// SPDX-License-Identifier: MPL-2.0
// n=12: ExfatDentrySet::validate_dentry_set, core/src/fs/fs_impls/exfat/dentry.rs:335. No precondition.
// The callees that can panic (state machine, verify_checksum, calculate_checksum, get_file_dentry) are proved too.
#![allow(dead_code, unused_variables, unused_imports)]
use std::ops::Range;
use vstd::prelude::*;

macro_rules! errno { ($e:ident, $m:expr) => { Error::$e } }

verus! {

global size_of usize == 8;

pub enum Error { EINVAL }
type Result<T> = std::result::Result<T, Error>;
const MAX_NAME_LENGTH: usize = 255;
const EXFAT_FILE_NAME_LEN: usize = 15;

// Payload of a dentry: only the type and, for File, the checksum matter here.
#[derive(Clone, Copy)]
pub struct Raw { b: [u8; 32] }
#[derive(Clone, Copy)]
pub struct ExfatFileDentry { checksum: u16, rest: Raw }
#[derive(Clone, Copy)]
pub enum ExfatDentry {
    File(ExfatFileDentry), Stream(Raw), Name(Raw), Bitmap(Raw), Upcase(Raw), VendorExt(Raw), VendorAlloc(Raw),
    GenericPrimary(Raw), GenericSecondary(Raw), Deleted(Raw), UnUsed,
}
impl ExfatDentry {
    /// Pod view of the payload (dentry.rs:37), no panic.
    #[verifier::external_body]
    fn as_le_bytes(&self) -> &[u8] { unimplemented!() }
}
/// utils.rs calc_checksum_16: enumerates the slice and uses rotate/wrapping arithmetic only.
#[verifier::external_body]
fn calc_checksum_16(data: &[u8], ignore: Range<usize>, prev: u16) -> u16 { unimplemented!() }

enum ExfatValidateDentryMode {
    Started,
    GetFile,
    GetStream,
    GetName(usize),
    GetBenignSecondary,
}

const MAX_NAME_DENTRIES: usize = MAX_NAME_LENGTH / EXFAT_FILE_NAME_LEN; // was local to the function

impl ExfatValidateDentryMode {
    /// The name count stays below the maximum, so `count + 1` cannot overflow.
    spec fn wf(self) -> bool { self is GetName ==> self->GetName_0 < MAX_NAME_DENTRIES }

    fn transit_to_next_state(&self, dentry: &ExfatDentry) -> (r: Result<Self>)
        requires self.wf(),
        ensures
            r is Ok ==> r->Ok_0.wf() && !(r->Ok_0 is Started),
            r is Ok && self is Started ==> dentry is File,
    {
        match self {
            ExfatValidateDentryMode::Started => {
                if matches!(dentry, ExfatDentry::File(_)) {
                    Ok(ExfatValidateDentryMode::GetFile)
                } else {
                    Err(errno!(EINVAL, "invalid dentry state machine"))
                }
            }
            ExfatValidateDentryMode::GetFile => {
                if matches!(dentry, ExfatDentry::Stream(_)) {
                    Ok(ExfatValidateDentryMode::GetStream)
                } else {
                    Err(errno!(EINVAL, "invalid dentry state machine"))
                }
            }
            ExfatValidateDentryMode::GetStream => {
                if matches!(dentry, ExfatDentry::Name(_)) {
                    Ok(ExfatValidateDentryMode::GetName(0))
                } else {
                    Err(errno!(EINVAL, "invalid dentry state machine"))
                }
            }
            ExfatValidateDentryMode::GetName(count) => {
                if *count + 1 < MAX_NAME_DENTRIES && matches!(dentry, ExfatDentry::Name(_)) { // was `count + 1`
                    Ok(ExfatValidateDentryMode::GetName(*count + 1))
                } else if matches!(dentry, ExfatDentry::GenericSecondary(_))
                    || matches!(dentry, ExfatDentry::VendorAlloc(_))
                    || matches!(dentry, ExfatDentry::VendorExt(_))
                {
                    Ok(ExfatValidateDentryMode::GetBenignSecondary)
                } else {
                    Err(errno!(EINVAL, "invalid dentry state machine"))
                }
            }
            ExfatValidateDentryMode::GetBenignSecondary => {
                if matches!(dentry, ExfatDentry::GenericSecondary(_))
                    || matches!(dentry, ExfatDentry::VendorAlloc(_))
                    || matches!(dentry, ExfatDentry::VendorExt(_))
                {
                    Ok(ExfatValidateDentryMode::GetBenignSecondary)
                } else {
                    Err(errno!(EINVAL, "invalid dentry state machine"))
                }
            }
        }
    }
}

pub struct ExfatDentrySet { dentries: Vec<ExfatDentry> }

impl ExfatDentrySet {
    const ES_IDX_FILE: usize = 0;

    spec fn file_first(self) -> bool { self.dentries@.len() > 0 && self.dentries@[0] is File }

    fn validate_dentry_set(&self) -> Result<()> {
        let mut status = ExfatValidateDentryMode::Started;

        // Maximum dentries = 255 + 1(File dentry)
        if self.dentries.len() > u8::MAX as usize + 1 {
            return Err(errno!(EINVAL, "too many dentries"));
        }

        for dentry in it: &self.dentries // `it:` names the ghost iterator
            invariant
                status.wf(),
                it.index@ == 0 ==> status is Started,
                it.index@ > 0 ==> !(status is Started) && self.file_first(),
        {
            status = status.transit_to_next_state(dentry)?;
        }

        if !matches!(status, ExfatValidateDentryMode::GetName(_))
            && !matches!(status, ExfatValidateDentryMode::GetBenignSecondary)
        {
            return Err(errno!(EINVAL, "dentries not enough"));
        }

        if !self.verify_checksum() {
            return Err(errno!(EINVAL, "checksum mismatched"));
        }

        Ok(())
    }

    fn get_file_dentry(&self) -> ExfatFileDentry
        requires self.file_first(),
    {
        if let ExfatDentry::File(file) = self.dentries[Self::ES_IDX_FILE] {
            file
        } else {
            assert(false); // was panic!("Not possible")
            vstd::pervasive::unreached()
        }
    }

    fn calculate_checksum(&self) -> u16
        requires self.file_first(),
    {
        let mut checksum = calc_checksum_16(
            self.dentries[Self::ES_IDX_FILE].as_le_bytes(),
            2..4, // was a const Range
            0,
        );

        // was `for dentry in self.dentries.iter().skip(1)`
        for i in 1..self.dentries.len() {
            checksum = calc_checksum_16(self.dentries[i].as_le_bytes(), 0..0, checksum);
        }
        checksum
    }

    // was in impl Checksum
    fn verify_checksum(&self) -> bool
        requires self.file_first(),
    {
        let checksum = self.calculate_checksum();
        let file = self.get_file_dentry();
        file.checksum == checksum
    }
}

} // verus!
