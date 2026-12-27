// SPDX-License-Identifier: MPL-2.0
// Panic freedom and termination of the exFAT parsing layer (dentry.rs, utils.rs, upcase_table.rs,
// super_block.rs of asterinas 2912c5390) for arbitrary disk contents, with fixes P1..P5.
// "CHG" marks a change to the executable code made only because of Verus; "Pn" marks a bug fix.
#![feature(allocator_api)]
#![allow(unused_imports, dead_code, unused_variables, unused_parens, unused_mut)]
use std::ops::Range;
use std::sync::{Arc, Weak};
use std::time::Duration;
use vstd::layout::size_of;
use vstd::prelude::*;
use vstd::std_specs::convert::TryFromSpecImpl;
use vstd::std_specs::iter::IteratorSpecImpl;

macro_rules! errno { ($e:ident $(, $m:expr)? $(,)?) => { Error::$e } }

/// Everything that is assumed. `--no-cheating` rejects assumptions outside trusted items.
#[verus::trusted]
mod env {
use super::{ExfatFs, ExfatUpcaseTable};
use std::sync::{Arc, Weak};
use std::time::Duration;
use vstd::layout::size_of;
use vstd::prelude::*;

verus! {

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Error { EIO, EINVAL, ENOENT }
pub type Result<T> = std::result::Result<T, Error>;

/// ostd-pod: `from_bytes` panics iff the length is not the size of the type. The value is unconstrained.
pub trait Pod: Copy {
    #[verifier::external_body]
    fn from_bytes(bytes: &[u8]) -> (r: Self)
        requires bytes@.len() == size_of::<Self>(),
    { unimplemented!() }

    #[verifier::external_body]
    fn as_bytes(&self) -> (r: &[u8])
        ensures r@.len() == size_of::<Self>(),
    { unimplemented!() }
}

/// Vmo-backed page cache. A read gives arbitrary bytes or an error.
#[verifier::external_body]
pub struct PageCache { p: std::sync::Mutex<Vec<u8>> }
impl PageCache {
    pub uninterp spec fn cap(self) -> int;
    /// The capacity is a usize multiple of the page size.
    #[verifier::external_body]
    pub fn size(&self) -> (r: usize)
        ensures r == self.cap(), r % 4096 == 0,
    { unimplemented!() }
    #[verifier::external_body]
    pub fn read_bytes(&self, offset: usize, buf: &mut [u8]) -> (r: Result<()>)
        ensures final(buf)@.len() == old(buf)@.len(),
    { unimplemented!() }
}

/// The disk; what is read is arbitrary.
#[verifier::external_body]
pub struct BlockDevice { p: std::sync::Mutex<Vec<u8>> }
impl BlockDevice {
    #[verifier::external_body]
    pub fn read_val<T: Pod>(&self, offset: usize) -> Result<T> { unimplemented!() }
}

/// Largest request that is taken to succeed: 128 KiB. vstd's `vec!` specification ignores
/// capacity overflow and memory exhaustion, both of which panic in the kernel.
pub const MAX_ALLOC: usize = 0x2_0000;
#[verifier::external_body]
pub fn zeroed_vec(n: usize) -> (r: Vec<u8>)
    requires n <= MAX_ALLOC,
    ensures r@.len() == n,
{ vec![0; n] }

/// Only passed around in these files (the uses are commented out in the kernel).
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub struct SpinLock<T> { t: std::sync::Mutex<T> }

#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(A)]
pub struct ExWeak<T: ?Sized, A: std::alloc::Allocator>(Weak<T, A>);

pub uninterp spec fn target(w: Weak<ExfatFs>) -> ExfatFs;
/// `Weak::upgrade` while the caller keeps a strong reference to the same object.
#[verifier::external_body]
pub fn upgrade(w: &Weak<ExfatFs>, Tracked(keep): Tracked<&Arc<ExfatFs>>) -> (r: Option<Arc<ExfatFs>>)
    requires target(*w) == **keep,
    ensures r is Some, *r->0 == target(*w),
{ w.upgrade() }
#[verifier::external_body]
pub fn clone_weak(w: &Weak<ExfatFs>) -> (r: Weak<ExfatFs>)
    ensures r == *w,
{ w.clone() }

/// `name.encode_utf16().collect()`. One unit takes at least one UTF-8 byte.
#[verifier::external_body]
pub fn encode_utf16(name: &str) -> (r: Vec<u16>)
    ensures r@.len() <= isize::MAX,
{ name.encode_utf16().collect() }

#[verifier::external_body]
pub fn to_uppercase(s: &str) -> String { s.to_uppercase() }

/// `name.eq(STR_EXFAT.as_bytes())`
#[verifier::external_body]
pub fn is_exfat(name: &[u8; 8]) -> bool { name.eq("EXFAT   ".as_bytes()) }

pub assume_specification[ Duration::as_nanos ](d: &Duration) -> u128;
/// Panics if the carry from the nanoseconds overflows the seconds.
pub assume_specification[ Duration::new ](secs: u64, nanos: u32) -> (r: Duration)
    requires secs + nanos / 1_000_000_000 <= u64::MAX,
;
/// `RealTimeClock::get().read_time()`
#[verifier::external_body]
pub fn read_real_time() -> Duration { unimplemented!() }

/// `u16::to_le_bytes`
#[verifier::external_body]
pub fn u16_to_le_bytes(x: u16) -> [u8; 2] { x.to_le_bytes() }

/// `Arc::downgrade`, used in the check `sat` only.
#[verifier::external_body]
pub fn downgrade(a: &Arc<ExfatFs>) -> (r: Weak<ExfatFs>)
    ensures target(r) == **a,
{ Arc::downgrade(a) }

} // verus!
}
pub use env::*;

verus! {

broadcast use vstd::layout::group_layout_axioms;

// ===== constants.rs, fat.rs, inode.rs =====
pub const MAX_NAME_LENGTH: usize = 255;
pub const EXFAT_FILE_NAME_LEN: usize = 15;
pub const UNICODE_SIZE: usize = 2;
pub const BOOT_SIGNATURE: u16 = 0xAA55;
pub const VOLUME_DIRTY: u16 = 0x0002;
pub const MEDIA_FAILURE: u16 = 0x0004;
pub const EXFAT_RESERVED_CLUSTERS: u32 = 2;
pub const EXFAT_FIRST_CLUSTER: u32 = 2;
pub const EXFAT_MIN_SECT_SIZE_BITS: u8 = 9;
pub const EXFAT_MAX_SECT_SIZE_BITS: u8 = 12;
pub type ClusterID = u32;

// CHG: replaces the bitflags! types.
#[derive(Clone, Copy)]
pub struct FatChainFlags { pub bits: u8 }
impl FatChainFlags {
    pub const ALLOC_POSSIBLE: FatChainFlags = FatChainFlags { bits: 0x01 };
    pub const FAT_CHAIN_NOT_IN_USE: FatChainFlags = FatChainFlags { bits: 0x03 };
    pub fn bits(&self) -> u8 { self.bits }
}
#[derive(Clone, Copy)]
pub struct FatAttr { pub bits: u16 }
impl FatAttr {
    pub const DIRECTORY: FatAttr = FatAttr { bits: 0x0010 };
    pub fn bits(&self) -> u16 { self.bits }
}
#[derive(Clone, Copy, PartialEq, Eq, Structural)]
pub enum InodeType { File, Dir }
#[derive(Clone, Copy)]
pub struct InodeMode { pub bits: u16 }

/// ostd/libs/align_ext; its panics are the preconditions.
pub trait AlignExt: Sized {
    spec fn can_align_up(self, align: Self) -> bool;
    fn align_up(self, align: Self) -> (r: Self)
        requires self.can_align_up(align);
}
impl AlignExt for usize {
    open spec fn can_align_up(self, align: usize) -> bool {
        &&& align >= 2 && align & sub(align, 1) == 0 // is_power_of_two
        &&& self + align - 1 <= usize::MAX
    }
    fn align_up(self, align: usize) -> (r: usize)
        ensures r <= self + align - 1,
    {
        // CHG: the assert! is the precondition.
        proof {
            let x = add(self, sub(align, 1));
            let m = !sub(align, 1);
            assert(x & m <= x) by (bit_vector);
        }
        self.checked_add(align - 1).unwrap() & !(align - 1)
    }
}

} // verus!

/// On-disk formats. Not assumptions: rustc evaluates every `global size_of` as well.
#[verus::trusted]
mod layout {
use super::env::Pod;
use vstd::layout::size_of;
use vstd::prelude::*;

verus! {

global size_of usize == 8;
global size_of RawExfatDentry == 32;
global size_of ExfatFileDentry == 32;
global size_of ExfatStreamDentry == 32;
global size_of ExfatNameDentry == 32;
global size_of ExfatBitmapDentry == 32;
global size_of ExfatUpcaseDentry == 32;
global size_of ExfatVendorExtDentry == 32;
global size_of ExfatVendorAllocDentry == 32;
global size_of ExfatGenericPrimaryDentry == 32;
global size_of ExfatGenericSecondaryDentry == 32;
global size_of ExfatDeletedDentry == 32;
global size_of ExfatBootSector == 512;

/// `global size_of` is visible in this module only.
pub proof fn lemma_sizes()
    ensures
        size_of::<RawExfatDentry>() == 32,
        size_of::<ExfatFileDentry>() == 32,
        size_of::<ExfatStreamDentry>() == 32,
        size_of::<ExfatNameDentry>() == 32,
        size_of::<ExfatBitmapDentry>() == 32,
        size_of::<ExfatUpcaseDentry>() == 32,
        size_of::<ExfatVendorExtDentry>() == 32,
        size_of::<ExfatVendorAllocDentry>() == 32,
        size_of::<ExfatGenericPrimaryDentry>() == 32,
        size_of::<ExfatGenericSecondaryDentry>() == 32,
        size_of::<ExfatDeletedDentry>() == 32,
{}

// Derived in the kernel.
impl Pod for RawExfatDentry {}
impl Pod for ExfatFileDentry {}
impl Pod for ExfatStreamDentry {}
impl Pod for ExfatNameDentry {}
impl Pod for ExfatBitmapDentry {}
impl Pod for ExfatUpcaseDentry {}
impl Pod for ExfatVendorExtDentry {}
impl Pod for ExfatVendorAllocDentry {}
impl Pod for ExfatGenericPrimaryDentry {}
impl Pod for ExfatGenericSecondaryDentry {}
impl Pod for ExfatDeletedDentry {}
impl Pod for ExfatBootSector {}

#[repr(C, packed)]
#[derive(Clone, Copy)]
pub struct RawExfatDentry {
    pub dentry_type: u8,
    pub value: [u8; 31],
}

/// On-disk dentry formats
#[repr(C, packed)]
#[derive(Clone, Copy)]
pub struct ExfatFileDentry {
    pub dentry_type: u8, // 0x85
    pub num_secondary: u8,
    pub checksum: u16,
    pub attribute: u16,
    pub reserved1: u16,
    pub create_time: u16,
    pub create_date: u16,
    pub modify_time: u16,
    pub modify_date: u16,
    pub access_time: u16,
    pub access_date: u16,
    pub create_time_cs: u8,
    pub modify_time_cs: u8,
    pub create_utc_offset: u8,
    pub modify_utc_offset: u8,
    pub access_utc_offset: u8,
    pub reserved2: [u8; 7],
}

#[repr(C, packed)]
#[derive(Clone, Copy)]
pub struct ExfatStreamDentry {
    pub dentry_type: u8, // 0xC0
    pub flags: u8,
    pub reserved1: u8,
    pub name_len: u8,
    pub name_hash: u16,
    pub reserved2: u16,
    pub valid_size: u64,
    pub reserved3: u32,
    pub start_cluster: u32,
    pub size: u64,
}

#[repr(C, packed)]
#[derive(Clone, Copy)]
pub struct ExfatNameDentry {
    pub dentry_type: u8, // 0xC1
    pub flags: u8,
    pub unicode_0_14: [u16; 15],
}

#[repr(C, packed)]
#[derive(Clone, Copy)]
pub struct ExfatBitmapDentry {
    pub dentry_type: u8,
    pub flags: u8,
    pub reserved: [u8; 18],
    pub start_cluster: u32,
    pub size: u64,
}

#[repr(C, packed)]
#[derive(Clone, Copy)]
pub struct ExfatUpcaseDentry {
    pub dentry_type: u8,
    pub reserved1: [u8; 3],
    pub checksum: u32,
    pub reserved2: [u8; 12],
    pub start_cluster: u32,
    pub size: u64,
}

#[repr(C, packed)]
#[derive(Clone, Copy)]
pub struct ExfatVendorExtDentry {
    pub dentry_type: u8,
    pub flags: u8,
    pub vendor_guid: [u8; 16],
    pub vendor_defined: [u8; 14],
}

#[repr(C, packed)]
#[derive(Clone, Copy)]
pub struct ExfatVendorAllocDentry {
    pub dentry_type: u8,
    pub flags: u8,
    pub vendor_guid: [u8; 16],
    pub vendor_defined: [u8; 2],
    pub start_cluster: u32,
    pub size: u64,
}

#[repr(C, packed)]
#[derive(Clone, Copy)]
pub struct ExfatGenericPrimaryDentry {
    pub dentry_type: u8,
    pub secondary_count: u8,
    pub checksum: u16,
    pub flags: u16,
    pub custom_defined: [u8; 14],
    pub start_cluster: u32,
    pub size: u64,
}

#[repr(C, packed)]
#[derive(Clone, Copy)]
pub struct ExfatGenericSecondaryDentry {
    pub dentry_type: u8,
    pub flags: u8,
    pub custom_defined: [u8; 18],
    pub start_cluster: u32,
    pub size: u64,
}

#[repr(C, packed)]
#[derive(Clone, Copy)]
pub struct ExfatDeletedDentry {
    pub dentry_type: u8,
    pub reserved: [u8; 31],
}

pub const BOOTSEC_JUMP_BOOT_LEN: usize = 3;
pub const BOOTSEC_FS_NAME_LEN: usize = 8;
pub const BOOTSEC_OLDBPB_LEN: usize = 53;
// EXFAT: Main and Backup Boot Sector (512 bytes)
#[repr(C, packed)]
#[derive(Clone, Copy)]
pub struct ExfatBootSector {
    pub jmp_boot: [u8; BOOTSEC_JUMP_BOOT_LEN],
    pub fs_name: [u8; BOOTSEC_FS_NAME_LEN],
    pub must_be_zero: [u8; BOOTSEC_OLDBPB_LEN],
    pub partition_offset: u64,
    pub vol_length: u64,
    pub fat_offset: u32,
    pub fat_length: u32,
    pub cluster_offset: u32,
    pub cluster_count: u32,
    pub root_cluster: u32,
    pub vol_serial: u32,
    pub fs_revision: [u8; 2],
    pub vol_flags: u16,
    pub sector_size_bits: u8,
    pub sector_per_cluster_bits: u8,
    pub num_fats: u8,
    pub drv_sel: u8,
    pub percent_in_use: u8,
    pub reserved: [u8; 7],
    pub boot_code: [u8; 390],
    pub signature: u16,
}

} // verus!
}
pub use layout::*;

/// The part of the `time` crate (0.3.53) that is used. Facts are tested in native/.
#[verus::trusted]
pub mod time {
    use vstd::prelude::*;
    verus! {
    #[derive(Debug)]
    pub struct ComponentRange { _p: u8 }
    #[verifier::external_body]
    #[derive(Clone, Copy)]
    pub struct OffsetDateTime { _p: i128 }
    impl OffsetDateTime {
        pub uninterp spec fn ts(self) -> i64;
        #[verifier::external_body]
        pub fn from_unix_timestamp_nanos(n: i128) -> std::result::Result<OffsetDateTime, ComponentRange> { unimplemented!() }
        #[verifier::external_body]
        pub fn year(self) -> (r: i32) ensures -999_999 <= r <= 999_999, { unimplemented!() }
        #[verifier::external_body]
        pub fn month(self) -> Month { unimplemented!() }
        #[verifier::external_body]
        pub fn day(self) -> (r: u8) ensures 1 <= r <= 31, { unimplemented!() }
        #[verifier::external_body]
        pub fn hour(self) -> (r: u8) ensures r < 24, { unimplemented!() }
        #[verifier::external_body]
        pub fn minute(self) -> (r: u8) ensures r < 60, { unimplemented!() }
        #[verifier::external_body]
        pub fn second(self) -> (r: u8) ensures r < 60, { unimplemented!() }
        #[verifier::external_body]
        pub fn nanosecond(self) -> (r: u32) ensures r < 1_000_000_000, { unimplemented!() }
        #[verifier::external_body]
        pub fn unix_timestamp(self) -> (r: i64) ensures r == self.ts(), { unimplemented!() }
    }
    #[derive(Clone, Copy)]
    #[repr(u8)]
    pub enum Month { January = 1, February, March, April, May, June, July, August, September, October, November, December }
    /// `Month::try_from(u8)`
    #[verifier::external_body]
    pub fn month_try_from(m: u8) -> std::result::Result<Month, ComponentRange> { unimplemented!() }
    #[verifier::external_body]
    #[derive(Clone, Copy)]
    pub struct Date { _p: i32 }
    impl Date {
        pub uninterp spec fn year(self) -> i32;
        #[verifier::external_body]
        pub fn from_calendar_date(year: i32, month: Month, day: u8) -> (r: std::result::Result<Date, ComponentRange>)
            ensures r is Ok ==> r->Ok_0.year() == year,
        { unimplemented!() }
    }
    #[verifier::external_body]
    #[derive(Clone, Copy)]
    pub struct Time { _p: i32 }
    impl Time {
        #[verifier::external_body]
        pub fn from_hms(hour: u8, minute: u8, second: u8) -> std::result::Result<Time, ComponentRange> { unimplemented!() }
    }
    #[verifier::external_body]
    #[derive(Clone, Copy)]
    pub struct PrimitiveDateTime { _p: i32 }
    impl PrimitiveDateTime {
        pub uninterp spec fn year(self) -> i32;
        #[verifier::external_body]
        pub fn new(date: Date, time: Time) -> (r: PrimitiveDateTime)
            ensures r.year() == date.year(),
        { unimplemented!() }
        /// Years 1970..=9999 lie between 0 and 253402300799 seconds after the epoch.
        #[verifier::external_body]
        pub fn assume_utc(self) -> (r: OffsetDateTime)
            ensures 1970 <= self.year() <= 9999 ==> 0 <= r.ts() <= 253_402_300_799,
        { unimplemented!() }
    }
    } // verus!
}
use crate::time::{OffsetDateTime, PrimitiveDateTime, Time};

verus! {

// ===== utils.rs =====
pub fn make_hash_index(cluster: ClusterID, offset: u32) -> usize {
    ((cluster as usize) << 32usize) | (offset as usize & 0xffffffffusize)
}

pub fn calc_checksum_32(data: &[u8]) -> u32 {
    let mut checksum: u32 = 0;
    for &value in data {
        checksum = checksum.rotate_right(1).wrapping_add(value as u32);
    }
    checksum
}

/// Calculating checksum, ignoring certarin bytes in the range
pub fn calc_checksum_16(data: &[u8], ignore: Range<usize>, prev_checksum: u16) -> u16 {
    let mut result = prev_checksum;
    for (pos, &value) in data.iter().enumerate() {
        // Ignore the checksum field
        if ignore.contains(&pos) {
            continue;
        }
        result = result.rotate_right(1).wrapping_add(value as u16);
    }
    result
}

// The callers pass the constants below only.
pub fn get_value_from_range(value: u16, range: Range<usize>) -> (r: u16)
    requires range.start < range.end <= 16, range.end - range.start < 16,
    ensures
        range.end - range.start <= 7 ==> r <= 127,
        range.end - range.start <= 5 ==> r <= 31,
{
    proof {
        let n = (range.end - range.start) as usize;
        assert(n < 16 ==> 1u16 << n >= 1) by (bit_vector);
        let v = value >> range.start;
        assert(n <= 7 ==> v & sub(1u16 << n, 1) <= 127) by (bit_vector);
        assert(n <= 5 ==> v & sub(1u16 << n, 1) <= 31) by (bit_vector);
    }
    (value >> range.start) & ((1 << (range.end - range.start)) - 1)
}

pub const DOUBLE_SECOND_RANGE: Range<usize> = 0..5;
pub const MINUTE_RANGE: Range<usize> = 5..11;
pub const HOUR_RANGE: Range<usize> = 11..16;
pub const DAY_RANGE: Range<usize> = 0..5;
pub const MONTH_RANGE: Range<usize> = 5..9;
pub const YEAR_RANGE: Range<usize> = 9..16;

pub const EXFAT_TIME_ZONE_VALID: u8 = 1 << 7;

#[derive(Clone, Copy)]
pub struct DosTimestamp {
    // Timestamp at the precision of double seconds.
    pub time: u16,
    pub date: u16,
    // Precise time in 10ms.
    pub increment_10ms: u8,
    pub utc_offset: u8,
}

impl DosTimestamp {
    pub fn now() -> Result<Self> {
        // CHG: only the not(ktest) branch.
        DosTimestamp::from_duration(read_real_time())
    }

    pub fn new(time: u16, date: u16, increment_10ms: u8, utc_offset: u8) -> (r: Result<Self>)
        ensures r is Ok,
    {
        let time = Self {
            time,
            date,
            increment_10ms,
            utc_offset,
        };
        Ok(time)
    }

    pub fn from_duration(duration: Duration) -> Result<Self> {
        let date_time_result =
            OffsetDateTime::from_unix_timestamp_nanos(duration.as_nanos() as i128);
        if date_time_result.is_err() {
            return Err(errno!(EINVAL, "failed to parse date time"));
        }

        let date_time = date_time_result.unwrap();

        let time = ((date_time.hour() as u16) << HOUR_RANGE.start)
            | ((date_time.minute() as u16) << MINUTE_RANGE.start)
            | ((date_time.second() as u16) >> 1);
        let date = (((date_time.year() - 1980) as u16) << YEAR_RANGE.start)
            | ((date_time.month() as u16) << MONTH_RANGE.start)
            | ((date_time.day() as u16) << DAY_RANGE.start);

        const NSEC_PER_10MSEC: u32 = 10000000;
        let increment_10ms =
            (date_time.second() as u32 % 2 * 100 + date_time.nanosecond() / NSEC_PER_10MSEC) as u8;

        Ok(Self {
            time,
            date,
            increment_10ms,
            utc_offset: 0,
        })
    }

    pub fn as_duration(&self) -> Result<Duration> {
        let year = 1980 + get_value_from_range(self.date, YEAR_RANGE) as u32;
        let month_result =
            time::month_try_from(get_value_from_range(self.date, MONTH_RANGE) as u8); // CHG: Month::try_from
        if month_result.is_err() {
            return Err(errno!(EINVAL, "invalid month"));
        }

        let month = month_result.unwrap();

        let day = get_value_from_range(self.date, DAY_RANGE);

        let hour = get_value_from_range(self.time, HOUR_RANGE);
        let minute = get_value_from_range(self.time, MINUTE_RANGE);
        let second = get_value_from_range(self.time, DOUBLE_SECOND_RANGE) * 2;

        let day_result = time::Date::from_calendar_date(year as i32, month, day as u8);
        if day_result.is_err() {
            return Err(errno!(EINVAL, "invalid day"));
        }

        let time_result = Time::from_hms(hour as u8, minute as u8, second as u8);
        if time_result.is_err() {
            return Err(errno!(EINVAL, "invalid time"));
        }

        let date_time = PrimitiveDateTime::new(day_result.unwrap(), time_result.unwrap());

        let mut sec = date_time.assume_utc().unix_timestamp() as u64;

        let mut nano_sec: u32 = 0;
        if self.increment_10ms != 0 {
            const NSEC_PER_MSEC: u32 = 1000000;
            sec += self.increment_10ms as u64 / 100;
            nano_sec = (self.increment_10ms as u32 % 100) * 10 * NSEC_PER_MSEC;
        }

        /* Adjust timezone to UTC0. */
        if (self.utc_offset & EXFAT_TIME_ZONE_VALID) != 0u8 {
            proof {
                let o = self.utc_offset;
                assert(o & !(1u8 << 7) <= 0x7F) by (bit_vector);
            }
            sec = Self::adjust_time_zone(sec, self.utc_offset & (!EXFAT_TIME_ZONE_VALID));
        } else {
            // TODO: Use mount info for timezone adjustment.
        }

        Ok(Duration::new(sec, nano_sec))
    }

    // The sign for time_zone <= 0x3F is wrong (known, see ../exfat-qemu, scenario tz); not a panic, left alone.
    fn adjust_time_zone(sec: u64, time_zone: u8) -> (r: u64)
        requires sec <= 253_402_300_801, time_zone <= 0x7F,
        ensures r <= 253_402_500_000,
    {
        if time_zone <= 0x3F {
            sec + Self::time_zone_sec(time_zone)
        } else {
            sec + Self::time_zone_sec(0x80_u8 - time_zone)
        }
    }

    fn time_zone_sec(x: u8) -> (r: u64)
        ensures r == x * 900,
    {
        // Each time zone represents 15 minutes.
        x as u64 * 15 * 60
    }
}

// ===== dentry.rs =====
pub const DENTRY_SIZE: usize = 32; // directory entry size

#[derive(Clone, Copy)]
pub enum ExfatDentry {
    File(ExfatFileDentry),
    Stream(ExfatStreamDentry),
    Name(ExfatNameDentry),
    Bitmap(ExfatBitmapDentry),
    Upcase(ExfatUpcaseDentry),
    VendorExt(ExfatVendorExtDentry),
    VendorAlloc(ExfatVendorAllocDentry),
    GenericPrimary(ExfatGenericPrimaryDentry),
    GenericSecondary(ExfatGenericSecondaryDentry),
    Deleted(ExfatDeletedDentry),
    UnUsed,
}

impl ExfatDentry {
    fn as_le_bytes(&self) -> (r: &[u8])
        ensures r@.len() == DENTRY_SIZE,
    {
        proof { lemma_sizes(); }
        match self {
            ExfatDentry::File(file) => file.as_bytes(),
            ExfatDentry::Stream(stream) => stream.as_bytes(),
            ExfatDentry::Name(name) => name.as_bytes(),
            ExfatDentry::Bitmap(bitmap) => bitmap.as_bytes(),
            ExfatDentry::Upcase(upcase) => upcase.as_bytes(),
            ExfatDentry::VendorExt(vendor_ext) => vendor_ext.as_bytes(),
            ExfatDentry::GenericPrimary(primary) => primary.as_bytes(),
            ExfatDentry::GenericSecondary(secondary) => secondary.as_bytes(),
            ExfatDentry::Deleted(deleted) => deleted.as_bytes(),
            _ => &[0; DENTRY_SIZE],
        }
    }
}

const EXFAT_UNUSED: u8 = 0x00;
const EXFAT_BITMAP: u8 = 0x81;
const EXFAT_UPCASE: u8 = 0x82;
const EXFAT_FILE: u8 = 0x85;
const EXFAT_STREAM: u8 = 0xC0;
const EXFAT_NAME: u8 = 0xC1;
const EXFAT_VENDOR_EXT: u8 = 0xE0;
const EXFAT_VENDOR_ALLOC: u8 = 0xE1;

impl TryFromSpecImpl<RawExfatDentry> for ExfatDentry {
    open spec fn obeys_try_from_spec() -> bool { false }
    open spec fn try_from_spec(v: RawExfatDentry) -> Result<Self> { arbitrary() }
}
impl TryFrom<RawExfatDentry> for ExfatDentry {
    type Error = Error;
    fn try_from(dentry: RawExfatDentry) -> (r: Result<Self>)
        ensures r is Ok,
    {
        proof { lemma_sizes(); }
        let dentry_bytes = dentry.as_bytes();
        match dentry.dentry_type {
            EXFAT_FILE => Ok(ExfatDentry::File(ExfatFileDentry::from_bytes(dentry_bytes))),
            EXFAT_STREAM => Ok(ExfatDentry::Stream(ExfatStreamDentry::from_bytes(dentry_bytes))),
            EXFAT_NAME => Ok(ExfatDentry::Name(ExfatNameDentry::from_bytes(dentry_bytes))),
            EXFAT_BITMAP => Ok(ExfatDentry::Bitmap(ExfatBitmapDentry::from_bytes(dentry_bytes))),
            EXFAT_UPCASE => Ok(ExfatDentry::Upcase(ExfatUpcaseDentry::from_bytes(dentry_bytes))),
            EXFAT_VENDOR_EXT => Ok(ExfatDentry::VendorExt(ExfatVendorExtDentry::from_bytes(dentry_bytes))),
            EXFAT_VENDOR_ALLOC => Ok(ExfatDentry::VendorAlloc(ExfatVendorAllocDentry::from_bytes(dentry_bytes))),

            EXFAT_UNUSED => Ok(ExfatDentry::UnUsed),
            // Deleted
            0x01..0x80 => Ok(ExfatDentry::Deleted(ExfatDeletedDentry::from_bytes(dentry_bytes))),
            // Primary
            0x80..0xC0 => Ok(ExfatDentry::GenericPrimary(ExfatGenericPrimaryDentry::from_bytes(dentry_bytes))),
            // Secondary
            0xC0..=0xFF => Ok(ExfatDentry::GenericSecondary(ExfatGenericSecondaryDentry::from_bytes(dentry_bytes))),
        }
    }
}

// State machine used to validate dentry set.
pub enum ExfatValidateDentryMode {
    Started,
    GetFile,
    GetStream,
    // 17 name dentires at maximal.
    GetName(usize),
    GetBenignSecondary,
}

impl ExfatValidateDentryMode {
    /// The state is consistent with the first `n` entries of `d`.
    pub open spec fn reached(self, d: Seq<ExfatDentry>, n: int) -> bool {
        &&& (n >= 1 ==> d[0] is File)
        &&& (n >= 2 ==> d[1] is Stream)
        &&& match self {
            ExfatValidateDentryMode::Started => n == 0,
            ExfatValidateDentryMode::GetFile => n == 1,
            ExfatValidateDentryMode::GetStream => n == 2,
            ExfatValidateDentryMode::GetName(count) => n >= 3 && count < 17,
            ExfatValidateDentryMode::GetBenignSecondary => n >= 3,
        }
    }

    fn transit_to_next_state(&self, dentry: &ExfatDentry, Ghost(d): Ghost<Seq<ExfatDentry>>, Ghost(n): Ghost<int>) -> (r: Result<Self>)
        requires self.reached(d, n), 0 <= n < d.len(), d[n] == *dentry,
        ensures r is Ok ==> r->Ok_0.reached(d, n + 1),
    {
        const MAX_NAME_DENTRIES: usize = MAX_NAME_LENGTH / EXFAT_FILE_NAME_LEN;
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
                if *count + 1 < MAX_NAME_DENTRIES && matches!(dentry, ExfatDentry::Name(_)) { // CHG: *count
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

pub trait Checksum {
    spec fn has_file(&self) -> bool;
    fn verify_checksum(&self) -> bool
        requires self.has_file();
    fn update_checksum(&mut self)
        requires old(self).has_file();
}

/// A set of dentries that collectively describe a file or folder.
/// Root directory cannot be represented as an ordinal dentryset.
pub struct ExfatDentrySet {
    pub dentries: Vec<ExfatDentry>,
}

impl ExfatDentrySet {
    /// Entry set indexes
    /// File dentry index.
    const ES_IDX_FILE: usize = 0;
    /// Stream dentry index.
    const ES_IDX_STREAM: usize = 1;

    /// What `new` establishes; the field is private in the kernel.
    pub open spec fn wf(self) -> bool {
        &&& 3 <= self.dentries@.len() <= 256
        &&& self.dentries@[0] is File
        &&& self.dentries@[1] is Stream
    }

    // The precondition is met by `from`, the only caller that passes false.
    pub fn new(dentries: Vec<ExfatDentry>, should_checksum_match: bool) -> (r: Result<Self>)
        requires !should_checksum_match ==> dentries@.len() > 0 && dentries@[0] is File,
        ensures r is Ok ==> r->Ok_0.wf() && r->Ok_0.dentries@.len() == dentries@.len(),
    {
        let mut dentry_set = ExfatDentrySet { dentries };
        if !should_checksum_match {
            dentry_set.update_checksum();
        }
        dentry_set.validate_dentry_set()?;
        Ok(dentry_set)
    }

    pub fn from(
        fs: Arc<ExfatFs>,
        name: &str,
        inode_type: InodeType,
        _mode: InodeMode,
    ) -> (r: Result<Self>)
        ensures r is Ok ==> r->Ok_0.wf(),
    {
        let attrs = {
            if inode_type == InodeType::Dir {
                FatAttr::DIRECTORY.bits()
            } else {
                0
            }
        };

        let name = ExfatName::from_str(name, fs.upcase_table())?;
        let mut name_dentries = name.to_dentries();

        let dos_time = DosTimestamp::now()?;

        let mut dentries = Vec::new();
        let file_dentry = ExfatDentry::File(ExfatFileDentry {
            dentry_type: EXFAT_FILE,
            num_secondary: (name_dentries.len() + 1) as u8,
            checksum: 0,
            attribute: attrs,
            reserved1: 0,
            create_time: dos_time.time,
            create_date: dos_time.date,
            modify_time: dos_time.time,
            modify_date: dos_time.date,
            access_time: dos_time.time,
            access_date: dos_time.date,
            create_time_cs: dos_time.increment_10ms,
            modify_time_cs: dos_time.increment_10ms,
            create_utc_offset: dos_time.utc_offset,
            modify_utc_offset: dos_time.utc_offset,
            access_utc_offset: dos_time.utc_offset,
            reserved2: [0; 7],
        });

        let stream_dentry = ExfatDentry::Stream(ExfatStreamDentry {
            dentry_type: EXFAT_STREAM,
            flags: FatChainFlags::FAT_CHAIN_NOT_IN_USE.bits(),
            reserved1: 0,
            name_len: name.0.len() as u8,
            name_hash: name.checksum(),
            reserved2: 0,
            valid_size: 0,
            reserved3: 0,
            start_cluster: 0,
            size: 0,
        });

        dentries.push(file_dentry);
        dentries.push(stream_dentry);
        dentries.append(&mut name_dentries);

        Self::new(dentries, false)
    }

    pub fn read_from(page_cache: &PageCache, offset: usize) -> (r: Result<Self>)
        ensures r is Ok ==> r->Ok_0.wf(),
    {
        let mut iter = ExfatDentryIterator::new(page_cache, offset, None)?;
        let primary_dentry_result = iter.next();

        if primary_dentry_result.is_none() {
            return Err(errno!(ENOENT));
        }

        let primary_dentry = primary_dentry_result.unwrap()?;

        if let ExfatDentry::File(file_dentry) = primary_dentry {
            Self::read_from_iterator(&file_dentry, &mut iter)
        } else {
            Err(errno!(EIO, "invalid dentry type, file dentry expected"))
        }
    }

    pub fn read_from_iterator(
        file_dentry: &ExfatFileDentry,
        iter: &mut ExfatDentryIterator,
    ) -> (r: Result<Self>)
        ensures r is Ok ==> r->Ok_0.wf(),
    {
        let num_secondary = file_dentry.num_secondary as usize;

        let mut dentries = Vec::<ExfatDentry>::with_capacity(num_secondary + 1);
        dentries.push(ExfatDentry::File(*file_dentry));

        for _i in 0..num_secondary {
            let dentry_result = iter.next();
            if dentry_result.is_none() {
                return Err(errno!(ENOENT));
            }
            let dentry = dentry_result.unwrap()?;
            dentries.push(dentry);
        }

        Self::new(dentries, true)
    }

    pub fn len(&self) -> (r: usize)
        ensures r == self.dentries@.len(),
    {
        self.dentries.len()
    }

    pub fn to_le_bytes(&self) -> (r: Vec<u8>)
        requires self.wf(),
        ensures r@.len() == self.dentries@.len() * DENTRY_SIZE,
    {
        let mut bytes = zeroed_vec(self.dentries.len() * DENTRY_SIZE); // CHG: vec![0; ..]
        for (i, dentry) in it: self.dentries.iter().enumerate()
            invariant
                self.wf(),
                bytes@.len() == self.dentries@.len() * DENTRY_SIZE,
                it.seq().len() == self.dentries@.len(),
                forall|k: int| 0 <= k < it.seq().len() ==> (#[trigger] it.seq()[k]).0 == k,
        {
            let dentry_bytes = dentry.as_le_bytes();
            let (_, to_write) = bytes.split_at_mut(i * DENTRY_SIZE);
            to_write[..DENTRY_SIZE].copy_from_slice(dentry_bytes)
        }
        bytes
    }

    fn validate_dentry_set(&self) -> (r: Result<()>)
        ensures r is Ok ==> self.wf(),
    {
        let mut status = ExfatValidateDentryMode::Started;

        // Maximum dentries = 255 + 1(File dentry)
        if self.dentries.len() > u8::MAX as usize + 1 {
            return Err(errno!(EINVAL, "too many dentries"));
        }

        for dentry in it: &self.dentries
            invariant
                it.seq().len() == self.dentries@.len(),
                forall|k: int| 0 <= k < it.seq().len() ==> *(#[trigger] it.seq()[k]) == self.dentries@[k],
                status.reached(self.dentries@, it.index()),
        {
            status = status.transit_to_next_state(dentry, Ghost(self.dentries@), Ghost(it.index()))?;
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

    // Weaker than wf because update_checksum runs before validation.
    pub fn get_file_dentry(&self) -> ExfatFileDentry
        requires self.has_file(),
    {
        if let ExfatDentry::File(file) = self.dentries[Self::ES_IDX_FILE] {
            file
        } else {
            vstd::pervasive::unreached() // CHG: panic!("Not possible"); requires false
        }
    }

    pub fn set_file_dentry(&mut self, file: &ExfatFileDentry)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        self.dentries[Self::ES_IDX_FILE] = ExfatDentry::File(*file);
    }

    pub fn get_stream_dentry(&self) -> ExfatStreamDentry
        requires self.wf(),
    {
        if let ExfatDentry::Stream(stream) = self.dentries[Self::ES_IDX_STREAM] {
            stream
        } else {
            vstd::pervasive::unreached() // CHG: panic!("Not possible"); requires false
        }
    }

    pub fn set_stream_dentry(&mut self, stream: &ExfatStreamDentry)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        self.dentries[Self::ES_IDX_STREAM] = ExfatDentry::Stream(*stream);
    }

    pub fn get_name(
        &self,
        upcase_table: Arc<SpinLock<ExfatUpcaseTable>>,
    ) -> Result<ExfatName>
        requires self.wf(),
    {
        // CHG: a loop instead of iter().filter_map(..).collect(); vstd has no filter_map.
        let mut name_dentries: Vec<ExfatNameDentry> = Vec::new();
        for &dentry in &self.dentries {
            if let ExfatDentry::Name(name_dentry) = dentry {
                name_dentries.push(name_dentry);
            }
        }

        let name = ExfatName::from_name_dentries(&name_dentries, upcase_table)?;
        if name.checksum() != self.get_stream_dentry().name_hash {
            return Err(errno!(EINVAL, "name hash mismatched"));
        }
        Ok(name)
    }

    /// Name dentries are not permitted to modify. We should create a new dentry set for renaming.
    fn calculate_checksum(&self) -> u16
        requires self.has_file(),
    {
        const CHECKSUM_BYTES_RANGE: Range<usize> = 2..4;
        const EMPTY_RANGE: Range<usize> = 0..0;

        let mut checksum = calc_checksum_16(
            self.dentries[Self::ES_IDX_FILE].as_le_bytes(),
            CHECKSUM_BYTES_RANGE,
            0,
        );

        for dentry in self.dentries.iter().skip(1) {
            checksum = calc_checksum_16(dentry.as_le_bytes(), EMPTY_RANGE, checksum);
        }
        checksum
    }
}

impl Checksum for ExfatDentrySet {
    open spec fn has_file(&self) -> bool {
        self.dentries@.len() > 0 && self.dentries@[0] is File
    }

    fn verify_checksum(&self) -> bool {
        let checksum = self.calculate_checksum();
        let file = self.get_file_dentry();
        file.checksum == checksum
    }

    fn update_checksum(&mut self)
        ensures
            final(self).has_file(),
            final(self).dentries@.len() == old(self).dentries@.len(),
            old(self).wf() ==> final(self).wf(),
    {
        let checksum = self.calculate_checksum();
        let mut file = self.get_file_dentry();
        file.checksum = checksum;
        self.dentries[Self::ES_IDX_FILE] = ExfatDentry::File(file);
    }
}

pub struct ExfatDentryIterator<'a> {
    /// The dentry position in current inode.
    entry: usize, // P1: was u32; `entry += 1` overflows in a directory of 2^37 bytes
    /// The page cache of the iterated inode.
    page_cache: &'a PageCache,
    /// Remaining size that can be iterated. If none, iterate through the whole cluster chain.
    size: Option<usize>,
}

impl<'a> ExfatDentryIterator<'a> {
    pub closed spec fn pos(self) -> int { self.entry as int }
    pub closed spec fn cache(self) -> PageCache { *self.page_cache }

    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        &&& self.entry * DENTRY_SIZE <= usize::MAX
        &&& self.size is Some ==> self.size->0 % DENTRY_SIZE == 0
    }

    pub fn new(
        page_cache: &'a PageCache,
        offset: usize,
        size: Option<usize>,
    ) -> (r: Result<Self>)
        ensures
            r is Ok <==> offset % DENTRY_SIZE == 0 && (size is Some ==> size->0 % DENTRY_SIZE == 0),
            r is Ok ==> r->Ok_0.pos() * DENTRY_SIZE == offset && r->Ok_0.cache() == page_cache,
    {
        if size.is_some() && !size.unwrap().is_multiple_of(DENTRY_SIZE) {
            return Err(errno!(EINVAL, "remaining size unaligned to dentry size"));
        }

        if !offset.is_multiple_of(DENTRY_SIZE) {
            return Err(errno!(EINVAL, "dentry offset unaligned to dentry size"));
        }

        Ok(Self {
            entry: offset / DENTRY_SIZE, // P1: was `as u32`
            page_cache,
            size,
        })
    }
}

impl IteratorSpecImpl for ExfatDentryIterator<'_> {
    // Not claimed: another thread may change the page cache between two calls.
    open spec fn obeys_prophetic_iter_laws(&self) -> bool { false }
    open spec fn remaining(&self) -> Seq<Self::Item> { arbitrary() }
    open spec fn produces(&self) -> Seq<bool> { arbitrary() }
    open spec fn decrease(&self) -> Option<nat> { None }
    open spec fn peek(&self, index: int) -> Option<Self::Item> { None }
}

impl Iterator for ExfatDentryIterator<'_> {
    type Item = Result<ExfatDentry>;

    fn next(&mut self) -> (r: Option<Self::Item>)
        ensures
            final(self).cache() == old(self).cache(),
            // Progress towards the end of the page cache, so a caller that stops at an error terminates.
            r matches Some(Ok(_)) ==> final(self).pos() == old(self).pos() + 1
                && old(self).pos() * DENTRY_SIZE < old(self).cache().cap(),
    {
        proof { use_type_invariant(&*self); lemma_sizes(); }
        if self.entry * DENTRY_SIZE >= self.page_cache.size() {
            return None;
        }

        if self.size.is_some() && self.size.unwrap() == 0 {
            return None;
        }

        let byte_start = self.entry * DENTRY_SIZE;
        let mut dentry_buf = [0u8; DENTRY_SIZE];

        let read_result = self.page_cache.read_bytes(byte_start, &mut dentry_buf);

        if let Err(_e) = read_result {
            return Some(Err(errno!(EIO, "Unable to read dentry from page cache.",)));
        }

        // The result is always OK.
        let dentry_result = ExfatDentry::try_from(RawExfatDentry::from_bytes(&dentry_buf)).unwrap();

        self.entry += 1;
        if let Some(s) = self.size {
            self.size = Some(s - DENTRY_SIZE);
        }

        Some(Ok(dentry_result))
    }
}

pub type UTF16Char = u16;

pub struct ExfatName(pub Vec<UTF16Char>);

impl ExfatName {
    pub fn from_name_dentries(
        names: &[ExfatNameDentry],
        upcase_table: Arc<SpinLock<ExfatUpcaseTable>>,
    ) -> Result<Self> {
        let mut exfat_name = ExfatName::new();
        for name in names {
            for value in name.unicode_0_14 {
                if value == 0 {
                    return Ok(exfat_name);
                }
                exfat_name.push_char(value, upcase_table.clone())?;
            }
        }
        Ok(exfat_name)
    }

    fn push_char(
        &mut self,
        value: UTF16Char,
        _upcase_table: Arc<SpinLock<ExfatUpcaseTable>>,
    ) -> Result<()> {
        if !Self::is_valid_char(value) {
            return Err(errno!(EINVAL, "not a valid char"));
        }
        self.0.push(value);
        Ok(())
    }

    fn is_valid_char(value: UTF16Char) -> bool {
        match value {
            0..0x20 => false, // Control Code
            0x22 => false,    // Quotation Mark
            0x2A => false,    // Asterisk
            0x2F => false,    // Forward slash
            0x3A => false,    // Colon
            0x3C => false,    // Less-than sign
            0x3E => false,    // Greater-than sign
            0x3F => false,    // Question mark
            0x5C => false,    // Back slash
            0x7C => false,    // Vertical bar
            _ => true,
        }
    }

    pub fn checksum(&self) -> u16 {
        // CHG: loops instead of flat_map(|character| character.to_le_bytes()).collect().
        let mut bytes: Vec<u8> = Vec::new();
        for character in self.0.iter() {
            for b in u16_to_le_bytes(*character) {
                bytes.push(b);
            }
        }
        const EMPTY_RANGE: Range<usize> = 0..0;
        calc_checksum_16(&bytes, EMPTY_RANGE, 0)
    }

    pub fn from_str(
        name: &str,
        _upcase_table: Arc<SpinLock<ExfatUpcaseTable>>,
    ) -> (r: Result<Self>)
        ensures r is Ok ==> r->Ok_0.0@.len() <= isize::MAX,
    {
        let name = ExfatName(encode_utf16(name));
        name.verify()?;
        Ok(name)
    }

    pub fn new() -> Self {
        ExfatName(Vec::new())
    }

    // The precondition holds for every Vec<u16>; vstd does not know that.
    pub fn to_dentries(&self) -> (r: Vec<ExfatDentry>)
        requires self.0@.len() <= isize::MAX,
        ensures r@.len() <= self.0@.len(),
    {
        let mut name_dentries = Vec::new();
        // CHG: a while loop instead of (0..self.0.len()).step_by(EXFAT_FILE_NAME_LEN).
        let mut start = 0;
        while start < self.0.len()
            invariant
                self.0@.len() <= isize::MAX,
                start <= isize::MAX + 15,
                name_dentries@.len() <= start,
                name_dentries@.len() <= self.0@.len(),
                name_dentries@.len() * 15 == start,
            decreases self.0@.len() + 15 - start,
        {
            let end = (start + EXFAT_FILE_NAME_LEN).min(self.0.len());
            let mut name: [u16; EXFAT_FILE_NAME_LEN] = [0; EXFAT_FILE_NAME_LEN];

            name[..end - start].copy_from_slice(&self.0[start..end]);

            name_dentries.push(ExfatDentry::Name(ExfatNameDentry {
                dentry_type: EXFAT_NAME,
                flags: 0,
                unicode_0_14: name,
            }));
            start += EXFAT_FILE_NAME_LEN;
        }
        name_dentries
    }

    pub fn verify(&self) -> Result<()> {
        if self
            .0
            .iter()
            .any(|&uni_char| !Self::is_valid_char(uni_char))
        {
            return Err(errno!(EINVAL, "invalid file name"));
        }
        // TODO:verify dots
        Ok(())
    }
}

impl Clone for ExfatName {
    fn clone(&self) -> Self {
        ExfatName(self.0.clone())
    }
}

// ===== upcase_table.rs =====
#[verus::trusted] // named by ExfatUpcaseTable
pub const UPCASE_MANDATORY_SIZE: usize = 128;

#[verifier::reject_recursive_types]
#[verus::trusted] // a type definition named by env
pub struct ExfatUpcaseTable {
    pub upcase_table: [u16; UPCASE_MANDATORY_SIZE],
    // CHG: the field `fs: Weak<ExfatFs>` is dropped; nothing reads it, and it makes the types recursive.
}

impl ExfatUpcaseTable {
    pub fn empty() -> Self {
        Self {
            upcase_table: [0; UPCASE_MANDATORY_SIZE],
        }
    }

    pub fn load_table_from_dentry(
        fs_weak: Weak<ExfatFs>,
        dentry: &ExfatUpcaseDentry,
        Tracked(k): Tracked<&Arc<ExfatFs>>,
    ) -> Result<Self>
        requires target(fs_weak) == **k, k.super_block.mount_ok(),
    {
        if (dentry.size as usize) < UPCASE_MANDATORY_SIZE * UNICODE_SIZE {
            return Err(errno!(EINVAL, "upcase table too small"));
        }
        // P2 (public #4551, #4560): the table maps at most 65536 code units of 2 bytes.
        if dentry.size as usize > 65536 * UNICODE_SIZE {
            return Err(errno!(EINVAL, "upcase table too large"));
        }

        let fs = upgrade(&fs_weak, Tracked(k)).unwrap();
        let num_clusters = (dentry.size as usize).align_up(fs.cluster_size()) / fs.cluster_size();
        let chain = ExfatChain::new(
            clone_weak(&fs_weak),
            dentry.start_cluster,
            Some(num_clusters as u32),
            FatChainFlags::ALLOC_POSSIBLE,
        )?;

        let mut buf = zeroed_vec(dentry.size as usize); // CHG: vec![0; ..]
        fs.read_meta_at(chain.physical_cluster_start_offset(Tracked(k))?, &mut buf)?;

        if dentry.checksum != calc_checksum_32(&buf) {
            return Err(errno!(EINVAL, "invalid checksum"));
        }

        let mut res = ExfatUpcaseTable {
            upcase_table: [0; UPCASE_MANDATORY_SIZE],
        };

        for i in 0..UPCASE_MANDATORY_SIZE
            invariant buf@.len() >= UPCASE_MANDATORY_SIZE * UNICODE_SIZE,
        {
            res.upcase_table[i] = (buf[2 * i] as u16) | ((buf[2 * i + 1] as u16) << 8);
        }

        Ok(res)
    }

    pub fn str_to_upcase(&self, value: &str) -> Result<String> {
        // TODO: use upcase table
        Ok(to_uppercase(value))
    }

    pub fn slice_to_upcase(&self, buf: &mut [UTF16Char]) -> Result<()> {
        // CHG: an index loop instead of `for value in buf`.
        for i in 0..buf.len()
            invariant buf@.len() == old(buf)@.len(),
        {
            buf[i] = self.char_to_upcase(buf[i])?;
        }
        Ok(())
    }

    pub fn char_to_upcase(&self, value: UTF16Char) -> Result<UTF16Char> {
        if (value as usize) < UPCASE_MANDATORY_SIZE {
            Ok(self.upcase_table[value as usize])
        } else {
            Ok(value)
        }
    }
}

// ===== fat.rs and fs.rs, the parts used above (proved in full in ../exfat-fat) =====
pub struct ExfatChain {
    pub current: ClusterID,
    pub num_clusters: u32,
    pub flags: FatChainFlags,
    pub fs: Weak<ExfatFs>,
}

impl ExfatChain {
    // CHG: only the case num_clusters = Some(_), the only one used here.
    pub fn new(fs: Weak<ExfatFs>, current: ClusterID, num_clusters: Option<u32>, flags: FatChainFlags) -> (r: Result<Self>)
        requires num_clusters is Some,
        ensures r is Ok ==> r->Ok_0.fs == fs,
    {
        let chain = Self { current, num_clusters: num_clusters.unwrap(), flags, fs };
        Ok(chain)
    }

    pub fn physical_cluster_start_offset(&self, Tracked(k): Tracked<&Arc<ExfatFs>>) -> Result<usize>
        requires target(self.fs) == **k, k.super_block.mount_ok(),
    {
        if self.current < EXFAT_RESERVED_CLUSTERS { // P3 (public #3801, #4387, #4395)
            return Err(errno!(EINVAL, "invalid cluster"));
        }
        let cluster_num = (self.current - EXFAT_RESERVED_CLUSTERS) as usize;
        let fs = upgrade(&self.fs, Tracked(k)).unwrap();
        proof {
            let sb = fs.super_block;
            assert(cluster_num * sb.cluster_size <= 0x1_0000_0000 * 0x200_0000) by (nonlinear_arith)
                requires cluster_num <= 0x1_0000_0000, sb.cluster_size <= 0x200_0000;
            assert(sb.data_start_sector * sb.sector_size <= 0x1_0000_0000 * 4096) by (nonlinear_arith)
                requires sb.data_start_sector <= 0x1_0000_0000, sb.sector_size <= 4096;
        }
        Ok((cluster_num * fs.cluster_size())
            + fs.super_block().data_start_sector as usize
                * fs.super_block().sector_size as usize)
    }
}

#[verus::trusted] // a type definition named by env
pub struct ExfatFs {
    pub super_block: ExfatSuperBlock,
    pub meta_cache: PageCache,
    pub upcase_table: Arc<SpinLock<ExfatUpcaseTable>>,
}

impl ExfatFs {
    fn super_block(&self) -> (r: ExfatSuperBlock)
        ensures r == self.super_block,
    { self.super_block }

    fn cluster_size(&self) -> (r: usize)
        ensures r == self.super_block.cluster_size,
    { self.super_block.cluster_size as usize }

    fn upcase_table(&self) -> Arc<SpinLock<ExfatUpcaseTable>> { self.upcase_table.clone() }

    fn read_meta_at(&self, offset: usize, buf: &mut [u8]) -> (r: Result<()>)
        ensures final(buf)@.len() == old(buf)@.len(),
    {
        self.meta_cache.read_bytes(offset, buf)?;
        Ok(())
    }

    pub fn read_super_block(block_device: &BlockDevice) -> (r: Result<ExfatSuperBlock>)
        ensures r is Ok ==> r->Ok_0.mount_ok(),
    {
        let boot_sector = block_device.read_val::<ExfatBootSector>(0)?;
        /* Check the validity of BOOT */
        if boot_sector.signature != BOOT_SIGNATURE {
            return Err(errno!(EINVAL, "invalid boot record signature"));
        }

        if !is_exfat(&boot_sector.fs_name) {
            return Err(errno!(EINVAL, "invalid fs name"));
        }

        /*
         * must_be_zero field must be filled with zero to prevent mounting
         * from FAT volume.
         */
        if boot_sector.must_be_zero.iter().any(|&x| x != 0) {
            return Err(errno!(
                EINVAL,
                "must_be_zero field must be filled with zero"
            ));
        }

        if boot_sector.num_fats != 1 && boot_sector.num_fats != 2 {
            return Err(errno!(EINVAL, "bogus number of FAT structure"));
        }

        // sect_size_bits could be at least 9 and at most 12.
        if boot_sector.sector_size_bits < EXFAT_MIN_SECT_SIZE_BITS
            || boot_sector.sector_size_bits > EXFAT_MAX_SECT_SIZE_BITS
        {
            return Err(errno!(EINVAL, "bogus sector size bits"));
        }

        // P4 (public #3799, #4383, #4391): was a u8 addition.
        if boot_sector.sector_per_cluster_bits as u32 + boot_sector.sector_size_bits as u32 > 25 {
            return Err(errno!(EINVAL, "bogus sector size bits per cluster"));
        }

        // P5 (public #3800, #4384, #4392, #4071)
        if boot_sector.cluster_count > 0xFFFF_FFF5 {
            return Err(errno!(EINVAL, "bogus cluster count"));
        }

        let super_block = ExfatSuperBlock::try_from(boot_sector)?;

        proof {
            let n = super_block.num_fat_sectors as u64;
            let s = boot_sector.sector_size_bits;
            assert(n <= 0xFFFF_FFFF && s <= 12 ==> n << s <= 0xFFF_FFFF_F000) by (bit_vector);
            assert(n * boot_sector.num_fats <= 0x2_0000_0000) by (nonlinear_arith)
                requires n <= 0xFFFF_FFFF, boot_sector.num_fats <= 2;
        }
        /* Check consistencies */
        if ((super_block.num_fat_sectors as u64) << boot_sector.sector_size_bits)
            < (super_block.num_clusters as u64) * 4
        {
            return Err(errno!(EINVAL, "bogus fat length"));
        }

        if super_block.data_start_sector
            < super_block.fat1_start_sector
                + (super_block.num_fat_sectors as u64 * boot_sector.num_fats as u64)
        {
            return Err(errno!(EINVAL, "bogus data start vector"));
        }

        // CHG: the two warn! on vol_flags and the empty calibrate_blocksize are dropped.
        Ok(super_block)
    }
}

// ===== super_block.rs =====
#[repr(C, packed)]
#[derive(Clone, Copy)]
// The in-memory superblock info
#[verus::trusted] // a type definition named by env
pub struct ExfatSuperBlock {
    pub num_sectors: u64,
    pub num_clusters: u32,
    pub sector_size: u32,
    pub cluster_size: u32,
    pub cluster_size_bits: u32,
    pub sect_per_cluster: u32,
    pub sect_per_cluster_bits: u32,
    pub fat1_start_sector: u64,
    pub fat2_start_sector: u64,
    pub data_start_sector: u64,
    pub num_fat_sectors: u32,
    pub root_dir: u32,
    pub dentries_per_clu: u32,
    pub vol_flags: u32,
    pub vol_flags_persistent: u32,
    pub cluster_search_ptr: u32,
    pub used_clusters: u32,
}

const DENTRY_SIZE_BITS: u32 = 5;

impl ExfatSuperBlock {
    /// What mount guarantees; proved for `read_super_block`.
    pub open spec fn mount_ok(self) -> bool {
        &&& 512 <= self.sector_size <= 4096
        &&& 512 <= self.cluster_size <= 0x200_0000
        &&& (self.cluster_size as usize) & sub(self.cluster_size as usize, 1) == 0
        &&& self.data_start_sector <= u32::MAX
        &&& 2 <= self.num_clusters
    }

    // CHG: was `impl TryFrom<ExfatBootSector>`, which cannot have a precondition. The only caller,
    // read_super_block (fs.rs:281), checks these fields first.
    pub fn try_from(sector: ExfatBootSector) -> (r: Result<ExfatSuperBlock>)
        requires
            9 <= sector.sector_size_bits <= 12,
            sector.sector_per_cluster_bits + sector.sector_size_bits <= 25,
            sector.cluster_count + 2 <= u32::MAX,
        ensures r is Ok, r->Ok_0.mount_ok(), r->Ok_0.fat1_start_sector == sector.fat_offset,
    {
        const EXFAT_CLUSTERS_UNTRACKED: u32 = !0;

        proof {
            let b = sector.sector_size_bits;
            let c = (sector.sector_per_cluster_bits + sector.sector_size_bits) as u32;
            assert(9 <= b <= 12 ==> 512 <= 1u32 << b <= 4096) by (bit_vector);
            assert(9 <= c <= 25 ==> 512 <= 1u32 << c <= 0x200_0000) by (bit_vector);
            assert(9 <= c <= 25 ==> ((1u32 << c) as usize) & sub((1u32 << c) as usize, 1) == 0) by (bit_vector);
        }
        let mut block = ExfatSuperBlock {
            num_sectors: sector.vol_length,
            num_clusters: sector.cluster_count + EXFAT_RESERVED_CLUSTERS,

            sector_size: 1 << sector.sector_size_bits,

            cluster_size: 1 << (sector.sector_per_cluster_bits + sector.sector_size_bits) as u32,
            cluster_size_bits: (sector.sector_per_cluster_bits + sector.sector_size_bits) as u32,

            sect_per_cluster: 1 << sector.sector_per_cluster_bits as u32,
            sect_per_cluster_bits: sector.sector_per_cluster_bits as u32,

            fat1_start_sector: sector.fat_offset as u64,
            fat2_start_sector: sector.fat_offset as u64,
            data_start_sector: sector.cluster_offset as u64,

            num_fat_sectors: sector.fat_length,

            root_dir: sector.root_cluster,

            dentries_per_clu: 1
                << ((sector.sector_per_cluster_bits + sector.sector_size_bits) as u32
                    - DENTRY_SIZE_BITS),

            vol_flags: sector.vol_flags as u32,
            vol_flags_persistent: (sector.vol_flags & (VOLUME_DIRTY | MEDIA_FAILURE)) as u32,

            cluster_search_ptr: EXFAT_FIRST_CLUSTER,
            used_clusters: EXFAT_CLUSTERS_UNTRACKED,
        };

        // Wrong condition (F10 in ../exfat-fat, should be num_fats); not a panic, left alone.
        if block.num_fat_sectors == 2 {
            block.fat2_start_sector += block.num_fat_sectors as u64;
        }

        Ok(block)
    }
}

// ===== checks of the specification =====
/// The loop shape used by the callers in inode.rs (`for d in iter { d?; .. }`) terminates.
fn scan(mut iter: ExfatDentryIterator) -> (r: Result<()>) {
    loop
        invariant true,
        decreases iter.cache().cap() + DENTRY_SIZE - iter.pos() * DENTRY_SIZE,
    {
        match iter.next() {
            None => return Ok(()),
            Some(Err(e)) => return Err(e),
            Some(Ok(_)) => {}
        }
    }
}

/// The preconditions can be met starting from an arbitrary disk, in the order of the kernel:
/// mount, load the upcase table, read a dentry set, update it as sync_metadata does, create a file.
fn sat(dev: &BlockDevice, meta_cache: PageCache, table: Arc<SpinLock<ExfatUpcaseTable>>, dir: &PageCache, off: usize) -> Result<()> {
    let super_block = ExfatFs::read_super_block(dev)?;
    let fs = Arc::new(ExfatFs { super_block, meta_cache, upcase_table: table });
    let mut iter = ExfatDentryIterator::new(dir, 0, None)?;
    if let Some(Ok(ExfatDentry::Upcase(d))) = iter.next() {
        let t = ExfatUpcaseTable::load_table_from_dentry(downgrade(&fs), &d, Tracked(&fs))?;
        let _ = t.char_to_upcase(97);
    }
    let mut set = ExfatDentrySet::read_from(dir, off)?;
    let file = set.get_file_dentry();
    let stream = set.get_stream_dentry();
    let _ = DosTimestamp::new(file.create_time, file.create_date, file.create_time_cs, file.create_utc_offset)?.as_duration();
    let _ = set.get_name(fs.upcase_table());
    set.set_file_dentry(&file);
    set.set_stream_dentry(&stream);
    set.update_checksum();
    let bytes = set.to_le_bytes();
    let new = ExfatDentrySet::from(fs, "A", InodeType::File, InodeMode { bits: 0 })?;
    let bytes = new.to_le_bytes();
    Ok(())
}

} // verus!
