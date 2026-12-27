// SPDX-License-Identifier: MPL-2.0
// <PciDeviceLocation>::write32, core/comps/pci/src/device_info.rs:82, with the x86 arch::write32
#![allow(unused_imports, dead_code, unused_variables)]
use vstd::prelude::*;
verus! {
global size_of usize == 8;

#[derive(Debug)]
pub enum Error { InvalidArgs, IoError }

#[derive(Clone, Copy)]
pub struct PciDeviceLocation { pub bus: u8, pub device: u8, pub function: u8 }

// ===== trusted environment =====
#[verifier::external_body] pub struct IoMem { x: u8 }
impl IoMem {
    pub uninterp spec fn base(self) -> int;
    pub uninterp spec fn size(self) -> int;
    /// ostd/src/io/io_mem/mod.rs:297: Err iff out of range or misaligned.
    #[verifier::external_body]
    pub fn write_once(&self, offset: usize, value: &u32) -> (r: Result<(), Error>)
        ensures r is Ok <==> offset + 4 <= self.size() && (self.base() + offset) % 4 == 0,
    { unimplemented!() }
}
#[verifier::external_body] pub struct PioPorts { x: u8 }
impl PioPorts {
    /// CHANGED: `lock()` and the two port writes; none of them can fail.
    #[verifier::external_body] pub fn write(&self, address: u32, value: u32) { }
}
/// The two `Once` statics after arch::init (x86/mod.rs:115).
pub uninterp spec fn ecam() -> Option<IoMem>;
pub uninterp spec fn pio() -> bool;
#[verifier::external_body]
pub fn get_ecam() -> (r: Option<&'static IoMem>) ensures r is Some <==> ecam() is Some, r is Some ==> *r->0 == ecam()->0 { unimplemented!() }
#[verifier::external_body]
pub fn get_pio() -> (r: Option<&'static PioPorts>) ensures r is Some <==> pio() { unimplemented!() }

// ===== spec =====
/// UNPROVED here: the configuration space is initialised and covers this bus. pci_init runs arch::init
/// before scan_bus (lib.rs:64,72), locations are built only in scan_bus after range.contains(bus)
/// (lib.rs:92,109), and init maps (bus_end + 1) << 20 bytes. The 4-byte alignment of the ECAM base
/// comes from the ACPI MCFG table and is not checked by code read here.
pub open spec fn accessible(l: PciDeviceLocation) -> bool {
    &&& l.device <= 31 && l.function <= 7
    &&& ecam() matches Some(m) ==> m.base() % 4 == 0 && m.size() >= (l.bus + 1) * 0x10_0000
    &&& ecam() is None ==> pio()
}

const PCI_ECAM_MAX_OFFSET: u32 = 0xffc;
const PCI_ECAM_BUS_SHIFT: u32 = 20;
const PCI_ECAM_DEVICE_SHIFT: u32 = 15;
const PCI_ECAM_FUNCTION_SHIFT: u32 = 12;
const PCI_PIO_MAX_OFFSET: u32 = 0xfc;
const PCI_PIO_BUS_SHIFT: u32 = 16;
const PCI_PIO_DEVICE_SHIFT: u32 = 11;
const PCI_PIO_FUNCTION_SHIFT: u32 = 8;

fn encode_as_address_offset(location: &PciDeviceLocation) -> (r: u32)
    ensures r == ((location.bus as u32) << 20u32) | ((location.device as u32) << 15u32) | ((location.function as u32) << 12u32),
{
    ((location.bus as u32) << PCI_ECAM_BUS_SHIFT)
        | ((location.device as u32) << PCI_ECAM_DEVICE_SHIFT)
        | ((location.function as u32) << PCI_ECAM_FUNCTION_SHIFT)
}
fn encode_as_port(location: &PciDeviceLocation) -> u32 {
    (1u32 << 31)
        | ((location.bus as u32) << PCI_PIO_BUS_SHIFT)
        | ((location.device as u32) << PCI_PIO_DEVICE_SHIFT)
        | ((location.function as u32) << PCI_PIO_FUNCTION_SHIFT)
}

pub fn arch_write32(location: &PciDeviceLocation, offset: u32, value: u32) -> (r: Result<(), Error>)
    requires accessible(*location), offset % 4 == 0,
    ensures offset <= 0xfc ==> r is Ok,
{
    if let Some(ecam) = get_ecam() {
        if offset > PCI_ECAM_MAX_OFFSET {
            return Err(Error::InvalidArgs);
        }
        let ghost (b, d, f) = (location.bus as u32, location.device as u32, location.function as u32);
        assert(b <= 255 && d <= 31 && f <= 7 && offset <= 0xffc && offset % 4 == 0 ==> {
            let a = ((b << 20u32) | (d << 15u32) | (f << 12u32)) | offset;
            a % 4 == 0 && a < add(mul(b, 0x10_0000), 0x10_0000)
        }) by (bit_vector);
        ecam.write_once((encode_as_address_offset(location) | offset) as usize, &value)?;
        return Ok(());
    }

    if let Some(pio_ports) = get_pio() {
        if offset > PCI_PIO_MAX_OFFSET {
            return Err(Error::InvalidArgs);
        }
        pio_ports.write(encode_as_port(location) | offset, value); // CHANGED: see PioPorts::write; to_le dropped
        return Ok(());
    }

    Err(Error::IoError)
}

impl PciDeviceLocation {
    // Offsets from the callers, all multiples of 4 and at most 0xfc: write8/write16 pass `offset & !3`
    // with offset = Command = 4 (common_device.rs:57, msix.rs:142) or msix ptr + 2 (msix.rs:216, ptr is a
    // u8 aligned down to 4, mod.rs:89,96); cfg_space.rs:394..512 passes 0x10 + 4 * index (+ 4) <= 0x28.
    // vendor.rs:82 forwards any offset, but nothing in the kernel calls the vendor write functions.
    pub fn write32(&self, offset: u16, val: u32)
        requires accessible(*self), offset % 4 == 0, offset <= 0xfc,
    {
        assert(offset % 4 == 0 ==> (offset & 0b11) == 0) by (bit_vector);
        let aligned = (offset & 0b11) == 0; // CHANGED: debug_assert!
        assert(aligned);
        arch_write32(self, offset as u32, val).unwrap()
    }
}
}
