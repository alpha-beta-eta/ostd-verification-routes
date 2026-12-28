// xinit.rs: /init for the non-x86 reproductions. Built with rustc for the bare-metal targets
// (riscv64imac-unknown-none-elf, aarch64-unknown-none-softfloat, loongarch64-unknown-none-softfloat),
// so no cross C toolchain is needed. Every syscall is issued directly with the generic Linux numbers.
//
// Scenarios (argv[1]):
//   hello    print one line and power off (boot check, and the Arm PAN check)
//   futex    FUTEX_WAKE_OP (SET 0, then ADD 1) on a word holding 5, then 0xffffffff (RISC-V cmpxchg)
//   futexor  FUTEX_WAKE_OP OR 0 on a word holding 5, then 0xffffffff
//   alias    touch a user page through its upper-half alias, munmap it, touch the alias again (Arm)
//   sigctx   raise a signal and print the zero-register slot of the saved context (LoongArch)
#![no_std]
#![no_main]

use core::panic::PanicInfo;

const SYS_WRITE: usize = 64;
const SYS_EXIT_GROUP: usize = 94;
const SYS_FUTEX: usize = 98;
const SYS_KILL: usize = 129;
const SYS_RT_SIGACTION: usize = 134;
const SYS_RT_SIGRETURN: usize = 139;
const SYS_REBOOT: usize = 142;
const SYS_SETUID: usize = 146;
const SYS_GETPID: usize = 172;
const SYS_MUNMAP: usize = 215;
const SYS_MMAP: usize = 222;

#[cfg(target_arch = "riscv64")]
core::arch::global_asm!(".globl _start", "_start:", "mv a0, sp", "call rmain", "1: j 1b");
#[cfg(target_arch = "aarch64")]
core::arch::global_asm!(".globl _start", "_start:", "mov x0, sp", "bl rmain", "1: b 1b");
#[cfg(target_arch = "loongarch64")]
core::arch::global_asm!(".globl _start", "_start:", "move $a0, $sp", "bl rmain", "1: b 1b");

#[cfg(target_arch = "riscv64")]
unsafe fn sys6(n: usize, a: [usize; 6], marker: usize) -> isize {
    let r: isize;
    core::arch::asm!("ecall", in("a7") n, inlateout("a0") a[0] => r, in("a1") a[1], in("a2") a[2],
        in("a3") a[3], in("a4") a[4], in("a5") a[5], in("t0") marker);
    r
}
#[cfg(target_arch = "aarch64")]
unsafe fn sys6(n: usize, a: [usize; 6], marker: usize) -> isize {
    let r: isize;
    core::arch::asm!("svc 0", in("x8") n, inlateout("x0") a[0] => r, in("x1") a[1], in("x2") a[2],
        in("x3") a[3], in("x4") a[4], in("x5") a[5], in("x9") marker);
    r
}
#[cfg(target_arch = "loongarch64")]
unsafe fn sys6(n: usize, a: [usize; 6], marker: usize) -> isize {
    let r: isize;
    // The Linux syscall ABI on LoongArch clobbers $t0-$t8; $t0 carries the marker in.
    core::arch::asm!("syscall 0", in("$a7") n, inlateout("$a0") a[0] => r, in("$a1") a[1],
        in("$a2") a[2], in("$a3") a[3], in("$a4") a[4], in("$a5") a[5],
        inlateout("$t0") marker => _, lateout("$t1") _, lateout("$t2") _, lateout("$t3") _,
        lateout("$t4") _, lateout("$t5") _, lateout("$t6") _, lateout("$t7") _, lateout("$t8") _);
    r
}

fn sys(n: usize, a0: usize, a1: usize, a2: usize, a3: usize, a4: usize, a5: usize) -> isize {
    unsafe { sys6(n, [a0, a1, a2, a3, a4, a5], 0) }
}

fn puts(s: &[u8]) {
    sys(SYS_WRITE, 1, s.as_ptr() as usize, s.len(), 0, 0, 0);
}

fn put_hex(v: u64) {
    let mut b = [0u8; 18];
    b[0] = b'0';
    b[1] = b'x';
    for i in 0..16 {
        let d = ((v >> ((15 - i) * 4)) & 0xf) as u8;
        b[2 + i] = if d < 10 { b'0' + d } else { b'a' + d - 10 };
    }
    puts(&b);
}

fn line(label: &[u8], v: u64) {
    puts(b"T ");
    puts(label);
    puts(b" ");
    put_hex(v);
    puts(b"\n");
}

fn poweroff() -> ! {
    sys(SYS_REBOOT, 0xfee1dead, 672274793, 0x4321fedc, 0, 0, 0);
    loop {
        sys(SYS_EXIT_GROUP, 0, 0, 0, 0, 0, 0);
    }
}

fn streq(p: *const u8, s: &[u8]) -> bool {
    if p.is_null() {
        return false;
    }
    for (i, c) in s.iter().enumerate() {
        if unsafe { *p.add(i) } != *c {
            return false;
        }
    }
    unsafe { *p.add(s.len()) == 0 }
}

static mut WORD_A: u32 = 0;
static mut WORD_B: u32 = 0;

// FUTEX_OP(op, oparg, CMP_EQ, 0)
const OP_SET0: usize = 0;
const OP_ADD1: usize = (1 << 28) | (1 << 12);
const OP_OR0: usize = 2 << 28;

fn futex_case(init: u32, op: usize) {
    unsafe {
        WORD_A = 0;
        WORD_B = init;
    }
    line(b"futex op", op as u64);
    line(b"futex init", init as u64);
    // FUTEX_WAKE_OP | FUTEX_PRIVATE_FLAG
    let r = sys(
        SYS_FUTEX,
        core::ptr::addr_of_mut!(WORD_A) as usize,
        5 | 128,
        1,
        1,
        core::ptr::addr_of_mut!(WORD_B) as usize,
        op,
    );
    let after = unsafe { core::ptr::read_volatile(core::ptr::addr_of!(WORD_B)) };
    line(b"futex ret", r as u64);
    line(b"futex word after", after as u64);
}

const MARK: usize = 0x5a5a_1234_5678_9abc;

#[cfg(target_arch = "loongarch64")]
const MARK_REG: usize = 12; // $t0 is r12
#[cfg(target_arch = "riscv64")]
const MARK_REG: usize = 5; // t0 is x5
#[cfg(target_arch = "aarch64")]
const MARK_REG: usize = 9;

extern "C" fn on_signal(_sig: i32, _info: *mut u8, uc: *mut u64) {
    // Find the saved marker register; the zero register sits MARK_REG slots before it
    // (sc_regs[0] on LoongArch and RISC-V; x0 is a real register on Arm, printed anyway).
    let mut idx = usize::MAX;
    for i in 0..160 {
        if unsafe { *uc.add(i) } as usize == MARK {
            idx = i;
            break;
        }
    }
    line(b"sigctx marker slot", idx as u64);
    if idx != usize::MAX && idx >= MARK_REG {
        line(b"sigctx regs[0]", unsafe { *uc.add(idx - MARK_REG) });
        line(b"sigctx regs[3] (sp)", unsafe { *uc.add(idx - MARK_REG + 3) });
    }
    poweroff();
}

extern "C" fn restorer() {
    sys(SYS_RT_SIGRETURN, 0, 0, 0, 0, 0, 0);
}

fn sigctx_case() {
    // struct sigaction as the kernel reads it: handler, flags, restorer, mask.
    let act: [usize; 4] = [on_signal as *const () as usize, 4 | 0x0400_0000, restorer as *const () as usize, 0];
    let r = sys(SYS_RT_SIGACTION, 10, act.as_ptr() as usize, 0, 8, 0, 0);
    line(b"sigaction ret", r as u64);
    let pid = sys(SYS_GETPID, 0, 0, 0, 0, 0, 0) as usize;
    let r = unsafe { sys6(SYS_KILL, [pid, 10, 0, 0, 0, 0], MARK) };
    line(b"kill ret (handler did not run)", r as u64);
}

fn alias_case() {
    let p = sys(SYS_MMAP, 0, 4096, 3, 0x22, usize::MAX, 0);
    line(b"mmap", p as u64);
    if p < 0 {
        return;
    }
    let p = p as usize;
    let q = p | 0xffff_0000_0000_0000;
    unsafe { core::ptr::write_volatile(p as *mut u64, 0x1122_3344_5566_7788) };
    puts(b"T reading the alias\n");
    line(b"alias before munmap", unsafe { core::ptr::read_volatile(q as *const u64) });
    let r = sys(SYS_MUNMAP, p, 4096, 0, 0, 0, 0);
    line(b"munmap", r as u64);
    puts(b"T reading the alias after munmap\n");
    line(b"alias after munmap", unsafe { core::ptr::read_volatile(q as *const u64) });
}

#[no_mangle]
extern "C" fn rmain(sp: *const usize) -> ! {
    let argc = unsafe { *sp };
    let argv1 = if argc > 1 { unsafe { *sp.add(2) as *const u8 } } else { core::ptr::null() };
    let w = sys(SYS_WRITE, 1, b"T start\n".as_ptr() as usize, 8, 0, 0, 0);
    let s = sys(SYS_SETUID, 1000, 0, 0, 0, 0, 0);
    line(b"first write ret", w as u64);
    line(b"setuid(1000) ret", s as u64);
    if w < 0 {
        // Writes from user memory fail; exit with the errno so the kernel log shows it.
        sys(SYS_EXIT_GROUP, (-w) as usize, 0, 0, 0, 0, 0);
    }
    if streq(argv1, b"futex") {
        futex_case(5, OP_SET0);
        futex_case(0xffff_ffff, OP_SET0);
        futex_case(5, OP_ADD1);
        futex_case(0xffff_ffff, OP_ADD1);
    } else if streq(argv1, b"futexor") {
        futex_case(5, OP_OR0);
        futex_case(0xffff_ffff, OP_OR0);
    } else if streq(argv1, b"alias") {
        alias_case();
    } else if streq(argv1, b"sigctx") {
        sigctx_case();
    }
    puts(b"T done\n");
    poweroff();
}

#[panic_handler]
fn panic(_: &PanicInfo) -> ! {
    puts(b"T rust panic\n");
    poweroff();
}
