// Runner for AArch64 (qemu-system-aarch64 -M virt,virtualization=on,gic-version=3). EL2 loads a state and
// enters EL1 or EL0 at the snippet; every snippet stops with brk, which MDCR_EL2.TDE sends to EL2, so that
// no EL1 register changes. EL1 runs on an identity map (RAM only for EL1); RAM appears again at ALIAS for EL0.
// Record in : v[32], x0..x30, sp, pc, pstate, fpcr, fpsr, sys[NSYS], fixup pc, pad, mem[MEMW]
// Record out: v[32], x0..x30, sp, pc, pstate, esr_el2, 0, fpcr, fpsr, sys before, sys after, mem
.arch armv8.5-a
.globl _start
.section .text.start, "ax"
_start:
    ldr x0, =stack_top
    mov sp, x0
    ldr x0, =vec2
    msr vbar_el2, x0
    mov x0, #(1 << 31)              // HCR_EL2.RW
    msr hcr_el2, x0
    mov x0, #(1 << 8)               // MDCR_EL2.TDE
    msr mdcr_el2, x0
    msr cptr_el2, xzr
    mov x0, #3
    msr cnthctl_el2, x0
    msr cntvoff_el2, xzr
    mrs x0, mpidr_el1
    msr vmpidr_el2, x0
    mov x0, #0xf
    msr S3_4_C12_C9_5, x0           // ICC_SRE_EL2
    isb
    ldr x0, =l1
    mov x1, #0x405                  // device, EL1 only
    str x1, [x0]
    ldr x1, =(0x40000000 | 0x701)   // normal memory, EL1 only
    str x1, [x0, #8]
    ldr x1, =(0x40000000 | 0x741)   // the same RAM for EL0
    str x1, [x0, #32]
    ldr x19, =vec                   // next input
    ldr x20, =out                   // next output
    ldp x21, x0, [x19], #16         // number of records
next:
    cbz x21, done
    tlbi alle1
    ldr x0, =SCR
    ldr x1, =IN_MEM
    add x1, x1, x19
    mov x2, #MEMW
1:  ldr x3, [x1], #8
    str x3, [x0], #8
    subs x2, x2, #1
    b.ne 1b
    add x22, x19, #(IN_SYS)
    WRSYS
    ldr x0, [x19, #IN_FIX]
    ldr x1, =fixpc
    str x0, [x1]
    dsb sy
    isb
    add x22, x20, #(OUT_SYS)
    RDSYS
    add x0, x19, #(512 + 31 * 8)
    ldp x1, x2, [x0]                // sp, pc
    msr sp_el1, x1
    msr elr_el2, x2
    ldp x1, x2, [x0, #16]           // pstate, fpcr
    msr spsr_el2, x1
    msr fpcr, x2
    ldr x1, [x0, #32]
    msr fpsr, x1
    .irp r, 0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30
    LQ \r, x19
    .endr
    ldr x0, =save
    stp x19, x20, [x0]
    str x21, [x0, #16]
    add x30, x19, #512
    .irp r, 0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28
    LX \r
    .endr
    ldr x30, [x30, #240]
    eret

.balign 2048
vec2:
.rept 16
    .balign 128
    b cap
.endr
cap:
    msr tpidr_el2, x0
    ldr x0, =save
    str x20, [x0, #24]
    ldr x20, [x0, #8]
    add x0, x20, #512
    stp x1, x2, [x0, #8]
    .irp r, 3, 5, 7, 9, 11, 13, 15, 17
    SX \r
    .endr
    str x19, [x0, #152]
    ldr x1, =save
    ldr x1, [x1, #24]
    str x1, [x0, #160]
    .irp r, 21, 23, 25, 27, 29
    SX \r
    .endr
    mrs x1, tpidr_el2
    str x1, [x0]
    mrs x1, sp_el1
    mrs x2, elr_el2
    stp x1, x2, [x0, #248]
    mrs x1, spsr_el2
    mrs x2, esr_el2
    stp x1, x2, [x0, #264]
    mrs x1, fpcr
    mrs x2, fpsr
    stp x1, x2, [x0, #288]
    .irp r, 0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30
    SQ \r, x20
    .endr
    add x22, x20, #(OUT_SYS + NSYS * 8)
    RDSYS
    ldr x0, =SCR
    mov x2, #MEMW
1:  ldr x3, [x0], #8
    str x3, [x22], #8
    subs x2, x2, #1
    b.ne 1b
    ldr x0, =save
    ldr x19, [x0]
    ldr x21, [x0, #16]
    mov x20, x22
    ldr x0, =IN_SIZE
    add x19, x19, x0
    sub x21, x21, #1
    b next
done:
    ldr x0, =out
    ldr x1, =0x09000000
1:  cmp x0, x20
    b.hs 2f
    ldrb w2, [x0], #1
    strb w2, [x1]
    b 1b
2:  ldr w0, =0x84000008             // PSCI SYSTEM_OFF, answered by QEMU
    smc #0
    b .

// vector tables for EL1: one that stops at once, one that does what OSTD's handler does for an ex_table entry
.balign 2048
.globl vt, vfix
vt:
.rept 16
    .balign 128
    brk #1
.endr
.balign 2048
vfix:
.rept 16
    .balign 128
    msr sp_el0, x0
    ldr x0, =fixpc
    ldr x0, [x0]
    msr elr_el1, x0
    mrs x0, sp_el0
    eret
.endr
.globl vt_10, vt_20
.set vt_10, vt + 0x200
.set vt_20, vt + 0x400
.ltorg
.data
.balign 16
save: .quad 0, 0, 0, 0
fixpc: .quad 0
.balign 4096
.globl l1
l1: .skip 4096
    .skip 4096
stack_top:
.globl ustack
ustack:
