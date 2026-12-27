# Runner for RV64 (qemu-system-riscv64 -M virt -bios none). M-mode loads a state, enters S-mode at the
# snippet; every snippet stops with ebreak, which comes back to M-mode without touching S-mode state.
# Record in : x0 slot = code address, x1..x31, csr[NCSR], fcsr, f0..f31, mem[MEMW]
# Record out: csr before, x (x0 slot = 0), csr after, fcsr, f, mcause, mepc, mstatus, mem
.option norelax
.option arch, +d, +zicsr, +h, +sstc, +zicbom, +svinval
.globl _start
.section .text.start, "ax"
_start:
    la sp, stack_top
    la t0, trap
    csrw mtvec, t0
    li t0, -1
    csrw pmpaddr0, t0
    li t0, 0x1f
    csrw pmpcfg0, t0
    csrw medeleg, zero
    li t0, 0x222
    csrw mideleg, t0
    csrw mie, zero
    li t0, 7
    csrw mcounteren, t0
    li t0, (1 << 63) | 0xf0         # STCE, CBCFE, CBIE
    csrw menvcfg, t0
    li t0, 0x300                    # mseccfg.SSEED | USEED
    csrs 0x747, t0
    la s0, vec                      # next input
    la s1, out                      # next output
    ld s2, 0(s0)                    # number of records
    addi s0, s0, 8
    li t0, PT                       # identity map with 1 GiB leaves: Sv39 root at PT, Sv48 root at PT + 4096
    li t1, 0xcf
    li t2, 1 << 28
    li t3, 4
1:  sd t1, 0(t0)
    add t1, t1, t2
    addi t0, t0, 8
    addi t3, t3, -1
    bnez t3, 1b
    li t0, PT
    srli t1, t0, 2
    ori t1, t1, 1
    li t2, 4096
    add t0, t0, t2
    sd t1, 0(t0)
next:
    beqz s2, done
    li s3, SCR                      # copy memory image
    li s4, IN_MEM
    add s4, s4, s0
    li s5, MEMW
1:  ld t0, 0(s4)
    sd t0, 0(s3)
    addi s3, s3, 8
    addi s4, s4, 8
    addi s5, s5, -1
    bnez s5, 1b
    li t0, 0x6000
    csrs mstatus, t0
    addi s3, s0, IN_FCSR
    ld t0, 0(s3)
    fscsr t0
    addi s3, s3, 8
    LOADF
    addi s3, s0, 256
    WRCSR
    sfence.vma
    mv s3, s1
    RDCSR
    mv s1, s3
    csrw mscratch, s1
    la t0, cur
    sd s0, 0(t0)
    sd s1, 8(t0)
    sd s2, 16(t0)
    ld t0, 0(s0)
    csrw mepc, t0
    li t0, 0x1800 | (1 << 39)       # MPP = S, MPV = 0
    csrc mstatus, t0
    li t0, 0x0800
    csrs mstatus, t0
    mv x31, s0
    .irp r, 1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
    ld x\r, \r*8(x31)
    .endr
    mret
.balign 4
trap:
    csrrw x31, mscratch, x31
    sd zero, 0(x31)
    .irp r, 1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30
    sd x\r, \r*8(x31)
    .endr
    csrr t0, mscratch
    sd t0, 31*8(x31)
    mv s1, x31
    csrr s6, mstatus
    addi s3, s1, 256
    RDCSR
    li t0, 0x6000
    csrs mstatus, t0
    frcsr t0
    sd t0, 0(s3)
    addi s3, s3, 8
    SAVEF
    csrr t0, mcause
    sd t0, 0(s3)
    csrr t0, mepc
    sd t0, 8(s3)
    sd s6, 16(s3)
    addi s1, s3, 24
    csrw satp, zero
    csrw sie, zero
    li s3, SCR
    li s5, MEMW
1:  ld t0, 0(s3)
    sd t0, 0(s1)
    addi s3, s3, 8
    addi s1, s1, 8
    addi s5, s5, -1
    bnez s5, 1b
    la t0, cur
    ld s0, 0(t0)
    ld s2, 16(t0)
    li t0, IN_SIZE
    add s0, s0, t0
    addi s2, s2, -1
    j next
done:
    la t0, out
    li t1, 0x10000000
1:  bgeu t0, s1, 2f
    lbu t2, 0(t0)
    sb t2, 0(t1)
    addi t0, t0, 1
    j 1b
2:  li t0, 0x5555
    li t1, 0x100000
    sw t0, 0(t1)
    j .
.data
cur: .quad 0, 0, 0
.balign 16
    .skip 4096
stack_top:
