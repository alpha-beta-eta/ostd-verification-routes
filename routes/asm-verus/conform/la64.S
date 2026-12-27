# Runner for LoongArch64 (qemu-system-loongarch64 -M virt). There is no level above PLV0 to watch from, so a
# snippet in PLV0 stops by jumping to cap (END: SAVE5 holds $t0, no other state changes) and one in PLV3
# stops with break, which changes PRMD, ERA and ESTAT. Direct address translation (CRMD.DA) all the time.
# Record in : f[32] (256 bits each), x0 slot = pc, x1..x31, csr[NCSR], fcsr, fcc[8], pad, mem[MEMW]
# Record out: f[32], x0 slot = pc of END or 0 after an exception, x1..x31, estat, fcsr, fcc[8], csr before, csr after, mem
.equ TMP, 0x35
.section .text.start, "ax"
.globl _start
_start:
    li.d $t0, 7
    csrwr $t0, 0x2
    csrwr $zero, 0x4
    la.local $s0, vec               # next input
    la.local $s1, out               # next output
    ld.d $s2, $s0, 0                # number of records
    addi.d $s0, $s0, 32
next:
    beqz $s2, done
    li.d $t0, SCR
    li.d $t1, IN_MEM
    add.d $t1, $t1, $s0
    li.d $t2, MEMW
1:  ld.d $t3, $t1, 0
    st.d $t3, $t0, 0
    addi.d $t0, $t0, 8
    addi.d $t1, $t1, 8
    addi.d $t2, $t2, -1
    bnez $t2, 1b
    LOADF
    li.d $t1, 1024 + 256
    add.d $s3, $s0, $t1
    WRCSR                           # leaves $s3 after the csrs
    ld.d $t0, $s3, 0
    movgr2fcsr $fcsr0, $t0
    .irp i, 0, 1, 2, 3, 4, 5, 6, 7
    ld.d $t0, $s3, 8 + \i * 8
    movgr2cf $fcc\i, $t0
    .endr
    li.d $t1, OUT_CSR
    add.d $s3, $s1, $t1
    ld.d $t0, $s0, 1024 + 256 + EUEN_AT * 8
    csrwr $t0, 0x2
    RDCSR
    la.local $t0, cur
    st.d $s0, $t0, 0
    st.d $s1, $t0, 8
    st.d $s2, $t0, 16
    addi.d $r31, $s0, 1024
    ld.d $r1, $r31, 0
    csrwr $r1, TMP
    .irp r, 1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30
    ld.d $r\r, $r31, \r * 8
    .endr
    # the last jump needs a register: put it in place at the snippet itself
    csrwr $r31, TMP                 # $r31 = pc, TMP = record
    jr $r31                         # every entry point starts with `csrrd $r31, TMP; ld.d $r31, $r31, 248`

.balign 4096
.globl exc
exc:
    csrwr $r12, TMP
    move $r12, $zero
.globl cap
cap:
    csrwr $r13, 0x34
    la.local $r13, cur
    ld.d $r13, $r13, 8
    addi.d $r13, $r13, 1024
    st.d $r12, $r13, 0
    .irp r, 1,2,3,4,5,6,7,8,9,10,11,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
    st.d $r\r, $r13, \r * 8
    .endr
    csrrd $t0, 0x34
    st.d $t0, $r13, 13 * 8
    csrrd $t0, TMP
    st.d $t0, $r13, 12 * 8
    csrrd $t0, 0x5
    st.d $t0, $r13, 256
    addi.d $s1, $r13, -1024
    li.d $t1, OUT_CSR + 8 * NCSR
    add.d $s3, $s1, $t1
    RDCSR
    csrrd $t0, 0x0                  # back to PLV0, DA = 1, interrupts off
    li.d $t0, 8
    csrwr $t0, 0x0
    li.d $t0, 7
    csrwr $t0, 0x2
    csrwr $zero, 0x4
    movfcsr2gr $t0, $fcsr0
    st.d $t0, $s1, 1024 + 264
    .irp i, 0, 1, 2, 3, 4, 5, 6, 7
    movcf2gr $t0, $fcc\i
    st.d $t0, $s1, 1024 + 272 + \i * 8
    .endr
    SAVEF
    li.d $t0, SCR
    li.d $t2, MEMW
1:  ld.d $t3, $t0, 0
    st.d $t3, $s3, 0
    addi.d $t0, $t0, 8
    addi.d $s3, $s3, 8
    addi.d $t2, $t2, -1
    bnez $t2, 1b
    la.local $t0, cur
    ld.d $s0, $t0, 0
    ld.d $s2, $t0, 16
    move $s1, $s3
    li.d $t1, IN_SIZE
    add.d $s0, $s0, $t1
    addi.d $s2, $s2, -1
    b next
done:
    la.local $t0, out
    li.d $t1, 0x1fe001e0
1:  bgeu $t0, $s1, 2f
    ld.bu $t2, $t0, 0
3:  ld.bu $t3, $t1, 5
    andi $t3, $t3, 0x20
    beqz $t3, 3b
    st.b $t2, $t1, 0
    addi.d $t0, $t0, 1
    b 1b
2:  li.d $t1, 0x100e001c
    li.d $t0, 0x34
    st.b $t0, $t1, 0
1:  b 1b
.data
.balign 8
cur: .quad 0, 0, 0
.balign 4096
.globl ustack
ustack:
