# Runner for x86-64 (qemu-system-x86_64, PVH entry; KVM runs it on the host CPU). Ring 0 loads a state
# and reaches the snippet with iretq; every snippet stops with int3, which switches to IST1 and records.
# Record in : rip, r[16], rflags, cs, ss, gs, kgs, fs, star, lstar, fmask, cr2, idt choice, fixup rip, mem[MEMW]
# Record out: cr0 cr3 cr4 efer cr2 before, r[16], vector, error, rip, cs, rflags, rsp, ss, cr0 cr3 cr4 efer cr2,
#             gs, kgs, fs, star, lstar, fmask, mem
.intel_syntax noprefix
.section .note.pvh, "a", @note
    .long 4, 4, 18
    .asciz "Xen"
    .long _start
.text
.code32
.globl _start
_start:
    cli
    mov esp, offset hstack
    mov edi, offset pml4
    mov dword ptr [edi], offset pdpt + 7
    mov edi, offset pdpt
    mov dword ptr [edi], offset pd + 7
    mov edi, offset pd                      # the first GiB, for ring 0 and ring 3, without the hole
    mov eax, 0x87
1:  mov [edi], eax
    add eax, 0x200000
    add edi, 8
    cmp eax, 0x40000087
    jne 1b
    mov dword ptr [pd + 8 * (HOLE / 0x200000)], 0
    mov eax, 0x6a0                          # PAE, PGE, OSFXSR, OSXMMEXCPT
    mov cr4, eax
    mov eax, offset pml4
    mov cr3, eax
    mov ecx, 0xc0000080
    mov eax, 0x901                          # SCE, LME, NXE
    xor edx, edx
    wrmsr
    mov eax, 0x80000033
    mov cr0, eax
    lgdt [gdtr]
    ljmp 0x8, offset long
.code64
long:
    xor eax, eax
    mov ss, ax
    mov ds, ax
    mov es, ax
    mov fs, ax
    mov gs, ax
    mov al, 0xff
    out 0x21, al
    out 0xa1, al
    mov ax, 0x38
    ltr ax
    lea rdi, idt                            # vectors 0..63: record; 64..127 and 128..255: the two OSTD tables
    lea rsi, htab
    xor ecx, ecx
1:  cmp ecx, 64
    jne 2f
    lea rsi, trap_handler_table
2:  cmp ecx, 128
    jne 3f
    lea rsi, trap_handler_table_p
3:  mov rax, [rsi + rcx * 8]
    mov edx, 0xee01
    cmp ecx, 64
    jb 4f
    mov edx, 0xee00
4:  call gate
    inc ecx
    cmp ecx, 256
    jne 1b
    lidt [idtr]
    lea rsi, vec
    mov rax, [rsi]
    mov [left], rax
    add rsi, 8
    mov [cin], rsi
    lea rsi, out
    mov [cout], rsi

next:
    cmp qword ptr [left], 0
    je done
    mov r15, [cin]
    lea rsi, [r15 + 29 * 8]
    mov edi, SCR
    mov ecx, MEMW
    rep movsq
    .macro WR msr, off
    mov ecx, \msr
    mov eax, [r15 + \off * 8]
    mov edx, [r15 + \off * 8 + 4]
    wrmsr
    .endm
    WR 0xc0000101, 20
    WR 0xc0000102, 21
    WR 0xc0000100, 22
    WR 0xc0000081, 23
    WR 0xc0000082, 24
    WR 0xc0000084, 25
    mov rax, [r15 + 26 * 8]
    mov cr2, rax
    lea rsi, htab                           # who takes #UD, #GP and #PF
    mov rbx, [r15 + 27 * 8]
    mov ebp, 0xee01
    test rbx, rbx
    jz 1f
    mov ebp, 0xee00
    lea rsi, trap_handler_table
    cmp rbx, 1
    je 1f
    lea rsi, trap_handler_table_p
    cmp rbx, 2
    je 1f
    lea rsi, fixtab
    mov ebp, 0xee01
1:  .irp v, 6, 13, 14
    mov ecx, \v
    lea rdi, [idt + \v * 16]
    mov rax, [rsi + \v * 8]
    mov edx, ebp
    call gate
    .endr
    mov rax, [r15 + 28 * 8]
    mov [fixrip], rax
    mov rdi, [cout]
    call sysregs
    mov [cout], rdi
    push qword ptr [r15 + 19 * 8]
    push qword ptr [r15 + 5 * 8]
    push qword ptr [r15 + 17 * 8]
    push qword ptr [r15 + 18 * 8]
    push qword ptr [r15 + 0 * 8]
    mov rax, [r15 + 1 * 8]
    mov rcx, [r15 + 2 * 8]
    mov rdx, [r15 + 3 * 8]
    mov rbx, [r15 + 4 * 8]
    mov rbp, [r15 + 6 * 8]
    mov rsi, [r15 + 7 * 8]
    mov rdi, [r15 + 8 * 8]
    .irp n, 8, 9, 10, 11, 12, 13, 14
    mov r\n, [r15 + (\n + 1) * 8]
    .endr
    mov r15, [r15 + 16 * 8]
    iretq

# rax = target, edx = type and IST, rdi = gate (advanced)
gate:
    mov [rdi], ax
    mov word ptr [rdi + 2], 8
    mov [rdi + 4], dl
    mov [rdi + 5], dh
    shr rax, 16
    mov [rdi + 6], ax
    shr rax, 16
    mov [rdi + 8], rax
    add rdi, 16
    ret

sysregs:
    mov rax, cr0
    stosq
    mov rax, cr3
    stosq
    mov rax, cr4
    stosq
    mov ecx, 0xc0000080
    call rd1
    mov rax, cr2
    stosq
    ret
rd1:
    rdmsr
    shl rdx, 32
    or rax, rdx
    stosq
    ret

.altmacro
.macro H i
h\i:
.if \i == 8 || (\i >= 10 && \i <= 14) || \i == 17 || \i == 21 || \i == 29 || \i == 30
.else
    push 0
.endif
    push \i
    jmp cap
.endm
.macro T i
    .quad h\i
.endm
.set i, 0
.rept 64
    H %i
    .set i, i + 1
.endr
.section .rodata
htab:
.set i, 0
.rept 64
    T %i
    .set i, i + 1
.endr
fixtab: .quad 0, 0, 0, 0, 0, 0, h6, 0, 0, 0, 0, 0, 0, h13, fix
.noaltmacro
.text
fix:                                        # what OSTD's page fault handler does for an ex_table entry
    push rax
    mov rax, [fixrip]
    mov [rsp + 16], rax
    pop rax
    add rsp, 8
    iretq

cap:
    mov [SAVE + 0], rax
    mov rax, [cout]
    mov [rax + 8], rcx
    mov [rax + 16], rdx
    mov [rax + 24], rbx
    mov [rax + 40], rbp
    mov [rax + 48], rsi
    mov [rax + 56], rdi
    .irp n, 8, 9, 10, 11, 12, 13, 14, 15
    mov [rax + \n * 8], r\n
    .endr
    mov rcx, [SAVE]
    mov [rax], rcx
    mov rcx, [rsp + 5 * 8]
    mov [rax + 32], rcx
    lea rdi, [rax + 128]
    mov rsi, rsp
    mov ecx, 7
    cld
    rep movsq
    call sysregs
    .irp m, 0xc0000101, 0xc0000102, 0xc0000100, 0xc0000081, 0xc0000082, 0xc0000084
    mov ecx, \m
    call rd1
    .endr
    mov esi, SCR
    mov ecx, MEMW
    rep movsq
    mov [cout], rdi
    add qword ptr [cin], (29 + MEMW) * 8
    dec qword ptr [left]
    mov rsp, offset hstack
    fninit
    jmp next

done:
    lea rsi, out
    mov rcx, [cout]
    sub rcx, rsi
    mov dx, 0xe9
    cld
    rep outsb
    mov dx, 0xf4
    mov eax, 0
    out dx, eax
1:  hlt
    jmp 1b

.data
.balign 8
left: .quad 0
cin: .quad 0
cout: .quad 0
fixrip: .quad 0
SAVE: .quad 0
.globl gdt, idt
.balign 16
gdt: .quad 0, 0x00af9b000000ffff, 0x00cf93000000ffff, 0, 0, 0x00cff3000000ffff, 0x00affb000000ffff
    .word 103, SCR_LO
    .byte SCR_MID, 0x89, 0, SCR_HI
    .quad 0
gdtr: .word . - gdt - 1
    .quad gdt
idtr: .word 4095
    .quad idt
.bss
.balign 4096
pml4: .skip 4096
pdpt: .skip 4096
pd: .skip 4096
idt: .skip 4096
    .skip 4096
hstack:
    .skip 4096
.globl istack, ustack
istack:
    .skip 4096
ustack: .skip 64
