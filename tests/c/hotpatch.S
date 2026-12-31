.section probes,"ax",@progbits
.p2align 12
.byte 0x90,0x90,0x90
.byte 0x90,0xcc,0x90,0xcc,0x90
.global hot
.type hot,@function
hot:
.byte 0x66,0x90
lea 1(%rdi),%eax
ret

.p2align 4
.global landing_zero
landing_zero:
    endbr64
    xor %eax,%eax
    ret

.p2align 4
.global split_instruction
split_instruction:
    // Branch into the immediate of the following mov, inside the stolen window.
    .byte 0x74,0x01
    mov $42,%eax
    ret

.p2align 4
.byte 0x90,0x90,0x90
.byte 0x90,0x90,0x01,0x90,0x90
.global bad_padding
bad_padding:
    .byte 0x66,0x90
    lea 1(%rdi),%eax
    ret

.macro head name, first, second, pad=0x90
    .p2align 4
    .byte 0,0,0
    .fill 5,1,\pad
    .global \name
    .type \name,@function
\name:
    .byte \first,\second
.endm

.macro increment name, first, second, pad
    head \name, \first, \second, \pad
    lea 1(%rdi),%eax
    ret
.endm

increment nop_90, 0x66, 0x90, 0x90
increment nop_cc, 0x66, 0x90, 0xcc
increment mov89_90, 0x89, 0xff, 0x90
increment mov89_cc, 0x89, 0xff, 0xcc
increment mov8b_90, 0x8b, 0xff, 0x90
increment mov8b_cc, 0x8b, 0xff, 0xcc

// Seed EAX and ZF before entering the target in RSI.
.global seeded
seeded:
    mov $13,%eax
    cmp %edi,%edi
    jmp *%rsi

head hot_mov, 0x89, 0xf8
    ret
head hot_xor, 0x31, 0xc0
    ret
head hot_add, 0x01, 0xf8
    ret
head hot_test, 0x85, 0xff
    setnz %al
    movzbl %al,%eax
    ret

head two_pushes, 0x55, 0x53
    pop %rbx
    pop %rbp
    ret
head hot_jmp, 0xeb, 0
    ret
head hot_jcc, 0x74, 0
    ret
head hot_ud2, 0x0f, 0x0b
head hot_syscall, 0x0f, 0x05
head hot_int, 0xcd, 0x80
head short_xor, 0x31, 0xc0, 0
    ret
head short_mov, 0x89, 0xf8, 0
    ret
head hot_loop, 0x89, 0xff
    dec %edi
    jne hot_loop
    ret
head hot_mid, 0x89, 0xff
    jmp hot_mid+1

.p2align 4
.global inline_loop
inline_loop:
    mov $42,%eax
    test %edi,%edi
    jne inline_loop
    ret
.p2align 4
.global inline_mid
inline_mid:
    mov $42,%eax
    jmp inline_mid+1
.space 32
.section .note.GNU-stack,"",@progbits
