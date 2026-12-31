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
.section .note.GNU-stack,"",@progbits

.section probes,"ax",@progbits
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
.space 32
