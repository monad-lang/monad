    .text
    .globl _start
# shift_slt: sar of a negative, setl signed compare, shl; rdi = 13.
# x1 = -8; x2 = x1 >>> 1 = -4; x3 = (x1 < 0 signed) = 1;
# x5 = x2 + x3 = -3; x6 = 1 << 4 = 16; x5 = x5 + x6 = 13. Exit code 13.
_start:
    mov $-8, %rax
    mov %rax, %rbx
    sar $1, %rbx
    xor %ecx, %ecx
    test %rax, %rax
    setl %cl
    add %rcx, %rbx
    mov $1, %r8
    shl $4, %r8
    add %r8, %rbx
    mov %rbx, %rdi
    mov $60, %rax
    syscall
