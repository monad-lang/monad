    .data
buf: .quad 0
    .text
    .globl _start
# memory: store/load round-trip through .data at a RIP-relative
# address (lea msg(%rip)); rdi = 42. Exit code 42.
_start:
    lea buf(%rip), %rbx
    mov $42, %rax
    mov %rax, (%rbx)
    mov (%rbx), %rcx
    mov %rcx, %rdi
    mov $60, %rax
    syscall
