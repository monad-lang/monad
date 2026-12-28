    .data
buf: .quad 0
    .text
    .globl _start
# memory: store/load round-trip through .data at a PC-relative address
# (la expands to auipc + addi); a0 = 42. Exit code 42.
# The model loads only .text; its sparse memory accepts the store at
# whatever address la computes, and the load reads it back.
_start:
    la x2, buf
    li x1, 42
    sd x1, 0(x2)
    ld x3, 0(x2)
    mv x10, x3
    li x17, 93
    ecall
