# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Initial lengths admitting divisible sums of Fibonacci squares

## Original statement

    For $1\le k\le137$, a block of length $k$ has square sum divisible by $k$ exactly for these lengths: 1, 2, 3, 5, 7, 10, 11, 12, 13, 15, 17, 19, 23, 24, 25, 26, 29, 31, 34, 35, 36, 37, 41, 43, 47, 48, 50, 53, 59, 60, 61, 67, 71, 72, 73, 74, 75, 79, 83, 89, 91, 93, 96, 97, 101, 103, 105, 106, 107, 108, 109, 110, 113, 119, 120, 122, 125, 127, 129, 130, 131, 137.

## Source or original work

    OEIS A403235, revision fifteen, December 2026. The entry lists Ctibor O. Zizka as its author.

## Definitions and assumptions

    Let $F_0=0$, $F_1=1$ and $F_{j+2}=F_{j+1}+F_j$. A qualifying block has positive length $k$, starts at $i\ge1$ and satisfies $k\mid\sum_{j=0}^{k-1}F_{i+j}^2$.
