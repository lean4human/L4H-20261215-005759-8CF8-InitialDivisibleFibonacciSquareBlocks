# Initial lengths admitting divisible sums of Fibonacci squares

## Original statement

For $1\le k\le137$, a block of length $k$ has square sum divisible by $k$ exactly for these lengths: 1, 2, 3, 5, 7, 10, 11, 12, 13, 15, 17, 19, 23, 24, 25, 26, 29, 31, 34, 35, 36, 37, 41, 43, 47, 48, 50, 53, 59, 60, 61, 67, 71, 72, 73, 74, 75, 79, 83, 89, 91, 93, 96, 97, 101, 103, 105, 106, 107, 108, 109, 110, 113, 119, 120, 122, 125, 127, 129, 130, 131, 137.

## Source or original work

OEIS A403235, revision fifteen, December 2026. The entry lists Ctibor O. Zizka as its author.

## Definitions and assumptions

Let $F_0=0$, $F_1=1$ and $F_{j+2}=F_{j+1}+F_j$. A qualifying block has positive length $k$, starts at $i\ge1$ and satisfies $k\mid\sum_{j=0}^{k-1}F_{i+j}^2$.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Divisible sums of consecutive Fibonacci squares

https://raw.githubusercontent.com/oeis/oeisdata/7d95608e7c94f8570f34ba7b8b77a32e1aad2c60/seq/A403/A403235.seq

File SHA-256: 006b171ab78dfe8476d581cb79128521aa4b9d59db827cd6ed9c6dbefee2d709

Initial terms through one hundred thirty seven, lines 2 to 4

%S A403235 1,2,3,5,7,10,11,12,13,15,17,19,23,24,25,26,29,31,34,35,36,37,41,43,
%T A403235 47,48,50,53,59,60,61,67,71,72,73,74,75,79,83,89,91,93,96,97,101,103,
%U A403235 105,106,107,108,109,110,113,119,120,122,125,127,129,130,131,137
