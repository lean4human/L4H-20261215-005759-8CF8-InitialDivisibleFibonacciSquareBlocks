import Mathlib

def fibBlock (i k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, Nat.fib (i + j) ^ 2

def hasBlock (k : ℕ) : Prop :=
  1 ≤ k ∧ ∃ i : ℕ, 1 ≤ i ∧ k ∣ fibBlock i k

def wishpool_target_prop : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 137 →
    (hasBlock k ↔ k ∈ ([1, 2, 3, 5, 7, 10, 11, 12, 13, 15, 17, 19, 23, 24, 25, 26, 29, 31, 34, 35, 36, 37, 41, 43, 47, 48, 50, 53, 59, 60, 61, 67, 71, 72, 73, 74, 75, 79, 83, 89, 91, 93, 96, 97, 101, 103, 105, 106, 107, 108, 109, 110, 113, 119, 120, 122, 125, 127, 129, 130, 131, 137] : List ℕ))
