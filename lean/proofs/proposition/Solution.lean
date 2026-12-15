import Target

def e8cf8Step (k : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (p.2, (p.1 + p.2) % k)

def e8cf8Pairs (k : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1 % k)
  | n + 1 => e8cf8Step k (e8cf8Pairs k n)

theorem e8cf8_pairs_spec (k n : ℕ) :
    e8cf8Pairs k n = (Nat.fib n % k, Nat.fib (n + 1) % k) := by
  induction n with
  | zero => simp [e8cf8Pairs]
  | succ n ih =>
    simp only [e8cf8Pairs, ih, e8cf8Step, Nat.fib_add_two, Prod.mk.injEq, true_and]
    simp [Nat.add_mod]

def e8cf8Test (k : ℕ) (L U : ℕ × ℕ) : Bool := (U.1 * U.2) % k == (L.1 * L.2) % k

def e8cf8Scan (k : ℕ) : ℕ → ℕ × ℕ → ℕ × ℕ → Bool
  | 0, _, _ => false
  | n + 1, L, U => e8cf8Test k L U || e8cf8Scan k n (e8cf8Step k L) (e8cf8Step k U)

def e8cf8T (k m : ℕ) : Prop :=
  e8cf8Test k (e8cf8Pairs k m) (e8cf8Pairs k (m + k)) = true

theorem e8cf8_scan (k n j : ℕ) :
    e8cf8Scan k n (e8cf8Pairs k j) (e8cf8Pairs k (j + k)) = true ↔
      ∃ t, t < n ∧ e8cf8T k (j + t) := by
  induction n generalizing j with
  | zero => simp [e8cf8Scan]
  | succ n ih =>
    have h1 : e8cf8Step k (e8cf8Pairs k j) = e8cf8Pairs k (j + 1) := rfl
    have h2 : e8cf8Step k (e8cf8Pairs k (j + k)) = e8cf8Pairs k (j + 1 + k) := by
      rw [show j + 1 + k = (j + k) + 1 by omega]; rfl
    simp only [e8cf8Scan, Bool.or_eq_true, h1, h2, ih]
    constructor
    · rintro (h | ⟨t, ht, h⟩)
      · exact ⟨0, by omega, by simpa [e8cf8T] using h⟩
      · exact ⟨t + 1, by omega, by rw [show j + (t + 1) = j + 1 + t by omega]; exact h⟩
    · rintro ⟨t, ht, h⟩
      rcases t with _ | t
      · left; simpa [e8cf8T] using h
      · right; exact ⟨t, by omega, by rw [show j + 1 + t = j + (t + 1) by omega]; exact h⟩

theorem e8cf8_block (i k : ℕ) :
    fibBlock (i + 1) k + Nat.fib i * Nat.fib (i + 1) =
      Nat.fib (i + k) * Nat.fib (i + k + 1) := by
  induction k with
  | zero => simp [fibBlock]
  | succ k ih =>
    unfold fibBlock at ih ⊢
    rw [Finset.sum_range_succ]
    have h2 : Nat.fib (i + (k + 1) + 1) = Nat.fib (i + k) + Nat.fib (i + k + 1) := by
      rw [show i + (k + 1) + 1 = (i + k) + 2 by ring]
      exact Nat.fib_add_two
    rw [h2, show i + 1 + k = i + k + 1 by ring, show i + (k + 1) = i + k + 1 by ring]
    nlinarith [ih]

theorem e8cf8_T_iff (k m : ℕ) : e8cf8T k m ↔ k ∣ fibBlock (m + 1) k := by
  have hb := e8cf8_block m k
  simp only [e8cf8T, e8cf8Test, e8cf8_pairs_spec, beq_iff_eq]
  rw [← Nat.mul_mod, ← Nat.mul_mod, show m + k + 1 = m + k + 1 from rfl, ← hb]
  constructor
  · intro h
    exact (Nat.modEq_iff_dvd' (Nat.le_add_left _ _)).mp h.symm |>.trans (by simp)
  · intro h
    exact ((Nat.modEq_iff_dvd' (Nat.le_add_left _ _)).mpr (by simpa using h)).symm

theorem e8cf8_period (k d : ℕ) (hd : e8cf8Pairs k d = e8cf8Pairs k 0) (n : ℕ) :
    e8cf8Pairs k (n + d) = e8cf8Pairs k n := by
  induction n with
  | zero => simpa using hd
  | succ n ih =>
    rw [show n + 1 + d = (n + d) + 1 by omega]
    simp only [e8cf8Pairs, ih]

theorem e8cf8_T_mod (k d : ℕ) (hd : e8cf8Pairs k d = e8cf8Pairs k 0) (m : ℕ) :
    e8cf8T k m ↔ e8cf8T k (m % d) := by
  have key : ∀ q r, e8cf8T k (r + q * d) ↔ e8cf8T k r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [← ih]
      simp only [e8cf8T]
      rw [show r + (q + 1) * d = (r + q * d) + d by ring,
        show r + q * d + d + k = (r + q * d + k) + d by ring,
        e8cf8_period k d hd, e8cf8_period k d hd]
  have := key (m / d) (m % d)
  rw [Nat.mod_add_div' m d] at this
  exact this

theorem e8cf8_has (k d : ℕ) (hk : 1 ≤ k) (hd0 : 1 ≤ d)
    (hd : e8cf8Pairs k d = e8cf8Pairs k 0) :
    hasBlock k ↔ e8cf8Scan k d (e8cf8Pairs k 0) (e8cf8Pairs k (0 + k)) = true := by
  rw [e8cf8_scan]
  constructor
  · rintro ⟨-, i, hi, hdv⟩
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    refine ⟨m % d, Nat.mod_lt _ (by omega), ?_⟩
    rw [zero_add, ← e8cf8_T_mod k d hd]
    exact (e8cf8_T_iff k m).mpr hdv
  · rintro ⟨t, -, ht⟩
    rw [zero_add] at ht
    exact ⟨hk, t + 1, by omega, (e8cf8_T_iff k t).mp ht⟩

def e8cf8D : List ℕ := [1, 3, 8, 6, 20, 24, 16, 12, 24, 60, 10, 24, 28, 48, 40, 24, 36, 24, 18, 60, 16, 30, 48, 24, 100, 84, 72, 48, 14, 120, 30, 48, 40, 36, 80, 24, 76, 18, 56, 60, 40, 48, 88, 30, 120, 48, 32, 24, 112, 300, 72, 84, 108, 72, 20, 48, 72, 42, 58, 120, 60, 30, 48, 96, 140, 120, 136, 36, 48, 240, 70, 24, 148, 228, 200, 18, 80, 168, 78, 120, 216, 120, 168, 48, 180, 264, 56, 60, 44, 120, 112, 48, 120, 96, 180, 48, 196, 336, 120, 300, 50, 72, 208, 84, 80, 108, 72, 72, 108, 60, 152, 48, 76, 72, 240, 42, 168, 174, 144, 120, 110, 60, 40, 30, 500, 48, 256, 192, 88, 420, 130, 120, 144, 408, 360, 36, 276]

def e8cf8L : List ℕ := [1, 2, 3, 5, 7, 10, 11, 12, 13, 15, 17, 19, 23, 24, 25, 26, 29, 31, 34, 35, 36, 37, 41, 43, 47, 48, 50, 53, 59, 60, 61, 67, 71, 72, 73, 74, 75, 79, 83, 89, 91, 93, 96, 97, 101, 103, 105, 106, 107, 108, 109, 110, 113, 119, 120, 122, 125, 127, 129, 130, 131, 137]

def e8cf8Ok (k : ℕ) : Bool :=
  let d := e8cf8D.getD (k - 1) 1
  decide (1 ≤ d) && (e8cf8Pairs k d == e8cf8Pairs k 0) &&
    (e8cf8Scan k d (e8cf8Pairs k 0) (e8cf8Pairs k (0 + k)) == decide (k ∈ e8cf8L))

theorem e8cf8_all : ∀ k ∈ List.range 138, 1 ≤ k → e8cf8Ok k = true := by
  decide +kernel

theorem wishpool_solution : wishpool_target_prop := by
  intro k hk1 hk2
  have h := e8cf8_all k (List.mem_range.mpr (by omega)) hk1
  simp only [e8cf8Ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨hd0, hd⟩, hs⟩ := h
  rw [e8cf8_has k _ hk1 hd0 hd, hs, decide_eq_true_iff]
  rfl
