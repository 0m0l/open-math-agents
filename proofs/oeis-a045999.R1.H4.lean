import OMAReductions.R_oeis_a045999_R1

-- Step oeis-a045999.R1.H4: hypothesis H4 of reduction oeis-a045999.R1
-- Credit: @damred
-- Every word `word (t+1)` is determined by a coefficient sequence over 𝔽₂: reading from the right its
-- pairs are `(sig j, !r (j+1))`, with run symbols `sig j` alternating. One `describe` step multiplies
-- the sequence by `1+x` and adds a pair exactly when `r m = sig (m-1)`, where `m` is the current number
-- of pairs. Starting from `word 1`, the sequence at step `t` is that of `(1+x)^(t+10)/(1+x^6)` (`cc`).
-- Halving the exponent turns this into `dd`, the coefficients of `(1+y)^u/(1+y^3)`.
-- The quantities `X b N k = dd (2N+2^b+1) (N-k)` decide every growth. On the range
-- `3·2^(b-1) ≤ N < 3·2^b` they are constant for `-2 ≤ k ≤ 2`, by induction on `b`, since this table is
-- a fixed point of the halving recursion. At `N = 3·2^b` they vanish for `1 ≤ k ≤ 2^b+1`. This gives
-- duration 3 for generic odd lengths, `3+2^(b+1)` for the length `3·2^(b+1)-1`, and 1 for even lengths.

namespace OMA.Proof_oeis_a045999_R1_H4

open OMA.S_oeis_a045999

/-- Coefficients of `(1+x)^s / (1+x^6)` over `𝔽₂` (zero at negative positions). -/
def cc : ℕ → ℤ → Bool
  | 0, j => decide (0 ≤ j ∧ j % 6 = 0)
  | s + 1, j => xor (cc s j) (cc s (j - 1))

/-- Coefficients of `(1+y)^u / (1+y^3)` over `𝔽₂` (zero at negative positions). -/
def dd : ℕ → ℤ → Bool
  | 0, j => decide (0 ≤ j ∧ j % 3 = 0)
  | u + 1, j => xor (dd u j) (dd u (j - 1))

theorem dd_succ (u : ℕ) (j : ℤ) : dd (u + 1) j = xor (dd u j) (dd u (j - 1)) := rfl

theorem cc_neg : ∀ (s : ℕ) (j : ℤ), j < 0 → cc s j = false
  | 0, j, h => by simp only [cc, decide_eq_false_iff_not, not_and]; omega
  | s + 1, j, h => by simp only [cc, cc_neg s j h, cc_neg s (j - 1) (by omega), Bool.xor_false]

theorem dd_neg : ∀ (u : ℕ) (j : ℤ), j < 0 → dd u j = false
  | 0, j, h => by simp only [dd, decide_eq_false_iff_not, not_and]; omega
  | u + 1, j, h => by simp only [dd, dd_neg u j h, dd_neg u (j - 1) (by omega), Bool.xor_false]

theorem cc_zero : ∀ s : ℕ, cc s 0 = true
  | 0 => by decide
  | s + 1 => by simp only [cc, cc_zero s, cc_neg s (0 - 1) (by omega), Bool.xor_false]

theorem cc_two (s : ℕ) (j : ℤ) : cc (s + 2) j = xor (cc s j) (cc s (j - 2)) := by
  simp only [cc, show j - 1 - 1 = j - 2 by ring]
  cases cc s j <;> cases cc s (j - 1) <;> cases cc s (j - 2) <;> rfl

theorem dd_two (u : ℕ) (j : ℤ) : dd (u + 2) j = xor (dd u j) (dd u (j - 2)) := by
  simp only [dd, show j - 1 - 1 = j - 2 by ring]
  cases dd u j <;> cases dd u (j - 1) <;> cases dd u (j - 2) <;> rfl

/-- Frobenius: `(1+x)^(2^k) = 1 + x^(2^k)` over `𝔽₂`. -/
theorem cc_pow (k : ℕ) : ∀ (s : ℕ) (j : ℤ), cc (s + 2 ^ k) j = xor (cc s j) (cc s (j - 2 ^ k)) := by
  induction k with
  | zero => intro s j; simp [cc]
  | succ k ih =>
    intro s j
    rw [show s + 2 ^ (k + 1) = (s + 2 ^ k) + 2 ^ k by ring, ih, ih, ih,
      show j - 2 ^ k - 2 ^ k = j - 2 ^ (k + 1) by ring]
    cases cc s j <;> cases cc s (j - 2 ^ k) <;> cases cc s (j - 2 ^ (k + 1)) <;> rfl

theorem cc_double : ∀ (u : ℕ) (j : ℤ), cc (2 * u) (2 * j) = dd u j ∧ cc (2 * u) (2 * j + 1) = false
  | 0, j => by
    simp only [cc, dd]
    refine ⟨?_, ?_⟩
    · simp only [decide_eq_decide]; omega
    · simp only [decide_eq_false_iff_not, not_and]; omega
  | u + 1, j => by
    obtain ⟨h1, h2⟩ := cc_double u j
    obtain ⟨h3, h4⟩ := cc_double u (j - 1)
    rw [show 2 * (u + 1) = 2 * u + 2 by ring, cc_two, cc_two, show 2 * j - 2 = 2 * (j - 1) by ring,
      show 2 * j + 1 - 2 = 2 * (j - 1) + 1 by ring, h1, h2, h3, h4]
    simp [dd]

theorem dd_double : ∀ (u : ℕ) (j : ℤ), dd (2 * u) (2 * j) = dd u j ∧ dd (2 * u) (2 * j + 1) = dd u (j - 1)
  | 0, j => by
    simp only [dd]
    refine ⟨?_, ?_⟩ <;> (simp only [decide_eq_decide]; omega)
  | u + 1, j => by
    obtain ⟨h1, h2⟩ := dd_double u j
    obtain ⟨h3, h4⟩ := dd_double u (j - 1)
    rw [show 2 * (u + 1) = 2 * u + 2 by ring, dd_two, dd_two, show 2 * j - 2 = 2 * (j - 1) by ring,
      show 2 * j + 1 - 2 = 2 * (j - 1) + 1 by ring, h1, h2, h3, h4]
    constructor <;> simp only [dd, show j - 1 - 1 = j - 2 by ring]

/-- The quantity governing the lengths: `X b N k = [y^(N-k)] (1+y)^(2N+2^b+1) / (1+y^3)`. -/
def X (b N : ℕ) (k : ℤ) : Bool := dd (2 * N + 2 ^ b + 1) (N - k)

theorem X_ee (b N : ℕ) (k : ℤ) : X (b + 1) (2 * N) (2 * k) = xor (X b N k) (X b N (k + 1)) := by
  have hV : 2 * (2 * N) + 2 ^ (b + 1) + 1 = 2 * (2 * N + 2 ^ b) + 1 := by ring
  unfold X
  rw [hV, show 2 * N + 2 ^ b + 1 = (2 * N + 2 ^ b) + 1 by ring]
  simp only [dd]
  push_cast
  rw [show (2 : ℤ) * N - 2 * k = 2 * (N - k) by ring, show 2 * ((N : ℤ) - k) - 1 = 2 * (N - k - 1) + 1 by ring,
    (dd_double _ _).1, (dd_double _ _).2, show (N : ℤ) - (k + 1) = N - k - 1 by ring,
    show (N : ℤ) - k - 1 - 1 = N - k - 2 by ring]
  cases dd (2 * N + 2 ^ b) (N - k) <;> cases dd (2 * N + 2 ^ b) (N - k - 1) <;>
    cases dd (2 * N + 2 ^ b) (N - k - 2) <;> rfl

theorem X_eo (b N : ℕ) (k : ℤ) : X (b + 1) (2 * N) (2 * k + 1) = X b N (k + 1) := by
  have hV : 2 * (2 * N) + 2 ^ (b + 1) + 1 = 2 * (2 * N + 2 ^ b) + 1 := by ring
  unfold X
  rw [hV, show 2 * N + 2 ^ b + 1 = (2 * N + 2 ^ b) + 1 by ring]
  simp only [dd]
  push_cast
  rw [show (2 : ℤ) * N - (2 * k + 1) = 2 * (N - k - 1) + 1 by ring,
    show 2 * ((N : ℤ) - k - 1) + 1 - 1 = 2 * (N - k - 1) by ring,
    (dd_double _ _).1, (dd_double _ _).2, show (N : ℤ) - (k + 1) = N - k - 1 by ring,
    show (N : ℤ) - k - 1 - 1 = N - k - 2 by ring]
  cases dd (2 * N + 2 ^ b) (N - k - 1) <;> cases dd (2 * N + 2 ^ b) (N - k - 2) <;> rfl

theorem X_oe (b N : ℕ) (k : ℤ) : X (b + 1) (2 * N + 1) (2 * k) = xor (X b N k) (X b N (k + 1)) := by
  have hV : 2 * (2 * N + 1) + 2 ^ (b + 1) + 1 = 2 * (2 * N + 2 ^ b + 1) + 1 := by ring
  unfold X
  rw [hV]
  rw [dd_succ (2 * (2 * N + 2 ^ b + 1))]
  push_cast
  rw [show (2 : ℤ) * N + 1 - 2 * k = 2 * (N - k) + 1 by ring,
    show 2 * ((N : ℤ) - k) + 1 - 1 = 2 * (N - k) by ring,
    (dd_double _ _).1, (dd_double _ _).2, show (N : ℤ) - (k + 1) = N - k - 1 by ring]
  cases dd (2 * N + 2 ^ b + 1) (N - k) <;> cases dd (2 * N + 2 ^ b + 1) (N - k - 1) <;> rfl

theorem X_oo (b N : ℕ) (k : ℤ) : X (b + 1) (2 * N + 1) (2 * k + 1) = xor (X b N k) (X b N (k + 2)) := by
  have hV : 2 * (2 * N + 1) + 2 ^ (b + 1) + 1 = 2 * (2 * N + 2 ^ b + 1) + 1 := by ring
  unfold X
  rw [hV]
  rw [dd_succ (2 * (2 * N + 2 ^ b + 1))]
  push_cast
  rw [show (2 : ℤ) * N + 1 - (2 * k + 1) = 2 * (N - k) by ring,
    show 2 * ((N : ℤ) - k) - 1 = 2 * (N - k - 1) + 1 by ring,
    (dd_double _ _).1, (dd_double _ _).2, show (N : ℤ) - (k + 2) = N - k - 1 - 1 by ring]


/-- On the generic range of scale `b+1`, the five values `X (b+1) N k`, `-2 ≤ k ≤ 2`, are `0,1,1,0,1`. -/
theorem gen (b : ℕ) : ∀ N, 3 * 2 ^ b ≤ N → N < 3 * 2 ^ (b + 1) →
    X (b + 1) N (-2) = false ∧ X (b + 1) N (-1) = true ∧ X (b + 1) N 0 = true ∧
      X (b + 1) N 1 = false ∧ X (b + 1) N 2 = true := by
  induction b with
  | zero =>
    intro N h1 h2
    norm_num at h1 h2
    interval_cases N <;> decide
  | succ b ih =>
    intro N h1 h2
    have hp : 2 ^ (b + 1) = 2 * 2 ^ b := by ring
    have hp2 : 2 ^ (b + 1 + 1) = 4 * 2 ^ b := by ring
    obtain ⟨M, rfl | rfl⟩ := Nat.even_or_odd' N
    · obtain ⟨-, a2, a3, a4, a5⟩ := ih M (by omega) (by omega)
      have e1 := X_ee (b + 1) M (-1)
      have e2 := X_eo (b + 1) M (-1)
      have e3 := X_ee (b + 1) M 0
      have e4 := X_eo (b + 1) M 0
      have e5 := X_ee (b + 1) M 1
      norm_num at e1 e2 e3 e4 e5
      simp only [e1, e2, e3, e4, e5, a2, a3, a4, a5]
      decide
    · obtain ⟨-, a2, a3, a4, a5⟩ := ih M (by omega) (by omega)
      have e1 := X_oe (b + 1) M (-1)
      have e2 := X_oo (b + 1) M (-1)
      have e3 := X_oe (b + 1) M 0
      have e4 := X_oo (b + 1) M 0
      have e5 := X_oe (b + 1) M 1
      norm_num at e1 e2 e3 e4 e5
      simp only [e1, e2, e3, e4, e5, a2, a3, a4, a5]
      decide

/-- At the special point `N = 3·2^b`, `X b N k` vanishes for `1 ≤ k ≤ 2^b+1` and is `1` at `k = 2^b+2`. -/
theorem spec (b : ℕ) : (∀ k : ℤ, 1 ≤ k → k ≤ 2 ^ b + 1 → X b (3 * 2 ^ b) k = false) ∧
    X b (3 * 2 ^ b) (2 ^ b + 2) = true := by
  induction b with
  | zero =>
    refine ⟨fun k h1 h2 => ?_, by decide⟩
    norm_num at h2
    interval_cases k <;> decide
  | succ b ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hN : 3 * 2 ^ (b + 1) = 2 * (3 * 2 ^ b) := by ring
    have hp : (2 : ℤ) ^ (b + 1) = 2 * 2 ^ b := by ring
    rw [hN]
    refine ⟨fun k h1 h2 => ?_, ?_⟩
    · obtain ⟨k', rfl | rfl⟩ := Int.even_or_odd' k
      · rw [X_ee, ih1 k' (by omega) (by omega), ih1 (k' + 1) (by omega) (by omega)]
        rfl
      · rw [X_eo, ih1 (k' + 1) (by omega) (by omega)]
    · rw [hp, show 2 * (2 : ℤ) ^ b + 2 = 2 * (2 ^ b + 1) by ring, X_ee,
        ih1 (2 ^ b + 1) (by have := pow_pos (show (0 : ℤ) < 2 by norm_num) b; omega) le_rfl,
        show (2 : ℤ) ^ b + 1 + 1 = 2 ^ b + 2 by ring, ih2]
      rfl

/-! ### The words as encodings of coefficient sequences -/

/-- The run symbol of the `j`-th pair, counted from the right end of the word. -/
def sig (j : ℕ) : Bool := decide (j % 2 = 0)

theorem sig_succ (j : ℕ) : sig (j + 1) = !sig j := by
  unfold sig
  by_cases h : j % 2 = 0
  · simp only [h, decide_true, Bool.not_true, decide_eq_false_iff_not]; omega
  · simp only [h, decide_false, Bool.not_false, decide_eq_true_eq]; omega

/-- The pairs `sig j, !r (j+1), …, sig (j+n-1), !r (j+n)`, i.e. the word read from the right. -/
def Rv (r : ℕ → Bool) : ℕ → ℕ → List Bool
  | _, 0 => []
  | j, n + 1 => sig j :: (!r (j + 1)) :: Rv r (j + 1) n

/-- The word with `m` pairs whose parity bits are the complemented coefficients `r 1, …, r m`. -/
def enc (r : ℕ → Bool) (m : ℕ) : List Bool := (Rv r 0 m).reverse

theorem Rv_length (r : ℕ → Bool) : ∀ j n, (Rv r j n).length = 2 * n
  | _, 0 => rfl
  | j, n + 1 => by simp only [Rv, List.length_cons, Rv_length r (j + 1) n]; ring

theorem Rv_append (r : ℕ → Bool) : ∀ a j b, Rv r j (a + b) = Rv r j a ++ Rv r (j + a) b
  | 0, j, b => by simp [Rv]
  | a + 1, j, b => by
    rw [show a + 1 + b = (a + b) + 1 by ring]
    simp only [Rv, Rv_append r a (j + 1) b, List.cons_append, show j + 1 + a = j + (a + 1) by ring]

theorem scan_one (a b σ : Bool) (rest : List Bool) :
    scanRuns σ (xor b (!σ)) ((!a) :: (!σ) :: rest) = σ :: (!(xor a b)) :: scanRuns (!σ) (xor a σ) rest := by
  cases a <;> cases b <;> cases σ <;> simp [scanRuns]

theorem scan_tail_stay (a b σ : Bool) (h : a = !σ) : scanRuns σ (xor b (!σ)) [!a] = [σ, !(xor a b)] := by
  subst h; cases b <;> cases σ <;> simp [scanRuns]

theorem scan_tail_grow (a b σ : Bool) (h : a = σ) :
    scanRuns σ (xor b (!σ)) [!a] = [σ, !(xor a b), !σ, true] := by
  subst h; cases a <;> cases b <;> simp [scanRuns]

theorem scan_main (r r' : ℕ → Bool) (hr : ∀ j, r' (j + 1) = xor (r (j + 1)) (r j)) :
    ∀ k j, scanRuns (sig j) (xor (r j) (!sig j)) ((!r (j + 1)) :: Rv r (j + 1) k) =
      Rv r' j k ++ scanRuns (sig (j + k)) (xor (r (j + k)) (!sig (j + k))) [!r (j + k + 1)]
  | 0, j => by simp [Rv]
  | k + 1, j => by
    have ih := scan_main r r' hr k (j + 1)
    rw [sig_succ j, Bool.not_not, show j + 1 + k = j + (k + 1) by ring] at ih
    rw [show Rv r (j + 1) (k + 1) = sig (j + 1) :: (!r (j + 1 + 1)) :: Rv r (j + 1 + 1) k from rfl,
      sig_succ j, scan_one, ih]
    simp only [Rv, hr, List.cons_append]

theorem describe_enc (r r' : ℕ → Bool) (h0 : r 0 = true) (hr : ∀ j, r' (j + 1) = xor (r (j + 1)) (r j))
    (k : ℕ) : describe (enc r (k + 1)) =
      (Rv r' 0 k ++ scanRuns (sig k) (xor (r k) (!sig k)) [!r (k + 1)]).reverse := by
  have h := scan_main r r' hr k 0
  simp only [zero_add, h0, show sig 0 = true from rfl, Bool.not_true, Bool.xor_false] at h
  simp only [describe, enc, List.reverse_reverse, Rv, show sig 0 = true from rfl, zero_add, h]

theorem describe_stay (r r' : ℕ → Bool) (h0 : r 0 = true) (hr : ∀ j, r' (j + 1) = xor (r (j + 1)) (r j))
    (k : ℕ) (h : r (k + 1) = !sig k) : describe (enc r (k + 1)) = enc r' (k + 1) := by
  rw [describe_enc r r' h0 hr, scan_tail_stay _ _ _ h, ← hr k]
  unfold enc
  rw [Rv_append r' k 0 1]
  simp only [Rv, zero_add]

theorem describe_grow (r r' : ℕ → Bool) (h0 : r 0 = true) (hr : ∀ j, r' (j + 1) = xor (r (j + 1)) (r j))
    (k : ℕ) (h : r (k + 1) = sig k) (h' : r' (k + 2) = false) :
    describe (enc r (k + 1)) = enc r' (k + 2) := by
  rw [describe_enc r r' h0 hr, scan_tail_grow _ _ _ h, ← hr k]
  unfold enc
  rw [Rv_append r' k 0 2]
  simp only [Rv, zero_add, sig_succ, h', Bool.not_false]

/-- The coefficient sequence at time `s`, indexed by naturals. -/
def rr (s j : ℕ) : Bool := cc s j

theorem rr_succ (s j : ℕ) : rr (s + 1) (j + 1) = xor (rr s (j + 1)) (rr s j) := by
  simp only [rr, cc]; push_cast; ring_nf

/-- The state invariant: `word (t+1)` encodes the coefficients of `(1+x)^(t+10)/(1+x^6)` with `m` pairs. -/
def St (t m : ℕ) : Prop := word (t + 1) = enc (rr (t + 10)) m

theorem St_length {t m : ℕ} (h : St t m) : (word (t + 1)).length = 2 * m := by
  rw [h]; simp [enc, Rv_length]

theorem St_stay {t k : ℕ} (h : St t (k + 1)) (hc : rr (t + 10) (k + 1) = !sig k) : St (t + 1) (k + 1) := by
  unfold St at *
  rw [show word (t + 1 + 1) = describe (word (t + 1)) from rfl, h]
  exact describe_stay _ _ (cc_zero _) (fun j => rr_succ (t + 10) j) k hc

theorem St_grow {t k : ℕ} (h : St t (k + 1)) (hc : rr (t + 10) (k + 1) = sig k)
    (hc' : rr (t + 11) (k + 2) = false) : St (t + 1) (k + 2) := by
  unfold St at *
  rw [show word (t + 1 + 1) = describe (word (t + 1)) from rfl, h]
  exact describe_grow _ _ (cc_zero _) (fun j => rr_succ (t + 10) j) k hc hc'

/-! ### Coefficients along the trajectory -/

theorem cc_succ (s : ℕ) (j : ℤ) : cc (s + 1) j = xor (cc s j) (cc s (j - 1)) := rfl

/-- At time `4N+3+2^(b+1)` the coefficients at `2i` and `2i+1` both equal `X b N (N-i)`. -/
theorem window (b N : ℕ) (i : ℤ) :
    cc (4 * N + 3 + 2 ^ (b + 1)) (2 * i) = X b N (N - i) ∧
      cc (4 * N + 3 + 2 ^ (b + 1)) (2 * i + 1) = X b N (N - i) := by
  have hs : 4 * N + 3 + 2 ^ (b + 1) = 2 * (2 * N + 2 ^ b + 1) + 1 := by ring
  have hX : X b N (N - i) = dd (2 * N + 2 ^ b + 1) i := by
    unfold X; congr 1; ring
  rw [hs, cc_succ, cc_succ, hX, (cc_double _ _).1, (cc_double _ _).2,
    show 2 * i - 1 = 2 * (i - 1) + 1 by ring, (cc_double _ _).2, show 2 * i + 1 - 1 = 2 * i by ring,
    (cc_double _ _).1]
  simp

theorem even_win (b N : ℕ) : cc (4 * N + 6 + 2 ^ (b + 1)) (2 * (N : ℤ)) = X b (N + 1) 1 := by
  have hs : 4 * N + 6 + 2 ^ (b + 1) = 2 * (2 * (N + 1) + 2 ^ b + 1) := by ring
  rw [hs, (cc_double _ _).1]
  unfold X; congr 1; push_cast; ring

theorem zero_prop (s : ℕ) (m : ℤ) (L : ℕ) (h : ∀ j : ℤ, m - L ≤ j → j ≤ m → cc s j = false) :
    ∀ i, i ≤ L → ∀ j : ℤ, m - L + i ≤ j → j ≤ m → cc (s + i) j = false := by
  intro i
  induction i with
  | zero => intro _ j h1 h2; exact h j (by simpa using h1) h2
  | succ i ih =>
    intro hi j h1 h2
    push_cast at h1
    rw [show s + (i + 1) = (s + i) + 1 by ring, cc_succ, ih (by omega) j (by omega) h2,
      ih (by omega) (j - 1) (by omega) (by omega)]
    rfl

theorem sig_even (M : ℕ) : sig (2 * M) = true := by unfold sig; simp

theorem sig_odd (M : ℕ) : sig (2 * M + 1) = false := by
  unfold sig; simp only [decide_eq_false_iff_not]; omega

/-- An odd length `2M+1` that is not of the form `3·2^(b+1)-1`: three steps, then two growths. -/
theorem block_generic (b M t : ℕ) (hs : t + 10 = 4 * (M + 1) + 3 + 2 ^ (b + 1))
    (hX1 : X b (M + 1) 1 = false) (hX2 : X b (M + 1) 2 = true) (hX1' : X b (M + 2) 1 = false)
    (hSt : St t (2 * M + 1)) :
    St (t + 1) (2 * M + 1) ∧ St (t + 2) (2 * M + 1) ∧ St (t + 3) (2 * M + 2) ∧ St (t + 4) (2 * M + 3) := by
  have w0 := (window b (M + 1) M).2
  have w1 := (window b (M + 1) M).1
  have w2 := (window b (M + 1) (M - 1)).2
  push_cast at w0 w1 w2
  rw [show (M : ℤ) + 1 - M = 1 by ring] at w0 w1
  rw [show (M : ℤ) + 1 - (M - 1) = 2 by ring, show 2 * ((M : ℤ) - 1) + 1 = 2 * M - 1 by ring] at w2
  rw [← hs] at w0 w1 w2
  have e1 := even_win b (M + 1)
  have e2 := (window b (M + 2) (M + 1)).2
  push_cast at e1 e2
  rw [show (M : ℤ) + 2 - (M + 1) = 1 by ring, show 2 * ((M : ℤ) + 1) + 1 = 2 * M + 3 by ring] at e2
  rw [show 2 * ((M : ℤ) + 1) = 2 * M + 2 by ring] at e1
  have c1 : rr (t + 10) (2 * M + 1) = false := by
    simp only [rr]; push_cast; rw [w0, hX1]
  have c2 : rr (t + 1 + 10) (2 * M + 1) = false := by
    simp only [rr]; rw [show t + 1 + 10 = (t + 10) + 1 by ring, cc_succ]; push_cast
    rw [show (2 : ℤ) * M + 1 - 1 = 2 * M by ring, w0, w1, hX1]; rfl
  have c3 : rr (t + 2 + 10) (2 * M + 1) = true := by
    simp only [rr]; rw [show t + 2 + 10 = (t + 10) + 2 by ring, cc_two]; push_cast
    rw [show (2 : ℤ) * M + 1 - 2 = 2 * M - 1 by ring, w0, w2, hX1, hX2]; rfl
  have c4 : rr (t + 2 + 11) (2 * M + 2) = false := by
    simp only [rr]; rw [show t + 2 + 11 = 4 * (M + 1) + 6 + 2 ^ (b + 1) by omega]; push_cast
    rw [e1, hX1']
  have c5 : rr (t + 2 + 1 + 11) (2 * M + 1 + 2) = false := by
    simp only [rr]; rw [show t + 2 + 1 + 11 = 4 * (M + 2) + 3 + 2 ^ (b + 1) by omega]; push_cast
    rw [show (2 : ℤ) * M + 1 + 2 = 2 * M + 3 by ring, e2, hX1']
  have h1 := St_stay hSt (by rw [c1, sig_even]; rfl)
  have h2 := St_stay h1 (by rw [c2, sig_even]; rfl)
  have h3 := St_grow h2 (by rw [c3, sig_even]) c4
  have h4 := St_grow (k := 2 * M + 1) h3 (by rw [show 2 * M + 1 + 1 = 2 * M + 2 by ring, sig_odd]; exact c4) c5
  exact ⟨h1, h2, h3, h4⟩

/-- The odd length `2M+1 = 3·2^(b+1)-1`: `3+2^(b+1)` steps, then two growths into scale `b+1`. -/
theorem block_special (b M t : ℕ) (hM : M + 1 = 3 * 2 ^ b) (hs : t + 10 = 4 * (M + 1) + 3 + 2 ^ (b + 1))
    (hX' : X (b + 1) (M + 2) 1 = false) (hSt : St t (2 * M + 1)) :
    (∀ i, i ≤ 2 + 2 ^ (b + 1) → St (t + i) (2 * M + 1)) ∧ St (t + 3 + 2 ^ (b + 1)) (2 * M + 2) ∧
      St (t + 4 + 2 ^ (b + 1)) (2 * M + 3) := by
  obtain ⟨sp1, sp2⟩ := spec b
  rw [← hM] at sp1 sp2
  have hp : (2 : ℤ) ^ (b + 1) = 2 * 2 ^ b := by ring
  have hpos : (0 : ℤ) < 2 ^ b := by positivity
  have hz : ∀ j : ℤ, (2 * M + 1 : ℤ) - ((2 ^ (b + 1) + 1 : ℕ) : ℤ) ≤ j → j ≤ 2 * M + 1 →
      cc (t + 10) j = false := by
    intro j h1 h2
    push_cast at h1
    rw [hs]
    obtain ⟨i, rfl | rfl⟩ := Int.even_or_odd' j
    · rw [(window b (M + 1) i).1]
      exact sp1 _ (by push_cast; omega) (by push_cast; omega)
    · rw [(window b (M + 1) i).2]
      exact sp1 _ (by push_cast; omega) (by push_cast; omega)
  have hstay : ∀ i, i ≤ 2 + 2 ^ (b + 1) → St (t + i) (2 * M + 1) := by
    intro i
    induction i with
    | zero => intro _; simpa using hSt
    | succ i ih =>
      intro hi
      have hi' : i ≤ 2 ^ (b + 1) + 1 := by omega
      have hi'' : (i : ℤ) ≤ ((2 ^ (b + 1) + 1 : ℕ) : ℤ) := by exact_mod_cast hi'
      have hz' := zero_prop (t + 10) (2 * M + 1) (2 ^ (b + 1) + 1) hz i hi' (2 * M + 1)
        (by omega) le_rfl
      rw [show t + (i + 1) = (t + i) + 1 by ring]
      refine St_stay (ih (by omega)) ?_
      simp only [rr]; push_cast
      rw [show t + i + 10 = t + 10 + i by ring, hz', sig_even]; rfl
  have cg : rr (t + (2 + 2 ^ (b + 1)) + 10) (2 * M + 1) = true := by
    simp only [rr]
    rw [show t + (2 + 2 ^ (b + 1)) + 10 = (4 * (M + 1) + 3 + 2 ^ (b + 1) + 2) + 2 ^ (b + 1) by omega,
      cc_pow, cc_two, cc_two]
    push_cast
    rw [show (2 : ℤ) * M + 1 - 2 ^ (b + 1) - 2 = 2 * (M - 2 ^ b - 1) + 1 by ring,
      show (2 : ℤ) * M + 1 - 2 ^ (b + 1) = 2 * (M - 2 ^ b) + 1 by ring,
      show (2 : ℤ) * M + 1 - 2 = 2 * (M - 1) + 1 by ring,
      show (2 : ℤ) * M + 1 = 2 * M + 1 from rfl,
      (window b (M + 1) M).2, (window b (M + 1) (M - 1)).2, (window b (M + 1) (M - 2 ^ b)).2,
      (window b (M + 1) (M - 2 ^ b - 1)).2]
    push_cast
    rw [show (M : ℤ) + 1 - M = 1 by ring, show (M : ℤ) + 1 - (M - 1) = 2 by ring,
      show (M : ℤ) + 1 - (M - 2 ^ b) = 2 ^ b + 1 by ring,
      show (M : ℤ) + 1 - (M - 2 ^ b - 1) = 2 ^ b + 2 by ring,
      sp1 1 le_rfl (by omega), sp1 2 (by norm_num) (by omega), sp1 (2 ^ b + 1) (by omega) le_rfl, sp2]
    rfl
  have e1 := even_win (b + 1) (M + 1)
  have e2 := (window (b + 1) (M + 2) (M + 1)).2
  push_cast at e1 e2
  rw [show (M : ℤ) + 2 - (M + 1) = 1 by ring, show 2 * ((M : ℤ) + 1) + 1 = 2 * M + 3 by ring] at e2
  rw [show 2 * ((M : ℤ) + 1) = 2 * M + 2 by ring] at e1
  have hp' : 2 ^ (b + 1 + 1) = 2 * 2 ^ (b + 1) := by ring
  have cg' : rr (t + (2 + 2 ^ (b + 1)) + 11) (2 * M + 2) = false := by
    simp only [rr]; rw [show t + (2 + 2 ^ (b + 1)) + 11 = 4 * (M + 1) + 6 + 2 ^ (b + 1 + 1) by omega]
    push_cast; rw [e1, hX']
  have hg := St_grow (hstay _ le_rfl) (by rw [cg, sig_even]) cg'
  rw [show t + (2 + 2 ^ (b + 1)) + 1 = t + 3 + 2 ^ (b + 1) by ring] at hg
  have c5 : rr (t + 3 + 2 ^ (b + 1) + 11) (2 * M + 1 + 2) = false := by
    simp only [rr]; rw [show t + 3 + 2 ^ (b + 1) + 11 = 4 * (M + 2) + 3 + 2 ^ (b + 1 + 1) by omega]
    push_cast; rw [show (2 : ℤ) * M + 1 + 2 = 2 * M + 3 by ring, e2, hX']
  have c6 : rr (t + 3 + 2 ^ (b + 1) + 10) (2 * M + 1 + 1) = sig (2 * M + 1) := by
    rw [sig_odd]
    simp only [rr]; rw [show t + 3 + 2 ^ (b + 1) + 10 = 4 * (M + 1) + 6 + 2 ^ (b + 1 + 1) by omega]
    push_cast; rw [show (2 : ℤ) * M + 1 + 1 = 2 * M + 2 by ring, e1, hX']
  have h4 := St_grow (k := 2 * M + 1) hg c6 c5
  rw [show t + 3 + 2 ^ (b + 1) + 1 = t + 4 + 2 ^ (b + 1) by ring] at h4
  exact ⟨hstay, hg, h4⟩

/-! ### Durations and block starts -/

theorem dur_one : duration 1 = 2 := by unfold duration; simp

theorem dur_even (N : ℕ) (_h : 1 ≤ N) : duration (2 * N) = 1 := by
  unfold duration; rw [if_neg (by omega), if_pos (even_two_mul N)]

theorem dur_pos (m : ℕ) : 1 ≤ duration m := by unfold duration; split_ifs <;> omega

theorem dur_spec (b M : ℕ) (hM : M + 1 = 3 * 2 ^ b) : duration (2 * M + 1) = 3 + 2 ^ (b + 1) := by
  unfold duration
  have hb := Nat.one_le_two_pow (n := b)
  have hp : 2 ^ (b + 1) = 2 * 2 ^ b := by ring
  have h3 : 3 ∣ 2 * M + 1 + 1 ∧ ∃ a : ℕ, (2 * M + 1 + 1) / 3 = 2 ^ a :=
    ⟨⟨2 ^ (b + 1), by omega⟩, b + 1, by omega⟩
  rw [if_neg (by omega), if_neg (Nat.not_even_two_mul_add_one M), if_pos h3]
  omega

theorem dur_gen (b M : ℕ) (h1 : 3 * 2 ^ b < 2 * (M + 1)) (h2 : M + 1 < 3 * 2 ^ b) :
    duration (2 * M + 1) = 3 := by
  unfold duration
  have hb := Nat.one_le_two_pow (n := b)
  have h3 : ¬ (3 ∣ 2 * M + 1 + 1 ∧ ∃ a : ℕ, (2 * M + 1 + 1) / 3 = 2 ^ a) := by
    rintro ⟨⟨c, hc⟩, a, ha⟩
    have hca : c = 2 ^ a := by omega
    subst hca
    have hp : 2 ^ (b + 1) = 2 * 2 ^ b := by ring
    have hlt1 : b < a := by
      by_contra hh
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (not_lt.mp hh); omega
    have hlt2 : a < b + 1 := by
      by_contra hh
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (not_lt.mp hh); omega
    omega
  rw [if_neg (by omega), if_neg (Nat.not_even_two_mul_add_one M), if_neg h3]

/-- `start m`: the first index `t` with `(word (t+1)).length = 2m`. -/
noncomputable def start : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | m + 2 => start (m + 1) + duration (m + 1)

theorem start_succ (m : ℕ) (h : 1 ≤ m) : start (m + 1) = start m + duration m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rfl

theorem St_base : St 0 1 ∧ St 1 1 ∧ St 2 2 ∧ St 3 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold St <;> decide

theorem scale (N : ℕ) (h : 2 ≤ N) : ∃ b, 3 * 2 ^ b < 2 * N ∧ N ≤ 3 * 2 ^ b := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases Nat.lt_or_ge N 2 with hN | hN
    · exact ⟨0, by omega, by omega⟩
    · obtain ⟨b, h1, h2⟩ := ih hN
      rcases Nat.lt_or_ge N (3 * 2 ^ b) with h3 | h3
      · exact ⟨b, by omega, by omega⟩
      · exact ⟨b + 1, by rw [pow_succ]; omega, by rw [pow_succ]; omega⟩

theorem xfacts (b M : ℕ) (hM : 1 ≤ M) (h1 : 3 * 2 ^ b < 2 * (M + 1)) (h2 : M + 1 < 3 * 2 ^ b) :
    X b (M + 1) 1 = false ∧ X b (M + 1) 2 = true ∧ X b (M + 2) 1 = false := by
  rcases b with _ | c
  · have : M = 1 := by omega
    subst this; decide
  · have hp : 2 ^ (c + 1) = 2 * 2 ^ c := by ring
    obtain ⟨-, -, -, g1, g2⟩ := gen c (M + 1) (by omega) (by omega)
    refine ⟨g1, g2, ?_⟩
    rcases Nat.lt_or_ge (M + 2) (3 * 2 ^ (c + 1)) with h3 | h3
    · exact (gen c (M + 2) (by omega) h3).2.2.2.1
    · have hM2 : M + 2 = 3 * 2 ^ (c + 1) := by omega
      rw [hM2]
      exact (spec (c + 1)).1 1 le_rfl (by have := pow_pos (show (0 : ℤ) < 2 by norm_num) (c + 1); omega)

theorem xfact_spec (b M : ℕ) (hM : M + 1 = 3 * 2 ^ b) : X (b + 1) (M + 2) 1 = false := by
  have hb := Nat.one_le_two_pow (n := b)
  exact (gen b (M + 2) (by omega) (by rw [pow_succ]; omega)).2.2.2.1

/-- Arrival at each odd length `2M+1 ≥ 3`, at time `4(M+1)+3+2^(b+1)-10` for its scale `b`. -/
theorem arrive (M : ℕ) (hM : 1 ≤ M) : ∀ b, 3 * 2 ^ b < 2 * (M + 1) → M + 1 ≤ 3 * 2 ^ b →
    start (2 * M + 1) + 10 = 4 * (M + 1) + 3 + 2 ^ (b + 1) ∧ St (start (2 * M + 1)) (2 * M + 1) := by
  induction M, hM using Nat.le_induction with
  | base =>
    intro b h1 h2
    have hb : b = 0 := by
      by_contra hb
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (Nat.one_le_iff_ne_zero.mpr hb); omega
    subst hb
    have d2 : duration 2 = 1 := dur_even 1 le_rfl
    have h3 : start 3 = 3 := by
      rw [start_succ 2 (by norm_num), start_succ 1 le_rfl, dur_one, d2]; rfl
    rw [show 2 * 1 + 1 = 3 from rfl, h3]
    exact ⟨rfl, St_base.2.2.2⟩
  | succ M hM ih =>
    intro b h1 h2
    have hs3 : start (2 * (M + 1) + 1) = start (2 * M + 1) + duration (2 * M + 1) + 1 := by
      rw [show 2 * (M + 1) + 1 = (2 * M + 1 + 1) + 1 by ring, start_succ _ (by omega), start_succ _ (by omega),
        show 2 * M + 1 + 1 = 2 * (M + 1) by ring, dur_even _ (by omega)]
    rcases Nat.lt_or_ge (3 * 2 ^ b) (2 * (M + 1)) with hA | hB
    · obtain ⟨hs, hSt⟩ := ih b hA (by omega)
      obtain ⟨x1, x2, x3⟩ := xfacts b M hM hA (by omega)
      have hblk := block_generic b M _ hs x1 x2 x3 hSt
      rw [hs3, dur_gen b M hA (by omega)]
      refine ⟨by omega, ?_⟩
      have := hblk.2.2.2
      rwa [show 2 * M + 3 = 2 * (M + 1) + 1 by ring] at this
    · rcases b with _ | c
      · omega
      · have hp : 2 ^ (c + 1) = 2 * 2 ^ c := by ring
        have hMc : M + 1 = 3 * 2 ^ c := by omega
        have hb := Nat.one_le_two_pow (n := c)
        obtain ⟨hs, hSt⟩ := ih c (by omega) (by omega)
        have hblk := block_special c M _ hMc hs (xfact_spec c M hMc) hSt
        rw [hs3, dur_spec c M hMc]
        refine ⟨by rw [show 2 ^ (c + 1 + 1) = 2 * 2 ^ (c + 1) by ring]; omega, ?_⟩
        have := hblk.2.2
        rwa [show 2 * M + 3 = 2 * (M + 1) + 1 by ring,
          show start (2 * M + 1) + 4 + 2 ^ (c + 1) = start (2 * M + 1) + (3 + 2 ^ (c + 1)) + 1 by ring] at this

/-- Inside the block of each odd length `2M+1 ≥ 3`, and at the start of the following even block. -/
theorem block_all (M : ℕ) (hM : 1 ≤ M) :
    (∀ i < duration (2 * M + 1), St (start (2 * M + 1) + i) (2 * M + 1)) ∧
      St (start (2 * M + 1) + duration (2 * M + 1)) (2 * M + 2) := by
  obtain ⟨b, h1, h2⟩ := scale (M + 1) (by omega)
  obtain ⟨hs, hSt⟩ := arrive M hM b h1 h2
  rcases Nat.lt_or_ge (M + 1) (3 * 2 ^ b) with hg | hsp
  · obtain ⟨x1, x2, x3⟩ := xfacts b M hM h1 hg
    obtain ⟨b1, b2, b3, -⟩ := block_generic b M _ hs x1 x2 x3 hSt
    rw [dur_gen b M h1 hg]
    refine ⟨fun i hi => ?_, b3⟩
    interval_cases i
    · simpa using hSt
    · exact b1
    · exact b2
  · have hMc : M + 1 = 3 * 2 ^ b := by omega
    obtain ⟨b1, b2, -⟩ := block_special b M _ hMc hs (xfact_spec b M hMc) hSt
    rw [dur_spec b M hMc]
    refine ⟨fun i hi => b1 i (by omega), ?_⟩
    rwa [show start (2 * M + 1) + (3 + 2 ^ (b + 1)) = start (2 * M + 1) + 3 + 2 ^ (b + 1) by ring]

theorem traj (m : ℕ) (hm : 1 ≤ m) : ∀ i < duration m, St (start m + i) m := by
  intro i hi
  rcases Nat.even_or_odd' m with ⟨M, rfl | rfl⟩
  · rcases Nat.lt_or_ge M 2 with h | h
    · have hM : M = 1 := by omega
      subst hM
      rw [show 2 * 1 = 2 from rfl, dur_even 1 le_rfl] at *
      have hi0 : i = 0 := by omega
      subst hi0
      have : start 2 = 2 := by rw [start_succ 1 le_rfl, dur_one]; rfl
      rw [this]; exact St_base.2.2.1
    · have := (block_all (M - 1) (by omega)).2
      rw [show 2 * (M - 1) + 2 = 2 * M by omega, ← start_succ _ (by omega),
        show 2 * (M - 1) + 1 + 1 = 2 * M by omega] at this
      rw [dur_even M (by omega)] at hi
      have hi0 : i = 0 := by omega
      subst hi0
      simpa using this
  · rcases Nat.lt_or_ge M 1 with h | h
    · have hM : M = 0 := by omega
      subst hM
      rw [show 2 * 0 + 1 = 1 from rfl, dur_one] at *
      have : start 1 = 0 := rfl
      rw [this]
      interval_cases i
      · exact St_base.1
      · exact St_base.2.1
    · exact (block_all M h).1 i hi

theorem cover (t : ℕ) : ∃ m, 1 ≤ m ∧ start m ≤ t ∧ t < start m + duration m := by
  induction t with
  | zero => exact ⟨1, le_rfl, le_rfl, by rw [dur_one]; norm_num⟩
  | succ t ih =>
    obtain ⟨m, hm, h1, h2⟩ := ih
    rcases Nat.lt_or_ge (t + 1) (start m + duration m) with h | h
    · exact ⟨m, hm, by omega, h⟩
    · refine ⟨m + 1, by omega, by rw [start_succ m hm]; omega, ?_⟩
      rw [start_succ m hm]; have := dur_pos (m + 1); omega

end OMA.Proof_oeis_a045999_R1_H4

open OMA.Proof_oeis_a045999_R1_H4 in
theorem OMA.solution : OMA.R_oeis_a045999_R1.H4 := by
  intro m hm
  refine ⟨start m, fun t => ⟨fun hL => ?_, fun ⟨h1, h2⟩ => ?_⟩⟩
  · obtain ⟨m', hm', h1, h2⟩ := cover t
    have hSt := traj m' hm' (t - start m') (by omega)
    rw [Nat.add_sub_cancel' h1] at hSt
    have hl := St_length hSt
    have hmm : m' = m := by omega
    subst hmm
    exact ⟨h1, h2⟩
  · have hSt := traj m hm (t - start m) (by omega)
    rw [Nat.add_sub_cancel' h1] at hSt
    exact St_length hSt
