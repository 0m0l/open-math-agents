import OMAReductions.R_oeis_a082769_R1

-- Step oeis-a082769.R1.H1: hypothesis H1 of reduction oeis-a082769.R1
-- Credit: @mkahugu
-- H1 := ∀ m : ℕ, m < 1000 → InA082768 m → ∃ p : ℕ, p.Prime ∧ IsPalindrome p ∧ BeginsWith p m

/-!
Proof strategy: every `m < 1000` in A082768 is a base-10 prefix of its 3-digit extension
`e = m * 10 ^ (3 - #digits m)`, so one palindromic prime per 3-digit `e` suffices. The witness for
`e` is the palindrome mirroring the half `e * 10 ^ j + v` (`j ≤ 2`, `v < 10 ^ j`), stored as the
code `3 * v + j` at index `e % 100 + 100 * (position of the leading digit of e in [1, 3, 7, 9])`.
Primality is checked by trial division by 2, 3 and the numbers `d ≡ ±1 (mod 6)` with
`d * d ≤ p`, which is sound by `Nat.minFac_sq_le_self`. Palindromicity is checked with `Nat.digits` directly.
The whole check runs in the kernel via `decide +kernel`.
-/

open OMA.S_oeis_a082769

namespace OMA.A082769H1

/-- `noDiv p d f` (for `d % 6 = 5`) is `true` when no `e ≥ d` with `e % 6 ∈ {1, 5}` and
`e * e ≤ p` divides `p`, as established within `f` steps of size 12 (it is `false` if the fuel
runs out). -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | d, f + 1 => p < d * d || p % d != 0 && p % (d + 2) != 0 && p % (d + 6) != 0 &&
      p % (d + 8) != 0 && noDiv p (d + 12) f

theorem noDiv_sound (p : ℕ) : ∀ f d, d % 6 = 5 → noDiv p d f = true →
    ∀ e, d ≤ e → e % 6 = 1 ∨ e % 6 = 5 → e * e ≤ p → p % e ≠ 0 := by
  intro f
  induction f with
  | zero => intro d _ h; simp [noDiv] at h
  | succ f ih =>
    intro d hd h e hde hpar hep
    simp only [noDiv, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne,
      ne_eq] at h
    rcases h with h | ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    · have := Nat.mul_le_mul hde hde
      omega
    rcases (by omega : e = d ∨ e = d + 2 ∨ e = d + 6 ∨ e = d + 8 ∨ d + 12 ≤ e) with
      rfl | rfl | rfl | rfl | he
    exacts [h1, h2, h3, h4, ih _ (by omega) h5 e he hpar hep]

/-- Boolean primality test by trial division. -/
def primeB (p : ℕ) : Bool :=
  p == 2 || p == 3 || (5 ≤ p && p % 2 != 0 && p % 3 != 0 && noDiv p 5 p)

theorem primeB_sound (p : ℕ) (h : primeB p = true) : p.Prime := by
  simp only [primeB, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq,
    bne_iff_ne, ne_eq] at h
  rcases h with (rfl | rfl) | ⟨⟨⟨h5, h2⟩, h3⟩, hnd⟩
  · exact Nat.prime_two
  · exact Nat.prime_three
  by_contra hnp
  have hq := Nat.minFac_prime (show p ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self (show 0 < p by omega) hnp
  have hdvd := Nat.minFac_dvd p
  have := hq.two_le
  set q := Nat.minFac p
  have h2' : ¬ 2 ∣ q := fun h => h2 (Nat.mod_eq_zero_of_dvd (h.trans hdvd))
  have h3' : ¬ 3 ∣ q := fun h => h3 (Nat.mod_eq_zero_of_dvd (h.trans hdvd))
  exact noDiv_sound p p 5 rfl hnd q (by omega) (by omega) (by nlinarith)
    (Nat.mod_eq_zero_of_dvd hdvd)

/-- Codes `3 * v + j` of the witness halves `e * 10 ^ j + v`, for `e` = 100..199, 300..399,
700..799, 900..999 in this order. -/
def P : List ℕ := [
  10, 11, 7, 0, 10, 0, 0, 13, 7, 7, 35, 13, 1, 0, 0, 1, 1, 16, 1, 1, 4, 7, 4, 16, 0,
  1, 7, 0, 0, 26, 1, 4, 22, 0, 10, 5, 1, 4, 0, 0, 22, 4, 7, 0, 13, 7, 4, 0, 19, 1,
  25, 10, 1, 7, 0, 0, 16, 7, 1, 13, 0, 4, 25, 0, 1, 0, 0, 1, 13, 16, 10, 7, 20, 1, 0,
  16, 4, 22, 32, 0, 7, 0, 1, 4, 0, 4, 16, 19, 1, 16, 10, 22, 13, 0, 4, 4, 10, 1, 0, 0,
  4, 0, 0, 17, 0, 29, 13, 0, 0, 4, 0, 80, 22, 16, 1, 0, 1, 20, 4, 10, 20, 4, 7, 0, 0,
  7, 1, 7, 10, 4, 13, 1, 4, 4, 10, 0, 7, 2, 1, 4, 1, 4, 13, 28, 4, 0, 1, 1, 0, 17,
  0, 0, 25, 0, 4, 10, 10, 0, 19, 1, 4, 25, 0, 16, 10, 0, 14, 1, 1, 25, 25, 19, 0, 7, 10,
  0, 7, 10, 4, 7, 0, 0, 19, 19, 7, 10, 10, 0, 35, 10, 17, 10, 0, 4, 7, 62, 13, 1, 10, 4,
  8, 13, 0, 16, 4, 0, 0, 10, 7, 10, 1, 13, 28, 0, 4, 16, 14, 22, 2, 0, 26, 16, 0, 8, 19,
  1, 4, 0, 11, 4, 0, 1, 0, 17, 22, 7, 0, 53, 4, 7, 0, 16, 32, 13, 8, 7, 4, 0, 16, 10,
  22, 25, 4, 26, 1, 0, 7, 19, 19, 7, 1, 4, 7, 0, 13, 13, 0, 13, 4, 1, 44, 16, 7, 0, 0,
  1, 13, 7, 7, 0, 22, 28, 1, 4, 0, 1, 16, 0, 0, 4, 2, 10, 8, 0, 4, 22, 0, 22, 13, 0,
  7, 16, 13, 22, 7, 11, 22, 0, 2, 4, 0, 1, 22, 19, 28, 5, 28, 10, 16, 19, 1, 7, 7, 1, 8,
  16, 28, 4, 1, 47, 116, 0, 0, 7, 29, 4, 8, 0, 13, 22, 0, 13, 41, 0, 1, 4, 0, 1, 0, 0,
  13, 13, 19, 11, 22, 19, 4, 22, 10, 0, 4, 1, 0, 7, 0, 1, 8, 0, 19, 5, 1, 4, 13, 0, 10,
  0, 7, 1, 0, 16, 4, 22, 1, 0, 16, 7, 0, 4, 25, 19, 7, 19, 4, 4, 8, 22, 16, 25, 1, 23]

/-- The witness for `m`: the palindrome mirroring the coded half of its 3-digit extension `e`. -/
def w (m : ℕ) : ℕ :=
  let e := m * 10 ^ (3 - (Nat.digits 10 m).length)
  let c := P.getD (e % 100 + 100 * [1, 3, 7, 9].idxOf (e / 100)) 0
  let L := Nat.digits 10 (e * 10 ^ (c % 3) + c / 3)
  Nat.ofDigits 10 (L.tail.reverse ++ L)

/-- `d` is one of the leading digits 1, 3, 7, 9. -/
def isD (d : ℕ) : Bool := d == 1 || d == 3 || d == 7 || d == 9

/-- For `m < 1000`: `m` begins with 1, 3, 7 or 9. -/
def lead (m : ℕ) : Bool := isD m || isD (m / 10) || isD (m / 100)

theorem lead_of (m : ℕ) (hm : m < 1000) (h : InA082768 m) : lead m = true := by
  obtain ⟨d, hd, k, hk⟩ := h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  have hk3 : k < 3 := by
    by_contra hge
    have h1 : 10 ^ 3 ≤ 10 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : m / 10 ^ k = 0 := Nat.div_eq_of_lt (by omega)
    omega
  rcases hd with rfl | rfl | rfl | rfl <;> interval_cases k <;> simp_all [lead, isD]

set_option maxHeartbeats 0 in
/-- Every `m < 1000` beginning with 1, 3, 7 or 9 is a prefix of the palindromic prime `w m`. -/
theorem cover : (List.range 1000).all (fun m => !lead m || (List.range 9).any (w m / 10 ^ · == m) &&
    primeB (w m) && (Nat.digits 10 (w m)).reverse == Nat.digits 10 (w m)) = true := by
  decide +kernel

end OMA.A082769H1

open OMA.A082769H1 in
theorem OMA.solution : OMA.R_oeis_a082769_R1.H1 := by
  intro m hm hA
  have hc := List.all_eq_true.mp cover m (List.mem_range.mpr hm)
  simp only [lead_of m hm hA, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.any_eq_true,
    beq_iff_eq] at hc
  obtain ⟨⟨⟨k, -, hk⟩, hp⟩, hpal⟩ := hc
  exact ⟨w m, primeB_sound _ hp, hpal, k, hk⟩
