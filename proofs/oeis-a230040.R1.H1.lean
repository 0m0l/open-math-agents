import OMAReductions.R_oeis_a230040_R1

-- Step oeis-a230040.R1.H1: hypothesis H1 of reduction oeis-a230040.R1
-- Credit: @58trgrgy2s-oss
-- H1: for 2 < n ≤ 150 an explicit (x, y, z) with x + y + z = n, y ≤ z and 6x−1, 6y−1, 6z−1, 6xy−1, 6xz−1
-- Sophie Germain primes (primality by trial division checked in the kernel).

namespace OMA.P_oeis_a230040_R1_H1

open OMA.S_oeis_a230040

/-- Trial division: `pl n f d` checks no `e ∈ [d, √n]` divides `n` (fuel `f`). -/
def pl (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => decide (n < d * d) || (n % d != 0 && pl n f (d + 1))

theorem pl_sound (n : ℕ) : ∀ (f d : ℕ), pl n f d = true →
    ∀ e, d ≤ e → e * e ≤ n → n % e ≠ 0 := by
  intro f
  induction f with
  | zero => intro d h; simp [pl] at h
  | succ f ih =>
    intro d h e hde hen
    simp only [pl, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · exfalso
      have : d * d ≤ e * e := Nat.mul_le_mul hde hde
      omega
    · rcases Nat.eq_or_lt_of_le hde with rfl | hlt
      · exact h1
      · exact ih (d + 1) h2 e hlt hen

def ptest (n : ℕ) : Bool := decide (2 ≤ n) && pl n n 2

theorem ptest_sound (n : ℕ) (h : ptest n = true) : n.Prime := by
  simp only [ptest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, h⟩ := h
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hm2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  exact pl_sound n n 2 h n.minFac hm2 (by nlinarith) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))


def sgB (p : ℕ) : Bool := ptest p && ptest (2 * p + 1)

theorem sg_of {p : ℕ} (h : sgB p = true) : IsSophieGermain p := by
  simp only [sgB, Bool.and_eq_true] at h
  exact ⟨ptest_sound _ h.1, ptest_sound _ h.2⟩

def rows : List (ℕ × ℕ × ℕ) := [
  (1, 1, 1), (1, 1, 2), (1, 2, 2), (1, 1, 4), (1, 1, 5), (1, 2, 5), (1, 1, 7), (1, 2, 7), (1, 1, 9), (1, 2, 9),
  (1, 5, 7), (1, 4, 9), (1, 5, 9), (1, 1, 14), (1, 1, 15), (1, 2, 15), (1, 4, 14), (1, 4, 15), (1, 1, 19), (1, 2, 19),
  (1, 7, 15), (1, 1, 22), (1, 2, 22), (15, 2, 9), (1, 4, 22), (1, 5, 22), (1, 9, 19), (1, 7, 22), (1, 1, 29), (1, 1, 30),
  (1, 2, 30), (1, 1, 32), (1, 2, 32), (1, 5, 30), (1, 4, 32), (1, 5, 32), (1, 9, 29), (1, 7, 32), (1, 1, 39), (1, 1, 40),
  (1, 2, 40), (1, 1, 42), (1, 2, 42), (1, 5, 40), (1, 4, 42), (1, 5, 42), (1, 1, 47), (1, 2, 47), (1, 1, 49), (1, 2, 49),
  (1, 5, 47), (1, 4, 49), (1, 5, 49), (1, 15, 40), (1, 7, 49), (1, 15, 42), (1, 9, 49), (1, 19, 40), (1, 30, 30), (1, 1, 60),
  (1, 2, 60), (1, 14, 49), (1, 4, 60), (1, 5, 60), (1, 19, 47), (1, 7, 60), (1, 19, 49), (1, 9, 60), (1, 30, 40), (1, 1, 70),
  (1, 2, 70), (1, 1, 72), (1, 2, 72), (1, 1, 74), (1, 2, 74), (1, 5, 72), (1, 4, 74), (1, 5, 74), (1, 40, 40), (1, 7, 74),
  (1, 22, 60), (1, 1, 82), (1, 2, 82), (1, 15, 70), (1, 1, 85), (1, 2, 85), (1, 14, 74), (1, 4, 85), (1, 5, 85), (1, 9, 82),
  (1, 7, 85), (1, 19, 74), (1, 9, 85), (60, 4, 32), (1, 14, 82), (1, 15, 82), (1, 49, 49), (1, 14, 85), (1, 1, 99), (1, 2, 99),
  (1, 30, 72), (1, 4, 99), (1, 5, 99), (15, 42, 49), (1, 7, 99), (1, 22, 85), (1, 1, 107), (1, 2, 107), (1, 1, 109), (1, 1, 110),
  (1, 2, 110), (1, 4, 109), (1, 4, 110), (1, 1, 114), (1, 2, 114), (1, 7, 110), (1, 4, 114), (1, 5, 114), (1, 60, 60), (1, 1, 120),
  (1, 2, 120), (1, 9, 114), (1, 4, 120), (1, 1, 124), (1, 2, 124), (1, 7, 120), (1, 1, 127), (1, 2, 127), (1, 60, 70), (1, 4, 127),
  (1, 5, 127), (1, 9, 124), (1, 7, 127), (1, 15, 120), (1, 1, 135), (1, 2, 135), (1, 14, 124), (1, 4, 135), (1, 5, 135), (1, 14, 127),
  (1, 7, 135), (1, 19, 124), (1, 9, 135), (1, 60, 85), (1, 19, 127), (1, 40, 107), (1, 39, 109), (1, 14, 135)]

def rowOK (n : ℕ) (r : ℕ × ℕ × ℕ) : Bool :=
  r.1 + r.2.1 + r.2.2 == n && decide (r.2.1 ≤ r.2.2) && sgB (6 * r.1 - 1) && sgB (6 * r.2.1 - 1) &&
    sgB (6 * r.2.2 - 1) && sgB (6 * r.1 * r.2.1 - 1) && sgB (6 * r.1 * r.2.2 - 1)

def allOK : List (ℕ × ℕ × ℕ) → ℕ → Bool
  | [], _ => true
  | r :: l, n => rowOK n r && allOK l (n + 1)

theorem allOK_spec : ∀ (l : List (ℕ × ℕ × ℕ)) (n i : ℕ) (hi : i < l.length), allOK l n = true →
    rowOK (n + i) (l[i]) = true := by
  intro l
  induction l with
  | nil => intro n i hi; simp at hi
  | cons k l ih =>
    intro n i hi h
    simp only [allOK, Bool.and_eq_true] at h
    rcases i with _ | i
    · simpa using h.1
    · have := ih (n + 1) i (by simpa using hi) h.2
      simpa [show n + (i + 1) = n + 1 + i by omega] using this

theorem rows_length : rows.length = 148 := by decide +kernel
theorem rows_ok : allOK rows 3 = true := by decide +kernel

theorem main_H1 : ∀ n : ℕ, n ≤ 150 → 2 < n → ∃ x y z : ℕ, x + y + z = n ∧ y ≤ z ∧
    IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧
    IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) := by
  intro n h1 h2
  have hr := allOK_spec rows 3 (n - 3) (by rw [rows_length]; omega) rows_ok
  rw [show 3 + (n - 3) = n by omega] at hr
  simp only [rowOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr
  obtain ⟨⟨⟨⟨⟨⟨hs, hyz⟩, a⟩, b⟩, c⟩, d⟩, e⟩ := hr
  exact ⟨_, _, _, hs, hyz, sg_of a, sg_of b, sg_of c, sg_of d, sg_of e⟩

end OMA.P_oeis_a230040_R1_H1

theorem OMA.solution : OMA.R_oeis_a230040_R1.H1 := by
  intro n h1 h2
  exact OMA.P_oeis_a230040_R1_H1.main_H1 n h1 h2
