import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Vieta jumping on `(a + 1)(b + 1) ∣ (a + b)²` for odd `a, b`

Writing `a + 1 = 2x` and `b + 1 = 2y` (`x, y ≥ 1`), the divisibility `(a + 1)(b + 1) ∣ (a + b)²`
is equivalent to `x * y ∣ (x + y - 1)²`. Writing `(x + y - 1)² = k * x * y` and assuming without
loss of generality `y ≤ x`:
* If `y = 1`, then `b + 1 = 2 * 1²`.
* `x = y ≥ 2` is impossible since `(2y - 1)² = k * y²` forces `y ∣ 1`.
* For `2 ≤ y < x`, the Vieta conjugate `x' = k * y + 2 - 2 * y - x` satisfies
  `x * x' = (y - 1)²`, `1 ≤ x' < y`, and `(x' + y - 1)² = k * x' * y`. By strong induction on
  `x + y`, either `y` or `x'` is a square; since `x * x' = (y - 1)²` preserves squareness, either
  `x` or `y` is a square.
-/


private lemma q1 {w m : ℕ} (hw : 0 < w) (h : w * w ∣ m * m) : w ∣ m := by
  let g := Nat.gcd w m
  have hg : 0 < g := Nat.gcd_pos_of_pos_left m hw
  have z10 : Nat.Coprime (w / g) (m / g) := Nat.coprime_div_gcd_div_gcd hg
  have z4 : g * (w / g) = w := Nat.mul_div_cancel' (Nat.gcd_dvd_left w m)
  have z22 : g * (m / g) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right w m)
  have z28 : (g * g) * ((w / g) * (w / g)) ∣ (g * g) * ((m / g) * (m / g)) := by
    have e1 : (g * g) * ((w / g) * (w / g)) = (g * (w / g)) * (g * (w / g)) := by ring
    have e2 : (g * g) * ((m / g) * (m / g)) = (g * (m / g)) * (g * (m / g)) := by ring
    rwa [e1, e2, z4, z22]
  have z18 : (w / g) * (w / g) ∣ (m / g) * (m / g) :=
    (Nat.mul_dvd_mul_iff_left (Nat.mul_pos hg hg)).mp z28
  have z19 : w / g ∣ (m / g) * (m / g) := dvd_trans ⟨w / g, rfl⟩ z18
  have z20 : w / g ∣ m / g := z10.dvd_of_dvd_mul_right z19
  have z21 : w / g ∣ 1 := by
    have h1 : w / g ∣ Nat.gcd (w / g) (m / g) := Nat.dvd_gcd dvd_rfl z20
    rwa [z10.gcd_eq_one] at h1
  have z38 : w / g = 1 := Nat.eq_one_of_dvd_one z21
  rw [z38, mul_one] at z4
  rw [← z4]
  exact Nat.gcd_dvd_right w m

private lemma q2 {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (z14 : y ≤ x)
    (z5 : x * y ∣ (x + y - 1) ^ 2)
    (ih : ∀ x' y' : ℕ, x' + y' < x + y → 1 ≤ x' → 1 ≤ y' →
      x' * y' ∣ (x' + y' - 1) ^ 2 → (∃ u : ℕ, x' = u ^ 2) ∨ (∃ v : ℕ, y' = v ^ 2)) :
    (∃ u : ℕ, x = u ^ 2) ∨ (∃ v : ℕ, y = v ^ 2) := by
  by_cases hy1 : y = 1
  · exact Or.inr ⟨1, by omega⟩
  have z42 : 2 ≤ y := by omega
  obtain ⟨k, hk⟩ := z5
  have z37 : x ≠ y := by
    rintro rfl
    have z15 : ((2 * (x : ℤ) - 1) ^ 2 : ℤ) = (x : ℤ) * (x : ℤ) * (k : ℤ) := by
      have z30 : x + x - 1 = 2 * x - 1 := by omega
      rw [z30] at hk
      have z3 : (((2 * x - 1 : ℕ) : ℤ) ^ 2) = ((x * x * k : ℕ) : ℤ) := by exact_mod_cast hk
      have z0 : ((2 * x - 1 : ℕ) : ℤ) = 2 * (x : ℤ) - 1 := by omega
      simpa [z0, mul_assoc] using z3
    have z35 : (x : ℤ) ∣ 1 := ⟨(x : ℤ) * (k : ℤ) + 4 - 4 * (x : ℤ), by linear_combination z15⟩
    have z41 : (x : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one z35
    omega
  have z12 : y < x := lt_of_le_of_ne z14 z37.symm
  have z3 : ((x : ℤ) + (y : ℤ) - 1) ^ 2 = (x : ℤ) * (y : ℤ) * (k : ℤ) := by
    have z0 : ((x + y - 1 : ℕ) : ℤ) = (x : ℤ) + (y : ℤ) - 1 := by omega
    have z11 : (((x + y - 1 : ℕ) : ℤ) ^ 2) = ((x * y * k : ℕ) : ℤ) := by exact_mod_cast hk
    simpa [z0, mul_assoc] using z11
  let X' : ℤ := (k : ℤ) * (y : ℤ) + 2 - 2 * (y : ℤ) - (x : ℤ)
  have z8 : (x : ℤ) * X' = ((y : ℤ) - 1) ^ 2 := by
    dsimp only [X']
    linear_combination -z3
  have z29 : (0 : ℤ) < ((y : ℤ) - 1) ^ 2 := by
    have : (0 : ℤ) < (y : ℤ) - 1 := by omega
    positivity
  have z7 : 0 < X' := by
    by_contra hnp
    have z27 : X' ≤ 0 := le_of_not_gt hnp
    have z13 : (0 : ℤ) < (x : ℤ) := by omega
    have z34 : (x : ℤ) * X' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos z13.le z27
    linarith
  let x' : ℕ := X'.toNat
  have z2 : (x' : ℤ) = X' := Int.toNat_of_nonneg z7.le
  have z32 : 1 ≤ x' := by omega
  have z25 : x * x' = (y - 1) * (y - 1) := by
    have hz : ((x * x' : ℕ) : ℤ) = (((y - 1) * (y - 1) : ℕ) : ℤ) := by
      have z9 : ((y - 1 : ℕ) : ℤ) = (y : ℤ) - 1 := by omega
      push_cast [z9]
      rw [z2, z8]
      ring
    exact_mod_cast hz
  have z33 : x' < y := by
    have z26 : y - 1 < x := by omega
    nlinarith
  have z6 : ((x' : ℤ) + (y : ℤ) - 1) ^ 2 = (x' : ℤ) * (y : ℤ) * (k : ℤ) := by
    rw [z2]
    dsimp only [X']
    linear_combination z3
  have z17 : x' * y ∣ (x' + y - 1) ^ 2 := by
    refine ⟨k, ?_⟩
    have hz : (((x' + y - 1 : ℕ) : ℤ) ^ 2) = ((x' * y * k : ℕ) : ℤ) := by
      have z0 : ((x' + y - 1 : ℕ) : ℤ) = (x' : ℤ) + (y : ℤ) - 1 := by omega
      simpa [z0, mul_assoc] using z6
    exact_mod_cast hz
  rcases ih x' y (by omega) z32 hy z17 with ⟨w, hw⟩ | z24
  · left
    have z1 : 0 < w := by
      by_contra hw0
      have : w = 0 := by omega
      subst this
      omega
    have z39 : x * (w * w) = (y - 1) * (y - 1) := by
      rw [sq] at hw
      rwa [← hw]
    have z16 : w ∣ y - 1 := q1 z1 ⟨x, by linarith⟩
    obtain ⟨u, hu⟩ := z16
    refine ⟨u, ?_⟩
    have z36 : x * (w * w) = (u ^ 2) * (w * w) := by
      rw [z39, hu]
      ring
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos z1 z1) z36
  · exact Or.inr z24

theorem q3 : ∀ s : ℕ, ∀ x y : ℕ, x + y = s → 1 ≤ x → 1 ≤ y →
    x * y ∣ (x + y - 1) ^ 2 → (∃ u : ℕ, x = u ^ 2) ∨ (∃ v : ℕ, y = v ^ 2) := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro x y z31 hx hy z5
    rcases le_total y x with z14 | z40
    · exact q2 hx hy z14 z5 (fun x' y' z12 => ih (x' + y') (z31 ▸ z12) x' y' rfl)
    · have z23 : y * x ∣ (y + x - 1) ^ 2 := by
        rwa [mul_comm, add_comm]
      exact (q2 hy hx z40 z23
        (fun x' y' z12 => ih (x' + y') (by omega) x' y' rfl)).symm


theorem OMA.solution :
    OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro a b ⟨x₀, ha⟩ ⟨y₀, hb⟩ z0
  let x := x₀ + 1
  let y := y₀ + 1
  have z3 : a + 1 = 2 * x := by omega
  have z4 : b + 1 = 2 * y := by omega
  have z5 : (a + b) ^ 2 = 4 * (x + y - 1) ^ 2 := by
    have h1 : a + b = 2 * (x + y - 1) := by omega
    rw [h1]
    ring
  have z2 : (a + 1) * (b + 1) = 4 * (x * y) := by
    rw [z3, z4]
    ring
  rw [z2, z5] at z0
  have z1 : x * y ∣ (x + y - 1) ^ 2 :=
    (Nat.mul_dvd_mul_iff_left (by decide : 0 < 4)).mp z0
  rcases q3 (x + y) x y rfl (by omega) (by omega) z1 with
    ⟨u, hu⟩ | ⟨v, hv⟩
  · exact Or.inl ⟨u, by rw [z3, hu]⟩
  · exact Or.inr ⟨v, by rw [z4, hv]⟩
