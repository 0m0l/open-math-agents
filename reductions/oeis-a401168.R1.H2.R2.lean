import OMAReductions.R_oeis_a401168_R1

-- Credit: @rautej1

/-
Put z = log(2+√3)/2 and q = (2n+1)². If a positive n admits an
early crossing, m/q is a lower convergent of z, possibly written
with a non-reduced denominator. H1 holds even without the square
restriction: use log(y)√y ≤ y−1 and then Legendre's theorem.
H2 tests the original strict inequality only at these convergents
in the smaller interval z√(q²−1) < m ≤ zq.

Source: https://oeis.org/A401168 (the quadratic threshold)
Parent reduction: @Ciphore, PR #103432.
-/

namespace OMA.R_oeis_a401168_R1_H2_R2

open Real

/-- Analytic test, valid for arbitrary denominators. -/
def H1 : Prop :=
  ∀ q m : ℕ, 9 ≤ q →
    let z := log (2+√3)/2
    2 + √3 < (((q:ℝ)+1)/(q-1))^m → (m:ℝ) ≤ z*q →
      z*√((q:ℝ)^2-1) < (m:ℝ) ∧ ∃ j : ℕ, (m:ℚ)/q = z.convergent j

/-- Only lower convergents admitting an odd square denominator in the
specified narrow band must be tested. The fraction may be unreduced. -/
def H2 : Prop :=
  ∀ b m : ℕ, 3 ≤ b → Odd b →
    let q := b^2
    let z := log (2+√3)/2
    (m:ℝ) ≤ z*q → z*√((q:ℝ)^2-1) < (m:ℝ) →
    (∃ j : ℕ, (m:ℚ)/q = z.convergent j) →
      (((q:ℝ)+1)/(q-1))^m ≤ 2 + √3

theorem power_test {y : ℝ} (hy : 1 ≤ y) :
    2 * y⁻¹ / (1 + (y⁻¹)^2) < 1/2 ↔ 2 + √3 < y := by
  have hy0 : 0 < y := by linarith
  have hs : (√3)^2 = (3:ℝ) := sq_sqrt (by norm_num)
  have hlo : 0 < y - (2-√3) := by nlinarith [sqrt_nonneg (3:ℝ)]
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  constructor
  · intro h
    field_simp at h
    by_contra! hle
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) hlo.le]
  · intro h
    field_simp
    nlinarith [mul_pos (sub_pos.mpr h) hlo]

theorem formula (n m : ℕ) (hn : 0 < n) :
    let q : ℕ := (2*n+1)^2
    let x := 2*(n:ℝ)*(n+1)/(2*(n:ℝ)*(n+1)+1)
    2*x^m / (1+x^(2*m)) < 1/2 ↔
      2 + √3 < (((q:ℝ)+1)/(q-1))^m := by
  let q : ℕ := (2*n+1)^2
  let x := 2*(n:ℝ)*(n+1)/(2*(n:ℝ)*(n+1)+1)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hq : 9 ≤ (q:ℝ) := by
    exact_mod_cast (show 9 ≤ q by unfold q; nlinarith)
  have hy : 1 ≤ ((q:ℝ)+1)/(q-1) := (one_le_div (by linarith)).mpr (by linarith)
  have hx : x = (((q:ℝ)+1)/(q-1))⁻¹ := by
    rw [inv_div]
    unfold x q
    push_cast
    field_simp
    ring
  change 2*x^m/(1+x^(2*m)) < 1/2 ↔ 2 + √3 < (((q:ℝ)+1)/(q-1))^m
  rw [mul_comm 2 m, pow_mul, hx, inv_pow]
  exact power_test (one_le_pow₀ hy)

theorem main : H1 → H2 → OMA.R_oeis_a401168_R1.H2 := by
  intro h₁ h₂ n hn m hm
  let b := 2*n+1
  let q := b^2
  let z := log (2+√3)/2
  have hb : 3 ≤ b := by unfold b; omega
  have hq : 9 ≤ q := by unfold q; nlinarith
  have ho : Odd b := ⟨n, rfl⟩
  have hc : 2 + √3 < (((q:ℝ)+1)/(q-1))^m := (formula n m hn).mp hm
  have he : log (2+√3) * (2*(n:ℝ)^2 + 2*n + 1/2) = z*q := by
    unfold q b z
    push_cast
    ring
  rw [he]
  by_contra! hf
  have hz : 0 ≤ z := div_nonneg (log_nonneg (by linarith [sqrt_nonneg (3:ℝ)])) (by norm_num)
  have hu : (m:ℝ) ≤ z*q :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ hf)).trans (Nat.floor_le (by positivity))
  obtain ⟨hl, hj⟩ := h₁ q m hq hc hu
  exact hc.not_ge (h₂ b m hb ho hu hl hj)

end OMA.R_oeis_a401168_R1_H2_R2

