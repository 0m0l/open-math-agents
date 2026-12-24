import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
import Mathlib

/-
Numerical form of the Adams vector field theorem in dimensions n >= 12, n % 4 = 0, n not 16.

Write n = 2^k * m with m odd, so k >= 2. The numerical bound needs far less than the full theorem of
Adams. It follows from one uniform bound and two single spheres.

Proved here:
* a family of r orthonormal tangent fields contains a family of every smaller size;
* the arithmetic: if n is not 12, 16 or 32 and r violates 3 r + 3 <= n or (r+1)^2 < 4 n, then
  2 k + 2 <= r; for n = 12 a violation gives 4 <= r and for n = 32 it gives 10 <= r.

Remaining hypotheses:
* H1: no four orthonormal tangent fields on the sphere S^11 (Steenrod and Whitehead 1951; primary
  operation Sq^4, because the binomial coefficient 12 over 4 is odd).
* H2: no ten orthonormal tangent fields on the sphere S^31 (Adams; this sphere needs real K-theory
  or a secondary operation).
* H3: no 2 k + 2 orthonormal tangent fields on the sphere of dimension 2^k m - 1 with m odd. This is
  the bound from complex K-theory of real projective spaces, where the reduced group of RP^(2k+2)
  is cyclic of order 2^(k+1).
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1

open scoped BigOperators

/-- The unit sphere of R^12 has no four orthonormal continuous tangent vector fields. -/
def H1 : Prop :=
  ¬ ∃ w : Fin 4 → (Fin 12 → ℝ) → (Fin 12 → ℝ),
    (∀ a, ContinuousOn (w a) {u | ∑ i, u i * u i = 1}) ∧
    (∀ a u, ∑ i, u i * u i = 1 → ∑ i, u i * w a u i = 0) ∧
    ∀ a b u, ∑ i, u i * u i = 1 → ∑ i, w a u i * w b u i = if a = b then 1 else 0

/-- The unit sphere of R^32 has no ten orthonormal continuous tangent vector fields. -/
def H2 : Prop :=
  ¬ ∃ w : Fin 10 → (Fin 32 → ℝ) → (Fin 32 → ℝ),
    (∀ a, ContinuousOn (w a) {u | ∑ i, u i * u i = 1}) ∧
    (∀ a u, ∑ i, u i * u i = 1 → ∑ i, u i * w a u i = 0) ∧
    ∀ a b u, ∑ i, u i * u i = 1 → ∑ i, w a u i * w b u i = if a = b then 1 else 0

/-- The unit sphere of R^n with n = 2^k m, m odd and k at least 2, has no 2 k + 2 orthonormal
continuous tangent vector fields. -/
def H3 : Prop :=
  ∀ k m : ℕ, 2 ≤ k → Odd m →
    ¬ ∃ w : Fin (2 * k + 2) → (Fin (2 ^ k * m) → ℝ) → (Fin (2 ^ k * m) → ℝ),
      (∀ a, ContinuousOn (w a) {u | ∑ i, u i * u i = 1}) ∧
      (∀ a u, ∑ i, u i * u i = 1 → ∑ i, u i * w a u i = 0) ∧
      ∀ a b u, ∑ i, u i * u i = 1 → ∑ i, w a u i * w b u i = if a = b then 1 else 0

/-- Part of an orthonormal family of tangent fields is an orthonormal family of tangent fields. -/
lemma fields_mono {n s r : ℕ} (h : s ≤ r)
    (hw : ∃ w : Fin r → (Fin n → ℝ) → (Fin n → ℝ),
      (∀ a, ContinuousOn (w a) {u | ∑ i, u i * u i = 1}) ∧
      (∀ a u, ∑ i, u i * u i = 1 → ∑ i, u i * w a u i = 0) ∧
      ∀ a b u, ∑ i, u i * u i = 1 → ∑ i, w a u i * w b u i = if a = b then 1 else 0) :
    ∃ w : Fin s → (Fin n → ℝ) → (Fin n → ℝ),
      (∀ a, ContinuousOn (w a) {u | ∑ i, u i * u i = 1}) ∧
      (∀ a u, ∑ i, u i * u i = 1 → ∑ i, u i * w a u i = 0) ∧
      ∀ a b u, ∑ i, u i * u i = 1 → ∑ i, w a u i * w b u i = if a = b then 1 else 0 := by
  obtain ⟨w, h1, h2, h3⟩ := hw
  refine ⟨fun a => w (Fin.castLE h a), fun a => h1 _, fun a => h2 _, fun a b u hu => ?_⟩
  rw [h3 _ _ u hu]
  simp only [Fin.castLE_inj]

/-- Two exponential bounds. -/
lemma pow_bounds {k : ℕ} (hk : 6 ≤ k) : 6 * k + 6 ≤ 2 ^ k ∧ (k + 1) ^ 2 < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    constructor
    · omega
    · nlinarith [ih.1, ih.2]

/-- Outside n = 12, 16, 32 a violation of the numerical bound gives at least 2 k + 2 fields. -/
lemma many_fields {k m r : ℕ} (hk : 2 ≤ k) (hm : Odd m) (h12 : 12 ≤ 2 ^ k * m)
    (n12 : 2 ^ k * m ≠ 12) (n16 : 2 ^ k * m ≠ 16) (n32 : 2 ^ k * m ≠ 32)
    (h : ¬ (3 * r + 3 ≤ 2 ^ k * m ∧ (r + 1) ^ 2 < 4 * (2 ^ k * m))) : 2 * k + 2 ≤ r := by
  by_contra hr
  apply h
  have hr1 : r + 1 ≤ 2 * k + 2 := by omega
  have hsq : (r + 1) ^ 2 ≤ (2 * k + 2) ^ 2 := Nat.pow_le_pow_left hr1 2
  obtain ⟨j, rfl⟩ := hm
  rcases Nat.lt_or_ge k 6 with hk6 | hk6
  · interval_cases k <;> norm_num at * <;> omega
  · obtain ⟨b1, b2⟩ := pow_bounds hk6
    have hn : 2 ^ k ≤ 2 ^ k * (2 * j + 1) := Nat.le_mul_of_pos_right _ (by omega)
    constructor
    · omega
    · nlinarith

theorem main : H1 → H2 → H3 →
    OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro h1 h2 h3 n hn h4 h16 r hr hw
  by_contra hbad
  by_cases e12 : n = 12
  · subst e12
    exact h1 (fields_mono (by by_contra hc; apply hbad; have : r ≤ 3 := by omega
                              interval_cases r <;> norm_num) hw)
  by_cases e32 : n = 32
  · subst e32
    exact h2 (fields_mono (by by_contra hc; apply hbad; have : r ≤ 9 := by omega
                              interval_cases r <;> norm_num) hw)
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := n) (by omega)
  have hk : 2 ≤ k := by
    by_contra hc
    obtain ⟨j, rfl⟩ := hm
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> omega
  exact h3 k m hk hm (fields_mono (many_fields hk hm hn e12 h16 e32 hbad) hw)

end OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
