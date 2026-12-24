import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Separated variables: rational-to-real upgrade and the real induction

Sub-reduction of `Bugeaud32.adamczewski_faverjon.R1.H2.R2.H3.R1.H3`.
1. `H1` (constant-field upgrade): a rational combination `G` of bounded natural power
   series that satisfies no nonzero rational polynomial relation with `z` on `(-1, 1)`
   satisfies no nonzero real polynomial relation either. Proof idea: split the real
   coefficients along a rational basis and compare Taylor coefficients, which are
   rational for each piece.
2. `H2` (separated variables over the reals): for arbitrary functions `G i`, each
   satisfying no nonzero real polynomial relation with `z` on `(-1, 1)`, the functions
   `G i (z i)` in separate variables satisfy no nonzero real polynomial relation on the
   polydisc. Proof idea: induction on the index type, freezing all but one variable.

`main` maps the rational relation to the reals, applies `H1` coordinatewise and `H2`,
and pulls back along the injective coefficient map.
-/

namespace OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H3_R1_H3_R1

open scoped BigOperators

/-- Rational-to-real upgrade of transcendence over the rational function field. -/
def H1 : Prop :=
  ∀ (m B : ℕ) (c : Fin m → ℕ → ℕ) (w : Fin m → ℚ),
    (∀ t l, c t l ≤ B) →
    (∀ R : MvPolynomial (Fin 2) ℚ,
      (∀ z : ℝ, |z| < 1 →
        MvPolynomial.aeval ![z, ∑ t : Fin m, (w t : ℝ) * ∑' l : ℕ, (c t l : ℝ) * z ^ l] R = 0) →
      R = 0) →
    ∀ R : MvPolynomial (Fin 2) ℝ,
      (∀ z : ℝ, |z| < 1 →
        MvPolynomial.eval ![z, ∑ t : Fin m, (w t : ℝ) * ∑' l : ℕ, (c t l : ℝ) * z ^ l] R = 0) →
      R = 0

/-- Separated variables over the reals, for arbitrary functions. -/
def H2 : Prop :=
  ∀ (ι : Type) [Fintype ι] (G : ι → ℝ → ℝ),
    (∀ i, ∀ R : MvPolynomial (Fin 2) ℝ,
      (∀ z : ℝ, |z| < 1 → MvPolynomial.eval ![z, G i z] R = 0) → R = 0) →
    ∀ R : MvPolynomial (ι ⊕ ι) ℝ,
      (∀ z : ι → ℝ, (∀ i, |z i| < 1) →
        MvPolynomial.eval (Sum.elim z (fun i => G i (z i))) R = 0) →
      R = 0

theorem main : H1 → H2 → OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H3_R1.H3 := by
  intro h1 h2 ι _ n B' c w hbd hft R hR
  let G : ι → ℝ → ℝ := fun i z =>
    ∑ t : Fin (n i), (w i t : ℝ) * ∑' l : ℕ, (c i t l : ℝ) * z ^ l
  have hreal : ∀ i, ∀ S : MvPolynomial (Fin 2) ℝ,
      (∀ z : ℝ, |z| < 1 → MvPolynomial.eval ![z, G i z] S = 0) → S = 0 :=
    fun i => h1 (n i) (B' i) (c i) (w i) (hbd i) (hft i)
  have hmap : MvPolynomial.map (algebraMap ℚ ℝ) R = 0 := by
    apply h2 ι G hreal
    intro z hz
    rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
    exact hR z hz
  apply MvPolynomial.map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective
  rw [hmap, map_zero]

end OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H3_R1_H3_R1
