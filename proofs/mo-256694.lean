import OMAStatements.S_mo_256694
import Mathlib
-- Credit: @pankajarm

namespace OMA.X256694

open MeasureTheory

theorem young (p u a0 a1 b0 b1 : ℝ) :
    -(2 * p * u * (a0 * b0 + a1 * b1)) ≤
      (1 / 2) * (p ^ 2 * (a0 ^ 2 + a1 ^ 2)) + 2 * (u ^ 2 * (b0 ^ 2 + b1 ^ 2)) := by
  nlinarith [sq_nonneg (p * a0 + 2 * u * b0), sq_nonneg (p * a1 + 2 * u * b1)]

theorem key (r : ℝ) (u φ : (Fin 2 → ℝ) → ℝ) (f : ℝ → ℝ)
    (gu gφ : (Fin 2 → ℝ) → Fin 2 → ℝ) (hr : 0 < r)
    (hu : ∀ x ∈ {x : Fin 2 → ℝ | (x 0) ^ 2 + (x 1) ^ 2 < (2 * r) ^ 2}, 0 ≤ u x)
    (hφ : ∀ x ∈ {x : Fin 2 → ℝ | (x 0) ^ 2 + (x 1) ^ 2 < r ^ 2}, φ x = 1)
    (i1 : IntegrableOn (fun x => φ x ^ 2 * ((gu x 0) ^ 2 + (gu x 1) ^ 2))
      {x : Fin 2 → ℝ | (x 0) ^ 2 + (x 1) ^ 2 < (2 * r) ^ 2})
    (i2 : IntegrableOn (fun x => 2 * φ x * u x * (gu x 0 * gφ x 0 + gu x 1 * gφ x 1))
      {x : Fin 2 → ℝ | (x 0) ^ 2 + (x 1) ^ 2 < (2 * r) ^ 2})
    (i4 : IntegrableOn (fun x => u x ^ 2 * ((gφ x 0) ^ 2 + (gφ x 1) ^ 2))
      {x : Fin 2 → ℝ | (x 0) ^ 2 + (x 1) ^ 2 < (2 * r) ^ 2})
    (i5 : IntegrableOn (fun x => |f (u x)| * u x * φ x ^ 2)
      {x : Fin 2 → ℝ | (x 0) ^ 2 + (x 1) ^ 2 < (2 * r) ^ 2})
    (i3 : IntegrableOn (fun x => -(f (u x) * u x * φ x ^ 2))
      {x : Fin 2 → ℝ | (x 0) ^ 2 + (x 1) ^ 2 < (2 * r) ^ 2})
    (hE : (∫ x in {x : Fin 2 → ℝ | (x 0) ^ 2 + (x 1) ^ 2 < (2 * r) ^ 2},
          φ x ^ 2 * ((gu x 0) ^ 2 + (gu x 1) ^ 2)) +
        (∫ x in {x : Fin 2 → ℝ | (x 0) ^ 2 + (x 1) ^ 2 < (2 * r) ^ 2},
          2 * φ x * u x * (gu x 0 * gφ x 0 + gu x 1 * gφ x 1)) =
        ∫ x in {x : Fin 2 → ℝ | (x 0) ^ 2 + (x 1) ^ 2 < (2 * r) ^ 2},
          -(f (u x) * u x * φ x ^ 2)) :
    ∫ x in {x : Fin 2 → ℝ | (x 0) ^ 2 + (x 1) ^ 2 < r ^ 2}, ((gu x 0) ^ 2 + (gu x 1) ^ 2) ≤
      4 * (∫ x in {x : Fin 2 → ℝ | (x 0) ^ 2 + (x 1) ^ 2 < (2 * r) ^ 2},
          u x ^ 2 * ((gφ x 0) ^ 2 + (gφ x 1) ^ 2)) +
      2 * (∫ x in {x : Fin 2 → ℝ | (x 0) ^ 2 + (x 1) ^ 2 < (2 * r) ^ 2},
          |f (u x)| * u x * φ x ^ 2) := by
  set S2 : Set (Fin 2 → ℝ) := {x : Fin 2 → ℝ | (x 0) ^ 2 + (x 1) ^ 2 < (2 * r) ^ 2} with hS2
  set S1 : Set (Fin 2 → ℝ) := {x : Fin 2 → ℝ | (x 0) ^ 2 + (x 1) ^ 2 < r ^ 2} with hS1
  have hm2 : MeasurableSet S2 := by
    rw [hS2]
    exact measurableSet_lt (by fun_prop) measurable_const
  have hm1 : MeasurableSet S1 := by
    rw [hS1]
    exact measurableSet_lt (by fun_prop) measurable_const
  have hsub : S1 ⊆ S2 := by
    intro x hx
    simp only [hS1, hS2, Set.mem_setOf_eq] at hx ⊢
    nlinarith
  -- Young
  have hY : -(∫ x in S2, 2 * φ x * u x * (gu x 0 * gφ x 0 + gu x 1 * gφ x 1)) ≤
      (1 / 2) * (∫ x in S2, φ x ^ 2 * ((gu x 0) ^ 2 + (gu x 1) ^ 2)) +
        2 * (∫ x in S2, u x ^ 2 * ((gφ x 0) ^ 2 + (gφ x 1) ^ 2)) := by
    rw [← integral_neg, ← integral_const_mul, ← integral_const_mul, ← integral_add
      (i1.const_mul _) (i4.const_mul _)]
    apply integral_mono i2.neg ((i1.const_mul _).add (i4.const_mul _))
    intro x
    exact young _ _ _ _ _ _
  have hF : (∫ x in S2, -(f (u x) * u x * φ x ^ 2)) ≤ ∫ x in S2, |f (u x)| * u x * φ x ^ 2 := by
    apply setIntegral_mono_on i3 i5 hm2
    intro x hx
    have h0 := hu x hx
    have ha : -(f (u x)) ≤ |f (u x)| := neg_le_abs _
    have hp : 0 ≤ u x * φ x ^ 2 := mul_nonneg h0 (sq_nonneg _)
    nlinarith
  have hL : (∫ x in S1, ((gu x 0) ^ 2 + (gu x 1) ^ 2)) =
      ∫ x in S1, φ x ^ 2 * ((gu x 0) ^ 2 + (gu x 1) ^ 2) := by
    apply setIntegral_congr_fun hm1
    intro x hx
    simp [hφ x hx]
  have hM : (∫ x in S1, φ x ^ 2 * ((gu x 0) ^ 2 + (gu x 1) ^ 2)) ≤
      ∫ x in S2, φ x ^ 2 * ((gu x 0) ^ 2 + (gu x 1) ^ 2) := by
    apply setIntegral_mono_set i1
    · exact Filter.Eventually.of_forall (fun x => by positivity)
    · exact Filter.Eventually.of_forall hsub
  linarith

end OMA.X256694

theorem OMA.solution : type_of% @OMA.S_mo_256694.main := by
  intro r u φ f gu gφ hr
  exact OMA.X256694.key r u φ f gu gφ hr
