import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R1_H2_R1
import Mathlib

/-!
# Quadratic twists over Q away from the two exceptional j-invariants

The c-invariants have weights four and six. Equality of j gives the
compatibility of their ratios. Taking the quotient of those ratios produces
the twist parameter over Q itself. Both models have the same short form
after this twist.
-/

open WeierstrassCurve

private theorem normalized (W : WeierstrassCurve ℚ) :
    W.toShortNF • W = ⟨0, 0, 0, -W.c₄/48, -W.c₆/864⟩ := by
  have hu : W.toShortNF.u = (1 : ℚˣ) := by
    change (1 : ℚˣ) * 1 = 1
    simp
  have h4 := (W.toShortNF • W).c₄_of_isShortNF
  have h6 := (W.toShortNF • W).c₆_of_isShortNF
  rw [variableChange_c₄, hu] at h4
  rw [variableChange_c₆, hu] at h6
  simp only [inv_one, Units.val_one, one_pow, one_mul] at h4 h6
  ext
  · exact a₁_of_isCharNeTwoNF _
  · exact a₂_of_isShortNF _
  · exact a₃_of_isCharNeTwoNF _
  · change _ = -W.c₄/48
    linarith only [h4]
  · change _ = -W.c₆/864
    linarith only [h6]

private theorem j_times_discriminant (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    W.j * W.Δ = W.c₄^3 := by
  have hd : W.Δ ≠ 0 := W.Δ'.ne_zero
  rw [j, Units.val_inv_eq_inv_val, coe_Δ']
  field_simp

private theorem c_six_ne_zero (W : WeierstrassCurve ℚ) [W.IsElliptic] (hj : W.j ≠ 1728) :
    W.c₆ ≠ 0 := by
  intro hz
  apply hj
  apply mul_right_cancel₀ (show W.Δ ≠ 0 from W.Δ'.ne_zero)
  rw [j_times_discriminant]
  have e := W.c_relation
  rw [hz] at e
  linear_combination -e

private theorem classify (A E : WeierstrassCurve ℚ) [A.IsElliptic] [E.IsElliptic]
    (hj : A.j=E.j) (h0 : E.j ≠ 0) (h1728 : E.j ≠ 1728) :
    ∃ (d : ℚ) (C : VariableChange ℚ), d ≠ 0 ∧
      C • E = (⟨0,d*A.b₂/4,0,d^2*A.b₄/2,d^3*A.b₆/4⟩ : WeierstrassCurve ℚ) := by
  have ha4 : A.c₄ ≠ 0 := fun h => h0 (hj ▸ A.j_eq_zero h)
  have he4 : E.c₄ ≠ 0 := fun h => h0 (E.j_eq_zero h)
  have ha6 := c_six_ne_zero A (hj ▸ h1728)
  have he6 := c_six_ne_zero E h1728
  have cross : A.c₄^3 * E.Δ = E.c₄^3 * A.Δ := by
    rw [← j_times_discriminant A, ← j_times_discriminant E, hj]
    ring
  have compat : A.c₄^3*E.c₆^2 = E.c₄^3*A.c₆^2 := by
    linear_combination A.c₄^3 * E.c_relation - E.c₄^3 * A.c_relation - 1728 * cross
  let d := E.c₆*A.c₄/(A.c₆*E.c₄)
  have hd : d ≠ 0 := div_ne_zero (mul_ne_zero he6 ha4) (mul_ne_zero ha6 he4)
  have h2 : d^2*A.c₄=E.c₄ := by
    unfold d
    field_simp [ha6,he4]
    linear_combination compat
  have h3 : d^3*A.c₆=E.c₆ := by
    apply mul_right_cancel₀ ha4
    calc
      _ = d*A.c₆*(d^2*A.c₄) := by ring
      _ = d*(A.c₆*E.c₄) := by rw [h2]; ring
      _ = E.c₆*A.c₄ := div_mul_cancel₀ _ (mul_ne_zero ha6 he4)
  let T : WeierstrassCurve ℚ := ⟨0,d*A.b₂/4,0,d^2*A.b₄/2,d^3*A.b₆/4⟩
  have ht4 : T.c₄ = E.c₄ := by
    rw [← h2]
    dsimp [T, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  have ht6 : T.c₆ = E.c₆ := by
    rw [← h3]
    dsimp [T, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    ring
  have forms : E.toShortNF • E = T.toShortNF • T := by rw [normalized E, normalized T, ht4, ht6]
  refine ⟨d,T.toShortNF⁻¹*E.toShortNF,hd,?_⟩
  change (T.toShortNF⁻¹*E.toShortNF) • E = T
  rw [mul_smul, forms, inv_smul_smul]

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R1_H2_R1.H2 := by
  exact classify
