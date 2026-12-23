import OMAStatements.S_mo_410423
import Mathlib

namespace OMA.P_mo_410423

open OMA.S_mo_410423
open scoped Matrix.Norms.Frobenius

variable {n : ℕ}

/-- Real coordinates of a complex matrix. -/
noncomputable def coordL (n : ℕ) : Square n →ₗ[ℝ] Coordinates n where
  toFun M := WithLp.toLp 2 (fun p => if p.1 then (M p.2.1 p.2.2).re else (M p.2.1 p.2.2).im)
  map_add' M N := by
    ext p
    simp only [PiLp.add_apply, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c M := by
    ext p
    simp only [PiLp.smul_apply, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp

lemma frob_sq (M : Square n) : ‖M‖ ^ 2 = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two]

lemma coordL_norm (M : Square n) : ‖coordL n M‖ ^ 2 = ‖M‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, frob_sq, Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [coordL, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, if_true,
    Bool.false_eq_true, if_false]
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The commutator with `B`. -/
noncomputable def commL (B : Square n) : Square n →ₗ[ℝ] Square n :=
  LinearMap.mulRight ℝ B - LinearMap.mulLeft ℝ B

lemma commL_apply (B X : Square n) : commL B X = X * B - B * X := rfl

/-- Coordinates of a Hermitian matrix. -/
noncomputable def hermEquiv (n : ℕ) : HermitianSpace n ≃ₗ[ℝ] (Fin n × Fin n → ℝ) where
  toFun X := fun p => if p.1 ≤ p.2 then ((X : Square n) p.1 p.2).re
    else ((X : Square n) p.2 p.1).im
  map_add' X Y := by
    funext p
    simp only [Submodule.coe_add, Matrix.add_apply, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c X := by
    funext p
    simp only [Submodule.coe_smul, Matrix.smul_apply, RingHom.id_apply, Pi.smul_apply,
      smul_eq_mul]
    split_ifs <;> simp
  invFun r := ⟨Matrix.of fun i j => if i = j then ((r (i, i) : ℝ) : ℂ)
      else if i < j then ⟨r (i, j), r (j, i)⟩ else ⟨r (j, i), -r (i, j)⟩, by
    change _ ∈ selfAdjoint (Square n)
    rw [selfAdjoint.mem_iff]
    ext i j
    simp only [Matrix.star_apply, Matrix.of_apply]
    rcases lt_trichotomy i j with h | h | h
    · simp only [h.ne, h.ne', not_lt.mpr h.le, if_false, h, if_true]
      apply Complex.ext <;> simp
    · subst h; simp
    · simp only [h.ne, h.ne', not_lt.mpr h.le, if_false, h, if_true]
      apply Complex.ext <;> simp⟩
  left_inv X := by
    have hX : ∀ i j, (X : Square n) j i = star ((X : Square n) i j) := by
      intro i j
      have h : (X : Square n) ∈ selfAdjoint (Square n) := X.2
      rw [selfAdjoint.mem_iff] at h
      have := congrFun (congrFun h j) i
      simp only [Matrix.star_apply] at this
      exact this.symm
    apply Subtype.ext
    ext i j
    simp only [Matrix.of_apply]
    rcases lt_trichotomy i j with h | h | h
    · have h' : ¬ j ≤ i := not_le.mpr h
      simp only [h.ne, h.le, h, if_true, if_false, h']
    · subst h
      simp only [if_true, le_refl]
      have h1 := hX i i
      apply Complex.ext
      · simp
      · have := congrArg Complex.im h1
        simp at this ⊢
        linarith
    · simp only [h.ne', not_lt.mpr h.le, if_false, h.le, if_true, not_le.mpr h]
      have h1 := hX j i
      apply Complex.ext
      · have := congrArg Complex.re h1
        simp at this ⊢
        linarith
      · have := congrArg Complex.im h1
        simp at this ⊢
        linarith
  right_inv r := by
    funext p
    obtain ⟨i, j⟩ := p
    simp only [Matrix.of_apply]
    rcases lt_trichotomy i j with h | h | h
    · simp [h.ne, h.le, h]
    · subst h; simp
    · simp [h.ne, h.ne', not_le.mpr h, not_lt.mpr h.le, h]

end OMA.P_mo_410423

open OMA.P_mo_410423 in
open scoped Matrix.Norms.Frobenius in
theorem OMA.solution : type_of% @OMA.S_mo_410423.main := by
  intro n A B α β hα hβ
  refine ⟨?_, ?_⟩
  · rw [(hermEquiv n).finrank_eq]
    simp [sq]
  · set S := selfAdjoint.submodule ℝ (OMA.S_mo_410423.Square n)
    let L : OMA.S_mo_410423.HermitianSpace n →ₗ[ℝ] OMA.S_mo_410423.Residual n :=
      (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ
        LinearMap.prod (Real.sqrt α • (coordL n ∘ₗ S.subtype))
          (Real.sqrt β • (coordL n ∘ₗ commL (B : OMA.S_mo_410423.Square n) ∘ₗ S.subtype))
    refine ⟨L, WithLp.toLp 2 (Real.sqrt α • coordL n (A : OMA.S_mo_410423.Square n), 0),
      fun X => ?_⟩
    rw [WithLp.prod_norm_sq_eq_of_L2]
    have h1 : (L X - WithLp.toLp 2 (Real.sqrt α • coordL n (A : OMA.S_mo_410423.Square n),
        0)).fst = Real.sqrt α • coordL n ((X : OMA.S_mo_410423.Square n) - A) := by
      simp [L, map_sub, smul_sub]
    have h2 : (L X - WithLp.toLp 2 (Real.sqrt α • coordL n (A : OMA.S_mo_410423.Square n),
        0)).snd = Real.sqrt β • coordL n ((X : OMA.S_mo_410423.Square n) * B - B * X) := by
      simp [L, commL_apply]
    rw [h1, h2, norm_smul, norm_smul, mul_pow, mul_pow, coordL_norm, coordL_norm,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt hα.le,
      Real.sq_sqrt hβ.le]
