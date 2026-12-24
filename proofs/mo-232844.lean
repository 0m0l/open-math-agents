import OMAStatements.S_mo_232844
import Mathlib

-- Rads (@xddddddp), adapted from the disproof by @alireza-karimi and @green1052.
-- The characteristic-11 example appears in Adj, Ahmadi and Menezes, section 5.2.2.

namespace OMA.S_mo_232844
open Polynomial WeierstrassCurve
variable {F : Type*} [Field F]

theorem veluPreservesJ_iff_variableChange [IsAlgClosed F] {E : WeierstrassCurve F}
    [E.IsElliptic] {ℓ : ℕ} (H : CyclicKernel E ℓ) :
    VeluPreservesJ H ↔ ∃ C : VariableChange F, C • veluQuotient H = E := by
  unfold VeluPreservesJ
  generalize veluQuotient H = Q
  constructor
  · rintro ⟨_, hj⟩
    exact exists_variableChange_of_j_eq _ _ hj
  · rintro ⟨C, rfl⟩
    have hΔ := (C • Q).isUnit_Δ.ne_zero
    rw [variableChange_Δ] at hΔ
    letI : Q.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hΔ)⟩
    exact ⟨inferInstance, (variableChange_j Q C).symm⟩

theorem primeDegreeEndomorphism_iff_veluPreservesJ [IsAlgClosed F]
    (E : WeierstrassCurve F) [E.IsElliptic] (ℓ : ℕ) :
    HasPrimeDegreeEndomorphism E ℓ ↔ ∃ H : CyclicKernel E ℓ, VeluPreservesJ H :=
  exists_congr (fun H => (veluPreservesJ_iff_variableChange H).symm)

private abbrev model (K : Type*) [Field K] : WeierstrassCurve K := ⟨0, 0, 0, 0, 1⟩

private theorem supersingular_model : Supersingular 11 (model F) := by
  have h : ((expand F 3) ((4 * X + 4 : Polynomial F) ^ 5)).coeff 10 = 0 := by
    simp only [coeff_expand (by decide : 0 < 3), show ¬ 3 ∣ 10 from by decide, ↓reduceIte]
  simpa [Supersingular, model, b₂, b₄, b₆, expand_X, map_ofNat] using h

private theorem kernel_point {E : WeierstrassCurve F} (H : CyclicKernel E 2) :
    ∃ P ∈ H.points, -P = P ∧ H.points = {P} := by
  classical
  have hcard : H.points.card = 1 := by
    rw [CyclicKernel.points, Finset.card_erase_of_mem (by simp [H.subgroup.zero_mem]),
      ← Set.ncard_eq_toFinset_card _ H.finite, ← Nat.card_coe_set_eq]
    change Nat.card H.subgroup - 1 = 1
    rw [H.card]
  obtain ⟨P, hP⟩ := Finset.card_eq_one.mp hcard
  have hm : P ∈ H.points := hP ▸ Finset.mem_singleton_self _
  have hs : P ∈ H.subgroup := H.finite.mem_toFinset.mp (Finset.mem_of_mem_erase hm)
  have ht := card_nsmul_eq_zero' (x := (⟨P, hs⟩ : H.subgroup))
  rw [H.card, two_nsmul] at ht
  exact ⟨P, hm, congrArg Subtype.val (neg_eq_iff_add_eq_zero.mpr ht), hP⟩

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩
private theorem cast_ne [CharP F 11] (n : ℕ) (h : ¬11 ∣ n) : (n : F) ≠ 0 :=
  (CharP.cast_eq_zero_iff F 11 n).not.mpr h

private instance [CharP F 11] : (model F).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  norm_num [model, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]
  exact cast_ne 432 (by decide)

private theorem changes_j [CharP F 11] (H : CyclicKernel (model F) 2) : ¬ VeluPreservesJ H := by
  classical
  obtain ⟨P, hm, hneg, hP⟩ := kernel_point H
  cases P with
  | zero => exact (Finset.notMem_erase _ _ hm).elim
  | some x y h =>
    rw [Affine.Point.neg_some, Affine.Point.some.injEq] at hneg
    have hY : -y = y := by simpa [Affine.negY, model] using hneg.2
    have hy : y = 0 := (mul_eq_zero.mp (show (2 : F) * y = 0 by
      linear_combination -hY)).resolve_left (cast_ne 2 (by decide))
    have hx : x ≠ 0 := by
      intro hx
      simpa [model, hx, hy] using (Affine.equation_iff x y).mp h.1
    have hc : (veluQuotient H).c₄ = 720 * x ^ 2 := by
      simp [veluQuotient, hP, pointCoordinates, c₄, b₂, b₄, model]
      ring
    rintro ⟨_, hj⟩
    have hz := (j_eq_zero_iff (W := veluQuotient H)).mp
      (hj.trans (j_eq_zero (W := model F) (by simp [c₄, b₂, b₄])))
    exact (mul_ne_zero (cast_ne 720 (by decide)) (pow_ne_zero 2 hx)) (hc.symm.trans hz)

private abbrev K := GaloisField 11 2

theorem no_degree_two_endomorphism : ¬ HasPrimeDegreeEndomorphism (geometricCurve (model K)) 2 := by
  have he : geometricCurve (model K) = model (AlgebraicClosure K) := by
    ext <;> simp [geometricCurve, WeierstrassCurve.map]
  rw [he, primeDegreeEndomorphism_iff_veluPreservesJ]
  rintro ⟨H, h⟩
  exact changes_j H h
end OMA.S_mo_232844

open OMA.S_mo_232844 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_232844.main) := by
  intro h
  exact no_degree_two_endomorphism (h 11 2 (by decide) (by decide) (model K) supersingular_model).1
