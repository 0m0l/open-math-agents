import OMAStatements.S_mo_463585
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Data.ZMod.Basic

open OMA.S_mo_463585 MeasureTheory

namespace OMA.P_mo_463585

lemma trans_apply {G : Type*} [Group G] (g y : G) (β : G →₀ ℂ) :
    rightTransFinsupp g β y = β (y * g) := by
  simp [rightTransFinsupp, Finsupp.equivMapDomain_apply, Equiv.mulRight_symm_apply]

lemma conv_sum {G : Type*} [Group G] (α β : G →₀ ℂ) :
    convFinsupp β α = ∑ x ∈ α.support, α x • rightTransFinsupp x⁻¹ β := by
  classical
  unfold convFinsupp Finsupp.sum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  unfold rightTransFinsupp
  rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.mapDomain, Finsupp.sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finsupp.smul_single]
  simp [smul_eq_mul, mul_comm (α x) (β u)]

lemma conv_reflect_sum {G : Type*} [Group G] (α β : G →₀ ℂ) :
    convFinsupp β (reflectFinsupp α) = ∑ x ∈ α.support, α x • rightTransFinsupp x β := by
  classical
  rw [conv_sum]
  change (reflectFinsupp α).sum (fun x a => a • rightTransFinsupp x⁻¹ β) = _
  rw [reflectFinsupp, Finsupp.sum_equivMapDomain]
  simp only [Equiv.inv_apply, inv_inv, Finsupp.sum]

lemma eval_sum {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (S : (G →₀ ℂ) →ₗ[ℂ] V) (t : V →ₗ[ℂ] ℂ) (α : G →₀ ℂ) (f : G → G →₀ ℂ) :
    t (S (∑ x ∈ α.support, α x • f x)) = ∑ x ∈ α.support, α x * t (S (f x)) := by
  simp only [map_sum, map_smul, smul_eq_mul]

noncomputable def regular (G : Type) [Group G] : G →* ((G →₀ ℂ) →ₗ[ℂ] (G →₀ ℂ)) where
  toFun g := (Finsupp.domLCongr (R := ℂ) (M := ℂ) (Equiv.mulRight g⁻¹)).toLinearMap
  map_one' := by
    apply LinearMap.ext
    intro β
    apply Finsupp.ext
    intro y
    change rightTransFinsupp 1 β y = β y
    rw [trans_apply, mul_one]
  map_mul' g h := by
    apply LinearMap.ext
    intro β
    apply Finsupp.ext
    intro y
    change rightTransFinsupp (g * h) β y = rightTransFinsupp g (rightTransFinsupp h β) y
    simp only [trans_apply, mul_assoc]

abbrev C3 := Multiplicative (ZMod 3)

lemma separating :
    ∃ z w : C3, ∃ α β : C3 →₀ ℂ,
      (∑ x ∈ α.support, α x * rightTransFinsupp x β z) ≠ convFinsupp β α z := by
  classical
  let w : C3 := Multiplicative.ofAdd (1 : ZMod 3)
  have h : w⁻¹ ≠ w := by
    change (-(1 : ZMod 3)) ≠ 1
    decide +kernel
  refine ⟨w, w, Finsupp.single w 1, Finsupp.single 1 1, ?_⟩
  have hconv : convFinsupp (Finsupp.single 1 1) (Finsupp.single w 1) = Finsupp.single w 1 := by
    simp [convFinsupp, Finsupp.sum_single_index]
  rw [hconv, Finsupp.support_single _ one_ne_zero, Finset.sum_singleton, Finsupp.single_eq_same,
    one_mul, rightTransFinsupp, Finsupp.equivMapDomain_single]
  change Finsupp.single (1 * w⁻¹) (1 : ℂ) w ≠ 1
  rw [one_mul, Finsupp.single_eq_of_ne h.symm]
  exact zero_ne_one

end OMA.P_mo_463585

open OMA.P_mo_463585

theorem OMA.solution : type_of% @OMA.S_mo_463585.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro G _ g h η
    constructor <;> funext y <;> simp [rightTrans, mul_assoc]
  · intro G V _ _ _ π g h t
    constructor <;> apply LinearMap.ext <;> intro v <;>
      simp [contragredient, mul_inv_rev]
  · intro G _ _ _ _ μ _ _ α β y
    have shift (f : G → ℂ) : (∫ x, f (y * x⁻¹) ∂μ) = ∫ x, f x ∂μ :=
      (integral_inv_eq_self (fun x => f (y * x)) μ).trans
        (integral_mul_left_eq_self (μ := μ) f y)
    have first : (∫ x, α x * rightTrans x⁻¹ β y ∂μ) = conv μ β α y := by
      unfold conv
      calc
        _ = ∫ x, β (y * x⁻¹) * α ((y * x⁻¹)⁻¹ * y) ∂μ := by
          congr 1
          funext x
          simp [rightTrans, mul_inv_rev, mul_assoc, mul_comm]
        _ = _ := shift (fun u => β u * α (u⁻¹ * y))
    refine ⟨first, ?_⟩
    calc
      _ = ∫ x, reflect α x * rightTrans x⁻¹ β y ∂μ := by
        simpa [reflect] using
          (integral_inv_eq_self (fun x => α x * rightTrans x β y) μ).symm
      _ = conv μ β (reflect α) y := by
        unfold conv
        calc
          _ = ∫ x, β (y * x⁻¹) * reflect α ((y * x⁻¹)⁻¹ * y) ∂μ := by
            congr 1
            funext x
            simp [rightTrans, mul_inv_rev, mul_assoc, mul_comm]
          _ = _ := shift (fun u => β u * reflect α (u⁻¹ * y))
  · intro G V _ _ _ _ μ π S t α β equivariant
    simp [contragredient, equivariant]
  · intro G V _ _ _ π S t α β equivariant
    constructor
    · rw [conv_sum, eval_sum]
      simp only [contragredient, LinearMap.comp_apply, equivariant]
    · rw [conv_reflect_sum, eval_sum]
      simp only [equivariant]
  · obtain ⟨z, _, α, β, h⟩ := separating
    refine ⟨C3, inferInstance, C3 →₀ ℂ, inferInstance, inferInstance, regular C3,
      LinearMap.id, Finsupp.lapply z, α, β, fun _ _ => rfl, ?_⟩
    exact h
