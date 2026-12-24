import OMAStatements.S_mo_432505
import Mathlib

-- Problem: mo-432505
-- Upstream: https://mathoverflow.net/questions/432505
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Polynomial

namespace OMA.P_mo_432505
open OMA.S_mo_432505

theorem comp_invol (p : ℂ[X]) : (p.comp (1 - X)).comp (1 - X) = p := by
  rw [Polynomial.comp_assoc]
  simp

theorem branch_comp (r s : Fin 6 → ℂ) (h : ∀ i, s i = 1 - r i) :
    (branchPolynomial r).comp (1 - X) = branchPolynomial s := by
  simp only [branchPolynomial, Fin.prod_univ_six, h, mul_comp, sub_comp, X_comp, C_comp,
    one_comp, C_sub, C_1]
  ring

/-- Substituting one minus x on the coordinate rings. -/
noncomputable def ringIso (r s : Fin 6 → ℂ) (h : ∀ i, s i = 1 - r i) :
    CurveRing r ≃+* CurveRing s where
  toFun z := ⟨z.re.comp (1 - X), z.im.comp (1 - X)⟩
  invFun z := ⟨z.re.comp (1 - X), z.im.comp (1 - X)⟩
  left_inv z := by ext1 <;> simp only [comp_invol]
  right_inv z := by ext1 <;> simp only [comp_invol]
  map_mul' z w := by
    ext1 <;> simp [← branch_comp r s h]
  map_add' z w := by ext1 <;> simp

theorem ringIso_algebraMap (r s : Fin 6 → ℂ) (h : ∀ i, s i = 1 - r i) (c : ℂ) :
    ringIso r s h (algebraMap ℂ (CurveRing r) c) = algebraMap ℂ (CurveRing s) c := by
  have e : ∀ t : Fin 6 → ℂ, algebraMap ℂ (CurveRing t) c = ⟨C c, 0⟩ := fun t => rfl
  rw [e, e]
  ext1 <;> simp [ringIso]

theorem fieldIso (r s : Fin 6 → ℂ) (h : ∀ i, s i = 1 - r i) :
    Nonempty (CurveField r ≃ₐ[ℂ] CurveField s) := by
  refine ⟨AlgEquiv.ofRingEquiv
    (f := IsFractionRing.ringEquivOfRingEquiv (K := CurveField r) (L := CurveField s)
      (ringIso r s h)) ?_⟩
  intro c
  change IsFractionRing.ringEquivOfRingEquiv (ringIso r s h)
    (algebraMap (CurveRing r) (CurveField r) (algebraMap ℂ (CurveRing r) c)) =
    algebraMap (CurveRing s) (CurveField s) (algebraMap ℂ (CurveRing s) c)
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap, ringIso_algebraMap]

end OMA.P_mo_432505

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_432505.main) := by
  intro H
  have hr : ∀ i : Fin 6, ((i : ℕ) : ℂ) + 2 ≠ 0 := fun i hi => by
    have h2 : (i : ℕ) + 2 = 0 := by exact_mod_cast hi
    omega
  have h := @H 6 6 (by norm_num) (by norm_num) (fun i => ((i : ℕ) : ℂ) + 2)
    (fun i => 1 - (((i : ℕ) : ℂ) + 2))
    (fun i j hij => by
      have : ((i : ℕ) : ℂ) = ((j : ℕ) : ℂ) := by linear_combination hij
      exact Fin.ext (by exact_mod_cast this))
    (fun i j hij => by
      have : ((i : ℕ) : ℂ) = ((j : ℕ) : ℂ) := by linear_combination -hij
      exact Fin.ext (by exact_mod_cast this))
    hr
    (fun i hi => by
      have : ((i : ℕ) : ℂ) + 2 = 1 := hi
      have h2 : (i : ℕ) + 2 = 1 := by exact_mod_cast this
      omega)
    (fun i hi => by
      have : ((i : ℕ) : ℂ) + 2 = 1 := by linear_combination -hi
      have h2 : (i : ℕ) + 2 = 1 := by exact_mod_cast this
      omega)
    (fun i hi => hr i (by linear_combination -hi))
    (OMA.P_mo_432505.fieldIso _ _ fun i => rfl)
  have h0 : (((0 : Fin 6) : ℕ) : ℂ) + 2 ∈ Set.range fun i : Fin 6 => ((i : ℕ) : ℂ) + 2 := ⟨0, rfl⟩
  rw [h] at h0
  obtain ⟨j, hj⟩ := h0
  have h1 : ((j : ℕ) : ℂ) + 3 = 0 := by
    simp only [Fin.val_zero, Nat.cast_zero] at hj
    linear_combination -hj
  have h2 : (j : ℕ) + 3 = 0 := by exact_mod_cast h1
  omega
