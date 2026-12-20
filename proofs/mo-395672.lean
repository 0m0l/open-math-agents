import OMAStatements.S_mo_395672
import Mathlib

-- Problem: mo-395672
-- Upstream: https://mathoverflow.net/questions/395672
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_395672

open Matrix

variable {K : Type} [Field K]

def wedge (x y : Fin 2 → K) := x 0 * y 1 - x 1 * y 0

lemma singular (A : Matrix (Fin 2) (Fin 2) K) (h : A.det = 0)
    (x y : Fin 2 → K) : wedge (A.mulVec x) (A.mulVec y) = 0 := by
  rw [mulVec_fin_two, mulVec_fin_two]
  simp [wedge]
  rw [det_fin_two] at h
  linear_combination (x 0 * y 1 - x 1 * y 0) * h

lemma aligned {x y : Fin 2 → K} (hx : x ≠ 0) (h : wedge x y = 0) :
    y ∈ Submodule.span K {x} := by
  apply Submodule.mem_span_singleton.mpr
  unfold wedge at h
  by_cases e : x 0 = 0
  · have f : x 1 ≠ 0 := by
      intro he
      apply hx
      funext i
      fin_cases i <;> assumption
    refine ⟨y 1 / x 1, ?_⟩
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    fin_cases i
    · simp [e, f] at h
      simp [e, h]
    · exact div_mul_cancel₀ _ f
  · refine ⟨y 0 / x 0, ?_⟩
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    fin_cases i
    · exact div_mul_cancel₀ _ e
    · change y 0 / x 0 * x 1 = y 1
      field_simp
      linear_combination -h

lemma line {Γ : Type*} [Group Γ] (ρ : Γ →* GeneralLinearGroup (Fin 2) K)
    (hd : ∀ g, (1 - (ρ g).val).det = 0) :
    ∃ L : Submodule K (Fin 2 → K), Module.finrank K L = 1 ∧
      ∀ g, ∀ v ∈ L, (ρ g).val.mulVec v ∈ L := by
  by_cases trivialAction : ∀ g : Γ, ∀ x : Fin 2 → K, (ρ g).val.mulVec x = x
  · refine ⟨Submodule.span K {fun _ => 1}, finrank_span_singleton ?_, ?_⟩
    · intro h
      exact one_ne_zero (congrFun h 0)
    · intro g v hv
      rwa [trivialAction]
  push Not at trivialAction
  obtain ⟨g, x, hx⟩ := trivialAction
  obtain ⟨v, hv, he⟩ := exists_mulVec_eq_zero_iff.mpr (hd g)
  rw [sub_mulVec, one_mulVec, sub_eq_zero] at he
  let w := x - (ρ g).val.mulVec x
  have hw : w ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  let L := Submodule.span K {w}
  have disp (b : Γ) : v - (ρ b).val.mulVec v ∈ L := by
    have d : ((ρ g).val - (ρ b).val).det = 0 := by
      have eq : (1 - (ρ (b * g⁻¹)).val) * (ρ g).val = (ρ g).val - (ρ b).val := by
        rw [sub_mul, one_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel_right]
      rw [← eq, det_mul, hd, zero_mul]
    have h₁ := singular _ (hd b) x v
    have h₂ := singular _ d x v
    rw [sub_mulVec, sub_mulVec, one_mulVec, one_mulVec] at h₁
    rw [sub_mulVec, sub_mulVec, ← he] at h₂
    apply aligned hw
    simp only [wedge, w, Pi.sub_apply] at *
    linear_combination h₁ - h₂
  by_cases fixed : ∀ b : Γ, (ρ b).val.mulVec v = v
  · refine ⟨Submodule.span K {v}, finrank_span_singleton hv, ?_⟩
    intro b u hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rwa [mulVec_smul, fixed]
  push Not at fixed
  obtain ⟨b, hb⟩ := fixed
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (disp b)
  have cn : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact hb (sub_eq_zero.mp hc.symm).symm
  refine ⟨L, finrank_span_singleton hw, ?_⟩
  intro a u hu
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hu
  rw [mulVec_smul]
  apply L.smul_mem
  have m := L.sub_mem (disp (a * b)) (disp a)
  rw [sub_sub_sub_cancel_left, map_mul, Units.val_mul, ← mulVec_mulVec,
    ← mulVec_sub, ← hc, mulVec_smul] at m
  simpa only [inv_smul_smul₀ cn] using L.smul_mem c⁻¹ m

end OMA.Aux_mo_395672

theorem OMA.solution : type_of% @OMA.S_mo_395672.main := by
  intro p hp Γ inst ρ Frob a S tr dt cheb dvd
  suffices hd : ∀ g, (1 - (ρ g).val).det = 0 from
    ⟨hd, OMA.Aux_mo_395672.line ρ hd⟩
  intro g
  obtain ⟨l, hl, pl, h, hh⟩ := cheb g (S.sup id + 1)
  have nl : l ∉ S := fun e => Nat.not_succ_le_self _ (hl.trans (Finset.le_sup (f := id) e))
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (dvd l pl nl)
  push_cast at hz
  have hf : (1 - (ρ (Frob l)).val).det = 0 := by
    rw [← tr l pl nl, ← dt l pl nl, Matrix.trace_fin_two, Matrix.det_fin_two] at hz
    simp [Matrix.det_fin_two]
    linear_combination hz
  have eq : 1 - (ρ g).val = (h⁻¹).val * (1 - (ρ (Frob l)).val) * h.val := by
    rw [mul_sub, sub_mul, mul_one, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, hh]
    simp [mul_assoc]
  rw [eq, Matrix.det_mul, Matrix.det_mul, hf, mul_zero, zero_mul]
