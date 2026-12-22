import OMAStatements.S_mo_295801
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Real OMA.S_mo_295801

theorem OMA.solution : type_of% @OMA.S_mo_295801.main := by
  intro K _ _ τ U W P Q T C B hT hC ct cu cw pos init diff test x
  let a := 1+T
  let b := 2*C+1
  have ha : 0 < a := by unfold a; linarith
  have hb : 0 < b := by unfold b; linarith
  let F (z : K) := peak a b (τ z) (U z) (W z)
  have cont : Continuous F := by unfold F peak; fun_prop
  obtain ⟨z,_,top⟩ := isCompact_univ.exists_isMaxOn ⟨x,Set.mem_univ _⟩ cont.continuousOn
  have peakBound : F z ≤ a*B^2 := by
    obtain ⟨ht,hle,hu,hw⟩ := pos z
    rcases ht.eq_or_lt with hz | hz
    · simpa [F,peak,← hz] using mul_le_mul_of_nonneg_left (init z hz.symm) ha.le
    have big := test a b ha hb z hz (fun y => top (Set.mem_univ y))
    obtain ⟨p,q⟩ := diff z hz
    have h : a*U z+τ z*W z ≤ 0 := by
      unfold b at big
      have az : 0 ≤ (a-τ z)*C*U z := by
        have : 0 ≤ a-τ z := by unfold a; linarith
        positivity
      have aw : W z ≤ a*W z := by unfold a; nlinarith
      nlinarith [mul_le_mul_of_nonneg_left p ha.le,mul_le_mul_of_nonneg_left q ht,
        show 0 ≤ τ z*C*W z by positivity]
    exact (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le h).trans (by positivity)
  have h := (top (Set.mem_univ x)).trans peakBound
  change exp (-(b*τ x)) * (a*U x+τ x*W x) ≤ a*B^2 at h
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)] at h
  obtain ⟨ht,hle,hu,hw⟩ := pos x
  have cmp := h.trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hb.le)) (by positivity))
  change U x ≤ exp (b*T)*B^2 ∧ τ x*W x ≤ a*exp (b*T)*B^2
  constructor
  · apply le_of_mul_le_mul_left _ ha
    nlinarith [mul_nonneg ht hw]
  · nlinarith [mul_nonneg ha.le hu]
