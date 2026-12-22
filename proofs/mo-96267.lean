import OMAStatements.S_mo_96267
import Mathlib

-- Problem: mo-96267
-- Upstream: https://mathoverflow.net/questions/96267
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_mo_96267 in
lemma OMA.Aux96267.gain (C c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    gainSquared C c s - 1 = C * (1 - c) * (C * (2 + 3 * (1 - c)) - 2 * (1 - c)) := by
  unfold gainSquared
  linear_combination (C * (2 - c)) ^ 2 * h

open OMA.S_mo_96267 in
theorem OMA.solution : type_of% @OMA.S_mo_96267.main := by
  refine ⟨fun u J p v hJ => hJ.hasLineDerivAt v, ?_, OMA.Aux96267.gain, ?_, ?_, ?_, ?_⟩
  · intro a b c d
    constructor
    · intro h
      have h1 := h (1, 0)
      have h2 := h (0, 1)
      simp only [jacobianApply, determinantApply, Prod.mk.injEq] at h1 h2
      obtain ⟨ha, hc⟩ := h1
      obtain ⟨hb, hd⟩ := h2
      have hb0 : b = 0 := by linarith
      have hc0 : c = 0 := by linarith
      subst hb0 hc0
      have had : a = d := by linarith
      subst had
      have : a * (a - 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h0 | h0
      · left; exact ⟨h0, rfl, rfl, h0⟩
      · right; exact ⟨by linarith, rfl, rfl, by linarith⟩
    · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩) v <;>
        simp [jacobianApply, determinantApply]
  · intro C c s hC hc h
    have e := OMA.Aux96267.gain C c s h
    have ht : 0 < 1 - c := by linarith
    have hpos : 0 < C * (1 - c) := mul_pos hC ht
    rw [le_div_iff₀ (by linarith)]
    constructor
    · intro hg
      have : C * (1 - c) * (C * (2 + 3 * (1 - c)) - 2 * (1 - c)) ≤ 0 := by linarith
      have := (mul_nonpos_iff_pos_imp_nonpos.mp this).1 hpos
      linarith
    · intro hle
      have : C * (2 + 3 * (1 - c)) - 2 * (1 - c) ≤ 0 := by linarith
      have := mul_nonpos_of_nonneg_of_nonpos hpos.le this
      linarith
  · intro C η hC hη
    set t := min (min η C) 1 / 2 with htdef
    have ht0 : 0 < t := by positivity
    have htη : t < η := by
      have : min (min η C) 1 ≤ η := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    have htC : t < C := by
      have : min (min η C) 1 ≤ C := (min_le_left _ _).trans (min_le_right _ _)
      linarith
    have ht1 : t < 1 := by
      have : min (min η C) 1 ≤ 1 := min_le_right _ _
      linarith
    refine ⟨1 - t, Real.sqrt (1 - (1 - t) ^ 2), ?_, by linarith, by linarith, ?_⟩
    · rw [Real.sq_sqrt (by nlinarith)]; ring
    · have h : (1 - t) ^ 2 + Real.sqrt (1 - (1 - t) ^ 2) ^ 2 = 1 := by
        rw [Real.sq_sqrt (by nlinarith)]; ring
      have e := OMA.Aux96267.gain C (1 - t) _ h
      have : 0 < C * (1 - (1 - t)) * (C * (2 + 3 * (1 - (1 - t))) - 2 * (1 - (1 - t))) := by
        apply mul_pos (mul_pos hC (by linarith))
        nlinarith
      linarith
  · intro a b center x y lo hi ha hb hab h1 h2 h3 h4 h5 h6
    unfold firstOrder
    constructor <;> nlinarith [mul_nonneg ha (sub_nonneg.mpr h3), mul_nonneg hb (sub_nonneg.mpr h5),
      mul_nonneg ha (sub_nonneg.mpr h4), mul_nonneg hb (sub_nonneg.mpr h6),
      mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr h1), mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr h2)]
  · intro n w e q h
    have key : energyAlong w e q h - energyAlong w e q 0 =
        h * (2 * ∑ i, w i * e i * q i + h * ∑ i, w i * (q i) ^ 2) := by
      unfold energyAlong
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    refine ⟨key, fun hh hB => ?_⟩
    rw [lt_div_iff₀ hB, ← sub_neg, key]
    constructor
    · intro hl
      have := (mul_neg_iff.mp hl).resolve_right (by intro h'; linarith [h'.1])
      linarith [this.2]
    · intro hl
      exact mul_neg_of_pos_of_neg hh (by linarith)
