import OMAStatements.S_mo_96267

/-! Proof of the matrix and transport-stencil diagnosis for image registration.
Source: https://mathoverflow.net/questions/96267. Credit: @thomasharvey94. -/
open OMA.S_mo_96267

namespace RegistrationFlow

private theorem matrix_iff (a b c d : ℝ) :
    (∀ v, jacobianApply a b c d v = determinantApply a b c d v) ↔
    (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) := by
  constructor
  · intro h
    have p := h (1, 0)
    have q := h (0, 1)
    simp only [jacobianApply, determinantApply, Prod.mk.injEq, mul_one, mul_zero,
      zero_add, add_zero] at p q
    obtain ⟨ha, rfl⟩ := p
    obtain ⟨rfl, hd⟩ := q
    simp at ha hd
    have eq : d = a := hd.trans ha.symm
    subst d
    have hh : a*(a-1) = 0 := by linarith
    rcases mul_eq_zero.mp hh with ha | ha
    · simp [ha]
    · right
      have : a = 1 := by linarith
      simp [this]
  · rintro (⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩) v <;>
      simp [jacobianApply, determinantApply]

private theorem gain (l c s : ℝ) (h : c^2+s^2 = 1) :
    gainSquared l c s - 1 = l*(1-c)*(l*(2+3*(1-c))-2*(1-c)) := by
  unfold gainSquared
  rw [show s^2 = 1-c^2 by linarith]
  ring

private theorem threshold (l c s : ℝ) (hl : 0 < l) (hc : c < 1) (h : c^2+s^2=1) :
    gainSquared l c s ≤ 1 ↔ l ≤ 2*(1-c)/(2+3*(1-c)) := by
  have hp : 0 < l*(1-c) := mul_pos hl (sub_pos.mpr hc)
  rw [le_div_iff₀ (show 0 < 2+3*(1-c) by linarith)]
  constructor
  · intro hg
    by_contra! hbad
    have hmul := mul_pos hp (sub_pos.mpr hbad)
    linarith [gain l c s h]
  · intro hh
    have hh' := mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr hh)
    linarith [gain l c s h]

end RegistrationFlow

open RegistrationFlow in
theorem OMA.solution : type_of% @OMA.S_mo_96267.main := by
  refine ⟨fun _ _ _ v h => h.hasLineDerivAt v, matrix_iff, gain, threshold, ?_, ?_, ?_⟩
  · intro l η hl hη
    let t := min 1 (min l η) / 2
    have ht : 0 < t := div_pos (lt_min (by norm_num) (lt_min hl hη)) (by norm_num)
    have ht1 : t ≤ 1 := by dsimp [t]; linarith [min_le_left (1 : ℝ) (min l η)]
    have htl : t < l := by
      dsimp [t]; linarith [(min_le_right 1 (min l η)).trans (min_le_left l η)]
    have hte : t < η := by
      dsimp [t]; linarith [(min_le_right 1 (min l η)).trans (min_le_right l η)]
    let c := 1-t
    let s := Real.sqrt (1-c^2)
    have hc : 0 ≤ 1-c^2 := by dsimp [c]; nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1)]
    have circ : c^2+s^2 = 1 := by dsimp [s]; rw [Real.sq_sqrt hc]; ring
    have ht' : 1-c=t := by dsimp [c]; ring
    refine ⟨c,s,circ,ht' ▸ ht,ht' ▸ hte,?_⟩
    have hbr : 0 < l*(2+3*t)-2*t := by nlinarith [mul_pos hl ht]
    have hpos := mul_pos (mul_pos hl ht) hbr
    have hg := gain l c s circ
    rw [ht'] at hg
    linarith
  · intro a b center x y lo hi ha hb hab hlc hch hlx hxh hly hyh
    have hc : 0 ≤ 1-a-b := by linarith
    unfold firstOrder
    constructor
    · nlinarith [mul_nonneg hc (sub_nonneg.mpr hlc),
        mul_nonneg ha (sub_nonneg.mpr hlx), mul_nonneg hb (sub_nonneg.mpr hly)]
    · nlinarith [mul_nonneg hc (sub_nonneg.mpr hch),
        mul_nonneg ha (sub_nonneg.mpr hxh), mul_nonneg hb (sub_nonneg.mpr hyh)]
  · intro n w e q h
    dsimp only
    have identity : energyAlong w e q h - energyAlong w e q 0 =
        h*(2*(∑ i, w i*e i*q i)+h*(∑ i, w i*(q i)^2)) := by
      unfold energyAlong
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    refine ⟨identity, ?_⟩
    intro hh hB
    rw [← sub_neg, identity, mul_neg_iff, lt_div_iff₀ hB]
    simp only [hh, not_lt_of_ge hh.le, true_and, false_and, or_false]
    constructor <;> intro hstep <;> linarith
