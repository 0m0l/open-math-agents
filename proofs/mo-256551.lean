import OMAStatements.S_mo_256551
import Mathlib
-- Credit: @pankajarm

namespace OMA.X212E
open OMA.S_mo_256551 Set

lemma glue {F G h : ℝ → ℝ} {a b : ℝ} (hF : HasDerivAt F a 0) (hG : HasDerivAt G b 0)
    (hR : ∀ y, 0 ≤ y → h y = F y) (hL : ∀ y, y ≤ 0 → h y = G y) (hab : b = a) :
    HasDerivAt h a 0 := by
  have h1 : HasDerivWithinAt h a (Ici 0) 0 :=
    hF.hasDerivWithinAt.congr_of_mem (fun y hy => hR y hy) self_mem_Ici
  have h2 : HasDerivWithinAt h a (Iic 0) 0 := by
    rw [← hab]; exact hG.hasDerivWithinAt.congr_of_mem (fun y hy => hL y hy) self_mem_Iic
  have h3 := h2.union h1
  rw [Iic_union_Ici] at h3
  exact hasDerivWithinAt_univ.mp h3

lemma locR {F h : ℝ → ℝ} {z a : ℝ} (hz : 0 < z) (hF : HasDerivAt F a z)
    (hR : ∀ y, 0 < y → h y = F y) : HasDerivAt h a z :=
  hF.congr_of_eventuallyEq (Filter.mem_of_superset (Ioi_mem_nhds hz) fun y hy => hR y hy)

lemma locL {F h : ℝ → ℝ} {z a : ℝ} (hz : z < 0) (hF : HasDerivAt F a z)
    (hL : ∀ y, y < 0 → h y = F y) : HasDerivAt h a z :=
  hF.congr_of_eventuallyEq (Filter.mem_of_superset (Iio_mem_nhds hz) fun y hy => hL y hy)

lemma reflD {F : ℝ → ℝ} {a z : ℝ} (hF : HasDerivAt F a (-z)) :
    HasDerivAt (fun y => F (-y)) (-a) z := by
  have := hF.comp z (hasDerivAt_neg z)
  rw [mul_neg, mul_one] at this
  exact this

lemma oddExt_pos (h : ℝ → ℝ → ℝ) (t z : ℝ) (hz : 0 ≤ z) : oddExt h t z = h t z := by
  simp [oddExt, hz]

lemma oddExt_neg (h : ℝ → ℝ → ℝ) (t z : ℝ) (hz : z < 0) : oddExt h t z = -h t (-z) := by
  simp [oddExt, not_le.mpr hz]

lemma evenExt_pos (h : ℝ → ℝ → ℝ) (t z : ℝ) (hz : 0 ≤ z) : evenExt h t z = h t z := by
  simp [evenExt, hz]

lemma evenExt_neg (h : ℝ → ℝ → ℝ) (t z : ℝ) (hz : z < 0) : evenExt h t z = h t (-z) := by
  simp [evenExt, not_le.mpr hz]

theorem sol : type_of% @OMA.S_mo_256551.main := by
  intro c σ σ_t σ_tt σ_z σ_zz τ τ_t τ_tt τ_z τ_zz f hc hσt hσtt hσz hσzz hτt hτtt hτz hτzz
    hpde hσ0 hτ0 hbd
  intro w w_t w_tt w_z w_zz g
  -- basic derivatives of w on z ≥ 0
  have Dt : ∀ t z, 0 ≤ z → HasDerivAt (fun s => w s z) (w_t t z) t :=
    fun t z hz => (hσt t z hz).sub (hτt t z hz)
  have Dtt : ∀ t z, 0 ≤ z → HasDerivAt (fun s => w_t s z) (w_tt t z) t :=
    fun t z hz => (hσtt t z hz).sub (hτtt t z hz)
  have Dz : ∀ t z, 0 ≤ z → HasDerivAt (fun y => w t y) (w_z t z) z :=
    fun t z hz => (hσz t z hz).sub (hτz t z hz)
  have Dzz : ∀ t z, 0 ≤ z → HasDerivAt (fun y => w_z t y) (w_zz t z) z :=
    fun t z hz => (hσzz t z hz).sub (hτzz t z hz)
  have w0 : ∀ t, w t 0 = 0 := fun t => by
    show σ t 0 - τ t 0 = 0
    rw [(hbd t).1, (hbd t).2, sub_self]
  -- s-derivatives of the odd extension for a fixed z (any z)
  have sD : ∀ (h h' : ℝ → ℝ → ℝ), (∀ t z, 0 ≤ z → HasDerivAt (fun s => h s z) (h' t z) t) →
      ∀ t z, HasDerivAt (fun s => oddExt h s z) (oddExt h' t z) t := by
    intro h h' hd t z
    rcases le_or_gt 0 z with hz | hz
    · have e : (fun s => oddExt h s z) = fun s => h s z := funext fun s => oddExt_pos h s z hz
      rw [e, oddExt_pos h' t z hz]; exact hd t z hz
    · have e : (fun s => oddExt h s z) = fun s => -h s (-z) :=
        funext fun s => oddExt_neg h s z hz
      rw [e, oddExt_neg h' t z hz]; exact (hd t (-z) (by linarith)).neg
  -- time-derivative uniqueness at the boundary
  have bt : ∀ t, σ_t t 0 = τ_t t 0 := by
    intro t
    have e : (fun s => σ s 0) = fun s => τ s 0 := funext fun s => by rw [(hbd s).1, (hbd s).2]
    have h1 := hσt t 0 le_rfl
    rw [e] at h1
    exact h1.unique (hτt t 0 le_rfl)
  have btt : ∀ t, σ_tt t 0 = τ_tt t 0 := by
    intro t
    have e : (fun s => σ_t s 0) = fun s => τ_t s 0 := funext bt
    have h1 := hσtt t 0 le_rfl
    rw [e] at h1
    exact h1.unique (hτtt t 0 le_rfl)
  refine ⟨fun t z hz => oddExt_pos w t z hz, fun t => by rw [oddExt_pos w t 0 le_rfl, w0],
    fun z => ⟨?_, ?_⟩, fun t z hz => ⟨sD w w_t Dt t z, sD w_t w_tt Dtt t z, ?_, ?_, ?_⟩,
    fun t hg => ?_⟩
  · rcases le_or_gt 0 z with hz | hz
    · rw [oddExt_pos w 0 z hz]
      show σ 0 z - τ 0 z = 0
      rw [(hσ0 z hz).1, (hτ0 z hz).1, sub_self]
    · rw [oddExt_neg w 0 z hz]
      show -(σ 0 (-z) - τ 0 (-z)) = 0
      rw [(hσ0 (-z) (by linarith)).1, (hτ0 (-z) (by linarith)).1]; ring
  · have := sD w w_t Dt 0 z
    have e : oddExt w_t 0 z = 0 := by
      rcases le_or_gt 0 z with hz | hz
      · rw [oddExt_pos w_t 0 z hz]
        show σ_t 0 z - τ_t 0 z = 0
        rw [(hσ0 z hz).2, (hτ0 z hz).2, sub_self]
      · rw [oddExt_neg w_t 0 z hz]
        show -(σ_t 0 (-z) - τ_t 0 (-z)) = 0
        rw [(hσ0 (-z) (by linarith)).2, (hτ0 (-z) (by linarith)).2]; ring
    rwa [e] at this
  · rcases lt_or_gt_of_ne hz with hz | hz
    · rw [evenExt_neg w_z t z hz]
      have h1 := (reflD (Dz t (-z) (by linarith))).neg
      rw [neg_neg] at h1
      exact locL hz h1 fun y hy => oddExt_neg w t y hy
    · rw [evenExt_pos w_z t z hz.le]
      exact locR hz (Dz t z hz.le) fun y hy => oddExt_pos w t y hy.le
  · rcases lt_or_gt_of_ne hz with hz | hz
    · rw [oddExt_neg w_zz t z hz]
      exact locL hz (reflD (Dzz t (-z) (by linarith))) fun y hy => evenExt_neg w_z t y hy
    · rw [oddExt_pos w_zz t z hz.le]
      exact locR hz (Dzz t z hz.le) fun y hy => evenExt_pos w_z t y hy.le
  · rcases le_or_gt 0 z with hz | hz
    · rw [oddExt_pos w_tt t z hz, oddExt_pos w_zz t z hz, oddExt_pos g t z hz]
      show σ_tt t z - τ_tt t z = c ^ 2 * (σ_zz t z - τ_zz t z) + (c ^ 2 * τ_zz t z - τ_tt t z)
      rw [hpde t z hz]; ring
    · rw [oddExt_neg w_tt t z hz, oddExt_neg w_zz t z hz, oddExt_neg g t z hz]
      show -(σ_tt t (-z) - τ_tt t (-z)) =
        c ^ 2 * -(σ_zz t (-z) - τ_zz t (-z)) + -(c ^ 2 * τ_zz t (-z) - τ_tt t (-z))
      rw [hpde t (-z) (by linarith)]; ring
  · -- boundary
    have hg' : c ^ 2 * τ_zz t 0 - τ_tt t 0 = 0 := hg
    have hzz : w_zz t 0 = 0 := by
      show σ_zz t 0 - τ_zz t 0 = 0
      have h1 := hpde t 0 le_rfl
      rw [btt t] at h1
      have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
      have : c ^ 2 * (σ_zz t 0 - τ_zz t 0) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hc2
      · exact h
    refine ⟨?_, ?_, ?_⟩
    · rw [evenExt_pos w_z t 0 le_rfl]
      have h1 := (reflD (Dz t (-0) (by norm_num))).neg
      rw [neg_neg, neg_zero] at h1
      refine glue (Dz t 0 le_rfl) h1 (fun y hy => oddExt_pos w t y hy) (fun y hy => ?_) rfl
      rcases lt_or_eq_of_le hy with hy | hy
      · exact oddExt_neg w t y hy
      · subst hy; rw [oddExt_pos w t 0 le_rfl]; simp only [Pi.neg_apply, neg_zero]; rw [w0, neg_zero]
    · have h1 := reflD (Dzz t (-0) (by norm_num))
      rw [neg_zero, hzz, neg_zero] at h1
      have h2 := Dzz t 0 le_rfl
      rw [hzz] at h2
      refine glue h2 h1 (fun y hy => evenExt_pos w_z t y hy) (fun y hy => ?_) rfl
      rcases lt_or_eq_of_le hy with hy | hy
      · exact evenExt_neg w_z t y hy
      · subst hy; rw [evenExt_pos w_z t 0 le_rfl, neg_zero]
    · rw [oddExt_pos w_tt t 0 le_rfl, oddExt_pos g t 0 le_rfl]
      show σ_tt t 0 - τ_tt t 0 = c ^ 2 * 0 + (c ^ 2 * τ_zz t 0 - τ_tt t 0)
      rw [btt t, hg']; ring

end OMA.X212E

theorem OMA.solution : type_of% @OMA.S_mo_256551.main := OMA.X212E.sol
