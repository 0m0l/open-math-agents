import OMAStatements.S_arxiv_2606_28850
import Mathlib
open Set
open OMA.S_arxiv_2606_28850
namespace Sol
lemma factor (a b c p t : ℝ) (ht : 0 < t) :
    turning a b c p t = t^2 * (t^2 / 16 + (2*b/(p+2))*t^(p-2) - c/4) - a := by
  have hr : t^p = t^(p-2) * t^2 := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht]
    congr 1
    ring
  simp only [turning, hr]
  ring

lemma root (a d c q : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ d) (hq : 0 < q)
    (had : 0 < a ∨ (a = 0 ∧ 0 < c)) :
    ∃! k : ℝ, 0 < k ∧ k^2 * (k^2/16+d*k^q-c/4) = a := by
  let H : ℝ → ℝ := fun t => t^2/16+d*t^q-c/4
  have hc : Continuous H := by
    exact ((continuous_id.pow 2 |>.div_const 16).add
      ((Real.continuous_rpow_const hq.le).const_mul d)).sub continuous_const
  have hm : ∀ x y : ℝ, 0 ≤ x → x < y → H x < H y := by
    intro x y hx hxy
    have hpow := Real.rpow_le_rpow hx hxy.le hq.le
    have hs : x^2 < y^2 := by nlinarith
    have := mul_le_mul_of_nonneg_left hpow hd
    dsimp [H]
    linarith
  let R := Real.sqrt (16*(a+|c|+1)) + 1
  have hs := Real.sq_sqrt (show 0 ≤ 16*(a+|c|+1) by positivity)
  have hr : 1 ≤ R := by dsimp [R]; linarith [Real.sqrt_nonneg (16*(a+|c|+1))]
  have hr2 : 16*(a+|c|+1) < R^2 := by
    dsimp [R]
    nlinarith [Real.sqrt_nonneg (16*(a+|c|+1))]
  have hR : a < H R := by
    have hn : 0 ≤ d*R^q := mul_nonneg hd (Real.rpow_nonneg (by positivity) _)
    dsimp [H]
    nlinarith [le_abs_self c, abs_nonneg c]
  have hR' : a < R^2 * H R := by
    have hsq : 1 ≤ R^2 := by nlinarith
    have := mul_le_mul_of_nonneg_right hsq (show 0 ≤ H R by linarith)
    nlinarith
  have hex : ∃ k, 0 < k ∧ k^2*H k = a := by
    rcases had with hap | ⟨haz, hcp⟩
    · have hcont : Continuous (fun t => t^2 * H t) := (continuous_id.pow 2).mul hc
      obtain ⟨k, hk, he⟩ := intermediate_value_Icc (show 0 ≤ R by linarith) hcont.continuousOn
        (show a ∈ Icc ((0:ℝ)^2*H 0) (R^2*H R) by simp only [zero_pow (by decide : 2 ≠ 0), zero_mul]; exact ⟨ha, hR'.le⟩)
      refine ⟨k, ?_, he⟩
      have hn := hk.1
      by_contra hn'
      have : k = 0 := by linarith
      subst k
      simp at he
      linarith
    · have hzero : H 0 = -c/4 := by simp [H, Real.zero_rpow hq.ne']; ring
      obtain ⟨k, hk, he⟩ := intermediate_value_Icc (show 0 ≤ R by linarith) hc.continuousOn
        (show 0 ∈ Icc (H 0) (H R) by rw [hzero]; constructor <;> linarith)
      refine ⟨k, ?_, by rw [he, mul_zero, haz]⟩
      by_contra hn
      have : k = 0 := by linarith [hk.1]
      subst k
      rw [hzero] at he
      linarith
  obtain ⟨k, hk, he⟩ := hex
  refine ⟨k, ⟨hk, he⟩, ?_⟩
  have no_lt : ∀ x y, 0 < x → 0 < y → x^2*H x = a → y^2*H y = a → ¬ x < y := by
    intro x y hx hy hxe hye hxy
    have hx2 : 0 < x^2 := sq_pos_of_pos hx
    have hH : 0 ≤ H x := by nlinarith
    have hxyH := hm x y hx.le hxy
    have hyH : 0 < H y := by linarith
    have hsq : x^2 < y^2 := by nlinarith
    have h1 := mul_lt_mul_of_pos_left hxyH hx2
    have h2 := mul_lt_mul_of_pos_right hsq hyH
    nlinarith
  intro y hy
  rcases lt_trichotomy y k with h | h | h
  · exact False.elim (no_lt y k hy.1 hk hy.2 he h)
  · exact h
  · exact False.elim (no_lt k y hk hy.1 he hy.2 h)
end Sol

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_28850.main := by
  intro ω c b p hb hp had
  dsimp only
  let a := ω-c^2/4
  have ha : 0 ≤ a := by rcases had with h | ⟨h, _, _⟩ <;> dsimp [a] <;> linarith
  have had' : 0 < a ∨ (a = 0 ∧ 0 < c) := by
    rcases had with h | ⟨h, _, hc⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, hc⟩
  have hd : 0 ≤ 2*b/(p+2) := div_nonneg (by positivity) (by linarith)
  obtain ⟨k, hk, hu⟩ := Sol.root a (2*b/(p+2)) c (p-2) ha hd (by linarith) had'
  constructor
  · refine ⟨k, ⟨hk.1, ?_⟩, ?_⟩
    · rw [Sol.factor _ _ _ _ _ hk.1]
      exact sub_eq_zero.mpr hk.2
    · intro y hy
      apply hu y
      refine ⟨hy.1, ?_⟩
      rw [Sol.factor _ _ _ _ _ hy.1] at hy
      exact sub_eq_zero.mp hy.2
  · intro t ht hz
    have hr : t^(p+1) = t^p*t := by rw [Real.rpow_add ht, Real.rpow_one]
    have hcoef : 0 ≤ b-2*(2*b/(p+2)) := by
      have hh : b-2*(2*b/(p+2)) = (b*(p-2))/(p+2) := by field_simp [show p+2 ≠ 0 by linarith] <;> ring
      rw [hh]
      have : 0 ≤ b*(p-2) := mul_nonneg hb (by linarith)
      exact div_nonneg this (by linarith)
    have hpos : 0 < t^5/16 := by positivity
    have hnon : 0 ≤ (b-2*(2*b/(p+2)))*t^p*t := by positivity
    have hat : 0 ≤ a*t := mul_nonneg ha ht.le
    dsimp [turning] at hz
    dsimp [reaction]
    rw [hr]
    have hid : -a*t-c/2*t^3+3/16*t^5+b*(t^p*t) =
        2*t*(-a-c/4*t^2+t^4/16+(2*b/(p+2))*t^p) +
        a*t+t^5/16+(b-2*(2*b/(p+2)))*t^p*t := by ring
    change 0 < -a*t-c/2*t^3+3/16*t^5+b*(t^p*t)
    rw [hid, show -a-c/4*t^2+t^4/16+(2*b/(p+2))*t^p = 0 from hz]
    nlinarith
