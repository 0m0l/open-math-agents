import OMAStatements.S_mo_277077
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open MeasureTheory Set Filter

private lemma sample {f g : ℝ → ℝ} (he : g =ᵐ[volume.restrict (Icc 0 1)] f)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ t ∈ Ioo a b, g t = f t := by
  apply Measure.exists_mem_of_measure_ne_zero_of_ae
    (μ := volume) (s := Ioo a b) (by rw [Real.volume_Ioo]; exact
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne')
  exact ae_mono (Measure.restrict_mono
    (show Ioo a b ⊆ Icc (0 : ℝ) 1 from fun _ hx => ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩) le_rfl) he

theorem OMA.solution : type_of% @OMA.S_mo_277077.main := by
  constructor
  · let r : ℕ → ℝ := fun n => (1 / 4 : ℝ) ^ n
    let A := ⋃ n : ℕ, Ioo (r (n+1)) (r n / 2)
    have hm : MeasurableSet A := MeasurableSet.iUnion fun _ => measurableSet_Ioo
    refine ⟨A.indicator (fun _ => 1), measurable_const.indicator hm, ?_,
      memLp_indicator_const _ hm _ (Or.inr (measure_ne_top _ _)), ?_⟩
    · intro t
      by_cases h : t ∈ A <;> simp [h]
    intro g he hc
    obtain ⟨δ,hδ,hd⟩ := Metric.continuousWithinAt_iff.mp hc (1/3) (by norm_num)
    obtain ⟨n,hn⟩ : ∃ n, r n < min δ 1 :=
      exists_pow_lt_of_lt_one (lt_min hδ zero_lt_one) (by norm_num)
    obtain ⟨hnδ,hn1⟩ := lt_min_iff.mp hn
    have hr : 0 < r n := by unfold r; positivity
    have heq : r (n+1) = r n / 4 := by simp [r, pow_succ, div_eq_mul_inv, mul_comm]
    obtain ⟨x,hx,hgx⟩ := sample he (a := r (n+1)) (b := r n / 2)
      (by rw [heq]; positivity) (by rw [heq]; linarith) (by linarith)
    obtain ⟨y,hy,hgy⟩ := sample he (a := r n / 2) (b := r n)
      (by positivity) (by linarith) hn1.le
    have hxA : x ∈ A := mem_iUnion.mpr ⟨n,hx⟩
    have hanti : Antitone r := antitone_nat_of_succ_le fun i => by
      unfold r
      rw [pow_succ]
      nlinarith [show 0 < (1/4 : ℝ)^i by positivity]
    have hyA : y ∉ A := by
      intro h
      obtain ⟨k,hk⟩ := mem_iUnion.mp h
      rcases lt_or_ge k n with hkn | hkn
      · exact hy.2.not_ge ((hanti (Nat.succ_le_of_lt hkn)).trans hk.1.le)
      · linarith [hk.2,hy.1,hanti hkn]
    rw [indicator_of_mem hxA] at hgx
    rw [indicator_of_notMem hyA] at hgy
    have near (z : ℝ) (hz : 0 ≤ z) (hz' : z < r n) : |g z - g 0| < 1 / 3 := by
      rw [← Real.dist_eq]
      exact hd hz (by simpa [Real.dist_eq, abs_of_nonneg hz] using hz'.trans hnδ)
    have ux := (abs_lt.mp (near x (by linarith [hx.1]) (by linarith [hx.2]))).2
    have uy := (abs_lt.mp (near y (by linarith [hy.1]) hy.2)).1
    linarith
  · intro B I C h _
    constructor <;> intro H t ht <;> specialize H t ht
    · rw [integral_const_mul]
      linarith
    · rw [integral_const_mul] at H
      linarith
