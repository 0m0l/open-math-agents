import OMAStatements.S_mo_114743
import Mathlib.Tactic

open OMA.S_mo_114743

theorem OMA.solution : type_of% @OMA.S_mo_114743.main := by
  intro V _ _ σ hadd hsmul hskew A _ _ _ W _ hnorm hweyl
  have exp_norm (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I x
  have product_norm (u v : V) : ‖W u * W v‖ = 1 := by
    rw [hweyl, norm_smul, hnorm, mul_one, neg_mul, ← mul_neg, ← Complex.ofReal_neg]
    exact exp_norm _
  have lower (f g : V) (hne : ∃ h : V, σ (f - g) h ≠ 0) :
      1 ≤ ‖W f - W g‖ := by
    obtain ⟨h, hh⟩ := hne
    let t : ℝ := Real.pi / (2 * σ (f - g) h)
    let k : V := t • h
    have hk : σ (f - g) k = Real.pi / 2 := by
      change σ (f - g) (t • h) = _
      rw [hskew (t • h) (f - g), hsmul, hskew (f - g) h]
      dsimp [t]
      field_simp [hh]
      <;> ring
    have hdiff : σ f k = σ g k + Real.pi / 2 := by
      have ha := hadd (f - g) g k
      rw [sub_add_cancel, hk] at ha
      linarith
    let p (v : V) : ℂ := Complex.exp (2 * Complex.I * (σ v k : ℂ))
    have pn (v : V) : ‖p v‖ = 1 := by
      change ‖Complex.exp (2 * Complex.I * (σ v k : ℂ))‖ = 1
      rw [show (2 : ℂ) * Complex.I * (σ v k : ℂ) =
        Complex.I * ((2 * σ v k : ℝ) : ℂ) by push_cast; ring]
      exact exp_norm _
    have hp : p f = -p g := by
      change Complex.exp (2 * Complex.I * (σ f k : ℂ)) = _
      rw [hdiff, show (2 : ℂ) * Complex.I * ((σ g k + Real.pi / 2 : ℝ) : ℂ) =
        (Real.pi : ℂ) * Complex.I + 2 * Complex.I * (σ g k : ℂ) by push_cast; ring,
        Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]
    have commute (v : V) : W k * W v = p v • (W v * W k) := by
      rw [hweyl k v, hweyl v k, hskew v k, add_comm k v, smul_smul]
      dsimp [p]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    let d : A := W f - W g
    have hid : p g • (d * W k) - W k * d =
        (2 : ℂ) • (p g • (W f * W k)) := by
      dsimp [d]
      rw [sub_mul, mul_sub, commute f, commute g, hp, smul_sub, neg_smul, two_smul]
      abel
    have hright : ‖p g • (d * W k)‖ ≤ ‖d‖ := by
      rw [norm_smul, pn, one_mul]
      simpa only [hnorm, mul_one] using (norm_mul_le d (W k))
    have hleft : ‖W k * d‖ ≤ ‖d‖ := by
      simpa only [hnorm, one_mul] using (norm_mul_le (W k) d)
    have hb := norm_sub_le (p g • (d * W k)) (W k * d)
    rw [hid, norm_smul, norm_smul, Complex.norm_two, pn, product_norm, one_mul,
      mul_one] at hb
    change 1 ≤ ‖d‖
    linarith
  constructor
  · intro f g h
    refine ⟨lower f g h, ?_⟩
    have hu := norm_sub_le (W f) (W g)
    rw [hnorm, hnorm] at hu
    linarith
  · intro α f hzero hnear hc
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hc 1 zero_lt_one
    obtain ⟨a, ha, h⟩ := hnear δ hδ
    have hdist : dist a 0 < δ := by simpa only [Real.dist_eq, sub_zero] using ha
    have hsmall := hclose hdist
    rw [dist_eq_norm, hzero] at hsmall
    exact (not_lt_of_ge (lower (α a f) f h)) hsmall
