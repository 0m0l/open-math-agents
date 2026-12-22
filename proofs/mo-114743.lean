import OMAStatements.S_mo_114743
import Mathlib

-- Problem: mo-114743
-- Upstream: https://mathoverflow.net/questions/114743
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_114743.main := by
  intro V _ _ σ hadd hsmul skew A _ _ _ W _ hn weyl
  suffices sep : ∀ f g : V, (∃ h : V, σ (f - g) h ≠ 0) →
      1 ≤ ‖W f - W g‖ ∧ ‖W f - W g‖ ≤ 2 by
    refine ⟨sep, ?_⟩
    intro α f hzero ha hc
    obtain ⟨δ, hd, hδ⟩ := Metric.continuousAt_iff.mp hc 1 one_pos
    obtain ⟨a, hab, hw⟩ := ha δ hd
    have hl := hδ (x := a) (by simpa [Real.dist_eq] using hab)
    exact (sep _ _ hw).1.not_gt (by simpa [hzero, dist_eq_norm] using hl)
  rintro f g ⟨h, hh⟩
  refine ⟨?_, (norm_sub_le _ _).trans (by rw [hn, hn]; norm_num)⟩
  let k := (Real.pi / (2 * σ h (f - g))) • h
  have hk : 2 * σ k f = Real.pi + 2 * σ k g := by
    have ne : σ h (f - g) ≠ 0 := by rw [skew]; exact neg_ne_zero.mpr hh
    have e : 2 * σ k (f - g) = Real.pi := by
      unfold k
      rw [hsmul]
      field_simp
    have s := hadd (f - g) g k
    rw [sub_add_cancel, skew k f, skew k (f - g), skew k g] at s
    linarith
  let p (u : V) := Complex.exp ((2 * (σ k u : ℂ)) * Complex.I)
  have hp (u : V) : ‖p u‖ = 1 := by
    simpa [p] using Complex.norm_exp_ofReal_mul_I (2 * σ k u)
  have comm (u : V) : W u * W k = p u • (W k * W u) := by
    unfold p
    rw [weyl, weyl, skew k u, Complex.ofReal_neg, add_comm u k, smul_smul,
      ← Complex.exp_add]
    congr 2
    ring
  have opp : p f = -p g := by
    have e : 2 * (σ k f : ℂ) = Real.pi + 2 * (σ k g : ℂ) := by exact_mod_cast hk
    unfold p
    rw [e, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]
  let d := W f - W g
  have eq : d * W k - p g • (W k * d) = W f * W k + W f * W k := by
    unfold d
    rw [sub_mul, mul_sub, smul_sub, comm f, comm g, opp, neg_smul]
    abel
  have n : ‖W f * W k‖ = 1 := by
    rw [weyl, norm_smul, hn, mul_one, neg_mul, ← mul_neg, ← Complex.ofReal_neg, Complex.norm_exp_I_mul_ofReal]
  have bound := norm_sub_le (d * W k) (p g • (W k * d))
  rw [eq, ← two_smul ℝ, norm_smul, n, norm_smul, hp, one_mul] at bound
  norm_num at bound
  have l := norm_mul_le d (W k)
  have r := norm_mul_le (W k) d
  rw [hn, mul_one] at l
  rw [hn, one_mul] at r
  change 1 ≤ ‖d‖
  linarith
