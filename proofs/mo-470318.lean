import OMAStatements.S_mo_470318

open OMA.S_mo_470318
open Filter Topology MeasureTheory Set intervalIntegral

namespace OMA.P_mo_470318

lemma estimate (ε x t : ℝ) (he : 0 < ε) (ht : t < 1) :
    |G ε x t + x / (1-t)| ≤ ε / (1-t) := by
  have hs : 0 < 1-t := by linarith
  have hab : -ε < ε := by linarith
  let k : ℝ → ℝ := fun u => 1 / Real.sqrt (1-t) * Real.exp (-u^2 / (2*(1-t)))
  have kc : Continuous k := by
    dsimp [k]
    fun_prop
  have kp (u : ℝ) : 0 < k u := by
    dsimp [k]
    positivity
  let D : ℝ := ∫ y in (-ε)..ε, Real.exp (-y^2/2)
  have Dc : Continuous (fun y : ℝ => Real.exp (-y^2/2)) := by fun_prop
  have Dp : 0 < D := intervalIntegral_pos_of_pos (Dc.intervalIntegrable _ _)
    (fun _ => Real.exp_pos _) hab
  let N : ℝ → ℝ := fun z => ∫ y in (-ε)..ε, k (y-z)
  have nc : Continuous (fun y : ℝ => k (y-x)) := by fun_prop
  have Np : 0 < N x := intervalIntegral_pos_of_pos (nc.intervalIntegrable _ _)
    (fun y => kp (y-x)) hab
  let H : ℝ → ℝ := fun z => ∫ y in (0:ℝ)..z, k y
  have Hd (z : ℝ) : HasDerivAt H (k z) z :=
    integral_hasDerivAt_right (kc.intervalIntegrable _ _) (kc.stronglyMeasurableAtFilter _ _) kc.continuousAt
  have Neq (z : ℝ) : N z = H (ε-z) - H (-ε-z) := by
    dsimp [N, H]
    rw [integral_comp_sub_right]
    have h := integral_add_adjacent_intervals (μ := volume) (kc.intervalIntegrable 0 (-ε-z))
      (kc.intervalIntegrable (-ε-z) (ε-z))
    linarith
  have hdN : HasDerivAt N (k (-ε-x) - k (ε-x)) x := by
    have h₁ : HasDerivAt (fun z : ℝ => H (ε-z)) (k (ε-x) * (-1)) x :=
      (Hd (ε-x)).comp x ((hasDerivAt_id x).const_sub ε)
    have h₂ : HasDerivAt (fun z : ℝ => H (-ε-z)) (k (-ε-x) * (-1)) x :=
      (Hd (-ε-x)).comp x ((hasDerivAt_id x).const_sub (-ε))
    have h := h₁.sub h₂
    have hr : k (ε-x)*(-1) - k (-ε-x)*(-1) = k (-ε-x) - k (ε-x) := by ring
    rw [hr] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall Neq)
  let M : ℝ := ∫ y in (-ε)..ε, (y-x)/(1-t)*k (y-x)
  have mc : Continuous (fun y : ℝ => (y-x)/(1-t)*k (y-x)) := by fun_prop
  have hder (y : ℝ) :
      HasDerivAt (fun u => -k (u-x)) ((y-x)/(1-t)*k (y-x)) y := by
    have h := ((((hasDerivAt_id y).sub_const x).pow 2).neg.div_const (2*(1-t))).exp.const_mul (1/Real.sqrt (1-t))
    have hh : HasDerivAt (fun u => -k (u-x))
        (-(1 / Real.sqrt (1-t) * (Real.exp (-(y-x)^2 / (2*(1-t))) *
          (-(2*(y-x)^1*1)/(2*(1-t)))))) y := h.neg
    apply hh.congr_deriv
    dsimp [k]
    simp only [pow_one, mul_one]
    field_simp [hs.ne']
    <;> ring
  have Meq : M = k (-ε-x) - k (ε-x) := by
    have h := integral_eq_sub_of_hasDerivAt (fun y _ => hder y) (mc.intervalIntegrable (-ε) ε)
    dsimp [M]
    rw [h]
    ring
  have Feq (z : ℝ) : F ε z t = N z / D := rfl
  have hdF : HasDerivAt (fun z => F ε z t) (M/D) x := by
    rw [Meq]
    exact (hdN.div_const D).congr_of_eventuallyEq (Eventually.of_forall Feq)
  have Geq : G ε x t = M / N x := by
    unfold G
    rw [hdF.deriv, Feq]
    field_simp [Dp.ne', Np.ne']
  have lo : ((-ε-x)/(1-t)) * N x ≤ M := by
    dsimp [N, M]
    rw [← intervalIntegral.integral_const_mul]
    apply integral_mono_on hab.le ((continuous_const.mul nc).intervalIntegrable _ _) (mc.intervalIntegrable _ _)
    intro y hy
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith [hy.1]) hs.le) (kp _).le
  have hi : M ≤ ((ε-x)/(1-t)) * N x := by
    dsimp [N, M]
    rw [← intervalIntegral.integral_const_mul]
    apply integral_mono_on hab.le (mc.intervalIntegrable _ _) ((continuous_const.mul nc).intervalIntegrable _ _)
    intro y hy
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith [hy.2]) hs.le) (kp _).le
  have l := (le_div_iff₀ Np).2 lo
  have r := (div_le_iff₀ Np).2 hi
  rw [Geq, abs_le]
  rw [sub_div, neg_div] at l
  rw [sub_div] at r
  constructor <;> linarith

end OMA.P_mo_470318

theorem OMA.solution : type_of% @OMA.S_mo_470318.main := by
  intro T hT
  have hbound : ∀ ε : ℝ, 0 < ε → ∀ x t : ℝ, 0 ≤ t → t ≤ T →
      |G ε x t + x / (1-t)| ≤ ε / (1-t) := by
    intro ε he x t _ ht
    exact OMA.P_mo_470318.estimate ε x t he (ht.trans_lt hT)
  refine ⟨hbound, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  have hpos : 0 < δ * (1-T) := mul_pos hδ (by linarith)
  have hsmall : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε < δ*(1-T) :=
    nhdsWithin_le_nhds (Iio_mem_nhds hpos)
  filter_upwards [hsmall, self_mem_nhdsWithin] with ε hε he p hp
  have he' : 0 < ε := he
  have ht : 0 < 1-p.2 := by linarith [hp.2]
  have hrate : ε / (1-p.2) < δ := by
    apply (div_lt_iff₀ ht).2
    exact hε.trans_le (mul_le_mul_of_nonneg_left (by linarith [hp.2]) hδ.le)
  rw [Real.dist_eq]
  have hu : |-p.1 / (1-p.2) - G ε p.1 p.2| = |G ε p.1 p.2 + p.1 / (1-p.2)| := by
    rw [← abs_neg]
    congr 1
    rw [neg_div]
    ring
  rw [hu]
  exact (hbound ε he' p.1 p.2 hp.1 hp.2).trans_lt hrate
