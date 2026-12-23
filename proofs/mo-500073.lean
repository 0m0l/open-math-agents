import OMAStatements.S_mo_500073
import Mathlib

open Filter MeasureTheory Set
open scoped ENNReal Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500073.main) := by
  intro h
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
  let v : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => (1 - ‖x‖ ^ 2)⁻¹
  let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => v x + 1
  have hpos : ∀ x ∈ Ω, 0 < 1 - ‖x‖ ^ 2 := by
    intro x hx
    have h1 : ‖x‖ < 1 := by simpa [Ω] using hx
    have h2 := norm_nonneg x
    nlinarith
  have hv : ConvexOn ℝ Ω v := by
    refine ⟨convex_ball _ _, ?_⟩
    intro x hx y hy a b ha hb hab
    have hz : a • x + b • y ∈ Ω := (convex_ball (0 : EuclideanSpace ℝ (Fin 1)) 1) hx hy ha hb hab
    have hp := hpos x hx
    have hq := hpos y hy
    have hn : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq : ‖a • x + b • y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
      have h1 : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hn 2
      have hb' : b = 1 - a := by linarith
      have h2 : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
        have h3 : 0 ≤ a * b * (‖x‖ - ‖y‖) ^ 2 := by positivity
        subst hb'
        nlinarith [h3]
      exact h1.trans h2
    set p := 1 - ‖x‖ ^ 2 with hpdef
    set q := 1 - ‖y‖ ^ 2 with hqdef
    have hm : 0 < a * p + b * q := by
      rcases ha.lt_or_eq with ha' | ha'
      · have := mul_pos ha' hp
        have := mul_nonneg hb hq.le
        linarith
      · have hb1 : b = 1 := by linarith
        rw [← ha', hb1]
        linarith
    have hle : a * p + b * q ≤ 1 - ‖a • x + b • y‖ ^ 2 := by
      have : a * p + b * q = (a + b) - (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) := by
        rw [hpdef, hqdef]; ring
      rw [this, hab]
      linarith
    have h1 : (1 - ‖a • x + b • y‖ ^ 2)⁻¹ ≤ (a * p + b * q)⁻¹ :=
      inv_anti₀ hm hle
    have h2 : (a * p + b * q)⁻¹ ≤ a * p⁻¹ + b * q⁻¹ := by
      have e : a * p⁻¹ + b * q⁻¹ = (a * q + b * p) / (p * q) := by
        field_simp
      rw [e, inv_eq_one_div, div_le_div_iff₀ hm (mul_pos hp hq)]
      have h3 : 0 ≤ a * b * (p - q) ^ 2 := by positivity
      have h4 : (a * q + b * p) * (a * p + b * q)
          = (a + b) ^ 2 * (p * q) + a * b * (p - q) ^ 2 := by ring
      rw [h4, hab]
      linarith
    simp only [v, smul_eq_mul]
    exact h1.trans h2
  have hu : ConvexOn ℝ Ω u := hv.add (convexOn_const 1 (convex_ball _ _))
  have htop : ∀ x ∈ frontier Ω, OMA.S_mo_500073.lowerEnvelope Ω v x = ⊤ := by
    intro x hx
    have hne : (𝓝[Ω] x).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure hx)
    have hx1 : ‖x‖ = 1 := by
      have : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
        rw [← frontier_ball (0 : EuclideanSpace ℝ (Fin 1)) one_ne_zero]
        exact hx
      simpa using this
    have h0 : Tendsto (fun y : EuclideanSpace ℝ (Fin 1) => 1 - ‖y‖ ^ 2) (𝓝[Ω] x) (𝓝 0) := by
      have hc : Continuous (fun y : EuclideanSpace ℝ (Fin 1) => 1 - ‖y‖ ^ 2) := by fun_prop
      have := (hc.tendsto x).mono_left (nhdsWithin_le_nhds (s := Ω))
      simpa [hx1] using this
    have h1 : Tendsto (fun y : EuclideanSpace ℝ (Fin 1) => 1 - ‖y‖ ^ 2) (𝓝[Ω] x) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨h0, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact hpos y hy
    have h2 : Tendsto v (𝓝[Ω] x) atTop := tendsto_inv_nhdsGT_zero.comp h1
    have h3 : Tendsto (fun y => (v y : EReal)) (𝓝[Ω] x) (𝓝 ⊤) :=
      EReal.tendsto_coe_nhds_top_iff.mpr h2
    exact h3.liminf_eq
  have hmass : ∀ s, OMA.S_mo_500073.mongeAmpereMass Ω v s
      ≤ OMA.S_mo_500073.mongeAmpereMass Ω u s := by
    intro s
    unfold OMA.S_mo_500073.mongeAmpereMass
    apply measure_mono
    rintro p ⟨x, hx, hp⟩
    refine ⟨x, hx, fun y hy => ?_⟩
    have := hp y hy
    simp only [u]
    linarith
  have key := h 1 one_pos Ω u v Metric.isOpen_ball Metric.isBounded_ball hu hv
    (fun x hx => by rw [htop x hx]; exact le_top)
    (fun s _ _ => hmass s) 0 (by simp [Ω])
  simp only [u] at key
  linarith
