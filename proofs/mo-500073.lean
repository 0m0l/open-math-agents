import OMAStatements.S_mo_500073
open OMA.S_mo_500073
open Filter MeasureTheory Set
open scoped ENNReal Topology
namespace OMAAux_S_mo_500073
open scoped ENNReal Topology
theorem main_aux : ¬ (∀ (n : ℕ) (_ : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n)))
      (u v : EuclideanSpace ℝ (Fin n) → ℝ),
      (IsOpen Ω → Bornology.IsBounded Ω → ConvexOn ℝ Ω u → ConvexOn ℝ Ω v →
        (∀ x ∈ frontier Ω, lowerEnvelope Ω u x ≤ lowerEnvelope Ω v x) →
        (∀ s : Set (EuclideanSpace ℝ (Fin n)), (MeasurableSet s → s ⊆ Ω →
          mongeAmpereMass Ω v s ≤ mongeAmpereMass Ω u s)) →
        (∀ x ∈ Ω, u x ≤ v x))) := by
  intro H
  let E := EuclideanSpace ℝ (Fin 1)
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
  let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => (1 - ‖x‖ ^ 2)⁻¹
  let v : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => u x - 1
  have hlt : ∀ x ∈ Ω, ‖x‖ ^ 2 < 1 := by
    intro x hx
    have : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    nlinarith [norm_nonneg x]
  have hu : ConvexOn ℝ Ω u := by
    refine ⟨convex_ball _ _, fun x hx y hy a b ha hb hab => ?_⟩
    have hz : a • x + b • y ∈ Ω := convex_ball _ _ hx hy ha hb hab
    have hsq : ‖a • x + b • y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
      have h1 : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      refine h2.trans ?_
      have hb' : b = 1 - a := by linarith
      subst hb'
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))]
    have p1 : 0 < 1 - ‖x‖ ^ 2 := by linarith [hlt x hx]
    have p2 : 0 < 1 - ‖y‖ ^ 2 := by linarith [hlt y hy]
    have hconv := (convexOn_zpow (𝕜 := ℝ) (-1)).2 (show (1 - ‖x‖ ^ 2) ∈ Set.Ioi (0:ℝ) from p1)
      (show (1 - ‖y‖ ^ 2) ∈ Set.Ioi (0:ℝ) from p2) ha hb hab
    simp only [zpow_neg_one, smul_eq_mul] at hconv
    show (1 - ‖a • x + b • y‖ ^ 2)⁻¹ ≤ a • (1 - ‖x‖ ^ 2)⁻¹ + b • (1 - ‖y‖ ^ 2)⁻¹
    rw [smul_eq_mul, smul_eq_mul]
    refine le_trans ?_ hconv
    have e : a * (1 - ‖x‖ ^ 2) + b * (1 - ‖y‖ ^ 2) = 1 - (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) := by
      linear_combination hab
    have p3 : 0 < a * (1 - ‖x‖ ^ 2) + b * (1 - ‖y‖ ^ 2) := by
      rcases eq_or_lt_of_le ha with h | h
      · have : b = 1 := by linarith
        rw [← h, this]; linarith
      · have := mul_pos h p1
        have := mul_nonneg hb p2.le
        linarith
    exact inv_anti₀ p3 (by linarith)
  have hv : ConvexOn ℝ Ω v := by
    have := hu.add_const (-1)
    exact this
  have htop : ∀ (w : EuclideanSpace ℝ (Fin 1) → ℝ) (c : ℝ), (∀ x, w x = u x - c) →
      ∀ x ∈ frontier Ω, lowerEnvelope Ω w x = ⊤ := by
    intro w c hw x hx
    have hx1 : ‖x‖ = 1 := by
      have : frontier Ω = Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := frontier_ball _ one_ne_zero
      rw [this] at hx
      simpa using hx
    have : (𝓝[Ω] x).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.mp ?_
      exact frontier_subset_closure hx
    have h1 : Tendsto (fun y => 1 - ‖y‖ ^ 2) (𝓝[Ω] x) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun y : EuclideanSpace ℝ (Fin 1) => 1 - ‖y‖ ^ 2) := by fun_prop
        have := (hc.tendsto x).mono_left (nhdsWithin_le_nhds (s := Ω))
        simpa [hx1] using this
      · filter_upwards [self_mem_nhdsWithin] with y hy
        show 0 < 1 - ‖y‖ ^ 2
        linarith [hlt y hy]
    have h2 : Tendsto w (𝓝[Ω] x) atTop := by
      have := tendsto_atTop_add_const_right _ (-c) h1.inv_tendsto_nhdsGT_zero
      refine this.congr fun y => ?_
      rw [hw]
      show (1 - ‖y‖ ^ 2)⁻¹ + -c = (1 - ‖y‖ ^ 2)⁻¹ - c
      ring
    have h3 : Tendsto (fun y => (w y : EReal)) (𝓝[Ω] x) (𝓝 ⊤) := EReal.tendsto_coe_nhds_top_iff.mpr h2
    exact h3.liminf_eq
  have key := H 1 one_pos Ω u v Metric.isOpen_ball Metric.isBounded_ball hu hv
    (fun x hx => by
      rw [htop v 1 (fun _ => rfl) x hx]
      exact le_top)
    (fun s _ _ => by
      refine le_of_eq ?_
      unfold mongeAmpereMass
      congr 1
      ext p
      refine exists_congr fun x => and_congr_right fun _ => forall₂_congr fun y _ => ?_
      show (u x - 1) + inner ℝ p (y - x) ≤ u y - 1 ↔ u x + inner ℝ p (y - x) ≤ u y
      constructor <;> intro h <;> linarith)
    0 (Metric.mem_ball_self one_pos)
  change u 0 ≤ u 0 - 1 at key
  linarith
end OMAAux_S_mo_500073

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500073.main) := by exact @OMAAux_S_mo_500073.main_aux
