import OMAStatements.S_lieb_oxford_constant_equals_uniform_electron_gas

namespace OMAPf

open BigOperators MeasureTheory Filter Topology
open OMA.S_lieb_oxford_constant_equals_uniform_electron_gas

lemma interaction_nonneg {N : ℕ} (x : Fin N → E3) : 0 ≤ interaction x := by
  unfold interaction
  refine Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => ?_))
  split_ifs
  · exact one_div_nonneg.2 dist_nonneg
  · exact le_refl 0

lemma interaction_const {N : ℕ} (y : E3) : interaction (fun _ : Fin N => y) = 0 := by
  simp [interaction]

lemma measurable_interaction {N : ℕ} : Measurable (interaction (N := N)) := by
  change Measurable (fun x : Fin N → E3 =>
    ∑ i, ∑ j, if i < j then 1 / dist (x i) (x j) else 0)
  refine Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ => ?_))
  by_cases h : i < j
  · simp only [h, ↓reduceIte]
    exact (measurable_const (a := (1 : ℝ))).div
      ((measurable_pi_apply i).dist (measurable_pi_apply j))
  · simp only [h, ↓reduceIte]
    exact measurable_const

def diagE (N : ℕ) : E3 → (Fin N → E3) := fun y _ => y

lemma measurable_diagE (N : ℕ) : Measurable (diagE N) :=
  measurable_pi_lambda _ (fun _ => measurable_id)

lemma sInf_le_zero (N : ℕ) (ρ : E3 → ℝ) :
    sInf {e | ∃ (h : 0 < N) (P : Measure (Fin N → E3)), IsRepresentation ρ P h ∧
        Integrable interaction P ∧ e = ∫ x, interaction x ∂P} ≤ 0 := by
  rcases Set.eq_empty_or_nonempty {e | ∃ (h : 0 < N) (P : Measure (Fin N → E3)),
      IsRepresentation ρ P h ∧ Integrable interaction P ∧ e = ∫ x, interaction x ∂P} with hE | hne
  · rw [hE, Real.sInf_empty]
  · obtain ⟨e0, h, P, ⟨rep1, -, rep3⟩, -, -⟩ := hne
    have hbdd : BddBelow {e | ∃ (h : 0 < N) (P : Measure (Fin N → E3)),
        IsRepresentation ρ P h ∧ Integrable interaction P ∧ e = ∫ x, interaction x ∂P} := by
      refine ⟨0, ?_⟩
      rintro e ⟨_, Q, _, _, rfl⟩
      exact integral_nonneg (fun x => interaction_nonneg x)
    refine csInf_le hbdd ?_
    have h0 : Measurable (fun x : Fin N → E3 => x ⟨0, h⟩) := measurable_pi_apply _
    have hd := measurable_diagE N
    simp only [Set.mem_ofPred_eq]
    refine ⟨h, (P.map (fun x : Fin N → E3 => x ⟨0, h⟩)).map (diagE N), ?_, ?_, ?_⟩
    · unfold IsRepresentation
      refine ⟨?_, ?_, ?_⟩
      · have : IsProbabilityMeasure (P.map (fun x : Fin N → E3 => x ⟨0, h⟩)) :=
          Measure.isProbabilityMeasure_map h0.aemeasurable
        exact Measure.isProbabilityMeasure_map hd.aemeasurable
      · intro σ
        have hσ : Measurable (fun x : Fin N → E3 => x ∘ σ) :=
          measurable_pi_lambda _ (fun i => measurable_pi_apply (σ i))
        have hc : (fun x : Fin N → E3 => x ∘ σ) ∘ diagE N = diagE N := rfl
        rw [Measure.map_map hσ hd, hc]
      · have hc : (fun x : Fin N → E3 => x ⟨0, h⟩) ∘ diagE N = id := rfl
        rw [Measure.map_map h0 hd, hc, Measure.map_id]
        exact rep3
    · rw [integrable_map_measure measurable_interaction.aestronglyMeasurable hd.aemeasurable]
      have hc : (interaction ∘ diagE N) = fun _ => (0 : ℝ) := funext fun y => interaction_const y
      rw [hc]
      exact integrable_zero _ _ _
    · have hz : (fun y : E3 => interaction (diagE N y)) = fun _ => (0 : ℝ) :=
        funext fun y => interaction_const y
      rw [integral_map hd.aemeasurable measurable_interaction.aestronglyMeasurable, hz,
        integral_zero]

lemma indirect_le (N : ℕ) (ρ : E3 → ℝ) : indirect N ρ ≤ -hartree ρ := by
  unfold indirect
  exact (sub_le_sub_right (sInf_le_zero N ρ) _).trans_eq (zero_sub _)

lemma cube_eq (L : ℝ) :
    cube L = (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹' Set.Icc (0 : Fin 3 → ℝ) (fun _ => L) := by
  ext x
  simp [cube, Pi.le_def, forall_and]

lemma measurableSet_cube (L : ℝ) : MeasurableSet (cube L) := by
  rw [cube_eq]
  exact measurableSet_Icc.preimage (PiLp.volume_preserving_ofLp (Fin 3)).measurable

lemma volume_cube {L : ℝ} (hL : 0 ≤ L) : volume (cube L) = ENNReal.ofReal (L ^ 3) := by
  rw [cube_eq, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi, ENNReal.ofReal_pow hL]
  simp

lemma integral_rho {L : ℝ} (hL : 0 ≤ L) :
    ∫ x, (cube L).indicator (1 : E3 → ℝ) x = L ^ 3 := by
  rw [integral_indicator_one (measurableSet_cube L), measureReal_def, volume_cube hL,
    ENNReal.toReal_ofReal (pow_nonneg hL 3)]

lemma integrable_rho {L : ℝ} (hL : 0 ≤ L) : Integrable ((cube L).indicator (1 : E3 → ℝ)) := by
  have hs : volume (cube L) ≠ ⊤ := by rw [volume_cube hL]; exact ENNReal.ofReal_ne_top
  exact (integrableOn_const (C := (1 : ℝ)) hs).integrable_indicator (measurableSet_cube L)

lemma dist_le_of_mem_cube {L : ℝ} (hL : 0 ≤ L) {x y : E3} (hx : x ∈ cube L) (hy : y ∈ cube L) :
    dist x y ≤ 2 * L := by
  have hx' : ∀ a, 0 ≤ x a ∧ x a ≤ L := hx
  have hy' : ∀ a, 0 ≤ y a ∧ y a ≤ L := hy
  have h : ∀ a, dist (x a) (y a) ^ 2 ≤ L ^ 2 := by
    intro a
    obtain ⟨h1, h2⟩ := hx' a
    obtain ⟨h3, h4⟩ := hy' a
    rw [Real.dist_eq, sq_abs]
    nlinarith [mul_nonneg (show 0 ≤ L - (x a - y a) by linarith)
      (show 0 ≤ L + (x a - y a) by linarith)]
  have hsum : ∑ i, dist (x i) (y i) ^ 2 ≤ (2 * L) ^ 2 := by
    rw [Fin.sum_univ_three]
    nlinarith [h 0, h 1, h 2, sq_nonneg L]
  rw [EuclideanSpace.dist_eq]
  exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by linarith))

lemma coulomb_integrable (R : ℝ) :
    Integrable ((Metric.ball (0 : E3) R).indicator (fun v => ‖v‖⁻¹)) := by
  rw [integrable_indicator_iff Metric.isOpen_ball.measurableSet]
  have h3 : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  have hfun : ∀ y : ℝ, y ^ (Module.finrank ℝ E3 - 1) • y⁻¹ = y := by
    intro y
    rw [h3, smul_eq_mul]
    have e : (3 - 1 : ℕ) = 2 := rfl
    rw [e]
    rcases eq_or_ne y 0 with hy | hy
    · rw [hy]; simp
    · rw [pow_two, mul_assoc, mul_inv_cancel₀ hy, mul_one]
  have hR : IntegrableOn (fun y : ℝ => y ^ (Module.finrank ℝ E3 - 1) • y⁻¹) (Set.Ioo 0 R) := by
    simp_rw [hfun]
    exact (continuous_id.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  exact (integrableOn_fun_norm_addHaar (volume : Measure E3) (f := fun t : ℝ => t⁻¹)
    (r := R)).2 hR

lemma hartree_ge {L : ℝ} (hL : 0 < L) :
    L ^ 5 / 4 ≤ hartree ((cube L).indicator (1 : E3 → ℝ)) := by
  set ρ : E3 → ℝ := (cube L).indicator (1 : E3 → ℝ) with hρdef
  set K : E3 → ℝ := (Metric.ball (0 : E3) (3 * L)).indicator (fun v => ‖v‖⁻¹) with hKdef
  have hL0 : L ≠ 0 := hL.ne'
  have hKint : Integrable K := coulomb_integrable (3 * L)
  have hKnn : ∀ v, 0 ≤ K v := fun v =>
    Set.indicator_nonneg (fun v _ => inv_nonneg.2 (norm_nonneg v)) v
  have hρm : Measurable ρ := measurable_one.indicator (measurableSet_cube L)
  have hρint : Integrable ρ := integrable_rho hL.le
  have hρI : ∫ x, ρ x = L ^ 3 := integral_rho hL.le
  have hρ1 : ∀ x ∈ cube L, ρ x = 1 := fun x hx => by
    simp [hρdef, Set.indicator_of_mem hx]
  have hρ0 : ∀ x ∉ cube L, ρ x = 0 := fun x hx => by
    simp [hρdef, Set.indicator_of_notMem hx]
  have hdom : ∀ x y, ‖ρ x * ρ y / dist x y‖ ≤ K (y - x) := by
    intro x y
    by_cases hx : x ∈ cube L
    · by_cases hy : y ∈ cube L
      · have hd := dist_le_of_mem_cube hL.le hx hy
        have hmem : y - x ∈ Metric.ball (0 : E3) (3 * L) := by
          rw [mem_ball_zero_iff, ← dist_eq_norm, dist_comm]; linarith
        have e1 : ‖ρ x * ρ y / dist x y‖ = (dist x y)⁻¹ := by
          rw [hρ1 x hx, hρ1 y hy, one_mul, one_div, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.2 dist_nonneg)]
        have e2 : K (y - x) = (dist x y)⁻¹ := by
          rw [hKdef, Set.indicator_of_mem hmem, dist_comm, dist_eq_norm]
        exact e1.trans_le e2.symm.le
      · rw [hρ0 y hy]; simp [hKnn]
    · rw [hρ0 x hx]; simp [hKnn]
  have hmeas2 : ∀ x, AEStronglyMeasurable (fun y => ρ x * ρ y / dist x y) := fun x =>
    ((hρm.const_mul (ρ x)).div ((measurable_const (a := x)).dist measurable_id)).aestronglyMeasurable
  have hinner_int : ∀ x, Integrable (fun y => ρ x * ρ y / dist x y) := fun x =>
    Integrable.mono' (hKint.comp_sub_right x) (hmeas2 x) (ae_of_all _ (hdom x))
  have hinner_le : ∀ x, ‖∫ y, ρ x * ρ y / dist x y‖ ≤ ∫ v, K v := by
    intro x
    calc ‖∫ y, ρ x * ρ y / dist x y‖ ≤ ∫ y, K (y - x) :=
          norm_integral_le_of_norm_le (hKint.comp_sub_right x) (ae_of_all _ (hdom x))
      _ = ∫ v, K v := integral_sub_right_eq_self K x
  have hinner_ge : ∀ x ∈ cube L, L ^ 2 / 2 ≤ ∫ y, ρ x * ρ y / dist x y := by
    intro x hx
    have h1 : ∫ y, ρ y * (2 * L)⁻¹ = L ^ 2 / 2 := by
      rw [integral_mul_const, hρI]
      field_simp <;> ring
    rw [← h1]
    refine integral_mono_ae (hρint.mul_const _) (hinner_int x) ?_
    filter_upwards [Measure.ae_ne volume x] with y hy
    by_cases hyQ : y ∈ cube L
    · rw [hρ1 x hx, hρ1 y hyQ]
      have hpos : 0 < dist x y := dist_pos.2 (Ne.symm hy)
      have hd := dist_le_of_mem_cube hL.le hx hyQ
      rw [one_mul, one_mul, one_div]
      exact inv_anti₀ hpos hd
    · rw [hρ0 y hyQ]; simp
  have hGm : StronglyMeasurable (fun x => ∫ y, ρ x * ρ y / dist x y) := by
    apply MeasureTheory.StronglyMeasurable.integral_prod_right
      (f := fun x y => ρ x * ρ y / dist x y)
    exact (((hρm.comp measurable_fst).mul (hρm.comp measurable_snd)).div
      measurable_dist).stronglyMeasurable
  have hGint : Integrable (fun x => ∫ y, ρ x * ρ y / dist x y) := by
    refine Integrable.mono' (hρint.const_mul (∫ v, K v)) hGm.aestronglyMeasurable
      (ae_of_all _ ?_)
    intro x
    by_cases hx : x ∈ cube L
    · calc ‖∫ y, ρ x * ρ y / dist x y‖ ≤ ∫ v, K v := hinner_le x
        _ = (∫ v, K v) * ρ x := by rw [hρ1 x hx, mul_one]
    · simp [hρ0 x hx]
  have houter : ∫ x, (L ^ 2 / 2) * ρ x ≤ ∫ x, ∫ y, ρ x * ρ y / dist x y := by
    refine integral_mono (hρint.const_mul _) hGint (fun x => ?_)
    by_cases hx : x ∈ cube L
    · have e : L ^ 2 / 2 * ρ x = L ^ 2 / 2 := by rw [hρ1 x hx, mul_one]
      show L ^ 2 / 2 * ρ x ≤ ∫ y, ρ x * ρ y / dist x y
      rw [e]
      exact hinner_ge x hx
    · show L ^ 2 / 2 * ρ x ≤ ∫ y, ρ x * ρ y / dist x y
      simp [hρ0 x hx]
  have hval : ∫ x, (L ^ 2 / 2) * ρ x = L ^ 2 / 2 * L ^ 3 := by
    rw [integral_const_mul, hρI]
  rw [hval] at houter
  unfold hartree
  nlinarith

lemma key (L : ℝ) (hL : 1 ≤ L) (N : ℕ) :
    L / 4 ≤ -(L ^ 3)⁻¹ * indirect N ((cube L).indicator (1 : E3 → ℝ)) := by
  have h1 := indirect_le N ((cube L).indicator (1 : E3 → ℝ))
  have h2 := hartree_ge (by linarith : (0 : ℝ) < L)
  have hL3 : 0 < L ^ 3 := pow_pos (by linarith) 3
  have e : -(L ^ 3)⁻¹ * indirect N ((cube L).indicator (1 : E3 → ℝ)) =
      (-indirect N ((cube L).indicator (1 : E3 → ℝ))) / L ^ 3 := by
    ring
  rw [e, le_div_iff₀ hL3]
  have h4 : 0 ≤ L ^ 4 * (L - 1) :=
    mul_nonneg (pow_nonneg (by linarith : (0 : ℝ) ≤ L) 4) (by linarith)
  nlinarith

end OMAPf

open Filter Topology

theorem OMA.disproof :
    ¬ (type_of% @OMA.S_lieb_oxford_constant_equals_uniform_electron_gas.main) := by
  rintro ⟨c, hT, -⟩
  have hcast : Tendsto (fun k : ℕ => (k : ℝ)) atTop
      (atTop ⊓ 𝓟 {L : ℝ | 0 < L ∧ ∃ n : ℕ, L ^ 3 = n}) := by
    refine tendsto_inf.2 ⟨tendsto_natCast_atTop_atTop, tendsto_principal.2 ?_⟩
    refine eventually_atTop.2 ⟨1, fun k hk => ?_⟩
    simp only [Set.mem_ofPred_eq]
    exact ⟨Nat.cast_pos.2 (by omega), k ^ 3, by norm_cast⟩
  have h1 := hT.comp hcast
  have h2 : Tendsto ((fun L : ℝ => -(L ^ 3)⁻¹ *
      OMA.S_lieb_oxford_constant_equals_uniform_electron_gas.indirect ⌊L ^ 3⌋₊
        ((OMA.S_lieb_oxford_constant_equals_uniform_electron_gas.cube L).indicator 1)) ∘
      (fun k : ℕ => (k : ℝ))) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 4))
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact OMAPf.key (k : ℝ) (by exact_mod_cast hk) _
  exact not_tendsto_nhds_of_tendsto_atTop h2 c h1
