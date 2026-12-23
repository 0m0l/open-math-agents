import OMAStatements.S_mo_304640

open OMA.S_mo_304640
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal InnerProductSpace MeasureTheory Topology

namespace OMA.P_mo_304640

abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def H {d : ℕ} (z : V d) (s : ℝ) (x : V d) : ℝ :=
  {y : V d | ⟪y, z⟫_ℝ ≤ s}.indicator (fun _ => 1) x

def Q {d : ℕ} (q : Fin d → ℚ) : V d :=
  WithLp.toLp 2 (fun i => (q i : ℝ))

lemma approx {d : ℕ} (z : V d) (t : ℝ) :
    ∃ q : ℕ → Fin d → ℚ, ∃ r : ℕ → ℚ,
    ∀ x : V d, (fun n => H (Q (q n)) (r n : ℝ) x) =ᶠ[atTop] (fun _ => H z t x) := by
  have hd : DenseRange (@Q d) := by
    have h : DenseRange (Pi.map (fun _ : Fin d => ((↑) : ℚ → ℝ))) :=
      DenseRange.piMap (fun _ => Rat.denseRange_cast)
    exact (WithLp.toLp_surjective (p := 2) (V := Fin d → ℝ)).denseRange.comp h (PiLp.continuous_toLp 2 _)
  let e (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have ep (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have el : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have eo (n : ℕ) : e n ≤ 1 := by
    dsimp [e]
    apply div_le_one (by positivity) |>.mpr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  choose q hq using fun n => hd.exists_dist_lt z (ε := e n ^ 2) (by positivity)
  choose r hr using fun n => exists_rat_btwn (show t + e n < t + 2 * e n by linarith [ep n])
  refine ⟨q, r, fun x => ?_⟩
  have hb (n : ℕ) : |⟪x, Q (q n)⟫_ℝ - ⟪x, z⟫_ℝ| ≤ ‖x‖ * e n ^ 2 := by
    rw [← inner_sub_right]
    apply (abs_real_inner_le_norm x _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg x)
    rw [← dist_eq_norm, dist_comm]
    exact (hq n).le
  have ht : Tendsto (fun n => e n * ‖x‖) atTop (𝓝 (0 : ℝ)) := by
    simpa using el.mul_const ‖x‖
  have hev : ∀ᶠ n in atTop, e n * ‖x‖ < 1 :=
    ht.eventually_lt tendsto_const_nhds zero_lt_one
  by_cases hx : ⟪x, z⟫_ℝ ≤ t
  · filter_upwards [hev] with n hn
    have hmul := mul_lt_mul_of_pos_left hn (ep n)
    have hh := (abs_le.mp (hb n)).2
    have hs := (hr n).1
    have : ⟪x, Q (q n)⟫_ℝ ≤ (r n : ℝ) := by nlinarith
    simp [H, Set.indicator, hx, this]
  · have ht' : Tendsto (fun n => e n * (‖x‖ + 2)) atTop (𝓝 (0 : ℝ)) := by
      simpa using el.mul_const (‖x‖ + 2)
    have hev' := ht'.eventually_lt tendsto_const_nhds (sub_pos.mpr (lt_of_not_ge hx))
    filter_upwards [hev'] with n hn
    have he : e n ^ 2 ≤ e n := by nlinarith [ep n, eo n]
    have hmul := mul_le_mul_of_nonneg_left he (norm_nonneg x)
    have hh := (abs_le.mp (hb n)).1
    have hs := (hr n).2
    have : ¬ ⟪x, Q (q n)⟫_ℝ ≤ (r n : ℝ) := by
      intro hc
      nlinarith
    simp [H, Set.indicator, hx, this]

lemma bound {d : ℕ} (a b : Measure (V d)) [IsProbabilityMeasure a] [IsProbabilityMeasure b]
    (c : ℝ≥0∞)
    (h : ∀ q : Fin d → ℚ, ∀ r : ℚ,
      ENNReal.ofReal |(∫ x, H (Q q) (r : ℝ) x ∂a) - (∫ x, H (Q q) (r : ℝ) x ∂b)| ≤ c)
    (z : V d) (t : ℝ) :
    ENNReal.ofReal |(∫ x, H z t x ∂a) - (∫ x, H z t x ∂b)| ≤ c := by
  obtain ⟨q, r, hqr⟩ := approx z t
  have conv (m : Measure (V d)) [IsProbabilityMeasure m] :
      Tendsto (fun n => ∫ x, H (Q (q n)) (r n : ℝ) x ∂m) atTop
        (𝓝 (∫ x, H z t x ∂m)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    · intro n
      exact (measurable_const.indicator (measurableSet_le (measurable_id.inner_const) measurable_const)).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact Eventually.of_forall fun x => by
        by_cases hx : ⟪x, Q (q n)⟫_ℝ ≤ (r n : ℝ) <;> simp [H, Set.indicator, hx]
    · exact Eventually.of_forall fun x => tendsto_const_nhds.congr' (hqr x).symm
  exact le_of_tendsto' (ENNReal.tendsto_ofReal ((conv a).sub (conv b)).abs) (fun n => h (q n) (r n))

end OMA.P_mo_304640

open OMA.P_mo_304640

theorem OMA.solution : type_of% @OMA.S_mo_304640.main := by
  classical
  intro Ω m₀ μ hμ F hF d X Y Z hX hY hZ
  dsimp only
  letI : MeasurableSpace Ω := m₀
  letI : MeasurableSpace (Ω × Unit) := F.comap Prod.fst
  let J : Ω → Ω × Unit := fun ω => (ω, ())
  have hJc : (inferInstance : MeasurableSpace (Ω × Unit)).comap J = F := by
    change (F.comap Prod.fst).comap J = F
    rw [MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_id
  have hJ : Measurable J := Measurable.of_comap_le (by rw [hJc]; exact hF)
  let K (U : Ω → V d) (ω : Ω) := condDistrib U J μ (J ω)
  have rep (U W : Ω → V d) (hU : Measurable U) (hW : Measurable[F] W) (t : ℝ) :
      μ[{ω | ⟪U ω, W ω⟫_ℝ ≤ t}.indicator (fun _ => (1 : ℝ)) | F] =ᵐ[μ]
        fun ω => ∫ x, H (W ω) t x ∂K U ω := by
    let A : Set ((Ω × Unit) × V d) := {p | ⟪p.2, W p.1.1⟫_ℝ ≤ t}
    have hW' : Measurable (fun p : Ω × Unit => W p.1) :=
      hW.comp (comap_measurable Prod.fst)
    have hA : MeasurableSet A :=
      measurableSet_le (measurable_snd.inner (hW'.comp measurable_fst)) measurable_const
    let f : (Ω × Unit) × V d → ℝ := A.indicator (fun _ => 1)
    have hf : Measurable f := measurable_const.indicator hA
    have hi : Integrable (fun ω => f (J ω, U ω)) μ := by
      change Integrable ({ω | ⟪U ω, W ω⟫_ℝ ≤ t}.indicator (fun _ => (1 : ℝ))) μ
      exact (integrable_const _).indicator (measurableSet_le (hU.inner (hW.mono hF le_rfl)) measurable_const)
    have he := condExp_prod_ae_eq_integral_condDistrib hJ hU.aemeasurable hf.stronglyMeasurable hi
    rw [hJc] at he
    exact he
  have allq : ∀ᵐ ω ∂μ, ∀ q : (Fin d → ℚ) × ℚ,
      ENNReal.ofReal |(∫ x, H (Q q.1) (q.2 : ℝ) x ∂K X ω) -
        (∫ x, H (Q q.1) (q.2 : ℝ) x ∂K Y ω)| ≤
      ⨆ p : (Fin d → ℚ) × ℚ, ENNReal.ofReal
        |(μ[{v | ⟪X v, Q p.1⟫_ℝ ≤ (p.2 : ℝ)}.indicator (fun _ => (1 : ℝ)) | F]) ω -
         (μ[{v | ⟪Y v, Q p.1⟫_ℝ ≤ (p.2 : ℝ)}.indicator (fun _ => (1 : ℝ)) | F]) ω| := by
    apply ae_all_iff.2
    intro q
    filter_upwards [rep X (fun _ => Q q.1) hX measurable_const (q.2 : ℝ),
      rep Y (fun _ => Q q.1) hY measurable_const (q.2 : ℝ)] with ω hx hy
    rw [← hx, ← hy]
    exact le_iSup (fun p : (Fin d → ℚ) × ℚ => ENNReal.ofReal
      |(μ[{v | ⟪X v, Q p.1⟫_ℝ ≤ (p.2 : ℝ)}.indicator (fun _ => (1 : ℝ)) | F]) ω -
       (μ[{v | ⟪Y v, Q p.1⟫_ℝ ≤ (p.2 : ℝ)}.indicator (fun _ => (1 : ℝ)) | F]) ω|) q
  have general (W : Ω → V d) (hW : Measurable[F] W) (t : ℝ) :
      ∀ᵐ ω ∂μ, ENNReal.ofReal
        |(μ[{v | ⟪X v, W v⟫_ℝ ≤ t}.indicator (fun _ => (1 : ℝ)) | F]) ω -
         (μ[{v | ⟪Y v, W v⟫_ℝ ≤ t}.indicator (fun _ => (1 : ℝ)) | F]) ω| ≤
      ⨆ p : (Fin d → ℚ) × ℚ, ENNReal.ofReal
        |(μ[{v | ⟪X v, Q p.1⟫_ℝ ≤ (p.2 : ℝ)}.indicator (fun _ => (1 : ℝ)) | F]) ω -
         (μ[{v | ⟪Y v, Q p.1⟫_ℝ ≤ (p.2 : ℝ)}.indicator (fun _ => (1 : ℝ)) | F]) ω| := by
    filter_upwards [allq, rep X W hX hW t, rep Y W hY hW t] with ω hq hx hy
    rw [hx, hy]
    exact bound (K X ω) (K Y ω) _ (fun q r => hq (q, r)) (W ω) t
  refine ⟨fun z s => general (fun _ => z) measurable_const s, ?_, general Z hZ⟩
  intro g hg
  have h := ae_all_iff.2 (fun q : (Fin d → ℚ) × ℚ => hg (Q q.1) (q.2 : ℝ))
  filter_upwards [h] with ω hw using iSup_le hw
