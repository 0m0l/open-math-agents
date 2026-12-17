import OMAStatements.S_mo_327701
import Mathlib

namespace OMA.MO327701

open MeasureTheory Filter Set OMA.S_mo_327701
open scoped Topology ENNReal NNReal

theorem cadlag_of_continuous {x : ℝ≥0 → ℝ} (h : Continuous x) : Cadlag x :=
  ⟨fun _ => h.continuousWithinAt, fun t _ => ⟨x t, (h.tendsto t).mono_left nhdsWithin_le_nhds⟩⟩

/-- A continuous bump of height one centred at `2 / (n + 1)`, supported in
`[1 / (n + 1), 3 / (n + 1)]`. -/
noncomputable def bump (n : ℕ) (t : ℝ≥0) : ℝ := max 0 (1 - |((n : ℝ) + 1) * (t : ℝ) - 2|)

theorem bump_continuous (n : ℕ) : Continuous (bump n) := by
  unfold bump
  fun_prop

theorem bump_tendsto (t : ℝ≥0) : Tendsto (fun n => bump n t) atTop (𝓝 0) := by
  rcases eq_or_ne t 0 with rfl | ht
  · have h0 : ∀ n, bump n 0 = 0 := by
      intro n
      unfold bump
      norm_num
    simp only [h0]
    exact tendsto_const_nhds
  · have htpos : (0 : ℝ) < t := by
      have : (0 : ℝ≥0) < t := pos_iff_ne_zero.mpr ht
      exact_mod_cast this
    obtain ⟨N, hN⟩ := exists_nat_gt (3 / (t : ℝ))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have h3 : 3 < ((n : ℝ) + 1) * t := by
      have h1 : 3 / (t : ℝ) < (n : ℝ) + 1 := by linarith
      rwa [div_lt_iff₀ htpos] at h1
    unfold bump
    rw [abs_of_nonneg (by linarith)]
    exact (max_eq_left (by linarith)).symm

/-- The location `2 / (n + 1)` of the peak. -/
noncomputable def pk (n : ℕ) : ℝ≥0 := 2 / ((n : ℝ≥0) + 1)

theorem pk_coe (n : ℕ) : ((pk n : ℝ≥0) : ℝ) = 2 / ((n : ℝ) + 1) := by
  unfold pk
  push_cast
  rfl

theorem bump_peak (n : ℕ) : bump n (pk n) = 1 := by
  unfold bump
  rw [pk_coe]
  have h : ((n : ℝ) + 1) * (2 / ((n : ℝ) + 1)) = 2 := by
    field_simp
  simp [h]

/-- `sup_{s ≤ u} min(|y(s)|, 1)`. -/
noncomputable def Sf (y : ℝ≥0 → ℝ) (u : ℝ≥0) : ℝ≥0∞ :=
  ⨆ s : ℝ≥0, ENNReal.ofReal (min (dist (0 : ℝ) (y (min s u))) 1)

noncomputable def G (y : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u)) * Sf y u.toNNReal

theorem Sf_le_one (y : ℝ≥0 → ℝ) (u : ℝ≥0) : Sf y u ≤ 1 :=
  iSup_le fun _ => ENNReal.ofReal_le_one.mpr (min_le_right _ _)

theorem Sf_mono (y : ℝ≥0 → ℝ) : Monotone (Sf y) := by
  intro u u' h
  refine iSup_le fun s => ?_
  refine le_iSup_of_le (min s u) ?_
  rw [min_eq_left ((min_le_right s u).trans h)]

theorem meas_Sf (y : ℝ≥0 → ℝ) :
    Measurable fun u : ℝ => ENNReal.ofReal (Real.exp (-u)) * Sf y u.toNNReal := by
  refine Measurable.mul ?_ ?_
  · exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp measurable_neg)
  · exact ((Sf_mono y).comp (fun _ _ h => Real.toNNReal_mono h)).measurable

theorem lint_exp (a : ℝ) :
    ∫⁻ u in Ioi a, ENNReal.ofReal (Real.exp (-u)) = ENNReal.ofReal (Real.exp (-a)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi a)
    (ae_of_all _ fun u => (Real.exp_pos _).le), integral_exp_neg_Ioi]

theorem G_le_one (y : ℝ≥0 → ℝ) : G y ≤ 1 := by
  have h : G y ≤ ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u)) := by
    refine lintegral_mono fun u => ?_
    calc ENNReal.ofReal (Real.exp (-u)) * Sf y u.toNNReal
        ≤ ENNReal.ofReal (Real.exp (-u)) * 1 := by gcongr; exact Sf_le_one _ _
      _ = ENNReal.ofReal (Real.exp (-u)) := mul_one _
  refine h.trans ?_
  rw [lint_exp]
  simp

theorem qtri (a b c : ℝ) : min (dist a c) 1 ≤ min (dist a b) 1 + min (dist b c) 1 := by
  have h1 := dist_triangle a b c
  have h2 := dist_nonneg (x := a) (y := b)
  have h3 := dist_nonneg (x := b) (y := c)
  rcases le_total (dist a b) 1 with hab | hab <;> rcases le_total (dist b c) 1 with hbc | hbc
  · rw [min_eq_left hab, min_eq_left hbc]; exact (min_le_left _ _).trans h1
  · rw [min_eq_left hab, min_eq_right hbc]; exact (min_le_right _ _).trans (by linarith)
  · rw [min_eq_right hab, min_eq_left hbc]; exact (min_le_right _ _).trans (by linarith)
  · rw [min_eq_right hab, min_eq_right hbc]; exact (min_le_right _ _).trans (by linarith)

theorem Sf_le (y0 y : ℝ≥0 → ℝ) (l : ℝ≥0 → ℝ≥0) (hl : Function.Surjective l) (u : ℝ≥0) :
    Sf y u ≤ Sf y0 u + dU y0 y l u := by
  refine iSup_le fun s => ?_
  obtain ⟨t, rfl⟩ := hl s
  calc ENNReal.ofReal (min (dist (0 : ℝ) (y (min (l t) u))) 1)
      ≤ ENNReal.ofReal (min (dist (0 : ℝ) (y0 (min t u))) 1
          + min (dist (y0 (min t u)) (y (min (l t) u))) 1) :=
        ENNReal.ofReal_le_ofReal (qtri _ _ _)
    _ ≤ ENNReal.ofReal (min (dist (0 : ℝ) (y0 (min t u))) 1)
          + ENNReal.ofReal (min (dist (y0 (min t u)) (y (min (l t) u))) 1) :=
        ENNReal.ofReal_add_le
    _ ≤ Sf y0 u + dU y0 y l u :=
        add_le_add (le_iSup (fun s : ℝ≥0 =>
          ENNReal.ofReal (min (dist (0 : ℝ) (y0 (min s u))) 1)) t)
          (le_iSup (fun t : ℝ≥0 =>
            ENNReal.ofReal (min (dist (y0 (min t u)) (y (min (l t) u))) 1)) t)

theorem Sf_le' (y0 y : ℝ≥0 → ℝ) (l : ℝ≥0 → ℝ≥0) (u : ℝ≥0) :
    Sf y0 u ≤ Sf y u + dU y0 y l u := by
  refine iSup_le fun t => ?_
  calc ENNReal.ofReal (min (dist (0 : ℝ) (y0 (min t u))) 1)
      ≤ ENNReal.ofReal (min (dist (0 : ℝ) (y (min (l t) u))) 1
          + min (dist (y (min (l t) u)) (y0 (min t u))) 1) :=
        ENNReal.ofReal_le_ofReal (qtri _ _ _)
    _ ≤ ENNReal.ofReal (min (dist (0 : ℝ) (y (min (l t) u))) 1)
          + ENNReal.ofReal (min (dist (y (min (l t) u)) (y0 (min t u))) 1) :=
        ENNReal.ofReal_add_le
    _ ≤ Sf y u + dU y0 y l u := by
        refine add_le_add (le_iSup (fun s : ℝ≥0 =>
          ENNReal.ofReal (min (dist (0 : ℝ) (y (min s u))) 1)) (l t)) ?_
        rw [dist_comm]
        exact le_iSup (fun t : ℝ≥0 =>
            ENNReal.ofReal (min (dist (y0 (min t u)) (y (min (l t) u))) 1)) t

theorem G_le (y0 y : ℝ≥0 → ℝ) (l : ℝ≥0 → ℝ≥0) (hl : Function.Surjective l) :
    G y ≤ G y0 + ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u)) * dU y0 y l u.toNNReal := by
  unfold G
  rw [← lintegral_add_left (meas_Sf y0)]
  refine lintegral_mono fun u => ?_
  show ENNReal.ofReal (Real.exp (-u)) * Sf y u.toNNReal
    ≤ ENNReal.ofReal (Real.exp (-u)) * Sf y0 u.toNNReal
      + ENNReal.ofReal (Real.exp (-u)) * dU y0 y l u.toNNReal
  rw [← mul_add]
  gcongr
  exact Sf_le y0 y l hl _

theorem G_le' (y0 y : ℝ≥0 → ℝ) (l : ℝ≥0 → ℝ≥0) :
    G y0 ≤ G y + ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u)) * dU y0 y l u.toNNReal := by
  unfold G
  rw [← lintegral_add_left (meas_Sf y)]
  refine lintegral_mono fun u => ?_
  show ENNReal.ofReal (Real.exp (-u)) * Sf y0 u.toNNReal
    ≤ ENNReal.ofReal (Real.exp (-u)) * Sf y u.toNNReal
      + ENNReal.ofReal (Real.exp (-u)) * dU y0 y l u.toNNReal
  rw [← mul_add]
  gcongr
  exact Sf_le' y0 y l _

/-- The test functional. -/
noncomputable def F (y : {x : ℝ≥0 → ℝ // Cadlag x}) : ℝ := (G y.1).toReal

theorem G_ne_top (y : ℝ≥0 → ℝ) : G y ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (G_le_one y)

theorem F_bdd : ∃ C : ℝ, ∀ y, |F y| ≤ C := by
  refine ⟨1, fun y => ?_⟩
  unfold F
  rw [abs_of_nonneg ENNReal.toReal_nonneg]
  have := ENNReal.toReal_mono ENNReal.one_ne_top (G_le_one y.1)
  simpa using this

theorem F_cont : @Continuous _ _ (skorokhodTopology ℝ) _ F := by
  refine continuous_def.mpr fun V hV => ?_
  intro x hx
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV (F x) hx
  refine ⟨ENNReal.ofReal δ, ENNReal.ofReal_pos.mpr hδ, fun y hy => ?_⟩
  simp only [skDist, iInf_lt_iff] at hy
  obtain ⟨l, _, hls, hlt⟩ := hy
  have hJ := (le_max_right _ _).trans_lt hlt
  have hJtop : (∫⁻ u in Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (-u)) * dU x.1 y.1 l u.toNNReal) ≠ ⊤ := hJ.ne_top
  have hJr := ENNReal.toReal_lt_of_lt_ofReal hJ
  have h1 := ENNReal.toReal_le_add (G_le x.1 y.1 l hls) (G_ne_top _) hJtop
  have h2 := ENNReal.toReal_le_add (G_le' x.1 y.1 l) (G_ne_top _) hJtop
  apply hball
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  unfold F
  constructor <;> linarith

theorem F_zero (h : Cadlag (fun _ : ℝ≥0 => (0 : ℝ))) : F ⟨fun _ => 0, h⟩ = 0 := by
  have hS : ∀ u, Sf (fun _ : ℝ≥0 => (0 : ℝ)) u = 0 := by
    intro u
    simp [Sf]
  simp [F, G, hS]

theorem F_bump (n : ℕ) (h : Cadlag (bump n)) : Real.exp (-2) ≤ F ⟨bump n, h⟩ := by
  have hS : ∀ u : ℝ, u ∈ Ioi (2 : ℝ) → (1 : ℝ≥0∞) ≤ Sf (bump n) u.toNNReal := by
    intro u hu
    have hu2 : (2 : ℝ) < u := hu
    refine le_iSup_of_le (pk n) ?_
    have hle : pk n ≤ u.toNNReal := by
      rw [Real.le_toNNReal_iff_coe_le (by linarith), pk_coe]
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have : 2 / ((n : ℝ) + 1) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      linarith
    rw [min_eq_left hle, bump_peak]
    simp
  have hG : ENNReal.ofReal (Real.exp (-2)) ≤ G (bump n) := by
    rw [← lint_exp 2]
    unfold G
    calc ∫⁻ u in Ioi (2 : ℝ), ENNReal.ofReal (Real.exp (-u))
        ≤ ∫⁻ u in Ioi (2 : ℝ), ENNReal.ofReal (Real.exp (-u)) * Sf (bump n) u.toNNReal := by
          refine setLIntegral_mono' measurableSet_Ioi fun u hu => ?_
          calc ENNReal.ofReal (Real.exp (-u)) = ENNReal.ofReal (Real.exp (-u)) * 1 :=
                (mul_one _).symm
            _ ≤ ENNReal.ofReal (Real.exp (-u)) * Sf (bump n) u.toNNReal := by
                gcongr
                exact hS u hu
      _ ≤ ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u)) * Sf (bump n) u.toNNReal :=
          lintegral_mono_set (Ioi_subset_Ioi (by norm_num))
  have := ENNReal.toReal_mono (G_ne_top (bump n)) hG
  rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at this

end OMA.MO327701

open MeasureTheory Filter OMA.S_mo_327701 OMA.MO327701 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_327701.main) := by
  intro H
  have hz : Cadlag (fun _ : NNReal => (0 : ℝ)) := cadlag_of_continuous continuous_const
  have hb : ∀ n, Cadlag (bump n) := fun n => cadlag_of_continuous (bump_continuous n)
  have h := H Unit ℝ (Measure.dirac ()) (fun n _ => ⟨bump n, hb n⟩) (fun _ => ⟨fun _ => 0, hz⟩)
    (fun _ _ => measurable_const) (fun _ => measurable_const) (fun _ => continuous_const)
    (by
      intro k t _ _ φ
      simp only [integral_dirac]
      exact (φ.continuous.tendsto _).comp (tendsto_pi_nhds.mpr fun i => bump_tendsto (t i)))
    F F_bdd F_cont
  simp only [integral_dirac] at h
  rw [F_zero hz] at h
  have hge : Real.exp (-2) ≤ 0 := ge_of_tendsto' h (fun n => F_bump n (hb n))
  exact absurd hge (not_le.mpr (Real.exp_pos _))
