import OMAStatements.S_mo_301884
import Mathlib

open MeasureTheory Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_301884.main := by
  intro N C lam hinj mu σ B hlm hls hms a0 r ha hr hdec hrb hint H
  have hB : 0 ≤ B := by
    have := hrb 1 ⟨one_pos, le_rfl⟩
    simp at this
    exact (norm_nonneg _).trans this
  have hcp : ∀ s : ℂ, ∀ m : Measure ℝ, m ≤ volume.restrict (Ioi 0) →
      AEStronglyMeasurable (fun t : ℝ => (t:ℂ)^(s-2)) m := by
    intro s m hm
    refine AEStronglyMeasurable.mono_measure ?_ hm
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t ht
    exact (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr (ne_of_gt ht))).continuousWithinAt
  have m1 : volume.restrict (Ioc (0:ℝ) 1) ≤ volume.restrict (Ioi 0) :=
    Measure.restrict_mono Ioc_subset_Ioi_self le_rfl
  have m2 : volume.restrict (Ioi (1:ℝ)) ≤ volume.restrict (Ioi 0) :=
    Measure.restrict_mono (Ioi_subset_Ioi zero_le_one) le_rfl
  have b1 : ∀ s : ℂ, ∀ a : ℝ, a ≤ s.re → ∀ t ∈ Ioc (0:ℝ) 1,
      ‖(t:ℂ)^(s-2) * r t‖ ≤ B * t^(a-2+mu) := by
    intro s a has t ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
    have e : (s-2).re = s.re - 2 := by simp
    rw [e]
    calc t^(s.re-2) * ‖r t‖ ≤ t^(a-2) * (B * t^mu) := by
          apply mul_le_mul (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith)) (hrb t ht)
            (norm_nonneg _) (Real.rpow_nonneg ht.1.le _)
      _ = B * t^(a-2+mu) := by rw [Real.rpow_add ht.1 (a-2)]; ring
  have b2 : ∀ s : ℂ, s.re ≤ σ → ∀ t ∈ Ioi (1:ℝ),
      ‖(t:ℂ)^(s-2) * a0 t‖ ≤ t^(σ-2) * ‖a0 t‖ := by
    intro s hs t ht
    have t0 : (0:ℝ) < t := lt_trans one_pos ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos t0]
    have e : (s-2).re = s.re - 2 := by simp
    rw [e]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (le_of_lt ht) (by linarith)) (norm_nonneg _)
  have gint : ∀ a : ℝ, 1 - mu < a → IntegrableOn (fun t : ℝ => B * t^(a-2+mu)) (Ioc 0 1) := by
    intro a h
    have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := a-2+mu) (by linarith)
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 this).const_mul B
  have m3 : ∀ s : ℂ, AEStronglyMeasurable (fun t : ℝ => (t:ℂ)^(s-2) * r t) (volume.restrict (Ioc 0 1)) :=
    fun s => (hcp s _ m1).mul hr
  have m4 : ∀ s : ℂ, AEStronglyMeasurable (fun t : ℝ => (t:ℂ)^(s-2) * a0 t) (volume.restrict (Ioi 1)) :=
    fun s => (hcp s _ m2).mul (ha.mono_measure m2)
  have i1 : ∀ s : ℂ, 1 - mu < s.re → IntegrableOn (fun t : ℝ => (t:ℂ)^(s-2) * r t) (Ioc 0 1) := by
    intro s h
    refine Integrable.mono' (gint s.re h) (m3 s) ?_
    exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ (b1 s s.re le_rfl))
  have i2 : ∀ s : ℂ, s.re ≤ σ → IntegrableOn (fun t : ℝ => (t:ℂ)^(s-2) * a0 t) (Ioi 1) := by
    intro s h
    refine Integrable.mono' hint (m4 s) ?_
    exact (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ (b2 s h))
  have cont : ∀ s0 : ℂ, 1 - mu < s0.re → s0.re < σ → ContinuousAt H s0 := by
    intro s0 h1 h2
    obtain ⟨a, a1, a2⟩ := exists_between h1
    have U : ∀ᶠ s : ℂ in 𝓝 s0, a < s.re ∧ s.re < σ :=
      (Complex.continuous_re.continuousAt.eventually_const_lt a2).and
        (Complex.continuous_re.continuousAt.eventually_lt_const h2)
    have cc : ∀ t : ℝ, 0 < t → ∀ c : ℂ, ContinuousAt (fun s : ℂ => (t:ℂ)^(s-2) * c) s0 := by
      intro t ht c
      refine ContinuousAt.mul ?_ continuousAt_const
      exact (continuousAt_id.sub continuousAt_const).const_cpow
        (Or.inl (by exact_mod_cast ht.ne'))
    refine ContinuousAt.add ?_ ?_
    · refine continuousAt_of_dominated (bound := fun t => B * t^(a-2+mu))
        (Eventually.of_forall m3) ?_ (gint a a1) ?_
      · filter_upwards [U] with s hs
        exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ (b1 s a hs.1.le))
      · exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => cc t ht.1 _)
    · refine continuousAt_of_dominated (bound := fun t => t^(σ-2) * ‖a0 t‖)
        (Eventually.of_forall m4) ?_ hint ?_
      · filter_upwards [U] with s hs
        exact (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ (b2 s hs.2.le))
      · exact (ae_restrict_iff' measurableSet_Ioi).2
          (ae_of_all _ fun t ht => cc t (lt_trans one_pos ht) _)
  refine ⟨?_, cont, ?_⟩
  · intro s h1 h2 h3
    have hre : ∀ j, -1 < (s - 2 + (lam j : ℂ)).re := by
      intro j
      have := h3 j
      simp
      linarith
    have pi : ∀ j, IntegrableOn (fun t : ℝ => C j * (t:ℂ)^(s-2+(lam j:ℂ))) (Ioc 0 1) := by
      intro j
      have := intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := 1) (hre j)
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 this).const_mul (C j)
    have pv : ∀ j, ∫ t in Ioc (0:ℝ) 1, C j * (t:ℂ)^(s-2+(lam j:ℂ)) = C j / (s - (1 - (lam j:ℂ))) := by
      intro j
      rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
        integral_cpow (Or.inl (hre j))]
      have e : s - 2 + (lam j:ℂ) + 1 = s - (1 - (lam j:ℂ)) := by ring
      have ne : s - (1 - (lam j:ℂ)) ≠ 0 := by
        intro h
        have := congrArg Complex.re h
        simp at this
        have := h3 j
        linarith
      rw [e]
      simp [Complex.zero_cpow ne, div_eq_mul_inv]
    have eq : EqOn (fun t : ℝ => (t:ℂ)^(s-2) * a0 t)
        (fun t : ℝ => (∑ j, C j * (t:ℂ)^(s-2+(lam j:ℂ))) + (t:ℂ)^(s-2) * r t) (Ioc 0 1) := by
      intro t ht
      have t0 : (t:ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
      simp only [hdec t ht, mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.cpow_add _ _ t0]; ring
    have si : IntegrableOn (fun t : ℝ => ∑ j, C j * (t:ℂ)^(s-2+(lam j:ℂ))) (Ioc 0 1) :=
      integrable_finset_sum _ fun j _ => pi j
    have i3 : IntegrableOn (fun t : ℝ => (t:ℂ)^(s-2) * a0 t) (Ioc 0 1) :=
      (si.add (i1 s h1)).congr_fun eq.symm measurableSet_Ioc
    have U : Ioc (0:ℝ) 1 ∪ Ioi 1 = Ioi 0 := Ioc_union_Ioi_eq_Ioi zero_le_one
    have i4 := i3.union (i2 s h2.le)
    rw [U] at i4
    refine ⟨i4, ?_, ?_⟩
    · rw [← U, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi i3 (i2 s h2.le),
        setIntegral_congr_fun measurableSet_Ioc eq, integral_add si (i1 s h1),
        integral_finset_sum _ fun j _ => pi j]
      simp only [pv, H]
      ring
    · refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have t0 : (t:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ht)
      have e : s - 1 = (s - 2) + 1 := by ring
      simp only [e, Complex.cpow_add _ _ t0, Complex.cpow_one]
      field_simp
  · intro j0
    set p : ℂ := 1 - (lam j0 : ℂ) with hp
    have hc : ContinuousAt H p := by
      apply cont
      · simp [hp]; exact hlm j0
      · have := hls j0
        simpa [hp] using this
    have key : Tendsto (fun s : ℂ => C j0 + (s - p) *
        ((∑ j ∈ Finset.univ.erase j0, C j / (s - (1 - (lam j : ℂ)))) + H s)) (𝓝 p) (𝓝 (C j0)) := by
      have : ContinuousAt (fun s : ℂ => C j0 + (s - p) *
          ((∑ j ∈ Finset.univ.erase j0, C j / (s - (1 - (lam j : ℂ)))) + H s)) p := by
        refine continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul (ContinuousAt.add ?_ hc))
        refine tendsto_finset_sum _ fun j hj => ?_
        refine continuousAt_const.div (continuousAt_id.sub continuousAt_const) ?_
        intro h
        apply (Finset.mem_erase.1 hj).1
        apply hinj
        have h' : (lam j : ℂ) = (lam j0 : ℂ) := by
          simp only [id_eq, hp] at h
          linear_combination h
        exact_mod_cast h'
      simpa using this.tendsto
    refine (key.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have ne : s - p ≠ 0 := sub_ne_zero.2 hs
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0), ← hp]
    field_simp
    ring
