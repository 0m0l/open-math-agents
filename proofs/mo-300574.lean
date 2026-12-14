import OMAStatements.S_mo_300574
import Mathlib

/-!
The strong law gives a full-measure set of sequences with the same limiting average.
Sums of two such sequences have a fixed limiting average, while adding a positive
constant shifts that limit.
-/

open OMA.S_mo_300574 MeasureTheory ProbabilityTheory Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300574.main) := by
  classical
  intro h
  let _ : IsProbabilityMeasure cubeMeasure := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => unif)))
  let X := fun (i : ℕ) (x : ℕ → ℝ) => x i
  have hp (i : ℕ) : MeasurePreserving (X i) cubeMeasure unif :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => unif) i
  have hi : Integrable (X 0) cubeMeasure :=
    (hp 0).integrable_comp_of_integrable (g := id)
      (show Integrable id unif from continuous_id.integrableOn_Icc)
  have hind : iIndepFun X cubeMeasure :=
    iIndepFun_infinitePi (P := fun _ : ℕ => unif) (X := fun _ => id) (fun _ => measurable_id)
  have hd (i : ℕ) : IdentDistrib (X i) (X 0) cubeMeasure cubeMeasure :=
    ⟨(hp i).measurable.aemeasurable, (hp 0).measurable.aemeasurable, (hp i).map_eq.trans (hp 0).map_eq.symm⟩
  let m := ∫ x, X 0 x ∂cubeMeasure
  let avg (x : ℕ → ℝ) (n : ℕ) := (∑ i ∈ Finset.range n, x i) / (n : ℝ)
  have havg : ∀ᵐ x ∂cubeMeasure, Tendsto (avg x) atTop (nhds m) :=
    strong_law_ae_real X hi (fun _ _ hij => hind.indepFun hij) hd
  have hc : ∀ᵐ x ∂cubeMeasure, x ∈ cube (1/2) := by
    apply ae_all_iff.mpr
    intro i
    have hu : ∀ᵐ t ∂unif, t ∈ Set.Icc (-1/2 : ℝ) (1/2) := ae_restrict_mem measurableSet_Icc
    have hx := (hp i).quasiMeasurePreserving.tendsto_ae.eventually hu
    filter_upwards [hx] with x hx
    exact abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  obtain ⟨A, hA, meas, hsub⟩ := (hc.and havg).exists_measurable_mem
  have hpA : 0 < cubeMeasure A := by rw [(mem_ae_iff_prob_eq_one meas).mp hA]; norm_num
  have hcube : A ⊆ cube (1/2) := fun x hx => (hsub x hx).1
  obtain ⟨s, _, ε, hε, hall⟩ := h A A meas meas hcube hcube hpA hpA
  have hsum (u : ℕ → ℝ) (hu : u ∈ cube 1) :
      Tendsto (avg (s + ε • u)) atTop (nhds (m + m)) := by
    obtain ⟨a, ha, b, hb, hab⟩ := hall u hu
    rw [hab]
    simpa only [avg, Pi.add_apply, Finset.sum_add_distrib, add_div] using ((hsub a ha).2.add (hsub b hb).2)
  have h0 : Tendsto (avg s) atTop (nhds (m + m)) := by
    simpa using hsum 0 (by intro i; norm_num)
  have h1 := hsum (fun _ => 1) (by intro i; norm_num)
  have hadd : Tendsto (avg (s + ε • (fun _ => 1))) atTop (nhds ((m + m) + ε)) := by
    refine Tendsto.congr' ?_ (h0.add (tendsto_const_nhds (x := ε)))
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    simp [avg, Finset.sum_add_distrib, add_div, hn']
  have := tendsto_nhds_unique h1 hadd
  linarith
