import OMAStatements.S_mo_246798

open Filter MeasureTheory OMA.S_mo_246798
open scoped ENNReal

namespace OMA.P_mo_246798

noncomputable def koopman {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {σ : Ω → Ω} (hσ : MeasurePreserving σ μ μ) : PositiveDS μ where
  op := Lp.compMeasurePreservingₗ ℂ σ hσ
  positive := by
    intro f hf
    have heq := Lp.coeFn_compMeasurePreserving f hσ
    filter_upwards [heq, hσ.quasiMeasurePreserving.ae hf] with x hx hpos
    change Lp.compMeasurePreserving σ hσ f x = f (σ x) at hx
    change (Lp.compMeasurePreserving σ hσ f x).im = 0 ∧
      0 ≤ (Lp.compMeasurePreserving σ hσ f x).re
    rw [hx]
    exact hpos
  contractive := by
    intro r _ f
    change eLpNorm (Lp.compMeasurePreserving σ hσ f : Ω → ℂ) r μ ≤ eLpNorm f r μ
    rw [eLpNorm_congr_ae (Lp.coeFn_compMeasurePreserving f hσ),
      eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f) hσ]

lemma koopman_orbit {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {σ : Ω → Ω} (hσ : MeasurePreserving σ μ μ) {X : Ω → ℂ} (hX : MemLp X 1 μ) :
    OrbitRep (koopman hσ) X (fun k => X ∘ σ^[k]) := by
  refine ⟨hX, rfl, fun k => ?_⟩
  change X ∘ σ^[k] =ᵐ[μ] ((Lp.compMeasurePreserving σ hσ)^[k] (hX.toLp X) : Ω → ℂ)
  rw [Lp.compMeasurePreserving_iterate hσ]
  exact ((hσ.iterate k).quasiMeasurePreserving.ae_eq_comp hX.coeFn_toLp).symm.trans
    (Lp.coeFn_compMeasurePreserving (hX.toLp X) (hσ.iterate k)).symm

def shift : ℕ → ℕ
  | 0 => 0
  | k + 1 => k + 2

lemma shift_preserving : MeasurePreserving shift (Measure.dirac 0) (Measure.dirac 0) := by
  refine ⟨measurable_of_countable _, ?_⟩
  rw [Measure.map_dirac]
  rfl

def observation : ℕ → ℂ
  | 0 => 0
  | k + 1 => 2 * (k : ℂ) + 1

lemma observation_memLp (r : ℝ≥0∞) : MemLp observation r (Measure.dirac 0) :=
  (memLp_congr_ae (ae_eq_dirac observation)).2 (memLp_const (observation 0))

lemma shift_iterate_one (k : ℕ) : shift^[k] 1 = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    rfl

lemma sum_odd (n : ℕ) : (∑ k ∈ Finset.range n, (2 * (k : ℂ) + 1)) = (n : ℂ)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

end OMA.P_mo_246798

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_246798.main) := by
  open OMA.P_mo_246798 in
  intro h
  let μ : Measure ℕ := Measure.dirac 0
  have hX (r : ℝ≥0∞) : MemLp (fun _ : ℕ => (1 : ℂ)) r μ := memLp_const 1
  let hid := MeasurePreserving.id μ
  have hF : OrbitRep (koopman hid) (fun _ => 1) (fun _ _ => 1) :=
    koopman_orbit hid (hX 1)
  obtain ⟨S, -, hS, hReturn⟩ :=
    h ℕ μ (koopman hid) 2 (by norm_num) (fun _ => 1) (hX _) (fun _ _ => 1) hF
  have hx : 0 ∈ S := by
    by_contra hnot
    have : μ S = 0 := by simp [μ, hnot]
    exact zero_ne_one (this.symm.trans hS)
  obtain ⟨c, hc⟩ := hReturn ℕ μ (koopman shift_preserving) observation (observation_memLp _)
    (fun k => observation ∘ shift^[k]) (koopman_orbit shift_preserving (observation_memLp 1))
    0 hx 1
  have havg (n : ℕ) :
      (∑ k ∈ Finset.range n, (1 : ℂ) * observation (shift^[k] 1)) / (n : ℂ) = (n : ℂ) := by
    simp only [one_mul, shift_iterate_one, observation, sum_odd]
    by_cases hn : n = 0
    · simp [hn]
    · apply (div_eq_iff (Nat.cast_ne_zero.mpr hn)).2
      ring
  change Tendsto (fun n : ℕ =>
    (∑ k ∈ Finset.range n, (1 : ℂ) * observation (shift^[k] 1)) / (n : ℂ)) atTop (nhds c) at hc
  simp only [havg] at hc
  have hre : Tendsto (fun n : ℕ => (n : ℝ)) atTop (nhds c.re) := by
    simpa [Function.comp_def] using (Complex.continuous_re.tendsto c).comp hc
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_natCast_atTop_atTop c.re hre
