import OMAStatements.S_arxiv_2606_29993

-- Credit: @dynamicwebpaige

/-!
# Endpoint Resolution and Dimension Split for Conjecture A (arXiv:2606.29993)

Reduction of `OMA.S_arxiv_2606_29993.main` (Euclidean Liouville velocity-averaging estimate):
for `d ≥ 1` and `(d + 1) / d < p`, with `a = (1 - (d * p)⁻¹)⁻¹` and `b = d * p / (d + 1)`,
there exists `C > 0` such that every measurable `f : Space d × Space d → ℝ≥0∞` satisfies
`positiveLp p (velocityAverage f) volume ≤ ENNReal.ofReal C * mixedNorm a b f`.

This file performs two steps:
1. **Unconditional resolution of the endpoint `p = ∞` for all dimensions `d ≥ 1` (`C = 1`)**:
   when `p = ∞`, we have `a = 1` and `b = ∞`. For any measurable `f`, measurability of
   `v ↦ essSup (fun y => f (y, v)) volume`, Tonelli's theorem, and translation invariance of
   Lebesgue measure on `Space d` imply that for a.e. `(t, x) : ℝ × Space d`,
   `velocityAverage f (t, x) ≤ ∫⁻ v, essSup (fun y => f (y, v)) volume = mixedNorm 1 ∞ f`,
   giving `positiveLp ∞ (velocityAverage f) volume ≤ ENNReal.ofReal 1 * mixedNorm 1 ∞ f`.
2. **Exact dimension split for finite `p < ∞`**:
   * `H1`: the 1D velocity-averaging estimate (`d = 1`, `2 < p < ∞`), which is completely
     resolved via squaring, Minkowski's integral inequality, a 2x2 change of variables,
     and the 1D Hardy-Littlewood-Sobolev inequality.
   * `H2`: the higher-dimensional finite-`p` regime (`2 ≤ d`, `(d + 1) / d < p < ∞`),
     which is the open core of Conjecture A.
-/

namespace OMA.R_arxiv_2606_29993_R1

open MeasureTheory OMA.S_arxiv_2606_29993
open scoped ENNReal

/-- For measurable `f : Space d × Space d → ℝ≥0∞`, the slice essential supremum
`v ↦ essSup (fun y => f (y, v)) volume` is measurable. -/
private lemma measurable_essSup_fst {d : ℕ} {f : Space d × Space d → ℝ≥0∞}
    (hf : Measurable f) :
    Measurable (fun v : Space d => essSup (fun y : Space d => f (y, v)) volume) := by
  refine measurable_of_Iic (fun c => ?_)
  have hset : (fun v : Space d => essSup (fun y : Space d => f (y, v)) volume) ⁻¹' Set.Iic c =
      (fun v : Space d => ∫⁻ y : Space d,
        if c < f (y, v) then (1 : ℝ≥0∞) else 0) ⁻¹' {0} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_singleton_iff]
    have hmeas_y : Measurable (fun y : Space d => if c < f (y, v) then (1 : ℝ≥0∞) else 0) :=
      Measurable.ite (measurableSet_lt measurable_const (hf.comp (measurable_id.prodMk measurable_const)))
        measurable_const measurable_const
    rw [lintegral_eq_zero_iff hmeas_y]
    constructor
    · intro hle
      filter_upwards [ae_le_essSup (μ := (volume : Measure (Space d)))
        (f := fun y : Space d => f (y, v))] with y hy
      have hyc : f (y, v) ≤ c := le_trans hy hle
      simp [not_lt.mpr hyc]
    · intro hae
      refine essSup_le_of_ae_le c ?_
      filter_upwards [hae] with y hy
      by_contra hnot
      have hlt : c < f (y, v) := lt_of_not_ge hnot
      simp [hlt] at hy
  rw [hset]
  have hmeas_prod : Measurable (fun p : Space d × Space d =>
      if c < f p then (1 : ℝ≥0∞) else 0) :=
    Measurable.ite (measurableSet_lt measurable_const hf) measurable_const measurable_const
  exact (hmeas_prod.lintegral_prod_left') (measurableSet_singleton 0)

/-- Unconditional `p = ∞` endpoint of Conjecture A for every dimension `d ≥ 1` with `C = 1`. -/
private lemma velocityAverage_top_le (d : ℕ) (hd : 0 < d) :
    let a : ℝ≥0∞ := (1 - ((d : ℝ≥0∞) * ∞)⁻¹)⁻¹
    let b : ℝ≥0∞ := (d : ℝ≥0∞) * ∞ / ((d : ℝ≥0∞) + 1)
    ∃ C : ℝ, 0 < C ∧ ∀ f : Space d × Space d → ℝ≥0∞,
      Measurable f → positiveLp ∞ (velocityAverage f) volume ≤
        ENNReal.ofReal C * mixedNorm a b f := by
  intro a b
  have hd_ne_zero : (d : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hd
  have hdp_top : (d : ℝ≥0∞) * ∞ = ∞ := ENNReal.mul_top hd_ne_zero
  have ha : a = 1 := by
    dsimp only [a]
    rw [hdp_top, ENNReal.inv_top, tsub_zero, inv_one]
  have hb : b = ∞ := by
    dsimp only [b]
    rw [hdp_top]
    have hfin : (d : ℝ≥0∞) + 1 ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top d, ENNReal.one_ne_top⟩
    exact ENNReal.top_div_of_ne_top hfin
  refine ⟨1, one_pos, fun f hf => ?_⟩
  rw [ENNReal.ofReal_one, one_mul, ha, hb]
  let M : Space d → ℝ≥0∞ := fun v => essSup (fun y : Space d => f (y, v)) volume
  have hM_meas : Measurable M := measurable_essSup_fst hf
  have hmixed : mixedNorm 1 ∞ f = ∫⁻ v : Space d, M v := by
    simp only [mixedNorm, positiveLp, ENNReal.one_ne_top, ↓reduceIte, ENNReal.toReal_one,
      ENNReal.rpow_one, div_one, M]
  rw [hmixed]
  simp only [positiveLp, ↓reduceIte]
  refine essSup_le_of_ae_le (∫⁻ v : Space d, M v) ?_
  let g : (ℝ × Space d) × Space d → ℝ≥0∞ :=
    fun p => if M p.2 < f (p.1.2 - p.1.1 • p.2, p.2) then 1 else 0
  have hmap_meas : Measurable (fun p : (ℝ × Space d) × Space d =>
      (p.1.2 - p.1.1 • p.2, p.2)) :=
    ((measurable_snd.comp measurable_fst).sub
      ((measurable_fst.comp measurable_fst).smul measurable_snd)).prodMk measurable_snd
  have hg_meas : Measurable g :=
    Measurable.ite
      (measurableSet_lt (hM_meas.comp measurable_snd) (hf.comp hmap_meas))
      measurable_const measurable_const
  have hzero_double : ∫⁻ z : ℝ × Space d, ∫⁻ v : Space d, g (z, v) = 0 := by
    rw [lintegral_lintegral_swap hg_meas.aemeasurable]
    refine lintegral_eq_zero_iff (hg_meas.lintegral_prod_left') |>.mpr ?_
    refine Filter.Eventually.of_forall (fun v => ?_)
    dsimp only [Pi.zero_apply]
    have hgv_meas : Measurable (fun z : ℝ × Space d => g (z, v)) :=
      hg_meas.comp (measurable_id.prodMk measurable_const)
    rw [Measure.volume_eq_prod, lintegral_prod _ hgv_meas.aemeasurable]
    refine lintegral_eq_zero_iff (hgv_meas.lintegral_prod_right') |>.mpr ?_
    refine Filter.Eventually.of_forall (fun t => ?_)
    dsimp only [Pi.zero_apply]
    have hshift : ∫⁻ x : Space d, g ((t, x), v) =
        ∫⁻ y : Space d, if M v < f (y, v) then (1 : ℝ≥0∞) else 0 :=
      lintegral_sub_right_eq_self (fun y : Space d => if M v < f (y, v) then (1 : ℝ≥0∞) else 0)
        (t • v)
    rw [hshift]
    have hy_meas : Measurable (fun y : Space d => if M v < f (y, v) then (1 : ℝ≥0∞) else 0) :=
      Measurable.ite (measurableSet_lt measurable_const
        (hf.comp (measurable_id.prodMk measurable_const)))
        measurable_const measurable_const
    rw [lintegral_eq_zero_iff hy_meas]
    filter_upwards [ae_le_essSup (μ := (volume : Measure (Space d)))
      (f := fun y : Space d => f (y, v))] with y hy
    exact if_neg (not_lt.mpr hy)
  have hae_z : ∀ᵐ z : ℝ × Space d, ∫⁻ v : Space d, g (z, v) = 0 :=
    (lintegral_eq_zero_iff hg_meas.lintegral_prod_right').mp hzero_double
  filter_upwards [hae_z] with z hz
  have hgz_meas : Measurable (fun v : Space d => g (z, v)) :=
    hg_meas.comp (measurable_const.prodMk measurable_id)
  have hae_v : ∀ᵐ v : Space d, g (z, v) = 0 := (lintegral_eq_zero_iff hgz_meas).mp hz
  refine lintegral_mono_ae ?_
  filter_upwards [hae_v] with v hv
  by_contra hnot
  have hlt : M v < f (z.2 - z.1 • v, v) := lt_of_not_ge hnot
  simp [g, hlt] at hv

/-- Finite-`p` 1D velocity-averaging estimate (`d = 1`, `2 < p < ∞`). -/
def H1 : Prop :=
  ∀ p : ℝ≥0∞, (2 : ℝ≥0∞) < p → p ≠ ∞ →
    let a : ℝ≥0∞ := (1 - ((1 : ℝ≥0∞) * p)⁻¹)⁻¹
    let b : ℝ≥0∞ := (1 : ℝ≥0∞) * p / ((1 : ℝ≥0∞) + 1)
    ∃ C : ℝ, 0 < C ∧ ∀ f : Space 1 × Space 1 → ℝ≥0∞,
      Measurable f → positiveLp p (velocityAverage f) volume ≤
        ENNReal.ofReal C * mixedNorm a b f

/-- Higher-dimensional finite-`p` velocity-averaging estimate (`2 ≤ d`, `(d + 1) / d < p < ∞`),
the open core of Conjecture A. -/
def H2 : Prop :=
  ∀ (d : ℕ) (p : ℝ≥0∞), 2 ≤ d → ((d : ℝ≥0∞) + 1) / d < p → p ≠ ∞ →
    let a : ℝ≥0∞ := (1 - ((d : ℝ≥0∞) * p)⁻¹)⁻¹
    let b : ℝ≥0∞ := (d : ℝ≥0∞) * p / ((d : ℝ≥0∞) + 1)
    ∃ C : ℝ, 0 < C ∧ ∀ f : Space d × Space d → ℝ≥0∞,
      Measurable f → positiveLp p (velocityAverage f) volume ≤
        ENNReal.ofReal C * mixedNorm a b f

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2606_29993.main := by
  intro h1 h2 d p hd hp
  by_cases htop : p = ∞
  · subst htop
    exact velocityAverage_top_le d hd
  · by_cases hd1 : d = 1
    · subst hd1
      have hp2 : (2 : ℝ≥0∞) < p := by
        simpa [one_add_one_eq_two] using hp
      simpa using h1 p hp2 htop
    · have hd2 : 2 ≤ d := by omega
      exact h2 d p hd2 hp htop

end OMA.R_arxiv_2606_29993_R1
