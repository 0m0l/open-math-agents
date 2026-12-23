/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @ihor-sokoliuk (upstream commit 60743c095e2d578520dcf51317458e81573a9ff1).
Proof from @MattGaiser (PR #184671, commit bfff0b5c9a58e12044dbfe416995c73af2e8a685).
Source: https://github.com/MattGaiser/open-math-agents/blob/bfff0b5c9a58e12044dbfe416995c73af2e8a685/proofs/arxiv-2502.11805.lean
Changes: added source attribution, normalized line endings, and removed two redundant change tactics.
-/

import OMAStatements.S_arxiv_2502_11805

-- Proof by MattGaiser. The profile is incompatible with domain inclusion.

open MeasureTheory Set Filter
open scoped ENNReal Interval Topology
noncomputable section
namespace X1Plunge
open OMA.S_arxiv_2502_11805

private theorem gaussian_sq : Integrable (fun t : ℝ => gaussian t ^ 2) := by
  have h := (integrable_exp_neg_mul_sq (by positivity : 0 < 2 * Real.pi)).const_mul
    (((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 2)
  convert h using 1
  funext t
  rw [gaussian, mul_pow]
  congr 1
  rw [sq, ← Real.exp_add]
  congr 1
  ring

private theorem transform_meas (f : Signals) : StronglyMeasurable (stft f) := by
  let g (p : ℂ × ℝ) : ℂ := f p.2 * (gaussian (p.2 - p.1.re) : ℂ) *
    Complex.exp ((-2 * Real.pi * p.2 * p.1.im : ℝ) * Complex.I)
  have hf : StronglyMeasurable (fun p : ℂ × ℝ => f p.2) :=
    (Lp.stronglyMeasurable f).comp_measurable measurable_snd
  have hg : StronglyMeasurable g := by
    dsimp [g, gaussian]
    exact (hf.mul (by fun_prop)).mul (by fun_prop)
  exact hg.integral_prod_right'

private theorem transform_bound (f : Signals) (z : ℂ) :
    ‖stft f z‖ ≤ ‖f‖ ^ 2 + ∫ t : ℝ, gaussian t ^ 2 := by
  have hf := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  have hg := gaussian_sq.comp_sub_right z.re
  have hnorm : (∫ t : ℝ, ‖f t‖ ^ 2) = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (x := f), L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  calc
    ‖stft f z‖ ≤ ∫ t : ℝ, ‖f t‖ ^ 2 + gaussian (t - z.re) ^ 2 := by
      apply norm_integral_le_of_norm_le (hf.add hg)
      apply ae_of_all
      intro t
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      change ‖f t‖ * |gaussian (t-z.re)| ≤ ‖f t‖ ^ 2 + gaussian (t-z.re) ^ 2
      nlinarith [sq_nonneg (‖f t‖ - |gaussian (t-z.re)|),
        sq_abs (gaussian (t-z.re)), sq_nonneg ‖f t‖, sq_nonneg (gaussian (t-z.re))]
    _ = _ := by rw [integral_add hf hg, hnorm, integral_sub_right_eq_self (fun t => gaussian t ^ 2)]

private theorem transform_integrable (f : Signals) {T : Set ℂ} (hT : IsCompact T) :
    IntegrableOn (fun z : ℂ => ‖stft f z‖ ^ 2) T := by
  let b := ‖f‖ ^ 2 + ∫ t : ℝ, gaussian t ^ 2
  have hc : IntegrableOn (fun _ : ℂ => b ^ 2) T :=
    integrableOn_const hT.measure_lt_top.ne
  apply hc.mono' ((transform_meas f).norm.pow _).aestronglyMeasurable
  apply ae_of_all
  intro z
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (transform_bound f z) _

private theorem energy_mono {A B : Set ℂ} (h : A ⊆ B) (hB : IsCompact B) (f : Signals) :
    energy A f ≤ energy B f := by
  exact setIntegral_mono_set (transform_integrable f hB) (ae_of_all _ fun _ => sq_nonneg _)
    h.eventuallyLE

private theorem energy_upper {B : Set ℂ} (hB : IsCompact B) {f : Signals} (hf : ‖f‖ = 1) :
    energy B f ≤ ∫ _ : ℂ in B, (1 + ∫ t : ℝ, gaussian t ^ 2) ^ 2 := by
  apply integral_mono (transform_integrable f hB) (integrableOn_const hB.measure_lt_top.ne)
  intro z
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa [hf] using transform_bound f z

private def vals (B : Set ℂ) (E : Submodule ℂ Signals) : Set ℝ :=
  {v | ∃ f ∈ E, ‖f‖ = 1 ∧ v = energy B f}

private theorem vals_lower (B : Set ℂ) (E : Submodule ℂ Signals) : BddBelow (vals B E) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨f, _, _, rfl⟩
  exact integral_nonneg fun _ => sq_nonneg _

private theorem vals_mono {A B : Set ℂ} (h : A ⊆ B) (hB : IsCompact B) (E : Submodule ℂ Signals) :
    sInf (vals A E) ≤ sInf (vals B E) := by
  by_cases he : (vals B E).Nonempty
  · apply le_csInf he
    rintro _ ⟨f, hf, hn, rfl⟩
    exact (csInf_le (vals_lower A E) ⟨f,hf,hn,rfl⟩).trans (energy_mono h hB f)
  · have h' : ¬ (vals A E).Nonempty := by
      rintro ⟨_, f, hf, hn, -⟩
      exact he ⟨_, f, hf, hn, rfl⟩
    rw [not_nonempty_iff_eq_empty.mp h', not_nonempty_iff_eq_empty.mp he]

private theorem eig_mono {A B : Set ℂ} (h : A ⊆ B) (hB : IsCompact B) (k : ℕ) :
    eigenvalue A k ≤ eigenvalue B k := by
  classical
  let F (D : Set ℂ) : Set ℝ := {a | ∃ E : Submodule ℂ Signals, FiniteDimensional ℂ E ∧
    Module.finrank ℂ E = k + 1 ∧ a = sInf (vals D E)}
  change sSup (F A) ≤ sSup (F B)
  have hb : BddAbove (F B) := by
    refine ⟨max 0 (∫ _ : ℂ in B, (1 + ∫ t : ℝ, gaussian t ^ 2) ^ 2), ?_⟩
    rintro _ ⟨E, _, _, rfl⟩
    by_cases he : (vals B E).Nonempty
    · obtain ⟨v, hv⟩ := he
      obtain ⟨f, hf, hn, eq⟩ := hv
      exact ((csInf_le (vals_lower B E) ⟨f,hf,hn,rfl⟩).trans
        (energy_upper hB hn)).trans (le_max_right _ _)
    · rw [not_nonempty_iff_eq_empty.mp he, Real.sInf_empty]
      exact le_max_left _ _
  by_cases ha : (F A).Nonempty
  · apply csSup_le ha
    rintro _ ⟨E, hf, hr, rfl⟩
    exact (vals_mono h hB E).trans (le_csSup hb ⟨E,hf,hr,rfl⟩)
  · have h' : ¬ (F B).Nonempty := by
      rintro ⟨_, E, hf, hr, -⟩
      exact ha ⟨_, E, hf, hr, rfl⟩
    rw [not_nonempty_iff_eq_empty.mp h', not_nonempty_iff_eq_empty.mp ha]

private theorem erfc_anti : StrictAnti erfc := by
  intro a b hab
  have hc : Continuous (fun t : ℝ => Real.exp (-t ^ 2)) := by fun_prop
  have h := intervalIntegral.integral_pos hab hc.continuousOn
    (fun t _ => (Real.exp_pos _).le) ⟨a, ⟨le_rfl, hab.le⟩, Real.exp_pos _⟩
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 a) (hc.intervalIntegrable (μ := volume) a b)
  dsimp [erfc]
  have ht : 0 < 2 / Real.sqrt Real.pi := by positivity
  apply sub_lt_sub_left
  apply mul_lt_mul_of_pos_left _ ht
  linarith

private def box (a b c d : ℝ) : Set ℂ := Complex.reProdIm (Icc a b) (Icc c d)

private theorem box_mem {a b c d : ℝ} {z : ℂ} :
    z ∈ box a b c d ↔ (a ≤ z.re ∧ z.re ≤ b) ∧ (c ≤ z.im ∧ z.im ≤ d) := Iff.rfl

private theorem box_compact (a b c d : ℝ) : IsCompact (box a b c d) :=
  isCompact_Icc.reProdIm isCompact_Icc

private theorem box_inside (a b c d : ℝ) :
    interior (box a b c d) = Complex.reProdIm (Ioo a b) (Ioo c d) := by
  let e := Complex.equivRealProdCLM.toHomeomorph
  change interior (e ⁻¹' (Icc a b ×ˢ Icc c d)) = e ⁻¹' (Ioo a b ×ˢ Ioo c d)
  rw [← e.preimage_interior, interior_prod_eq, interior_Icc, interior_Icc]

private theorem box_regular {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    closure (interior (box a b c d)) = box a b c d := by
  rw [box_inside]
  let e := Complex.equivRealProdCLM.toHomeomorph
  change closure (e ⁻¹' (Ioo a b ×ˢ Ioo c d)) = e ⁻¹' (Icc a b ×ˢ Icc c d)
  rw [← e.preimage_closure, closure_prod_eq, closure_Ioo hab.ne, closure_Ioo hcd.ne]

private theorem box_area {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    volume.real (box a b c d) = (b-a)*(d-c) := by
  change (volume (Complex.measurableEquivRealProd ⁻¹' (Icc a b ×ˢ Icc c d))).toReal = _
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), ENNReal.toReal_ofReal (sub_nonneg.mpr hcd)]

private def hor (a b y : ℝ) : Set ℂ := (fun x : ℝ => Complex.mk x y) '' Icc a b
private def ver (a b x : ℝ) : Set ℂ := (fun y : ℝ => Complex.mk x y) '' Icc a b

private theorem length_hor (a b y : ℝ) : μH[1] (hor a b y) = ENNReal.ofReal (b-a) := by
  have h : Isometry (fun x : ℝ => Complex.mk x y) :=
    Isometry.of_dist_eq fun _ _ => Complex.dist_of_im_eq rfl
  rw [hor, h.hausdorffMeasure_image (Or.inl (by norm_num)), hausdorffMeasure_real, Real.volume_Icc]

private theorem length_ver (a b x : ℝ) : μH[1] (ver a b x) = ENNReal.ofReal (b-a) := by
  have h : Isometry (fun y : ℝ => Complex.mk x y) :=
    Isometry.of_dist_eq fun _ _ => Complex.dist_of_re_eq rfl
  rw [ver, h.hausdorffMeasure_image (Or.inl (by norm_num)), hausdorffMeasure_real, Real.volume_Icc]

private theorem box_perim {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    μH[1] (frontier (box a b c d)) ≤ ENNReal.ofReal (2*(b-a)+2*(d-c)) := by
  have hc : frontier (box a b c d) ⊆ ((hor a b c ∪ hor a b d) ∪ ver c d a) ∪ ver c d b := by
    intro z hz
    obtain ⟨hz, hn⟩ := hz
    rw [(box_compact a b c d).isClosed.closure_eq, box_mem] at hz
    rw [box_inside] at hn
    change ¬ ((a < z.re ∧ z.re < b) ∧ (c < z.im ∧ z.im < d)) at hn
    rcases hz with ⟨⟨h1,h2⟩,h3,h4⟩
    rcases eq_or_lt_of_le h1 with ha|ha
    · exact Or.inl (Or.inr ⟨z.im, ⟨h3,h4⟩, Complex.ext ha rfl⟩)
    rcases eq_or_lt_of_le h2 with hb|hb
    · exact Or.inr ⟨z.im, ⟨h3,h4⟩, Complex.ext hb.symm rfl⟩
    rcases eq_or_lt_of_le h3 with hc|hc
    · exact Or.inl (Or.inl (Or.inl ⟨z.re, ⟨h1,h2⟩, Complex.ext rfl hc⟩))
    rcases eq_or_lt_of_le h4 with hd|hd
    · exact Or.inl (Or.inl (Or.inr ⟨z.re, ⟨h1,h2⟩, Complex.ext rfl hd.symm⟩))
    exact (hn ⟨⟨ha,hb⟩,hc,hd⟩).elim
  apply (measure_mono hc).trans
  calc
    _ ≤ (μH[1] (hor a b c) + μH[1] (hor a b d) + μH[1] (ver c d a)) +
        μH[1] (ver c d b) := by
      apply (measure_union_le _ _).trans
      gcongr
      apply (measure_union_le _ _).trans
      gcongr
      exact measure_union_le _ _
    _ = _ := by
      rw [length_hor, length_hor, length_ver, length_ver]
      have hx := sub_nonneg.mpr hab
      have hy := sub_nonneg.mpr hcd
      rw [← ENNReal.ofReal_add hx hx, ← ENNReal.ofReal_add (by positivity) hy,
        ← ENNReal.ofReal_add (by positivity) hy]
      congr 1
      ring

private theorem regular_union {A B : Set ℂ} (ha : closure (interior A) = A)
    (hb : closure (interior B) = B) : closure (interior (A ∪ B)) = A ∪ B := by
  have hA : IsClosed A := ha ▸ isClosed_closure
  have hB : IsClosed B := hb ▸ isClosed_closure
  apply Subset.antisymm (closure_minimal interior_subset (hA.union hB))
  apply union_subset
  · calc
      A = closure (interior A) := ha.symm
      _ ⊆ _ := closure_mono (interior_mono subset_union_left)
  · calc
      B = closure (interior B) := hb.symm
      _ ⊆ _ := closure_mono (interior_mono subset_union_right)

private theorem axis_front {D : Set ℂ} (h : ∀ z ∈ D, 0 ≤ z.im) {x : ℝ}
    (hx : Complex.mk x 0 ∈ D) : Complex.mk x 0 ∈ frontier D := by
  refine ⟨subset_closure hx, ?_⟩
  intro hi
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  have hz : Complex.mk x (-(ε/2)) ∈ Metric.ball (Complex.mk x 0) ε := by
    rw [Metric.mem_ball, Complex.dist_of_re_eq (show (Complex.mk x (-(ε/2))).re =
      (Complex.mk x 0).re from rfl), Real.dist_eq]
    change |-(ε/2) - 0| < ε
    rw [sub_zero, abs_neg, abs_of_nonneg (by positivity)]
    linarith
  have ht := h _ (hb hz)
  change 0 ≤ -(ε/2) at ht
  linarith

private def seed : Set ℂ := box 2 (2 + 1/64) 0 (1/64)
private def lineSeg : Set ℂ := hor 0 1 0
private def strip (h : ℝ) : Set ℂ := box 0 (1+h) 0 (2*h)

private structure Phase where
  dom : Set ℂ
  rad : ℝ
  seed_sub : seed ⊆ dom
  above : ∀ z ∈ dom, 0 ≤ z.im
  compact : IsCompact dom
  regular : closure (interior dom) = dom
  perimeter : μH[1] (frontier dom) < ENNReal.ofReal (1/4)
  rad_pos : 0 < rad
  rad_le : rad ≤ 1

private def start : Phase where
  dom := seed
  rad := 1
  seed_sub := Subset.rfl
  above := fun _ hz => (box_mem.mp hz).2.1
  compact := box_compact _ _ _ _
  regular := box_regular (by norm_num) (by norm_num)
  perimeter := by
    refine (box_perim (show (2:ℝ) ≤ 2+1/64 by norm_num) (show (0:ℝ) ≤ 1/64 by norm_num)).trans_lt ?_
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  rad_pos := zero_lt_one
  rad_le := le_rfl

private theorem phase_area (S : Phase) : 1/4096 ≤ volume.real S.dom := by
  have h := measureReal_mono (μ := volume) S.seed_sub S.compact.measure_lt_top.ne
  rw [seed, box_area (by norm_num) (by norm_num)] at h
  norm_num at h ⊢
  exact h

private theorem phase_pos (S : Phase) : 0 < μH[1] (frontier S.dom) := by
  have h : hor 2 (2+1/64) 0 ⊆ frontier S.dom := by
    rintro z ⟨x,hx,rfl⟩
    exact axis_front S.above (S.seed_sub (box_mem.mpr ⟨hx, ⟨le_rfl, by norm_num⟩⟩))
  have hl := measure_mono (μ := μH[1]) h
  rw [length_hor] at hl
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) hl

private theorem phase_nonempty (S : Phase) : S.dom.Nonempty :=
  ⟨Complex.mk 2 0, S.seed_sub (box_mem.mpr (by norm_num))⟩

private def width (R : ℝ) (n : ℕ) (S : Phase) : ℝ :=
  min (min S.rad (1/(n+1:ℝ))) (min (1/(32*(|R|+1))) ((1/4 - (μH[1] (frontier S.dom)).toReal)/8))

private theorem width_bounds (R : ℝ) (n : ℕ) (S : Phase) :
    0 < width R n S ∧ width R n S ≤ S.rad ∧ width R n S ≤ 1/(n+1:ℝ) ∧
    width R n S ≤ 1/(32*(|R|+1)) ∧
    width R n S ≤ (1/4 - (μH[1] (frontier S.dom)).toReal)/8 := by
  have hp := (ENNReal.lt_ofReal_iff_toReal_lt (ne_top_of_lt S.perimeter)).1 S.perimeter
  unfold width
  refine ⟨lt_min (lt_min S.rad_pos (by positivity)) (lt_min (by positivity) (by linarith)),
    (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩

private def tile (x h : ℝ) := box x (x+h) h (2*h)
private def advance (R : ℝ) (n : ℕ) (x : ℝ) (S : Phase) : Phase where
  dom := S.dom ∪ tile x (width R n S)
  rad := width R n S
  seed_sub := S.seed_sub.trans subset_union_left
  above := by
    intro z hz
    rcases hz with hz|hz
    · exact S.above z hz
    · exact (width_bounds R n S).1.le.trans (box_mem.mp hz).2.1
  compact := S.compact.union (box_compact _ _ _ _)
  regular := by
    have hp := (width_bounds R n S).1
    exact regular_union S.regular (box_regular (by linarith) (by linarith))
  perimeter := by
    let h := width R n S
    let p := (μH[1] (frontier S.dom)).toReal
    have hh : 0 < h := (width_bounds R n S).1
    have hb : h ≤ (1/4 - p)/8 := (width_bounds R n S).2.2.2.2
    have hp : p < 1/4 := (ENNReal.lt_ofReal_iff_toReal_lt (ne_top_of_lt S.perimeter)).1 S.perimeter
    have hp' : ENNReal.ofReal p = μH[1] (frontier S.dom) :=
      ENNReal.ofReal_toReal (ne_top_of_lt S.perimeter)
    have he : μH[1] (frontier (tile x h)) ≤ ENNReal.ofReal (4*h) := by
      apply (box_perim (show x ≤ x+h by linarith) (show h ≤ 2*h by linarith)).trans
      apply ENNReal.ofReal_le_ofReal
      linarith
    calc
      μH[1] (frontier (S.dom ∪ tile x h)) ≤ μH[1] (frontier S.dom ∪ frontier (tile x h)) :=
        measure_mono ((frontier_union_subset _ _).trans (union_subset_union inter_subset_left inter_subset_right))
      _ ≤ μH[1] (frontier S.dom) + μH[1] (frontier (tile x h)) := measure_union_le _ _
      _ ≤ ENNReal.ofReal p + ENNReal.ofReal (4*h) := add_le_add hp'.ge he
      _ = ENNReal.ofReal (p+4*h) := (ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)).symm
      _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith)
  rad_pos := (width_bounds R n S).1
  rad_le := (width_bounds R n S).2.1.trans S.rad_le

private def stages (ρ : ℕ → Set ℂ → ℝ) (x : ℕ → ℝ) : ℕ → Phase
  | 0 => start
  | n+1 => let S := stages ρ x n
           advance (ρ n S.dom) n (x n) S

private theorem dom_succ (ρ : ℕ → Set ℂ → ℝ) (x : ℕ → ℝ) (n : ℕ) :
    (stages ρ x (n+1)).dom = (stages ρ x n).dom ∪ tile (x n) (stages ρ x (n+1)).rad := rfl

private theorem step_facts (ρ : ℕ → Set ℂ → ℝ) (x : ℕ → ℝ) (n : ℕ) :
    (stages ρ x (n+1)).rad ≤ (stages ρ x n).rad ∧
    (stages ρ x (n+1)).rad ≤ 1/(n+1:ℝ) ∧
    (stages ρ x (n+1)).rad ≤ 1/(32*(|ρ n (stages ρ x n).dom|+1)) := by
  have h := (width_bounds (ρ n (stages ρ x n).dom) n (stages ρ x n)).2
  exact ⟨h.1,h.2.1,h.2.2.1⟩

private theorem dense_centers : ∃ x : ℕ → ℝ, (∀ n, x n ∈ Icc 0 1) ∧
    ∀ y ∈ Icc (0:ℝ) 1, ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N, dist y (x n) < ε := by
  let _ : Nonempty (Icc (0:ℝ) 1) := ⟨⟨0,by simp⟩⟩
  obtain ⟨f,hf⟩ := TopologicalSpace.exists_dense_seq (Icc (0:ℝ) 1)
  refine ⟨fun n => (f (Nat.unpair n).1).val, fun n => (f _).property, ?_⟩
  intro y hy ε hε N
  obtain ⟨i,hi⟩ := Metric.mem_closure_range_iff.mp (hf ⟨y,hy⟩) ε hε
  exact ⟨Nat.pair i N, Nat.right_le_pair _ _, by simpa only [Subtype.dist_eq, Nat.unpair_pair] using hi⟩

private theorem sample_domains (ρ : ℕ → Set ℂ → ℝ) :
    ∃ (S : ℕ → Phase) (D : Set ℂ), IsCompact D ∧ closure (interior D) = D ∧
      1 ≤ μH[1] (frontier D) ∧ μH[1] (frontier D) ≠ ⊤ ∧
      (∀ n, (S n).dom ⊆ D) ∧
      ∀ n, |ρ n (S n).dom| * (volume.real D - volume.real (S n).dom) ≤ 1/4 := by
  classical
  obtain ⟨x,hx,hdense⟩ := dense_centers
  let S := stages ρ x
  let U : Set ℂ := ⋃ n, (S n).dom
  let D := closure U
  have hu (n : ℕ) : (S n).dom ⊆ U := subset_iUnion (fun i => (S i).dom) n
  have hD (n : ℕ) : (S n).dom ⊆ D := (hu n).trans subset_closure
  have hrad : Antitone (fun n => (S n).rad) :=
    antitone_nat_of_succ_le (fun n => (step_facts ρ x n).1)
  have hdom : Monotone (fun n => (S n).dom) := by
    apply monotone_nat_of_le_succ
    intro n
    change (S n).dom ⊆ (S (n+1)).dom
    rw [dom_succ]
    exact subset_union_left
  have htail (n : ℕ) : D ⊆ (S n).dom ∪ strip (S (n+1)).rad := by
    apply closure_minimal _ ((S n).compact.isClosed.union (box_compact _ _ _ _).isClosed)
    apply iUnion_subset
    intro k
    rcases le_total k n with hkn|hnk
    · exact (hdom hkn).trans subset_union_left
    induction k, hnk using Nat.le_induction with
    | base => exact subset_union_left
    | succ m hnm ih =>
      rw [dom_succ]
      apply union_subset ih
      intro z hz
      right
      obtain ⟨⟨ha,hb⟩,hc,hd⟩ := box_mem.mp hz
      have hm := hrad (Nat.succ_le_succ hnm)
      have ht := (hx m).2
      exact box_mem.mpr ⟨⟨(hx m).1.trans ha, by dsimp only at hm; linarith⟩,
        (S (m+1)).rad_pos.le.trans hc, by dsimp only at hm; linarith⟩
  have hcD : IsCompact D :=
    ((S 0).compact.union (box_compact _ _ _ _)).of_isClosed_subset isClosed_closure (htail 0)
  have hrD : closure (interior D) = D := by
    apply Subset.antisymm (closure_minimal interior_subset hcD.isClosed)
    apply closure_minimal _ isClosed_closure
    apply iUnion_subset
    intro i
    calc
      (S i).dom = closure (interior (S i).dom) := (S i).regular.symm
      _ ⊆ _ := closure_mono (interior_mono (hD i))
  have haD : ∀ z ∈ D, 0 ≤ z.im := by
    intro z hz
    rcases htail 0 hz with hz|hz
    · exact (S 0).above z hz
    · exact (box_mem.mp hz).2.1
  have hline : lineSeg ⊆ frontier D := by
    rintro z ⟨y,hy,rfl⟩
    apply axis_front haD
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := exists_nat_one_div_lt (show 0 < ε/2 by linarith)
    obtain ⟨n,hn,hyx⟩ := hdense y hy (ε/2) (by linarith) N
    let r := (S (n+1)).rad
    have hr : 0 < r := (S (n+1)).rad_pos
    have hr' : r < ε/2 := by
      apply (step_facts ρ x n).2.1.trans_lt
      apply lt_of_le_of_lt _ hN
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
    refine ⟨Complex.mk (x n) r, hu (n+1) ?_, ?_⟩
    · rw [dom_succ]
      right
      exact box_mem.mpr ⟨⟨le_rfl, by dsimp only; linarith⟩, le_rfl, by dsimp only; linarith⟩
    · apply lt_of_le_of_lt (dist_triangle _ (Complex.mk (x n) 0) _)
      rw [Complex.dist_of_im_eq (show (Complex.mk y 0).im = (Complex.mk (x n) 0).im from rfl),
        Complex.dist_of_re_eq (show (Complex.mk (x n) 0).re = (Complex.mk (x n) r).re from rfl)]
      change dist y (x n) + dist (0:ℝ) r < ε
      rw [Real.dist_eq 0 r, zero_sub, abs_neg, abs_of_pos hr]
      linarith
  have hrep : D ⊆ lineSeg ∪ U := by
    intro z hz
    by_cases hzu : z ∈ U
    · exact Or.inr hzu
    have hs (n : ℕ) := (htail n hz).resolve_left (fun hh => hzu (hu n hh))
    have bounds (n : ℕ) : (0 ≤ z.re ∧ z.re ≤ 1+(S (n+1)).rad) ∧
        (0 ≤ z.im ∧ z.im ≤ 2*(S (n+1)).rad) := box_mem.mp (hs n)
    have hre : z.re ≤ 1 := by
      by_contra! hh
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hh)
      have hu : (S (n+1)).rad ≤ 1/(n+1:ℝ) := (step_facts ρ x n).2.1
      linarith [(bounds n).1.2]
    have him : z.im = 0 := by
      apply le_antisymm _ (bounds 0).2.1
      by_contra! hh
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show 0 < z.im/2 by linarith)
      have hu : (S (n+1)).rad ≤ 1/(n+1:ℝ) := (step_facts ρ x n).2.1
      linarith [(bounds n).2.2]
    exact Or.inl ⟨z.re, ⟨(bounds 0).1.1,hre⟩, Complex.ext rfl him.symm⟩
  have hpD : μH[1] (frontier D) ≠ ⊤ := by
    let K (n : ℕ) := {z : ℂ | ∀ k ≥ n, z ∈ frontier (S k).dom}
    have hK : Monotone K := fun _ _ h _ hz k hk => hz k (h.trans hk)
    have hKbd (n : ℕ) : μH[1] (K n) ≤ ENNReal.ofReal (1/4) :=
      (measure_mono (show K n ⊆ frontier (S n).dom from fun z hz => hz n le_rfl)).trans
        (S n).perimeter.le
    have hf : frontier D ⊆ lineSeg ∪ ⋃ n, K n := by
      intro z hz
      rcases hrep (hcD.isClosed.frontier_subset hz) with hl|hu
      · exact Or.inl hl
      · obtain ⟨n,hn⟩ := mem_iUnion.mp hu
        right
        apply mem_iUnion.mpr
        refine ⟨n, fun k hk => ⟨subset_closure (hdom hk hn), fun h => hz.2 (interior_mono (hD k) h)⟩⟩
    have hh : μH[1] (frontier D) ≤ 1 + ENNReal.ofReal (1/4) := by
      apply (measure_mono hf).trans ((measure_union_le _ _).trans _)
      rw [lineSeg, length_hor, sub_zero, ENNReal.ofReal_one, hK.measure_iUnion]
      exact add_le_add le_rfl (iSup_le hKbd)
    exact ne_top_of_le_ne_top (by finiteness) hh
  have hlen : 1 ≤ μH[1] (frontier D) := by
    simpa only [lineSeg, length_hor, sub_zero, ENNReal.ofReal_one] using
      measure_mono (μ := μH[1]) hline
  refine ⟨S,D,hcD,hrD,hlen,hpD,hD,?_⟩
  intro n
  let r := (S (n+1)).rad
  let R := ρ n (S n).dom
  have hr : 0 < r := (S (n+1)).rad_pos
  have hr1 : r ≤ 1 := (S (n+1)).rad_le
  have ha : volume.real D ≤ volume.real (S n).dom + (1+r)*(2*r) := by
    have ht := measureReal_mono (μ := volume) (htail n)
      (((S n).compact.union (box_compact _ _ _ _)).measure_lt_top.ne)
    apply ht.trans
    apply (measureReal_union_le _ _).trans
    rw [strip, box_area (by linarith) (by linarith), sub_zero, sub_zero]
  have hb : (1+r)*(2*r) ≤ 4*r := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr1)]
  have hh : r ≤ 1/(32*(|R|+1)) := (step_facts ρ x n).2.2
  have hh' := (le_div_iff₀ (by positivity : 0 < 32*(|R|+1))).mp hh
  change |R| * _ ≤ _
  apply (mul_le_mul_of_nonneg_left (show volume.real D - volume.real (S n).dom ≤ 4*r by linarith)
    (abs_nonneg R)).trans
  nlinarith

private def σ : ℝ := Real.sqrt (2*Real.pi)
private def gap : ℝ := (erfc (-4*σ) - erfc (-2*σ))/8

private theorem sigma_pos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
private theorem gap_pos : 0 < gap := by
  have h : -4*σ < -2*σ := by linarith [sigma_pos]
  have ht := erfc_anti h
  unfold gap
  linarith

private def argument (D : Set ℂ) (R : ℝ) (k : ℕ) :=
  σ * ((k:ℝ) - R^2*volume.real D) / (R*(μH[1] (frontier D)).toReal)

private def ev (D : Set ℂ) (R : ℝ) (k : ℕ) := eigenvalue ((fun z : ℂ => (R:ℂ)*z) '' D) k
private def errorAt (D : Set ℂ) (R : ℝ) (k : ℕ) := |ev D R k - (1/2:ℝ)*erfc (argument D R k)|
private def Valid (n : ℕ) (D : Set ℂ) (R : ℝ) :=
  (n:ℝ)+9000 ≤ R ∧ ∀ k : ℕ, errorAt D R k ≤ gap

private def radius (n : ℕ) (D : Set ℂ) : ℝ := by
  classical
  exact if h : ∃ R, Valid n D R then Classical.choose h else 1

private theorem radius_spec {n : ℕ} {D : Set ℂ}
    (h : ∃ R, Valid n D R) : Valid n D (radius n D) := by
  classical
  simpa only [radius, dif_pos h] using Classical.choose_spec h

private theorem error_small {C R : ℝ} (hR : 0 < R) (h : C/gap ≤ R) : C/R ≤ gap := by
  exact (div_le_iff₀ hR).2 (by linarith [(div_le_iff₀ gap_pos).mp h])

private theorem realize_radius (n : ℕ) {D : Set ℂ} (C R₀ : ℝ)
    (H : ∀ R ≥ R₀, ∀ k, errorAt D R k ≤ C/R) : Valid n D (radius n D) := by
  let R := max ((n:ℝ)+9000) (max R₀ (C/gap))
  have hR : (n:ℝ)+9000 ≤ R := le_max_left _ _
  have hR₀ : R₀ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hRC : C/gap ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  exact radius_spec ⟨R,hR,fun k => (H R hR₀ k).trans (error_small (by dsimp [R]; positivity) hRC)⟩

private theorem arg_separate (S : Phase) (D : Set ℂ) {R : ℝ} (hr : 9000 ≤ R)
    (hD : 1 ≤ μH[1] (frontier D)) (hD' : μH[1] (frontier D) ≠ ⊤)
    (ht : |R| * (volume.real D - volume.real S.dom) ≤ 1/4) :
    ∃ k, argument S.dom R k ≤ -4*σ ∧ -2*σ ≤ argument D R k := by
  let A := volume.real S.dom
  let B := volume.real D
  let p := (μH[1] (frontier S.dom)).toReal
  let P := (μH[1] (frontier D)).toReal
  have hp : 0 < p := ENNReal.toReal_pos (phase_pos S).ne' (ne_top_of_lt S.perimeter)
  have hp' : p < 1/4 := (ENNReal.lt_ofReal_iff_toReal_lt (ne_top_of_lt S.perimeter)).1 S.perimeter
  have hP : 1 ≤ P := by
    simpa [P] using ENNReal.toReal_mono hD' hD
  have ha : 1/4096 ≤ A := phase_area S
  have hrp : 0 < R := by linarith
  have hbig : 1 ≤ R*A := by
    have h := mul_le_mul_of_nonneg_left ha hrp.le
    linarith
  have hpos : 0 ≤ R^2*A-R := by nlinarith [mul_nonneg hrp.le (sub_nonneg.mpr hbig)]
  let k := ⌊R^2*A-R⌋₊
  have h1 : (k:ℝ) ≤ R^2*A-R := Nat.floor_le hpos
  have h2 : R^2*A-R < (k:ℝ)+1 := Nat.lt_floor_add_one _
  rw [abs_of_pos hrp] at ht
  change R*(B-A) ≤ 1/4 at ht
  have h3 : R^2*B - R^2*A ≤ R/4 := by nlinarith [mul_le_mul_of_nonneg_left ht hrp.le]
  have hf : (k:ℝ)-R^2*A ≤ -4*(R*p) := by
    nlinarith [mul_le_mul_of_nonneg_left hp'.le hrp.le]
  have hd : -2*(R*P) ≤ (k:ℝ)-R^2*B := by
    nlinarith [mul_le_mul_of_nonneg_left hP hrp.le]
  refine ⟨k, ?_, ?_⟩
  · change σ*((k:ℝ)-R^2*A)/(R*p) ≤ -4*σ
    apply (div_le_iff₀ (mul_pos hrp hp)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hf sigma_pos.le]
  · change -2*σ ≤ σ*((k:ℝ)-R^2*B)/(R*P)
    apply (le_div_iff₀ (mul_pos hrp (by linarith : 0 < P))).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hd sigma_pos.le]

private theorem incompatible (H : (type_of% @OMA.S_arxiv_2502_11805.main)) : False := by
  obtain ⟨S,D,hcD,hrD,hpD,hpD',hsub,harea⟩ := sample_domains radius
  have hnD : D.Nonempty := (phase_nonempty (S 0)).mono (hsub 0)
  obtain ⟨C,R₀,hC,hR₀,hprof⟩ := H D hnD hcD hrD (zero_lt_one.trans_le hpD) hpD'
  obtain ⟨n,hn⟩ := exists_nat_gt (max R₀ (C/gap))
  let T := S n
  let R := radius n T.dom
  obtain ⟨Cs,Rs,_,_,hs⟩ := H T.dom (phase_nonempty T) T.compact T.regular
    (phase_pos T) (ne_top_of_lt T.perimeter)
  have hs' : Valid n T.dom R := realize_radius n Cs Rs hs
  have hR : (n:ℝ)+9000 ≤ R := hs'.1
  have hR' : 9000 ≤ R := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm : max R₀ (C/gap) ≤ R := by linarith
  obtain ⟨k,ht,hd⟩ := arg_separate T D hR' hpD hpD' (harea n)
  have he1 := abs_le.mp (hs'.2 k)
  have he2 : errorAt D R k ≤ gap := (hprof R ((le_max_left _ _).trans hm) k).trans
    (error_small (by linarith) ((le_max_right _ _).trans hm))
  have he2' := abs_le.mp he2
  have hmono : ev T.dom R k ≤ ev D R k := eig_mono (image_mono (hsub n))
    (hcD.image (by fun_prop)) k
  have hlow := erfc_anti.antitone ht
  have hhigh := erfc_anti.antitone hd
  change -gap ≤ ev T.dom R k - (1/2:ℝ)*erfc (argument T.dom R k) ∧ _ at he1
  change _ ∧ ev D R k - (1/2:ℝ)*erfc (argument D R k) ≤ gap at he2'
  have hg := gap_pos
  unfold gap at hg he1 he2'
  linarith only [he1.1, he2'.2, hmono, hlow, hhigh, hg]

end X1Plunge

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2502_11805.main) := by
  exact X1Plunge.incompatible
