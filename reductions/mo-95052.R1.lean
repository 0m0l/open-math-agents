import OMAStatements.S_mo_95052
import Mathlib

/-!
# Random chords. A finite growth criterion and control of simultaneous hits
Credit: @sturdy4days

H1 concerns first moments on single lineages. H2 is a transfer lemma
for general iid draws satisfying a geometric overlap inequality.
Both steps remain to be formalized. Below we prove the overlap inequality
for the actual law, including the two-dimensional integration estimates.
We sum the correlations, bound all second moments by a single constant
and pass to the infinite-time event without a measurability assumption
on live. Distances use the product metric (maximum norm).
-/

namespace OMA.R_mo_95052_R1

open MeasureTheory OMA.S_mo_95052
open scoped Classical

/-- Single-cell, finite-depth growth. K is a measurable set of good cells.
On a local hit, grow either branches or switches to four single-lineage
cuts. Those four cuts must produce a small K-cell with clearance from the
outside of their starting cell, measured in units of the original diameter.
Conditioning on hits removes all empty ticks of this one lineage. -/
def H1 : Prop :=
  ∃ (K : Set Cell) (δ : ℝ) (m : ℕ), MeasurableSet K ∧ square ∈ K ∧ 0 < δ ∧
    let d := fun P => Metric.diam (region P)
    let e := fun R (f : List Cell → ℝ) =>
      ∫ z, f (split R z) ∂ProbabilityTheory.cond marks {z | hit R z}
    let pick := fun (u : Cell → ℝ) R => e R fun l => l.foldr (fun A b => max (u A) b) 0
    let carve := fun P R => pick^[4] (fun A =>
      if A ∈ K ∧ 2 * d A ≤ d P ∧
        ∀ x ∈ region A, ∀ y ∉ region R, δ * d P ≤ dist x y then 1 else 0) R
    let grow := fun P (v : Cell → ℝ) R => max (carve P R) (e R fun l => (l.map v).sum)
    ∀ P ∈ K, 3 ≤ (grow P)^[m] (carve P) P

/-- Shared-stream transfer from a finite reproduction rule. W is the mass
reaching a specified generation starting at the square. B bounds its second
moment uniformly over starting good descendants. X accounts for the first
generation children of a cell within one of that supremum. Their diagonal
contribution contracts, while pair inflation per generation is geometric
because of clearance and shrinking. No independence of siblings is assumed. -/
def H2 : Prop :=
  ∀ (ν : Measure Draw) [IsProbabilityMeasure ν],
    (∀ P Q : Cell, region P ⊆ region square → region Q ⊆ region square →
      0 < Metric.diam (region Q) → Metric.diam (region P) ≤ Metric.diam (region Q) →
      ∀ x ∈ region P, ∀ y ∈ region Q,
      dist x y * ν.real {z | hit P z ∧ hit Q z} ≤
        320000 * Metric.diam (region P) * ν.real {z | hit Q z}) →
  ∀ (K : Set Cell) (δ : ℝ) (m : ℕ), MeasurableSet K → square ∈ K → 0 < δ →
   (let d := fun P => Metric.diam (region P)
    let e := fun R (f : List Cell → ℝ) =>
      ∫ z, f (split R z) ∂ProbabilityTheory.cond ν {z | hit R z}
    let pick := fun (u : Cell → ℝ) R => e R fun l => l.foldr (fun A b => max (u A) b) 0
    let carve := fun P R => pick^[4] (fun A =>
      if A ∈ K ∧ 2 * d A ≤ d P ∧
        ∀ x ∈ region A, ∀ y ∉ region R, δ * d P ≤ dist x y then 1 else 0) R
    let grow := fun P (v : Cell → ℝ) R => max (carve P R) (e R fun l => (l.map v).sum)
    ∀ P ∈ K, 3 ≤ (grow P)^[m] (carve P) P) →
    let μ := process ν
    ∃ (W : ℕ → Stream → ℝ) (B : ℕ → ℝ) (X : ℕ → ℕ → Stream → ℝ) (J : ℕ) (C D : ℝ),
      0 ≤ C ∧ 0 ≤ D ∧ B 0 ≤ 1 ∧
      (∀ n, Integrable (W n) μ) ∧ (∀ n, Integrable (fun w => W n w ^ 2) μ) ∧
      (∀ n, (∫ w, W n w ∂μ) = 1) ∧ (∀ n, ∀ᵐ w ∂μ, W n w ≠ 0 → w ∈ live n) ∧
      (∀ n, (∫ w, W n w ^ 2 ∂μ) ≤ B n) ∧
      (∀ n i j, Integrable (fun w => X n i w * X n j w) μ) ∧
      (∀ n, B (n+1) ≤ (∫ w, (∑ i ∈ Finset.range J, X n i w) ^ 2 ∂μ) + 1) ∧
      (∀ n, (∑ i ∈ Finset.range J, ∫ w, X n i w ^ 2 ∂μ) ≤ B n * (2/3)) ∧
      ∀ n i j, i ≠ j → (∫ w, X n i w * X n j w ∂μ) ≤
        C * ∏ k ∈ Finset.range (n+1), (1 + D * (1/2:ℝ)^k)

open MeasureTheory
open scoped ENNReal

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-512731.lean#L70-L77 (via LTS Wiki)
private lemma one_le_abs_cos_add_abs_sin (t : ℝ) :
    1 ≤ |Real.cos t| + |Real.sin t| := by
  have hsq : (|Real.cos t| + |Real.sin t|) ^ 2 ≥ 1 := by
    have hcs := Real.cos_sq_add_sin_sq t
    have h1 : |Real.cos t| ^ 2 = Real.cos t ^ 2 := sq_abs _
    have h2 : |Real.sin t| ^ 2 = Real.sin t ^ 2 := sq_abs _
    nlinarith [abs_nonneg (Real.cos t), abs_nonneg (Real.sin t)]
  nlinarith [abs_nonneg (Real.cos t), abs_nonneg (Real.sin t)]

open MeasureTheory

-- Both proofs adapt the vertical slice and indicator argument of LTS Wiki 6666.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Arxiv.2607.03582.volume_lpSum_le.lean#L621-L643 (via LTS Wiki)

lemma tube_le (A : Set ℝ) (hA : MeasurableSet A) (_ha : volume A ≠ ⊤)
    (f : ℝ → ℝ) (hf : Continuous f) (r : ℝ) (_hr : 0 ≤ r) :
    volume {z : ℝ × ℝ | z.1 ∈ A ∧ |z.2 - f z.1| ≤ r} =
      volume A * ENNReal.ofReal (2*r) := by
  have hm : MeasurableSet {z : ℝ × ℝ | z.1 ∈ A ∧ |z.2 - f z.1| ≤ r} :=
    (hA.preimage measurable_fst).inter
      (measurableSet_le (measurable_snd.sub (hf.measurable.comp measurable_fst)).abs
        measurable_const)
  rw [Measure.volume_eq_prod, Measure.prod_apply hm, mul_comm,
    ← lintegral_indicator_const hA]
  apply lintegral_congr
  intro x
  change volume {y : ℝ | x ∈ A ∧ |y - f x| ≤ r} = _
  by_cases hx : x ∈ A
  · have hsec : {y : ℝ | x ∈ A ∧ |y - f x| ≤ r} = Set.Icc (f x - r) (f x + r) := by
      ext y
      simp only [Set.mem_ofPred_eq, hx, true_and, abs_le, Set.mem_Icc]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    rw [hsec, Set.indicator_of_mem hx, Real.volume_Icc, show (f x+r)-(f x-r) = 2*r by ring]
  · simp [hx]

lemma tube_lt (A : Set ℝ) (hA : MeasurableSet A) (_ha : volume A ≠ ⊤)
    (f : ℝ → ℝ) (hf : Continuous f) (r : ℝ) (_hr : 0 ≤ r) :
    volume {z : ℝ × ℝ | z.1 ∈ A ∧ |z.2 - f z.1| < r} =
      volume A * ENNReal.ofReal (2*r) := by
  have hm : MeasurableSet {z : ℝ × ℝ | z.1 ∈ A ∧ |z.2 - f z.1| < r} :=
    (hA.preimage measurable_fst).inter
      (measurableSet_lt (measurable_snd.sub (hf.measurable.comp measurable_fst)).abs
        measurable_const)
  rw [Measure.volume_eq_prod, Measure.prod_apply hm, mul_comm,
    ← lintegral_indicator_const hA]
  apply lintegral_congr
  intro x
  change volume {y : ℝ | x ∈ A ∧ |y - f x| < r} = _
  by_cases hx : x ∈ A
  · have hsec : {y : ℝ | x ∈ A ∧ |y - f x| < r} = Set.Ioo (f x - r) (f x + r) := by
      ext y
      simp only [Set.mem_ofPred_eq, hx, true_and, abs_lt, Set.mem_Ioo]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    rw [hsec, Set.indicator_of_mem hx, Real.volume_Ioo, show (f x+r)-(f x-r) = 2*r by ring]
  · simp [hx]

-- Interval volume calculations adapted from the following two bounds.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Green3.green_3.R2.H1.R1.H2.lean#L31-L33 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/arxiv-2310.13927.lean#L53-L56 (via LTS Wiki)
private lemma window_bounds : 1 ≤ volume.real lineWindow ∧ volume.real lineWindow ≤ 10 := by
  let L := (Set.Ioo (0 : ℝ) 1) ×ˢ (Set.Ioo (-(1/2 : ℝ)) (1/2))
  let U := (Set.Icc (0 : ℝ) 5) ×ˢ (Set.Icc (-1 : ℝ) 1)
  have hL : L ⊆ lineWindow := by
    intro z hz
    exact ⟨⟨hz.1.1.le, lt_trans hz.1.2 (by linarith [Real.pi_gt_three])⟩,
      lt_of_lt_of_le (abs_lt.mpr hz.2)
        (div_le_div_of_nonneg_right (one_le_abs_cos_add_abs_sin z.1) (by norm_num))⟩
  have hU : lineWindow ⊆ U := by
    intro z hz
    refine ⟨⟨hz.1.1, le_trans hz.1.2.le (by linarith [Real.pi_lt_four])⟩,
      abs_le.mp (le_trans hz.2.le ?_)⟩
    linarith [Real.abs_cos_le_one z.1, Real.abs_sin_le_one z.1]
  have hu : volume U ≠ ⊤ := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  constructor
  · refine le_trans ?_ (measureReal_mono hL (ne_top_of_le_ne_top hu (measure_mono hU)))
    rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
      Real.volume_Ioo, ENNReal.toReal_mul]
    norm_num
  · refine le_trans (measureReal_mono hU hu) ?_
    rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      Real.volume_Icc, ENNReal.toReal_mul]
    norm_num

lemma law_prob : IsProbabilityMeasure marks := by
  have : IsProbabilityMeasure lines := by
    have pos : volume.real lineWindow ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one window_bounds.1)
    apply ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    · exact fun h => pos (by rw [measureReal_def, h, ENNReal.toReal_zero])
    · exact fun h => pos (by rw [measureReal_def, h, ENNReal.toReal_top])
  unfold marks
  infer_instance

-- Conditioning on a measurable window works for arbitrary cylinders.
private lemma marks_rectangle (B : Set (ℝ × ℝ)) :
    volume.real lineWindow * marks.real (B ×ˢ Set.univ) = volume.real (lineWindow ∩ B) := by
  have hm : MeasurableSet lineWindow :=
    (measurableSet_Ico.preimage measurable_fst).inter
      (measurableSet_lt measurable_snd.abs (by fun_prop))
  have hn : volume.real lineWindow ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one window_bounds.1)
  change volume.real lineWindow *
    ((ProbabilityTheory.cond volume lineWindow).prod
      (PMF.uniformOfFintype Bool).toMeasure).real (B ×ˢ Set.univ) = _
  rw [measureReal_def _ (B ×ˢ Set.univ), Measure.prod_prod, measure_univ, mul_one,
    ProbabilityTheory.cond_apply hm, ENNReal.toReal_mul, ENNReal.toReal_inv]
  exact mul_inv_cancel_left₀ hn _

lemma mark_lower (A : Set ℝ) (hA : MeasurableSet A) (ha : volume A ≠ ⊤)
    (f : ℝ → ℝ) (hf : Continuous f) (r : ℝ) (hr : 0 ≤ r)
    (inside : ∀ z : ℝ × ℝ, z.1 ∈ A → |z.2 - f z.1| < r →
      z.1 ∈ Set.Ico 0 Real.pi ∧ |z.2| < (|Real.cos z.1| + |Real.sin z.1|) / 2) :
    volume.real A * (2*r) ≤ 10 * marks.real {z : Draw | z.1.1 ∈ A ∧ |z.1.2 - f z.1.1| < r} := by
  let B := {z : ℝ × ℝ | z.1 ∈ A ∧ |z.2 - f z.1| < r}
  have hb : B ⊆ lineWindow := fun z hz => inside z hz.1 hz.2
  have he : {z : Draw | z.1.1 ∈ A ∧ |z.1.2 - f z.1.1| < r} = B ×ˢ Set.univ := by
    ext z
    exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right window_bounds.2 measureReal_nonneg)
  rw [marks_rectangle, Set.inter_eq_self_of_subset_right hb, measureReal_def _ B,
    tube_lt A hA ha f hf r hr, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  exact le_rfl

lemma mark_upper (A : Set ℝ) (hA : MeasurableSet A) (ha : volume A ≠ ⊤)
    (f : ℝ → ℝ) (hf : Continuous f) (r : ℝ) (hr : 0 ≤ r) (E : Set Draw)
    (hs : ∀ z ∈ E, z.1.1 ∈ Set.Ico 0 Real.pi → z.1.1 ∈ A ∧ |z.1.2 - f z.1.1| ≤ r) :
    marks.real E ≤ volume.real A * (2*r) := by
  have : IsProbabilityMeasure marks := law_prob
  let B := Prod.fst '' E
  let T := {z : ℝ × ℝ | z.1 ∈ A ∧ |z.2 - f z.1| ≤ r}
  have he : E ⊆ B ×ˢ Set.univ := fun z hz => ⟨⟨z, hz, rfl⟩, trivial⟩
  have hs' : lineWindow ∩ B ⊆ T := by
    rintro _ ⟨h, z, hz, rfl⟩
    exact hs z hz h.1
  have ht : volume T ≠ ⊤ := by
    rw [tube_le A hA ha f hf r hr]
    exact ENNReal.mul_ne_top ha ENNReal.ofReal_ne_top
  refine le_trans (measureReal_mono he) ?_
  refine le_trans (le_mul_of_one_le_left measureReal_nonneg window_bounds.1) ?_
  rw [marks_rectangle]
  refine le_trans (measureReal_mono hs' ht) ?_
  rw [measureReal_def _ T, tube_le A hA ha f hf r hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  exact le_rfl

/-- Bound the angular width of directions where two projections are close.
Within either quarter turn, the determinant of the two unit normals
controls the angular separation. -/
lemma band_le (a b t : ℝ) (ht : 0 ≤ t) :
    max |a| |b| * volume.real {θ : ℝ | θ ∈ Set.Ico 0 Real.pi ∧
      |a * Real.cos θ + b * Real.sin θ| ≤ t} ≤ 20 * t := by
  let m := max |a| |b|
  let f (θ : ℝ) := a * Real.cos θ + b * Real.sin θ
  let S := {θ : ℝ | θ ∈ Set.Ico 0 Real.pi ∧ |f θ| ≤ t}
  change m * volume.real S ≤ _
  have hm0 : 0 ≤ m := le_trans (abs_nonneg _) (le_max_left _ _)
  rcases hm0.eq_or_lt with hm | hm
  · rw [← hm, zero_mul]
    positivity
  let r := 4 * t / m
  have hr : 0 ≤ r := by unfold r; positivity
  have small (x u : ℝ) (hx : x ∈ S) (hu : |u| ≤ 1) : |f x * u| ≤ t := by
    rw [abs_mul]
    exact (mul_le_mul hx.2 hu (abs_nonneg _) ht).trans (mul_one t).le
  have gap (x y : ℝ) (hx : x ∈ S) (hy : y ∈ S)
      (hd : |x - y| ≤ Real.pi / 2) : |x - y| ≤ r := by
    have ha : a * Real.sin (x - y) = f y * Real.sin x - f x * Real.sin y := by
      rw [Real.sin_sub]
      unfold f
      ring
    have hb : b * Real.sin (x - y) = f x * Real.cos y - f y * Real.cos x := by
      rw [Real.sin_sub]
      unfold f
      ring
    have hdet : m * |Real.sin (x - y)| ≤ 2 * t := by
      unfold m
      rw [two_mul]
      rcases le_total |a| |b| with h | h
      · rw [max_eq_right h, ← abs_mul, hb]
        exact (abs_sub _ _).trans (add_le_add
          (small x _ hx (Real.abs_cos_le_one y)) (small y _ hy (Real.abs_cos_le_one x)))
      · rw [max_eq_left h, ← abs_mul, ha]
        exact (abs_sub _ _).trans (add_le_add
          (small y _ hy (Real.abs_sin_le_one x)) (small x _ hx (Real.abs_sin_le_one y)))
    -- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/arxiv-2103.15249.lean#L5-L7 (via LTS Wiki)
    have hs := Real.mul_le_sin (abs_nonneg _) hd
    have hc : (1 : ℝ) / 2 ≤ 2 / Real.pi := by
      apply (le_div_iff₀ Real.pi_pos).mpr
      linarith [Real.pi_lt_four]
    have hl : Real.sin |x - y| ≤ |Real.sin (x - y)| := by
      rcases le_total 0 (x - y) with h | h
      · rw [abs_of_nonneg h]
        exact le_abs_self _
      · rw [abs_of_nonpos h, Real.sin_neg]
        exact neg_le_abs _
    have hh : |x - y| ≤ 2 * |Real.sin (x - y)| := by
      linarith [mul_le_mul_of_nonneg_right hc (abs_nonneg (x - y))]
    apply (le_div_iff₀ hm).mpr
    linarith [mul_le_mul_of_nonneg_left hh hm.le]
  have cover (u v : ℝ) (h : v - u ≤ Real.pi / 2) :
      ∃ c : ℝ, ∀ x ∈ S, x ∈ Set.Icc u v → x ∈ Set.Icc (c - r) (c + r) := by
    by_cases hp : ∃ y ∈ S, y ∈ Set.Icc u v
    · obtain ⟨y, hy, hyu, hyv⟩ := hp
      refine ⟨y, ?_⟩
      rintro x hx ⟨hxu, hxv⟩
      have hd : |x - y| ≤ Real.pi / 2 := abs_le.mpr (by constructor <;> linarith)
      obtain ⟨h₁, h₂⟩ := abs_le.mp (gap x y hx hy hd)
      constructor <;> linarith
    · exact ⟨0, fun x hx h' => (hp ⟨x, hx, h'⟩).elim⟩
  obtain ⟨c, hc⟩ := cover 0 (Real.pi / 2) (by linarith)
  obtain ⟨d, hd⟩ := cover (Real.pi / 2) Real.pi (by linarith)
  have sub : S ⊆ Set.Icc (c - r) (c + r) ∪ Set.Icc (d - r) (d + r) := by
    intro x hx
    rcases le_total x (Real.pi / 2) with h | h
    · exact Or.inl (hc x hx ⟨hx.1.1, h⟩)
    · exact Or.inr (hd x hx ⟨h, hx.1.2.le⟩)
  have hv : volume.real S ≤ 4 * r := by
    refine (measureReal_mono sub (isCompact_Icc.union isCompact_Icc).measure_lt_top.ne).trans
      ((measureReal_union_le _ _).trans ?_)
    rw [Real.volume_real_Icc, Real.volume_real_Icc,
      max_eq_left (by linarith : 0 ≤ c + r - (c - r)),
      max_eq_left (by linarith : 0 ≤ d + r - (d - r))]
    linarith
  calc
    m * volume.real S ≤ m * (4 * r) := mul_le_mul_of_nonneg_left hv hm.le
    _ = 16 * t := by unfold r; field_simp; ring
    _ ≤ 20 * t := by linarith

lemma lower_square (x : Point) (hx : x ∈ region square) (θ : ℝ) :
    |normalCoord x θ| ≤ (|Real.cos θ| + |Real.sin θ|) / 2 := by
  have a := hx (0 : Fin 4)
  have b := hx (1 : Fin 4)
  have c := hx (2 : Fin 4)
  have d := hx (3 : Fin 4)
  change 1*x.1 + 0*x.2 - 1/2 ≤ 0 at a
  change -1*x.1 + 0*x.2 - 1/2 ≤ 0 at b
  change 0*x.1 + 1*x.2 - 1/2 ≤ 0 at c
  change 0*x.1 + -1*x.2 - 1/2 ≤ 0 at d
  have h₁ : |x.1| ≤ 1/2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h₂ : |x.2| ≤ 1/2 := abs_le.mpr ⟨by linarith, by linarith⟩
  unfold normalCoord
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  linarith only [mul_le_mul_of_nonneg_right h₁ (abs_nonneg (Real.cos θ)),
    mul_le_mul_of_nonneg_right h₂ (abs_nonneg (Real.sin θ))]

lemma lower_between {s t d u : ℝ} (hg : d/40 < |s - t|)
    (hc : |u - (s + t)/2| < d/80) : s < u ∧ u < t ∨ t < u ∧ u < s := by
  obtain ⟨h₁, h₂⟩ := abs_lt.mp hc
  rcases le_total s t with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hg
    left
    constructor <;> linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hg
    right
    constructor <;> linarith

lemma diameter_le_hit (P : Cell) (hP : region P ⊆ region square) :
    Metric.diam (region P) ≤ 1000 * marks.real {z | hit P z} := by
  have : IsProbabilityMeasure marks := law_prob
  apply Metric.diam_le_of_forall_dist_le (by positivity)
  intro x hx y hy
  rcases eq_or_ne x y with he|hne
  · rw [he, dist_self]
    positivity
  let d := dist x y
  have hd : 0 < d := dist_pos.mpr hne
  let C := {θ : ℝ | θ ∈ Set.Ico 0 Real.pi ∧
    |(x.1-y.1) * Real.cos θ + (x.2-y.2) * Real.sin θ| ≤ d/40}
  let A := Set.Ico 0 Real.pi \ C
  have hm : MeasurableSet C := by
    have hm' : Measurable (fun θ : ℝ =>
        |(x.1-y.1) * Real.cos θ + (x.2-y.2) * Real.sin θ|) := by fun_prop
    exact measurableSet_Ico.inter (measurableSet_le hm' measurable_const)
  have ha : MeasurableSet A := measurableSet_Ico.diff hm
  have hfin : volume (Set.Ico (0:ℝ) Real.pi) ≠ ⊤ := by simp
  have hf : volume A ≠ ⊤ := measure_ne_top_of_subset Set.sdiff_subset hfin
  have small : volume.real C ≤ 1/2 := by
    have hb : d * volume.real C ≤ 20 * (d/40) := by
      change dist x y * volume.real C ≤ _
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact band_le _ _ _ (by positivity)
    apply le_of_mul_le_mul_left _ hd
    linarith
  have large : 1 ≤ volume.real A := by
    unfold A
    rw [measureReal_sdiff (show C ⊆ Set.Ico 0 Real.pi from fun _ h => h.1) hm hfin,
      Real.volume_real_Ico_of_le Real.pi_pos.le]
    linarith [Real.pi_gt_three]
  let f := fun θ => (normalCoord x θ + normalCoord y θ)/2
  have between (z : ℝ × ℝ) (h : z.1 ∈ A) (hu : |z.2 - f z.1| < d/80) :
      normalCoord x z.1 < z.2 ∧ z.2 < normalCoord y z.1 ∨
      normalCoord y z.1 < z.2 ∧ z.2 < normalCoord x z.1 := by
    apply lower_between _ hu
    have hg : d/40 < |(x.1-y.1) * Real.cos z.1 + (x.2-y.2) * Real.sin z.1| :=
      lt_of_not_ge fun hbad => h.2 ⟨h.1,hbad⟩
    convert hg using 2
    unfold normalCoord
    ring
  have ht := mark_lower A ha hf f (by unfold f normalCoord; fun_prop) (d/80)
    (by positivity) (by
      intro z h hu
      obtain ⟨xlo, xhi⟩ := abs_le.mp (lower_square x (hP hx) z.1)
      obtain ⟨ylo, yhi⟩ := abs_le.mp (lower_square y (hP hy) z.1)
      refine ⟨h.1, abs_lt.mpr ?_⟩
      rcases between z h hu with ⟨hl,hr⟩|⟨hl,hr⟩
      · exact ⟨xlo.trans_lt hl, hr.trans_le yhi⟩
      · exact ⟨ylo.trans_lt hl, hr.trans_le xhi⟩)
  have hsub : {z : Draw | z.1.1 ∈ A ∧ |z.1.2 - f z.1.1| < d/80} ⊆ {z | hit P z} := by
    rintro z ⟨h, hu⟩
    rcases between z.1 h hu with ⟨hl,hr⟩|⟨hl,hr⟩
    · exact ⟨⟨x,hx,hl⟩, ⟨y,hy,hr⟩⟩
    · exact ⟨⟨y,hy,hl⟩, ⟨x,hx,hr⟩⟩
  have hmon := measureReal_mono (μ := marks) hsub
  change d ≤ _
  linarith only [hd, mul_le_mul_of_nonneg_right large hd.le, ht, hmon]

lemma cell_bounded (P : Cell) (hp : region P ⊆ region square) :
    Bornology.IsBounded (region P) := by
  refine ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).isBounded.subset ?_
  intro x hx
  have h := hp hx
  have a := h (0 : Fin 4)
  have b := h (1 : Fin 4)
  have c := h (2 : Fin 4)
  have d := h (3 : Fin 4)
  change side (1,0,1/2,false) x ≤ 0 at a
  change side (-1,0,1/2,false) x ≤ 0 at b
  change side (0,1,1/2,true) x ≤ 0 at c
  change side (0,-1,1/2,true) x ≤ 0 at d
  norm_num [side] at a b c d
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

lemma offset_bound (P : Cell) (hp : region P ⊆ region square)
    (x : Point) (hx : x ∈ region P) (z : Draw) (hz : hit P z) :
    |z.1.2 - (x.1 * Real.cos z.1.1 + x.2 * Real.sin z.1.1)| ≤
    2 * Metric.diam (region P) := by
  have diff (y : Point) (hy : y ∈ region P) :
      |(y.1 - x.1) * Real.cos z.1.1 + (y.2 - x.2) * Real.sin z.1.1| ≤
      2 * Metric.diam (region P) := by
    have h := Metric.dist_le_diam_of_mem (cell_bounded P hp) hy hx
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff] at h
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, two_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans h.1)
      ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans h.2)
  obtain ⟨⟨a, ha, na⟩, ⟨b, hb, pb⟩⟩ := hz
  simp only [normalCoord] at na pb
  exact abs_le.mpr ⟨by linarith [(abs_le.mp (diff a ha)).1],
    by linarith [(abs_le.mp (diff b hb)).2]⟩

lemma overlap : ∀ P Q : Cell, region P ⊆ region square → region Q ⊆ region square →
      0 < Metric.diam (region Q) → Metric.diam (region P) ≤ Metric.diam (region Q) →
      ∀ x ∈ region P, ∀ y ∈ region Q,
      dist x y * marks.real {z | hit P z ∧ hit Q z} ≤
        320000 * Metric.diam (region P) * marks.real {z | hit Q z} := by
  intro P Q hp hq pos hle x hx y hy
  let p := Metric.diam (region P)
  let q := Metric.diam (region Q)
  have p0 : 0 ≤ p := Metric.diam_nonneg
  let A := {θ : ℝ | θ ∈ Set.Ico 0 Real.pi ∧
    |(x.1-y.1) * Real.cos θ + (x.2-y.2) * Real.sin θ| ≤ 4*q}
  have hm : MeasurableSet A := measurableSet_Ico.inter
    (measurableSet_le (f := fun θ : ℝ => |(x.1-y.1) * Real.cos θ + (x.2-y.2) * Real.sin θ|)
      (by fun_prop) measurable_const)
  have hf : volume A ≠ ⊤ := ne_of_lt <|
    lt_of_le_of_lt (measure_mono (show A ⊆ Set.Ico 0 Real.pi from fun _ h => h.1))
      (by simp)
  let f := fun θ => x.1 * Real.cos θ + x.2 * Real.sin θ
  have ha : dist x y * volume.real A ≤ 20 * (4*q) := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact band_le _ _ _ (by unfold q; positivity)
  have t := mark_upper A hm hf f (by unfold f; fun_prop) (2*p) (by positivity)
    {z | hit P z ∧ hit Q z} (by
      intro z hz hθ
      have h₁ := offset_bound P hp x hx z hz.1
      have h₂ := offset_bound Q hq y hy z hz.2
      refine ⟨⟨hθ, ?_⟩, h₁⟩
      unfold q
      obtain ⟨a,b⟩ := abs_le.mp h₁
      obtain ⟨c,d⟩ := abs_le.mp h₂
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
  calc
    _ ≤ dist x y * (volume.real A * (2*(2*p))) :=
      mul_le_mul_of_nonneg_left t dist_nonneg
    _ = 4 * p * (dist x y * volume.real A) := by ring
    _ ≤ 4 * p * (20 * (4*q)) := mul_le_mul_of_nonneg_left ha (by positivity)
    _ = 320 * p * q := by ring
    _ ≤ 320 * p * (1000 * marks.real {z | hit Q z}) :=
      mul_le_mul_of_nonneg_left (diameter_le_hit Q hq) (by positivity)
    _ = _ := by unfold p; ring

lemma variance_bound {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : ℕ → Ω → ℝ) (B : ℕ → ℝ) (C : ℝ) (D : ℝ)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hB : B 0 ≤ 1)
    (hW : ∀ n, (∫ ω, W n ω ^ 2 ∂μ) ≤ B n)
    (X : ℕ → ℕ → Ω → ℝ) (J : ℕ)
    (hX : ∀ n i j, Integrable (fun ω => X n i ω * X n j ω) μ)
    (hSq : ∀ n, B (n + 1) ≤ (∫ ω, (∑ i ∈ Finset.range J, X n i ω) ^ 2 ∂μ) + 1)
    (hdiag : ∀ n, (∑ i ∈ Finset.range J, ∫ ω, X n i ω ^ 2 ∂μ) ≤ B n * (2/3 : ℝ))
    (hoff : ∀ n i j, i ≠ j → (∫ ω, X n i ω * X n j ω ∂μ) ≤
      C * ∏ k ∈ Finset.range (n+1), (1 + D * (1/2 : ℝ)^k)) :
    ∃ L : ℝ, ∀ n, (∫ ω, W n ω ^ 2 ∂μ) ≤ L := by
  let K := C * Real.exp (D * 2)
  have hK : 0 ≤ K := by unfold K; positivity
  have hup (n : ℕ) : C * (∏ k ∈ Finset.range (n+1), (1 + D * (1/2 : ℝ)^k)) ≤ K := by
    apply mul_le_mul_of_nonneg_left _ hC
    refine (Real.prod_one_add_le_exp_sum _ (f := fun k : ℕ => D * (1/2 : ℝ)^k)
      (fun _ => by positivity)).trans ?_
    rw [Real.exp_le_exp, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_geometric_two_le _) hD
  have hrec (n : ℕ) : B (n+1) ≤ B n * (2/3) + (J : ℝ) * (J * K) + 1 := by
    refine (hSq n).trans (add_le_add_left ?_ _)
    simp only [pow_two, Finset.sum_mul_sum]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hX n i j))]
    refine le_trans ?_ (add_le_add_left (hdiag n) _)
    have hc : (J : ℝ) * (J * K) = ∑ _i ∈ Finset.range J, (J : ℝ) * K := by simp
    rw [hc, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [integral_finsetSum _ (fun j _ => hX n i j)]
    calc
      _ ≤ ∑ j ∈ Finset.range J, ((if j = i then (∫ ω, X n i ω ^ 2 ∂μ) else 0) + K) := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hj : j = i
        · subst j
          simp only [if_true, pow_two]
          exact le_add_of_nonneg_right hK
        · simpa only [if_neg hj, zero_add] using (hoff n i j (Ne.symm hj)).trans (hup n)
      _ = _ := by simp [Finset.sum_add_distrib, hi]
  let A := (J : ℝ) * (J * K) + 1
  refine ⟨3 * A, fun n => (hW n).trans ?_⟩
  induction n with
  | zero =>
    have h : 1 ≤ A := le_add_of_nonneg_left (by positivity)
    linarith
  | succ n ih =>
    unfold A at *
    linarith [hrec n]

lemma infinite_mass {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : ℕ → Set Ω) (X : ℕ → Ω → ℝ) (hX : ∀ n, Integrable (X n) μ)
    (hX2 : ∀ n, Integrable (fun ω => X n ω ^ 2) μ)
    (mean : ∀ n, (∫ ω, X n ω ∂μ) = 1) (C : ℝ)
    (bound : ∀ n, (∫ ω, X n ω ^ 2 ∂μ) ≤ C)
    (support : ∀ n, ∀ᵐ ω ∂μ, X n ω ≠ 0 → ω ∈ E n) (mono : Antitone E) :
    0 < μ (⋂ n, E n) := by
  by_contra! hnull
  have hmiss : ∀ᵐ ω ∂μ, ω ∉ ⋂ n, E n := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using (nonpos_iff_eq_zero.mp hnull)
  have hs : ∀ᵐ ω ∂μ, ∀ n, X n ω ≠ 0 → ω ∈ E n := ae_all_iff.mpr support
  -- The negative part of this quadratic is bounded, and has nonzero integral.
  let Y (n : ℕ) (ω : Ω) := X n ω ^ 2 - (C + 1) * X n ω
  let Z (n : ℕ) (ω : Ω) := Y n ω - |Y n ω|
  have hY (n : ℕ) : Integrable (Y n) μ := (hX2 n).sub ((hX n).const_mul _)
  have hZ (n : ℕ) : Integrable (Z n) μ := (hY n).sub (hY n).abs
  have ht : Filter.Tendsto (fun n => ∫ ω, Z n ω ∂μ) Filter.atTop (nhds 0) := by
    rw [← integral_zero Ω ℝ (μ := μ)]
    refine tendsto_integral_of_dominated_convergence (fun _ => (C + 1) ^ 2)
      (fun n => (hZ n).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro n
      refine ae_of_all μ (fun ω => ?_)
      rw [Real.norm_eq_abs, abs_le]
      have hle : 0 ≤ 2 * Y n ω + (C + 1) ^ 2 := by
        unfold Y
        nlinarith [sq_nonneg (X n ω), sq_nonneg (X n ω - (C + 1))]
      unfold Z
      rcases le_total 0 (Y n ω) with h | h
      · rw [abs_of_nonneg h]
        constructor <;> nlinarith [sq_nonneg (C + 1)]
      · rw [abs_of_nonpos h]
        constructor <;> nlinarith [sq_nonneg (C + 1)]
    · filter_upwards [hmiss, hs] with ω he hh
      rw [Set.mem_iInter] at he
      obtain ⟨k, hk⟩ := not_forall.mp he
      apply Filter.EventuallyEq.tendsto
      filter_upwards [Filter.eventually_ge_atTop k] with n hn
      have hx : X n ω = 0 := by
        by_contra h
        exact hk (mono hn (hh n h))
      simp [Z, Y, hx]
  have hn : (0 : ℝ) ≤ -1 := by
    apply le_of_tendsto ht
    refine Filter.Eventually.of_forall (fun n => ?_)
    have hle : Z n ≤ Y n := fun ω => sub_le_self _ (abs_nonneg _)
    refine (integral_mono (hZ n) (hY n) hle).trans ?_
    unfold Y
    rw [integral_sub (hX2 n) ((hX n).const_mul _), integral_const_mul, mean n]
    linarith [bound n]
  norm_num at hn

lemma decreasing : Antitone live := by
  apply antitone_nat_of_succ_le
  intro n ω h
  change cells ω (n+1) ≠ [] at h
  change cells ω n ≠ []
  intro hempty
  exact h (by rw [cells, hempty, List.flatMap_nil])

theorem main : H1 → H2 → type_of% @OMA.S_mo_95052.main := by
  intro h₁ h₂ ν hν e
  subst ν
  obtain ⟨K, δ, m, mk, sq, pos, g⟩ := h₁
  obtain ⟨W, B, X, J, C, D, hc, hd, hb, int, sqint, mean, supp, hs, prodInt,
    step, diag, off⟩ := h₂ marks overlap K δ m mk sq pos g
  have : IsProbabilityMeasure (process marks) := by unfold process; infer_instance
  obtain ⟨L, bound⟩ := variance_bound (process marks) W B C D hc hd hb hs X J prodInt step diag off
  exact infinite_mass (process marks) live W int sqint mean L bound supp decreasing

end OMA.R_mo_95052_R1
