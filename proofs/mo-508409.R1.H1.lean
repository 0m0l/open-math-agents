import OMAReductions.R_mo_508409_R1
import Mathlib

-- Credit: @bigdegenenergy

open scoped unitInterval ENNReal NNReal
open OMA.S_mo_508409

noncomputable section

private theorem surface_ext {S : Type} [TopologicalSpace S] {k : ℝ}
    {g h : SurfaceMetric S k} (heq : ∀ x y, g.metric.dist x y = h.metric.dist x y) :
    g = h := by
  have hm : g.metric = h.metric := by
    apply MetricSpace.ext
    apply Dist.ext
    funext x y
    exact heq x y
  cases g with
  | mk gm gc gmid gcurv =>
    cases h with
    | mk hm' hc hmid hcurv =>
      simp only at hm
      subst hm'
      rfl

private theorem angle_scale (a b d q : ℝ) (hq : 0 < q) :
    modelAngle 0 (q*a) (q*b) (q*d) = modelAngle 0 a b d := by
  unfold modelAngle
  simp only [lt_self_iff_false, if_false]
  congr 1
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  field_simp [ne_of_gt hq, ha, hb]
  <;> ring

private def scaledMetric {S : Type} [MetricSpace S] (q : ℝ) (hq : 0 < q) : MetricSpace S :=
  MetricSpace.ofDistTopology (fun x y => q * dist x y)
    (by intro x; simp)
    (by intro x y; rw [dist_comm])
    (by intro x y z; calc
      q * dist x z ≤ q * (dist x y + dist y z) := mul_le_mul_of_nonneg_left (dist_triangle x y z) hq.le
      _ = q * dist x y + q * dist y z := mul_add _ _ _)
    (by
      intro s
      rw [Metric.isOpen_iff]
      constructor
      · intro hs x hx
        obtain ⟨r, hr, hball⟩ := hs x hx
        refine ⟨q*r, mul_pos hq hr, ?_⟩
        intro y hy
        apply hball
        rw [Metric.mem_ball, dist_comm]
        exact (mul_lt_mul_iff_right₀ hq).mp hy
      · intro hs x hx
        obtain ⟨r, hr, hball⟩ := hs x hx
        refine ⟨r/q, div_pos hr hq, ?_⟩
        intro y hy
        apply hball
        rw [Metric.mem_ball, dist_comm] at hy
        simpa [mul_comm] using (lt_div_iff₀ hq).mp hy)
    (by
      intro x y h
      exact dist_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (ne_of_gt hq)))

private theorem scaledMetric_dist {S : Type} [MetricSpace S] (q : ℝ) (hq : 0 < q) (x y : S) :
    (scaledMetric q hq).dist x y = q * dist x y := rfl

private def scaleSurface {S : Type} [TopologicalSpace S]
    (g : SurfaceMetric S 0) (q : ℝ) (hq : 0 < q) : SurfaceMetric S 0 := by
  letI : MetricSpace S := g.metric
  refine ⟨scaledMetric q hq, g.compatible, ?_, ?_⟩
  · intro x y
    obtain ⟨z, hz₁, hz₂⟩ := g.midpoint x y
    refine ⟨z, ?_, ?_⟩ <;> simp only [scaledMetric_dist, hz₁, hz₂] <;> ring
  · intro p
    obtain ⟨r, hr, _, hcomp⟩ := g.curvature p
    refine ⟨q*r, mul_pos hq hr, ?_, ?_⟩
    · intro impossible
      exact (lt_irrefl (0 : ℝ) impossible).elim
    · intro o x y z ho hx hy hz hox hoy hoz
      have ht (w : S) (hw : (scaledMetric q hq).dist p w < q*r) : dist p w < r :=
        (mul_lt_mul_iff_right₀ hq).mp hw
      simpa only [scaledMetric_dist, angle_scale _ _ _ _ hq] using
        hcomp o x y z (ht o ho) (ht x hx) (ht y hy) (ht z hz) hox hoy hoz

@[local simp] private theorem scaleSurface_dist {S : Type} [TopologicalSpace S]
    (g : SurfaceMetric S 0) (q : ℝ) (hq : 0 < q) (x y : S) :
    (scaleSurface g q hq).metric.dist x y = q * g.metric.dist x y := rfl

private def expSurface {S : Type} [TopologicalSpace S] (g : SurfaceMetric S 0) (a : ℝ) :=
  scaleSurface g (Real.exp a) (Real.exp_pos a)

private theorem expSurface_bound {S : Type} [TopologicalSpace S]
    (g : SurfaceMetric S 0) (a b : ℝ) :
    markedDist (expSurface g a) (expSurface g b) ≤ ENNReal.ofReal |b-a| := by
  let q : ℝ≥0 := ⟨|b-a|, abs_nonneg _⟩
  change _ ≤ ENNReal.ofReal (q : ℝ)
  rw [← ENNReal.coe_nnreal_eq]
  unfold markedDist
  refine iInf_le_of_le q (iInf_le_of_le ?_ le_rfl)
  refine ⟨Homeomorph.refl S, ?_, ?_⟩
  · refine ⟨fun _ => Homeomorph.refl S, rfl, rfl, ?_, ?_⟩ <;>
      simpa using (continuous_snd : Continuous (fun p : I × S => p.2))
  · have hd (x y : S) : 0 ≤ g.metric.dist x y := @dist_nonneg S g.metric.toPseudoMetricSpace x y
    intro x y
    change (Real.exp b * g.metric.dist x y ≤ Real.exp (q : ℝ) * (Real.exp a * g.metric.dist x y)) ∧
      (Real.exp a * g.metric.dist x y ≤ Real.exp (q : ℝ) * (Real.exp b * g.metric.dist x y))
    constructor
    · rw [← mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_right _ (hd x y)
      apply Real.exp_le_exp.mpr
      change b ≤ |b-a| + a
      linarith [le_abs_self (b-a)]
    · rw [← mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_right _ (hd x y)
      apply Real.exp_le_exp.mpr
      change a ≤ |b-a| + b
      linarith [neg_abs_le (b-a)]

private theorem log_le_markedDist {S : Type} [top : TopologicalSpace S] [CompactSpace S]
    [Nontrivial S] (g h : SurfaceMetric S 0) (c : ℝ) (hc : 0 < c)
    (hscale : ∀ x y, h.metric.dist x y = c * g.metric.dist x y) :
    ENNReal.ofReal |Real.log c| ≤ markedDist g h := by
  unfold markedDist
  refine le_iInf fun b => le_iInf fun ⟨f, _, hf⟩ => ?_
  let orig : CompactSpace S := inferInstance
  letI : MetricSpace S := g.metric
  have hcompact : @CompactSpace S g.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace :=
    g.compatible.symm ▸ orig
  let D := Metric.diam (Set.univ : Set S)
  have hb : Bornology.IsBounded (Set.univ : Set S) :=
    @Metric.isBounded_of_compactSpace S Set.univ g.metric.toPseudoMetricSpace hcompact
  have hD : 0 < D := Metric.diam_pos Set.nontrivial_univ hb
  have hdist (x y : S) : g.metric.dist x y ≤ D :=
    Metric.dist_le_diam_of_mem hb (Set.mem_univ _) (Set.mem_univ _)
  have h₁ : D ≤ (Real.exp (b : ℝ) / c) * D := by
    apply Metric.diam_le_of_forall_dist_le (mul_nonneg (div_pos (Real.exp_pos _) hc).le hD.le)
    intro x _ y _
    obtain ⟨u, rfl⟩ := f.surjective x
    obtain ⟨v, rfl⟩ := f.surjective y
    have hh := (hf u v).1
    rw [hscale] at hh
    change g.metric.dist (f u) (f v) ≤ _
    rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm _ c]
    exact hh.trans (mul_le_mul_of_nonneg_left (hdist u v) (Real.exp_pos _).le)
  have h₂ : D ≤ (Real.exp (b : ℝ) * c) * D := by
    apply Metric.diam_le_of_forall_dist_le (mul_nonneg (mul_pos (Real.exp_pos _) hc).le hD.le)
    intro x _ y _
    have hh := (hf x y).2
    rw [hscale, ← mul_assoc] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (hdist _ _) (mul_pos (Real.exp_pos _) hc).le)
  have hc₁ : c ≤ Real.exp (b : ℝ) := by
    have hh := le_of_mul_le_mul_right (show 1 * D ≤ _ by simpa only [one_mul] using h₁) hD
    simpa only [one_mul] using (le_div_iff₀ hc).mp hh
  have hc₂ : 1 ≤ Real.exp (b : ℝ) * c :=
    le_of_mul_le_mul_right (show 1 * D ≤ _ by simpa only [one_mul] using h₂) hD
  have hlog₁ : Real.log c ≤ (b : ℝ) := Real.exp_le_exp.mp (by rwa [Real.exp_log hc])
  have hlog₂ : 0 ≤ (b : ℝ) + Real.log c := Real.exp_le_exp.mp (by
    rwa [Real.exp_zero, Real.exp_add, Real.exp_log hc])
  rw [ENNReal.coe_nnreal_eq]
  apply ENNReal.ofReal_le_ofReal
  rw [abs_le]
  constructor <;> linarith

private theorem path_continuous {S : Type} [TopologicalSpace S]
    (g : SurfaceMetric S 0) (L : ℝ) :
    continuousPath (fun t => expSurface g ((t : ℝ) * L)) := by
  intro s ε hε
  have hε' : 0 < (ε : ℝ) := by exact_mod_cast hε
  have hL : 0 < |L| + 1 := by linarith [abs_nonneg L]
  refine ⟨(ε : ℝ) / (|L| + 1), div_pos hε' hL, ?_⟩
  intro t ht
  refine (expSurface_bound g _ _).trans_lt ?_
  rw [ENNReal.coe_nnreal_eq, ENNReal.ofReal_lt_ofReal_iff hε', ← sub_mul, abs_mul]
  change |(s : ℝ) - (t : ℝ)| < _ at ht
  rw [abs_sub_comm] at ht
  have hh := (lt_div_iff₀ hL).mp ht
  nlinarith [abs_nonneg ((t : ℝ) - (s : ℝ))]

private theorem path_sum {S : Type} [TopologicalSpace S]
    (g : SurfaceMetric S 0) (L : ℝ) (n : ℕ) (t : ℕ → I) (ht : Monotone t) :
    ∑ i ∈ Finset.range n, markedDist (expSurface g ((t i : ℝ) * L))
      (expSurface g ((t (i+1) : ℝ) * L)) ≤ ENNReal.ofReal |L| := by
  have hmono (i : ℕ) : (t i : ℝ) ≤ (t (i+1) : ℝ) := ht (Nat.le_succ i)
  calc
    _ ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (((t (i+1) : ℝ) - (t i : ℝ)) * |L|) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [← sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hmono i))] using
        expSurface_bound g ((t i : ℝ) * L) ((t (i+1) : ℝ) * L)
    _ = ENNReal.ofReal (((t n : ℝ) - (t 0 : ℝ)) * |L|) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ =>
        mul_nonneg (sub_nonneg.mpr (hmono i)) (abs_nonneg L)), ← Finset.sum_mul,
        Finset.sum_range_sub (fun i => (t i : ℝ))]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      have hh : (t n : ℝ) - (t 0 : ℝ) ≤ 1 := by linarith [(t n).2.2, (t 0).2.1]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hh (abs_nonneg L))

theorem OMA.solution : OMA.R_mo_508409_R1.H1 := by
  intro S instTop instCompact g h c hc hscale
  classical
  cases subsingleton_or_nontrivial S with
  | inl hs =>
    have heq : g = h := surface_ext (fun x y => by
      rw [hs.elim x y]
      exact (@dist_self S g.metric.toPseudoMetricSpace y).trans
        (@dist_self S h.metric.toPseudoMetricSpace y).symm)
    subst h
    have hg : expSurface g 0 = g := surface_ext (by
      intro x y
      change Real.exp 0 * g.metric.dist x y = g.metric.dist x y
      rw [Real.exp_zero, one_mul])
    have hb : markedDist g g = 0 := by
      apply le_antisymm _ bot_le
      simpa [hg] using expSurface_bound g 0 0
    refine ⟨fun _ => g, rfl, rfl, ?_, ?_⟩
    · intro s ε hε
      refine ⟨1, zero_lt_one, fun t _ => ?_⟩
      simpa [hb] using hε
    · intro n t ht
      simp [hb]
  | inr hs =>
    letI : Nontrivial S := hs
    let L := Real.log c
    let p := fun t : I => expSurface g ((t : ℝ) * L)
    have h0 : p 0 = g := surface_ext (by
      intro x y
      change Real.exp (0 * L) * g.metric.dist x y = g.metric.dist x y
      rw [zero_mul, Real.exp_zero, one_mul])
    have h1 : p 1 = h := surface_ext (by
      intro x y
      change Real.exp (1 * Real.log c) * g.metric.dist x y = h.metric.dist x y
      rw [one_mul, Real.exp_log hc, hscale])
    have hfin : markedDist g h ≠ ⊤ := by
      have hh := expSurface_bound g 0 L
      rw [show expSurface g 0 = g by simpa [p] using h0,
        show expSurface g L = h by simpa [p] using h1] at hh
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hh
    refine ⟨p, h0, h1, path_continuous g L, ?_⟩
    intro n t ht
    rw [ENNReal.coe_toNNReal hfin]
    exact (path_sum g L n t ht).trans (log_le_markedDist g h c hc hscale)
