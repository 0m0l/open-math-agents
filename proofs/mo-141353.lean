import OMAStatements.S_mo_141353

/-!
# No compact null translation cover for all convex boundaries

In each layer, each horizontal interval splits into two intervals with a gap. Each child
independently picks one of 64 vertical strips inside its parent's strip. Hoeffding's inequality
selects a layer with small density simultaneously at all points of a translation grid. A bound on
how density changes under translation then extends this estimate to all bounded translations.
The quadratic shear gives the final sample points supporting lines of their convex hull.

The density argument adapts Fässler and Orponen, *Curve packing and modulus estimates*,
https://arxiv.org/abs/1602.01707, Lemma 3.2. See also Marstrand, *Packing smooth curves in R^q*,
https://doi.org/10.1112/S0025579300009542.

Credit: @UlteriorAI.
-/

open Set MeasureTheory

namespace Mo141353Disproof

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def point (x y : ℝ) : Plane :=
  WithLp.toLp 2 ![x, y]

@[simp] theorem point_zero (x y : ℝ) : point x y 0 = x := rfl
@[simp] theorem point_one (x y : ℝ) : point x y 1 = y := rfl

theorem small_set_on_convex_frontier (X : Set ℝ) (h : ℝ → ℝ)
    (hx : X ⊆ Icc 0 (1 / 4)) (hh : ∀ x ∈ X, h x ∈ Icc 0 (1 / 16))
    (hslope : ∀ x ∈ X, ∀ y ∈ X, h x - h y ≤ (y - x) ^ 2) :
    ∃ C : Set Plane, IsCompact C ∧ Convex ℝ C ∧ Metric.diam C ≤ 1 ∧
      (fun x => point x (x ^ 2 + h x)) '' X ⊆ frontier C := by
  let G : Set Plane := (fun x => point x (x ^ 2 + h x)) '' X
  let C : Set Plane := closure (convexHull ℝ G)
  have hball : G ⊆ Metric.closedBall 0 (1 / 2) := by
    rintro p ⟨x, hX, rfl⟩
    have hb := hx hX
    have hhx := hh x hX
    change 0 ≤ x ∧ x ≤ 1 / 4 at hb
    change 0 ≤ h x ∧ h x ≤ 1 / 16 at hhx
    rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    simp only [point_zero, point_one, Real.norm_eq_abs, sq_abs]
    have hx2 : x ^ 2 ≤ (1 / 4 : ℝ)^2 := pow_le_pow_left₀ hb.1 hb.2 2
    have hy2 : (x ^ 2 + h x) ^ 2 ≤ (1 / 8 : ℝ)^2 :=
      pow_le_pow_left₀ (by positivity [hhx.1]) (by linarith [hhx.2]) 2
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hCb : C ⊆ Metric.closedBall 0 (1 / 2) :=
    closure_minimal (convexHull_min hball (convex_closedBall _ _)) Metric.isClosed_closedBall
  refine ⟨C, (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hCb,
    (convex_convexHull ℝ G).closure, ?_, ?_⟩
  · simpa using (Metric.diam_le_of_subset_closedBall (by norm_num : (0 : ℝ) ≤ 1 / 2) hCb)
  · rintro p ⟨x, hX, rfl⟩
    let L : Plane →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 1 -
      (2 * x) • PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 0
    let A : Set Plane := {p | h x - x ^ 2 ≤ L p}
    have hL : ∀ p, L p = p 1 - (2 * x) * p 0 := fun _ => rfl
    have hAconv : Convex ℝ A := (convex_Ici _).linear_preimage L
    have hAclosed : IsClosed A := by
      refine isClosed_le continuous_const ?_
      change Continuous (fun p : Plane => p 1 - (2 * x) * p 0)
      exact (PiLp.continuous_apply 2 _ 1).sub (continuous_const.mul (PiLp.continuous_apply 2 _ 0))
    have hGA : G ⊆ A := by
      rintro p ⟨y, hy, rfl⟩
      change h x - x ^ 2 ≤ L _
      rw [hL, point_zero, point_one]
      linarith only [show h x - h y ≤ y ^ 2 - 2 * x * y + x ^ 2 by
        convert hslope x hX y hy using 1; ring]
    have hCA : C ⊆ A := closure_minimal (convexHull_min hGA hAconv) hAclosed
    have hp : point x (x ^ 2 + h x) ∈ C := subset_closure (subset_convexHull ℝ G ⟨x, hX, rfl⟩)
    rw [mem_frontier_iff_notMem_interior hp]
    intro hi
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
    have hnear : point x (x ^ 2 + h x - ε / 2) ∈ Metric.ball (point x (x ^ 2 + h x)) ε := by
      rw [Metric.mem_ball, PiLp.dist_eq_of_L2, Fin.sum_univ_two]
      simp only [point_zero, point_one, dist_self, zero_pow (by decide : 2 ≠ 0), zero_add]
      rw [Real.sqrt_sq dist_nonneg, Real.dist_eq]
      rw [show x ^ 2 + h x - ε / 2 - (x ^ 2 + h x) = -(ε / 2) by ring,
        abs_neg, abs_of_pos (by positivity)]
      linarith
    have hbad := hCA (hsub hnear)
    change h x - x ^ 2 ≤ L _ at hbad
    rw [hL, point_zero, point_one] at hbad
    linarith

end Mo141353Disproof


open Set MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace Mo141353Disproof

theorem select_with_bounded_sums
    {ι β τ : Type*} [Fintype ι] [Fintype β] [Fintype τ] [Nonempty β]
    (F : τ → ι → β → ℝ) (w e : ℝ) (hw : 0 ≤ w) (he : 0 ≤ e)
    (hF : ∀ t i x, F t i x ∈ Icc 0 w)
    (hsmall : (Fintype.card τ : ℝ) * Real.exp
      (-e ^ 2 / (2 * (Fintype.card ι : ℝ) * (w / 2) ^ 2)) < 1) :
    ∃ ω : ι → β, ∀ t, ∑ i, F t i (ω i) ≤
      (∑ i, (∑ x, F t i x) / Fintype.card β) + e := by
  classical
  let : MeasurableSpace β := ⊤
  let : MeasurableSingletonClass β := ⟨fun _ => trivial⟩
  let p : PMF β := PMF.uniformOfFintype β
  let ν : Measure β := p.toMeasure
  let μ : Measure (ι → β) := Measure.pi (fun _ => ν)
  have : IsProbabilityMeasure ν := PMF.toMeasure.isProbabilityMeasure _
  have hν (f : β → ℝ) : ∫ x, f x ∂ν = (∑ x, f x) / Fintype.card β := by
    rw [PMF.integral_eq_sum]
    simp only [p, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
    rw [← Finset.mul_sum, div_eq_mul_inv, mul_comm]
  let X (t : τ) (i : ι) (ω : ι → β) := F t i (ω i)
  let m (t : τ) (i : ι) := ∫ ω, X t i ω ∂μ
  have hmean (t : τ) (i : ι) : m t i = (∑ x, F t i x) / Fintype.card β := by
    rw [show m t i = (∫ ω : ι → β, F t i (ω i) ∂μ) from rfl, integral_comp_eval]
    · exact hν _
    · exact ((measurable_of_countable (F t i)).aestronglyMeasurable)
  let Z (t : τ) (i : ι) (ω : ι → β) := X t i ω - m t i
  let c : ℝ≥0 := (‖w - (0 : ℝ)‖₊ / 2) ^ 2
  let B (t : τ) : Set (ι → β) := {ω | e ≤ ∑ i, Z t i ω}
  have hB (t : τ) : μ.real (B t) ≤ Real.exp
      (-e ^ 2 / (2 * (Fintype.card ι : ℝ) * (w / 2) ^ 2)) := by
    have hIndep : iIndepFun (Z t) μ := by
      exact iIndepFun_pi (μ := fun _ => ν) (X := fun i x => F t i x - m t i)
        fun i => (measurable_of_countable _).aemeasurable
    have hsub (i : ι) : HasSubgaussianMGF (Z t i) c μ :=
      hasSubgaussianMGF_of_mem_Icc (a := 0) (b := w)
        (show AEMeasurable (X t i) μ from
          ((measurable_of_countable (F t i)).comp (measurable_pi_apply i)).aemeasurable)
        (Filter.Eventually.of_forall (fun ω => hF t i (ω i)))
    have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hIndep
      (s := Finset.univ) (c := fun _ => c) (fun i _ => hsub i) he
    simpa [B, c, Real.norm_eq_abs, abs_of_nonneg hw, mul_assoc] using h
  by_contra! hfail
  have hcover : (⋃ t, B t) = univ := by
    apply eq_univ_of_forall
    intro ω
    obtain ⟨t, ht⟩ := hfail ω
    apply mem_iUnion.2
    refine ⟨t, ?_⟩
    change e ≤ ∑ i, (X t i ω - m t i)
    rw [Finset.sum_sub_distrib]
    simp_rw [hmean]
    change (∑ i, (∑ x, F t i x) / Fintype.card β) + e < ∑ i, X t i ω at ht
    linarith
  have hUnion : μ.real (⋃ t, B t) ≤ ∑ t, μ.real (B t) := measureReal_iUnion_fintype_le _
  rw [hcover, probReal_univ] at hUnion
  have hsum := (Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hB t)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  linarith

end Mo141353Disproof


open Set MeasureTheory
open scoped ENNReal

namespace Mo141353Disproof

/-- The image of a half-open rectangle under quadratic shear and translation. -/
def tube (l r b t : ℝ) (v : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 - v.1 ∈ Icc l r ∧ p.2 - v.2 - (p.1 - v.1) ^ 2 ∈ Ico b t}

theorem measurableSet_tube (l r b t : ℝ) (v : ℝ × ℝ) : MeasurableSet (tube l r b t v) := by
  exact measurableSet_Icc.preimage (by fun_prop) |>.inter
    (measurableSet_Ico.preimage (by fun_prop))

theorem volume_tube (l r b t : ℝ) (v : ℝ × ℝ) :
    volume (tube l r b t v) = ENNReal.ofReal (r-l) * ENNReal.ofReal (t-b) := by
  change (volume.prod volume) (tube l r b t v) = _
  rw [Measure.prod_apply (measurableSet_tube ..)]
  let A := Icc (l + v.1) (r + v.1)
  have hsec (x : ℝ) :
      volume (Prod.mk x ⁻¹' tube l r b t v) = A.indicator (fun _ => ENNReal.ofReal (t-b)) x := by
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      change l + v.1 ≤ x ∧ x ≤ r + v.1 at hx
      have heq : Prod.mk x ⁻¹' tube l r b t v =
          Ico (b + v.2 + (x-v.1)^2) (t + v.2 + (x-v.1)^2) := by
        ext y
        change (l ≤ x - v.1 ∧ x - v.1 ≤ r) ∧
          (b ≤ y - v.2 - (x-v.1)^2 ∧ y - v.2 - (x-v.1)^2 < t) ↔ _
        rw [mem_Ico]
        grind
      rw [heq, Real.volume_Ico, show t + v.2 + (x-v.1)^2 - (b + v.2 + (x-v.1)^2) = t-b by ring]
    · rw [indicator_of_notMem hx]
      have heq : Prod.mk x ⁻¹' tube l r b t v = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y h
        apply hx
        change (l ≤ x - v.1 ∧ x - v.1 ≤ r) ∧ _ at h
        change l + v.1 ≤ x ∧ x ≤ r + v.1
        exact ⟨by linarith [h.1.1], by linarith [h.1.2]⟩
      simp [heq]
  simp_rw [hsec]
  rw [lintegral_indicator measurableSet_Icc, lintegral_const, Measure.restrict_apply_univ]
  simp only [Real.volume_Icc]
  rw [show r + v.1 - (l + v.1) = r-l by ring, mul_comm]

theorem volume_tube_ne_top (l r b t : ℝ) (v : ℝ × ℝ) : volume (tube l r b t v) ≠ ∞ := by
  rw [volume_tube]
  finiteness

theorem volumeReal_tube {l r b t : ℝ} (hx : l ≤ r) (hy : b ≤ t) (v : ℝ × ℝ) :
    volume.real (tube l r b t v) = (r-l) * (t-b) := by
  rw [measureReal_def, volume_tube, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]

/-- A shift by at most d in each coordinate fits into a simple enlarged tube. -/
theorem tube_subset_enlarged {l r b t d : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1/4) (hd : d ≤ 1/4)
    {v w : ℝ × ℝ} (hx : |v.1 - w.1| ≤ d) (hy : |v.2 - w.2| ≤ d) :
    tube l r b t v ⊆ tube (l-d) (r+d) (b-2*d) (t+2*d) w := by
  intro p hp
  unfold tube at hp ⊢
  change (l ≤ p.1-v.1 ∧ p.1-v.1 ≤ r) ∧
    (b ≤ p.2-v.2-(p.1-v.1)^2 ∧ p.2-v.2-(p.1-v.1)^2 < t) at hp
  obtain ⟨hxl, hxu⟩ := abs_le.mp hx
  obtain ⟨hyl, hyu⟩ := abs_le.mp hy
  have hd0 := (abs_nonneg _).trans hx
  have hsum : |(p.1-v.1) + (p.1-w.1)| ≤ 1 := by
    apply abs_le.mpr
    exact ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
  have hsq : |(p.1-v.1)^2 - (p.1-w.1)^2| ≤ d := by
    rw [show (p.1-v.1)^2 - (p.1-w.1)^2 = (w.1-v.1) * ((p.1-v.1)+(p.1-w.1)) by ring,
      abs_mul, abs_sub_comm w.1 v.1]
    simpa using mul_le_mul hx hsum (abs_nonneg _) hd0
  obtain ⟨hsql, hsqu⟩ := abs_le.mp hsq
  change (l-d ≤ p.1-w.1 ∧ p.1-w.1 ≤ r+d) ∧
     (b-2*d ≤ p.2-w.2-(p.1-w.1)^2 ∧ p.2-w.2-(p.1-w.1)^2 < t+2*d)
  exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
    ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩

theorem translate_tube_inter_le {l r b t d : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1/4) (hlr : l ≤ r)
    (hbt : b ≤ t) (hd : d ≤ 1/4) {v w : ℝ × ℝ}
    (hx : |v.1 - w.1| ≤ d) (hy : |v.2 - w.2| ≤ d) (E : Set (ℝ × ℝ)) :
    volume.real (E ∩ tube l r b t v) ≤ volume.real (E ∩ tube l r b t w) +
      d * (4*(r-l) + 2*(t-b) + 8*d) := by
  let S := tube l r b t w
  let W := tube (l-d) (r+d) (b-2*d) (t+2*d) w
  have h0 := (abs_nonneg _).trans hx
  have hsub : S ⊆ W := tube_subset_enlarged hl hr hd (by simpa) (by simpa)
  have houter : E ∩ tube l r b t v ⊆ (E ∩ S) ∪ (W \ S) := by
    intro p hp
    by_cases hs : p ∈ S
    · exact Or.inl ⟨hp.1, hs⟩
    · exact Or.inr ⟨tube_subset_enlarged hl hr hd hx hy hp.2, hs⟩
  have hW : volume W ≠ ∞ := volume_tube_ne_top _ _ _ _ _
  have hu : volume ((E ∩ S) ∪ (W \ S)) ≠ ∞ :=
    measure_ne_top_of_subset (union_subset (inter_subset_right.trans hsub) sdiff_subset) hW
  refine (measureReal_mono houter hu).trans ((measureReal_union_le _ _).trans ?_)
  rw [measureReal_sdiff hsub (measurableSet_tube ..) hW]
  dsimp only [W, S]
  rw [volumeReal_tube (by linarith) (by linarith), volumeReal_tube hlr hbt]
  ring_nf
  exact le_rfl

end Mo141353Disproof


open Set MeasureTheory

namespace Mo141353Disproof

noncomputable def width (n : ℕ) : ℝ := ((1/2 : ℝ)^n + (1/4 : ℝ)^n) / 8
noncomputable def height (n : ℕ) : ℝ := (1/64 : ℝ)^n / 256

theorem width_pos (n : ℕ) : 0 < width n := by unfold width; positivity
theorem height_pos (n : ℕ) : 0 < height n := by unfold height; positivity

theorem height_next (n : ℕ) : height (n+1) = height n / 64 := by
  simp only [height, pow_succ]; ring

theorem gap_eq (n : ℕ) : width n - 2 * width (n+1) = (1/4 : ℝ)^n / 16 := by
  simp only [width, pow_succ]; ring

theorem sq_gap (n : ℕ) : height n ≤ (width n - 2 * width (n+1))^2 := by
  rw [gap_eq]
  unfold height
  have hp : (1/64 : ℝ)^n ≤ ((1/4 : ℝ)^2)^n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [pow_right_comm] at hp
  nlinarith only [hp]

def Cell : ℕ → Type
  | 0 => Unit
  | n+1 => Cell n × Bool

instance cellFintype : (n : ℕ) → Fintype (Cell n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => @instFintypeProd (Cell n) Bool (cellFintype n) inferInstance

instance cellNonempty : (n : ℕ) → Nonempty (Cell n)
  | 0 => ⟨()⟩
  | n+1 => ⟨(Classical.choice (cellNonempty n), false)⟩

theorem cell_card (n : ℕ) : Fintype.card (Cell n) = 2^n := by
  induction n with
  | zero => simp [Cell]; rfl
  | succ n ih => change Fintype.card (Cell n × Bool) = _; simp [ih, pow_succ]

structure Layer (n : ℕ) where
  left : Cell n → ℝ
  bottom : Cell n → ℝ
  xbounds : ∀ i, 0 ≤ left i ∧ left i + width n ≤ 1/4
  ybounds : ∀ i, 0 ≤ bottom i ∧ bottom i + height n ≤ 1/256
  separate : Pairwise (fun i j => Disjoint (Icc (left i) (left i + width n))
    (Icc (left j) (left j + width n)))
  support : ∀ i j : Cell n, i ≠ j →
    ∀ x ∈ Icc (left i) (left i + width n), ∀ y ∈ Icc (left j) (left j + width n),
    ∀ s ∈ Icc (bottom i) (bottom i + height n), ∀ t ∈ Icc (bottom j) (bottom j + height n),
      s - t ≤ (y - x)^2

noncomputable def Layer.first : Layer 0 where
  left _ := 0
  bottom _ := 0
  xbounds _ := by norm_num [width]
  ybounds _ := by norm_num [height]
  separate := fun i j hij => False.elim (hij (@Subsingleton.elim Unit inferInstance i j))
  support := fun i j hij => False.elim (hij (@Subsingleton.elim Unit inferInstance i j))

noncomputable def Layer.childLeft {n : ℕ} (L : Layer n) (i : Cell n × Bool) : ℝ :=
  L.left i.1 + if i.2 then width n - width (n+1) else 0

noncomputable def Layer.childBottom {n : ℕ} (L : Layer n) (i : Cell n × Bool) (d : Fin 64) : ℝ :=
  L.bottom i.1 + (d : ℕ) * height (n+1)

theorem Layer.childHorizontal {n : ℕ} (L : Layer n) (i : Cell n × Bool) :
    Icc (L.childLeft i) (L.childLeft i + width (n+1)) ⊆
      Icc (L.left i.1) (L.left i.1 + width n) := by
  have hw := width_pos (n+1)
  have hg : 0 ≤ width n - 2 * width (n+1) := by rw [gap_eq]; positivity
  cases i with
  | mk j b => cases b <;> (apply Icc_subset_Icc <;> simp only [childLeft,
      Bool.false_eq_true, ↓reduceIte, add_zero] <;> linarith)

theorem Layer.childVertical {n : ℕ} (L : Layer n) (i : Cell n × Bool) (d : Fin 64) :
    Icc (L.childBottom i d) (L.childBottom i d + height (n+1)) ⊆
      Icc (L.bottom i.1) (L.bottom i.1 + height n) := by
  have hd : (d : ℕ) + 1 ≤ 64 := d.isLt
  have hb := height_pos (n+1)
  have hh := height_next n
  apply Icc_subset_Icc
  · unfold childBottom
    exact le_add_of_nonneg_right (by positivity)
  · unfold childBottom
    have hdf : ((d : ℕ) : ℝ) + 1 ≤ 64 := by exact_mod_cast hd
    nlinarith only [hh, mul_nonneg (show 0 ≤ 64 - (((d : ℕ) : ℝ) + 1) by linarith) hb.le]

theorem Layer.sibling_gap {n : ℕ} (L : Layer n) (j : Cell n)
    {x y : ℝ} (hx : x ∈ Icc (L.childLeft (j, false)) (L.childLeft (j, false) + width (n+1)))
    (hy : y ∈ Icc (L.childLeft (j, true)) (L.childLeft (j, true) + width (n+1))) :
    width n - 2 * width (n+1) ≤ y-x := by
  have hx' := hx.2
  have hy' := hy.1
  simp only [childLeft, Bool.false_eq_true, ↓reduceIte, add_zero] at hx' hy'
  linarith

noncomputable def Layer.extend {n : ℕ} (L : Layer n) (ω : Cell n × Bool → Fin 64) : Layer (n+1) where
  left := L.childLeft
  bottom i := L.childBottom i (ω i)
  xbounds i :=
    ⟨(L.xbounds i.1).1.trans (L.childHorizontal i ⟨le_rfl, by linarith [width_pos (n+1)]⟩).1,
      (L.childHorizontal i ⟨by linarith [width_pos (n+1)], le_rfl⟩).2.trans (L.xbounds i.1).2⟩
  ybounds i :=
    ⟨(L.ybounds i.1).1.trans (L.childVertical i (ω i) ⟨le_rfl, by linarith [height_pos (n+1)]⟩).1,
      (L.childVertical i (ω i) ⟨by linarith [height_pos (n+1)], le_rfl⟩).2.trans (L.ybounds i.1).2⟩
  separate := by
    intro i j hij
    by_cases h : i.1 = j.1
    · obtain ⟨i, hi⟩ := i
      obtain ⟨j, hj⟩ := j
      change i = j at h
      subst j
      have hgap : 0 < width n - 2 * width (n+1) := by rw [gap_eq]; positivity
      apply Set.disjoint_left.mpr
      intro p hp hq
      cases hi <;> cases hj
      · exact hij rfl
      · linarith [L.sibling_gap i hp hq]
      · linarith [L.sibling_gap i hq hp]
      · exact hij rfl
    · exact (L.separate h).mono (L.childHorizontal i) (L.childHorizontal j)
  support := by
    intro i j hij x hx y hy s hs t ht
    by_cases h : i.1 = j.1
    · have hvs := L.childVertical i (ω i) hs
      have hvt := L.childVertical j (ω j) ht
      have hst : s - t ≤ height n := by rw [← h] at hvt; linarith [hvs.2, hvt.1]
      obtain ⟨i, hi⟩ := i
      obtain ⟨j, hj⟩ := j
      change i = j at h
      subst j
      have hgap : 0 ≤ width n - 2 * width (n+1) := by rw [gap_eq]; positivity
      apply hst.trans ((sq_gap n).trans ?_)
      cases hi <;> cases hj
      · exact (hij rfl).elim
      · exact pow_le_pow_left₀ hgap (L.sibling_gap i hx hy) 2
      · rw [← neg_sq (y-x), neg_sub]; exact pow_le_pow_left₀ hgap (L.sibling_gap i hy hx) 2
      · exact (hij rfl).elim
    · exact L.support i.1 j.1 h x (L.childHorizontal i hx) y (L.childHorizontal j hy)
        s (L.childVertical i (ω i) hs) t (L.childVertical j (ω j) ht)

end Mo141353Disproof

namespace Mo141353Disproof

open Function
open scoped BigOperators ENNReal

theorem total_width (n : ℕ) : (2 : ℝ)^n * width n = (1 + (1/2 : ℝ)^n) / 8 := by
  unfold width
  rw [← mul_div_assoc, mul_add, ← mul_pow, ← mul_pow]
  norm_num

theorem total_width_bounds (n : ℕ) : (2 : ℝ)^n * width n ∈ Icc (1/8) (1/4) := by
  rw [total_width]
  have hp : (1/2 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact ⟨by linarith [show 0 ≤ (1/2 : ℝ)^n by positivity], by linarith⟩

theorem height_le_width (n : ℕ) : height n ≤ width n := by
  unfold height width
  have hl : (1/64 : ℝ)^n ≤ (1/2 : ℝ)^n := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h0 : 0 ≤ (1/64 : ℝ)^n := by positivity
  have h1 : 0 ≤ (1/4 : ℝ)^n := by positivity
  linarith

noncomputable def Layer.region {n : ℕ} (L : Layer n) (i : Cell n) (v : ℝ × ℝ) : Set (ℝ × ℝ) :=
  tube (L.left i) (L.left i + width n) (L.bottom i) (L.bottom i + height n) v

noncomputable def Layer.mass {n : ℕ} (L : Layer n) (E : Set (ℝ × ℝ)) (v : ℝ × ℝ) : ℝ :=
  ∑ i, volume.real (E ∩ L.region i v)

noncomputable def Layer.density {n : ℕ} (L : Layer n) (E : Set (ℝ × ℝ)) (v : ℝ × ℝ) : ℝ :=
  L.mass E v / height n

theorem Layer.regions_disjoint {n : ℕ} (L : Layer n) (v : ℝ × ℝ) :
    Pairwise (Disjoint on fun i => L.region i v) := by
  intro i j hij
  exact Set.disjoint_left.2 fun _ hp hq => Set.disjoint_left.1 (L.separate hij) hp.1 hq.1

theorem Layer.mass_eq_volume {n : ℕ} (L : Layer n) {E : Set (ℝ × ℝ)} (hE : MeasurableSet E)
    (v : ℝ × ℝ) : L.mass E v = volume.real (⋃ i, E ∩ L.region i v) := by
  unfold Layer.mass
  symm
  apply measureReal_iUnion_fintype
  · intro i j hij
    exact (L.regions_disjoint v hij).mono inter_subset_right inter_subset_right
  · intro i
    exact hE.inter (measurableSet_tube ..)
  · intro i
    exact measure_ne_top_of_subset inter_subset_right (volume_tube_ne_top _ _ _ _ _)

theorem Layer.mass_le_volume {n : ℕ} (L : Layer n) {E : Set (ℝ × ℝ)} (hE : MeasurableSet E)
    (hfinite : volume E ≠ ∞) (v : ℝ × ℝ) : L.mass E v ≤ volume.real E := by
  rw [L.mass_eq_volume hE]
  exact measureReal_mono (iUnion_subset fun _ => inter_subset_left) hfinite

theorem Layer.density_shift {n : ℕ} (L : Layer n) (E : Set (ℝ × ℝ)) {v w : ℝ × ℝ}
    {d : ℝ} (hd : d ≤ 1/4) (hdw : d ≤ width n)
    (hx : |v.1-w.1| ≤ d) (hy : |v.2-w.2| ≤ d) :
    L.density E v ≤ L.density E w + 4*d/height n := by
  have h0 := (abs_nonneg _).trans hx
  have h12 : (2 : ℝ)^n * width n ≤ 1/4 := (total_width_bounds n).2
  have hterm (i : Cell n) : volume.real (E ∩ L.region i v) ≤
      volume.real (E ∩ L.region i w) + 14 * d * width n := by
    have hb := translate_tube_inter_le (b := L.bottom i) (t := L.bottom i + height n)
      (L.xbounds i).1 (L.xbounds i).2
      (by linarith [width_pos n]) (by linarith [height_pos n]) hd hx hy E
    unfold Layer.region
    refine hb.trans ?_
    apply add_le_add_right
    have hlin : 4 * (L.left i + width n - L.left i) +
        2 * (L.bottom i + height n - L.bottom i) + 8*d ≤ 14 * width n := by
      linarith [height_le_width n]
    nlinarith only [mul_le_mul_of_nonneg_left hlin h0]
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cell_card,
    Nat.cast_pow, Nat.cast_ofNat] at hs
  unfold Layer.density Layer.mass
  rw [← add_div]
  apply (div_le_div_iff_of_pos_right (height_pos n)).2
  refine hs.trans ?_
  apply add_le_add_right
  calc
    (2:ℝ)^n * (14*d*width n) = 14*d*((2:ℝ)^n*width n) := by ring
    _ ≤ 14*d*(1/4) := mul_le_mul_of_nonneg_left h12 (by positivity)
    _ ≤ 4*d := by linarith

noncomputable def Layer.optionRegion {n : ℕ} (L : Layer n) (i : Cell n × Bool) (d : Fin 64)
    (v : ℝ × ℝ) : Set (ℝ × ℝ) :=
  tube (L.childLeft i) (L.childLeft i + width (n+1))
    (L.childBottom i d) (L.childBottom i d + height (n+1)) v

theorem Layer.option_subset {n : ℕ} (L : Layer n) (i : Cell n × Bool) (d : Fin 64) (v : ℝ × ℝ) :
    L.optionRegion i d v ⊆ L.region i.1 v := by
  intro p hp
  exact ⟨L.childHorizontal i hp.1,
    ⟨(L.childVertical i d (Ico_subset_Icc_self hp.2)).1, by
      have hh := height_next n
      have h0 := height_pos (n+1)
      have hdf : ((d : ℕ) : ℝ) + 1 ≤ 64 := by exact_mod_cast d.isLt
      have htop : L.childBottom i d + height (n+1) ≤ L.bottom i.1 + height n := by
        unfold Layer.childBottom
        nlinarith only [hh, mul_nonneg (show 0 ≤ 64 - (((d : ℕ) : ℝ) + 1) by linarith) h0.le]
      exact hp.2.2.trans_le htop⟩⟩

theorem Layer.options_disjoint {n : ℕ} (L : Layer n) (v : ℝ × ℝ) :
    Pairwise (Disjoint on fun i : (Cell n × Bool) × Fin 64 => L.optionRegion i.1 i.2 v) := by
  intro i j hij
  by_cases h : i.1 = j.1
  · rcases i with ⟨i,d⟩
    rcases j with ⟨j,f⟩
    change i = j at h
    subst j
    have hne : d ≠ f := fun h => hij (by subst f; rfl)
    have hdisj (a b : Fin 64) (hab : a < b) :
        Disjoint (L.optionRegion i a v) (L.optionRegion i b v) := by
      have hc : (((a : ℕ) : ℝ) + 1) ≤ (b : ℕ) := by exact_mod_cast hab
      have hh := height_pos (n+1)
      have htop : L.childBottom i a + height (n+1) ≤ L.childBottom i b := by
        unfold Layer.childBottom
        nlinarith only [mul_le_mul_of_nonneg_right hc hh.le]
      exact Set.disjoint_left.2 fun _ ha hb => (ha.2.2.trans_le (htop.trans hb.2.1)).false
    exact hne.lt_or_gt.elim (hdisj d f) (fun h => (hdisj f d h).symm)
  · by_cases hparent : i.1.1 = j.1.1
    · let H := L.extend (fun _ => 0)
      apply Set.disjoint_left.2
      intro p hp hq
      have hp' : p.1-v.1 ∈ Icc (H.left i.1) (H.left i.1+width (n+1)) :=
        (show p.1-v.1 ∈ Icc (L.childLeft i.1) (L.childLeft i.1+width (n+1)) from hp.1)
      have hq' : p.1-v.1 ∈ Icc (H.left j.1) (H.left j.1+width (n+1)) :=
        (show p.1-v.1 ∈ Icc (L.childLeft j.1) (L.childLeft j.1+width (n+1)) from hq.1)
      exact Set.disjoint_left.1 (H.separate h) hp' hq'
    · exact Set.disjoint_left.2 fun _ hp hq =>
        Set.disjoint_left.1 (L.separate hparent) (L.childHorizontal i.1 hp.1) (L.childHorizontal j.1 hq.1)

theorem Layer.expected_density_le {n : ℕ} (L : Layer n) {E : Set (ℝ × ℝ)} (hE : MeasurableSet E)
    (v : ℝ × ℝ) :
    (∑ i : Cell n × Bool, (∑ d : Fin 64,
      volume.real (E ∩ L.optionRegion i d v) / height (n+1)) / 64) ≤ L.density E v := by
  have hdisj : Pairwise (Disjoint on fun i : (Cell n × Bool) × Fin 64 =>
      E ∩ L.optionRegion i.1 i.2 v) := by
    intro i j h
    exact (L.options_disjoint v h).mono inter_subset_right inter_subset_right
  have hsum : (∑ i : (Cell n × Bool) × Fin 64, volume.real (E ∩ L.optionRegion i.1 i.2 v)) ≤
      L.mass E v := by
    rw [L.mass_eq_volume hE, ← measureReal_iUnion_fintype hdisj
      (fun _ => hE.inter (measurableSet_tube ..))
      (fun _ => measure_ne_top_of_subset inter_subset_right (volume_tube_ne_top _ _ _ _ _))]
    apply measureReal_mono
    · apply iUnion_subset
      intro i
      exact (inter_subset_inter_right E (L.option_subset i.1 i.2 v)).trans (subset_iUnion (fun j => E ∩ L.region j v) i.1.1)
    · exact ne_top_of_lt (measure_iUnion_fintype_le volume _ |>.trans_lt
        (ENNReal.sum_lt_top.2 fun _ _ => measure_ne_top_of_subset inter_subset_right
          (volume_tube_ne_top _ _ _ _ _) |>.lt_top))
  rw [Fintype.sum_prod_type] at hsum
  simp_rw [← Finset.sum_div, div_div, height_next, div_mul_cancel₀ _ (by norm_num : (64:ℝ) ≠ 0)]
  exact div_le_div_of_nonneg_right hsum (height_pos n).le

end Mo141353Disproof

namespace Mo141353Disproof

open Filter
open scoped Topology BigOperators

noncomputable def allowance (n : ℕ) : ℝ := (3/4 : ℝ)^n / 128

def denominator (n : ℕ) : ℕ := 524288 * 256^n

abbrev Grid (R n : ℕ) := Fin (2*R*denominator n+1)

noncomputable def gridCoord {R n : ℕ} (i : Grid R n) : ℝ := (i : ℕ) / (denominator n : ℝ) - R

noncomputable def netRadius (n : ℕ) : ℝ := 1 / (denominator n : ℝ)

theorem netRadius_le (n : ℕ) : netRadius n ≤ allowance n * height n / 16 := by
  unfold netRadius allowance height denominator
  push_cast
  rw [div_mul_div_comm, ← mul_pow]
  norm_num
  have hp : (1/256 : ℝ)^n ≤ (3/256 : ℝ)^n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [← inv_pow]
  norm_num at hp ⊢
  linarith

theorem allowance_pos (n : ℕ) : 0 < allowance n := by unfold allowance; positivity

theorem netRadius_le_height (n : ℕ) : netRadius n ≤ height n := by
  refine (netRadius_le n).trans ?_
  have hA : allowance n ≤ 1 := by
    unfold allowance
    have h : (3/4 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  nlinarith only [mul_le_mul_of_nonneg_right hA (height_pos n).le, height_pos n]

theorem width_le (n : ℕ) : width n ≤ 1/4 := by
  have hp : (1 : ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  nlinarith only [mul_le_mul_of_nonneg_right hp (width_pos n).le, (total_width_bounds n).2]

theorem exists_grid_close {R n : ℕ} {x : ℝ} (hx : |x| ≤ R) :
    ∃ i : Grid R n, |x-gridCoord i| ≤ netRadius n := by
  have hM : 0 < (denominator n : ℝ) := by unfold denominator; positivity
  obtain ⟨hx0, hx1⟩ := abs_le.mp hx
  let y := (x + R) * (denominator n : ℝ)
  let k := ⌊y⌋₊
  have hy0 : 0 ≤ y := mul_nonneg (by linarith) hM.le
  have hy1 : y ≤ ((2*R*denominator n : ℕ) : ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) hM.le
  have hk : k < 2*R*denominator n+1 := Nat.lt_succ_of_le (Nat.floor_le_of_le hy1)
  refine ⟨⟨k,hk⟩, abs_le.2 ⟨?_, ?_⟩⟩
  · unfold gridCoord netRadius
    have hky := Nat.floor_le hy0
    have h : (k : ℝ) / (denominator n : ℝ) ≤ x + R := by
      exact (div_le_iff₀ hM).2 hky
    have hp : 0 ≤ 1 / (denominator n : ℝ) := by positivity
    linarith
  · unfold gridCoord netRadius
    have hky := Nat.lt_floor_add_one y
    have h : x + (R : ℝ) < ((k : ℝ) + 1) / (denominator n : ℝ) :=
      (lt_div_iff₀ hM).2 hky
    rw [add_div] at h
    linarith

theorem eventually_exp_decay_of_pow {A B c r : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hc : 0 < c) (hr : 1 < r) : ∀ᶠ n : ℕ in atTop,
      A * B^n * Real.exp (-c*r^n) < 1 := by
  have hb : Tendsto (fun n : ℕ => (n : ℝ) / r^n) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 hr
  have ha : Tendsto (fun n : ℕ => Real.log A / r^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hr)
  have hBlog : Tendsto (fun n : ℕ => (n : ℝ) / r^n * Real.log B) atTop (𝓝 0) := by
    simpa only [zero_mul] using hb.mul_const (Real.log B)
  have h : Tendsto (fun n : ℕ => (Real.log A + n * Real.log B) / r^n) atTop (𝓝 0) := by
    have hh : Tendsto (fun n : ℕ => Real.log A / r^n + (n:ℝ)/r^n * Real.log B) atTop (𝓝 0) := by
      simpa only [add_zero] using ha.add hBlog
    convert hh using 1
    ext n
    ring
  filter_upwards [h.eventually_lt_const hc] with n hn
  have hp : 0 < r^n := pow_pos (zero_lt_one.trans hr) _
  have hneg := (div_lt_iff₀ hp).1 hn
  rw [← Real.exp_log hA, ← Real.exp_log hB, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_lt_one_iff.2 (by linarith)

theorem eventually_grid_budget (R : ℕ) : ∀ᶠ n : ℕ in atTop,
    (Fintype.card (Grid R n × Grid R n) : ℝ) *
      Real.exp (-(allowance n/2)^2 /
        (2 * (Fintype.card (Cell n) : ℝ) * (width n/2)^2)) < 1 := by
  let A : ℝ := ((2*R+1)*524288)^2
  have hA : 0 < A := by dsimp [A]; positivity
  filter_upwards [eventually_exp_decay_of_pow (B := 65536) (c := 1/2048) (r := 9/8)
    hA (by norm_num) (by norm_num) (by norm_num)] with n hn
  have hcard : (Fintype.card (Grid R n × Grid R n) : ℝ) ≤ A * 65536^n := by
    simp only [Fintype.card_prod, Fintype.card_fin, denominator, Nat.cast_add, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, ← sq]
    have hm : (1 : ℝ) ≤ 524288 * 256^n := by
      have hp : (1:ℝ) ≤ 256^n := one_le_pow₀ (by norm_num)
      linarith
    calc
      _ ≤ ((2*(R:ℝ)+1)*(524288*256^n))^2 := by
        apply pow_le_pow_left₀ (by positivity)
        linarith only [hm]
      _ = A * 65536^n := by
        dsimp [A]
        rw [mul_pow, mul_pow, pow_right_comm (256:ℝ)]
        norm_num
        ring
  have hwidth : width n ≤ (1/2 : ℝ)^n / 4 := by
    unfold width
    have h0 : (1/4 : ℝ)^n ≤ (1/2 : ℝ)^n := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    linarith
  have hExp : -(allowance n/2)^2 / (2 * (Fintype.card (Cell n) : ℝ) * (width n/2)^2) ≤
      -(1/2048 : ℝ)*(9/8)^n := by
    rw [cell_card, Nat.cast_pow, Nat.cast_ofNat, div_le_iff₀ (by positivity [width_pos n])]
    have hsq : (width n/2)^2 ≤ ((1/2 : ℝ)^n / 8)^2 :=
      pow_le_pow_left₀ (by positivity [width_pos n]) (by linarith) 2
    calc
      - (allowance n/2)^2 = -(1/2048 : ℝ)*(9/8)^n * (2*2^n*((1/2 : ℝ)^n/8)^2) := by
        have h1 : (allowance n/2)^2 = ((3/4 : ℝ)^2)^n / 256^2 := by
          unfold allowance
          rw [div_div, div_pow, pow_right_comm (3/4 : ℝ)]
          norm_num
        have h2 : (((1/2 : ℝ)^n)/8)^2 = ((1/2 : ℝ)^2)^n / 8^2 := by
          rw [div_pow, pow_right_comm (1/2 : ℝ)]
        have hp : ((3/4 : ℝ)^2)^n = (9/8 : ℝ)^n * 2^n * ((1/2 : ℝ)^2)^n := by
          rw [← mul_pow, ← mul_pow]
          norm_num
        rw [h1, h2, hp]
        ring
      _ ≤ _ := mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left hsq (by positivity))
        (show -(1/2048 : ℝ) * (9/8)^n ≤ 0 from by
          linarith [show 0 ≤ (9/8 : ℝ)^n by positivity])
  exact (mul_le_mul hcard (Real.exp_le_exp.2 hExp) (Real.exp_nonneg _) (by positivity)).trans_lt hn

end Mo141353Disproof

namespace Mo141353Disproof

open Filter MeasureTheory Set
open scoped Topology BigOperators ENNReal

noncomputable def gridPoint {R n : ℕ} (t : Grid R n × Grid R n) : ℝ × ℝ :=
  (gridCoord t.1, gridCoord t.2)

def gridBudget (R n : ℕ) : Prop :=
  (Fintype.card (Grid R n × Grid R n) : ℝ) *
    Real.exp (-(allowance n/2)^2 /
      (2 * (Fintype.card (Cell n) : ℝ) * (width n/2)^2)) < 1

theorem Layer.density_step {n R : ℕ} (L : Layer n) {E : Set (ℝ × ℝ)} (hE : MeasurableSet E)
    (hg : gridBudget R (n+1)) : ∃ L' : Layer (n+1), ∀ v : ℝ × ℝ,
      |v.1| ≤ R → |v.2| ≤ R → L'.density E v ≤ L.density E v + allowance (n+1) := by
  let F (t : Grid R (n+1) × Grid R (n+1)) (i : Cell (n+1)) (d : Fin 64) :=
    volume.real (E ∩ L.optionRegion i d (gridPoint t)) / height (n+1)
  have hF (t i d) : F t i d ∈ Icc 0 (width (n+1)) := by
    unfold F
    refine ⟨div_nonneg measureReal_nonneg (height_pos _).le, ?_⟩
    apply (div_le_iff₀ (height_pos _)).2
    refine (measureReal_mono inter_subset_right (volume_tube_ne_top _ _ _ _ _)).trans_eq ?_
    rw [volumeReal_tube (by linarith [width_pos (n+1)]) (by linarith [height_pos (n+1)])]
    ring
  obtain ⟨ω, hω⟩ := select_with_bounded_sums F (width (n+1)) (allowance (n+1)/2)
    (width_pos _).le (by positivity [allowance_pos (n+1)]) hF hg
  refine ⟨L.extend ω, ?_⟩
  intro v hv₁ hv₂
  obtain ⟨i, hi⟩ := exists_grid_close (n := n+1) hv₁
  obtain ⟨j, hj⟩ := exists_grid_close (n := n+1) hv₂
  let t : Grid R (n+1) × Grid R (n+1) := (i,j)
  let d := netRadius (n+1)
  have hsmall : d ≤ height (n+1) := netRadius_le_height (n+1)
  have hheight : height (n+1) ≤ height n := by linarith [height_next n, height_pos n]
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hω
  have hm := (hω t).trans (add_le_add_left (L.expected_density_le hE (gridPoint t)) _)
  have hm' : (L.extend ω).density E (gridPoint t) ≤
      L.density E (gridPoint t) + allowance (n+1)/2 := by
    change ((∑ i : Cell (n+1), volume.real (E ∩ L.optionRegion i (ω i) (gridPoint t))) /
      height (n+1)) ≤ _
    rw [Finset.sum_div]
    exact hm
  have h1 := (L.extend ω).density_shift E (d := d) (v := v) (w := gridPoint t)
    (hsmall.trans ((height_le_width _).trans (width_le _))) (hsmall.trans (height_le_width _)) hi hj
  have h2 := L.density_shift E (d := d) (v := gridPoint t) (w := v)
    ((hsmall.trans hheight).trans ((height_le_width _).trans (width_le _)))
    ((hsmall.trans hheight).trans (height_le_width _))
    (by rw [abs_sub_comm]; exact hi) (by rw [abs_sub_comm]; exact hj)
  have he := netRadius_le (n+1)
  have he₁ : 4*d/height (n+1) ≤ allowance (n+1)/4 := by
    apply (div_le_iff₀ (height_pos _)).2
    change 4*netRadius (n+1) ≤ _
    linarith
  have he₂ : 4*d/height n ≤ allowance (n+1)/4 := by
    apply (div_le_iff₀ (height_pos _)).2
    refine ((div_le_iff₀ (height_pos _)).1 he₁).trans ?_
    exact mul_le_mul_of_nonneg_left hheight (by positivity [allowance_pos (n+1)])
  linarith

noncomputable def Layer.default : (n : ℕ) → Layer n
  | 0 => Layer.first
  | n+1 => (Layer.default n).extend fun _ => 0

noncomputable def runningBudget (n : ℕ) : ℝ := (1-(3/4 : ℝ)^n)/32

theorem density_exists {R N : ℕ} (hg : ∀ n ≥ N, gridBudget R n)
    {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) (hfinite : volume E ≠ ∞)
    (hsmall : volume.real E < height N / 32) (m : ℕ) (hm : N ≤ m) :
    ∃ L : Layer m, ∀ v : ℝ × ℝ, |v.1| ≤ R → |v.2| ≤ R →
      L.density E v ≤ 1/32 + runningBudget m := by
  induction m, hm using Nat.le_induction with
  | base =>
    refine ⟨Layer.default N, fun v _ _ => ?_⟩
    have hb : 0 ≤ runningBudget N := by
      unfold runningBudget
      have hp : (3/4 : ℝ)^N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    unfold Layer.density
    refine (div_le_div_of_nonneg_right ((Layer.default N).mass_le_volume hE hfinite v) (height_pos _).le).trans ?_
    apply (div_le_iff₀ (height_pos _)).2
    nlinarith only [hsmall, mul_nonneg hb (height_pos N).le]
  | succ n hn ih =>
    obtain ⟨L,hL⟩ := ih
    obtain ⟨L',hL'⟩ := L.density_step hE (hg _ (hn.trans (Nat.le_succ n)))
    refine ⟨L', fun v h₁ h₂ => ?_⟩
    have h := (hL' v h₁ h₂).trans (add_le_add_left (hL v h₁ h₂) _)
    unfold runningBudget at h ⊢
    unfold allowance at h
    rw [pow_succ] at h ⊢
    linarith [show 0 ≤ (3/4 : ℝ)^n by positivity]

noncomputable def Layer.sample {n : ℕ} (L : Layer n) (i : Cell n) : ℝ × ℝ :=
  (L.left i, (L.left i)^2 + L.bottom i)

theorem Layer.sample_norm {n : ℕ} (L : Layer n) (i : Cell n) : ‖L.sample i‖ ≤ 1 := by
  have hx := L.xbounds i
  have hy := L.ybounds i
  have hl : L.left i ≤ 1/4 := by linarith [width_pos n]
  unfold Layer.sample
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hx.1, abs_of_nonneg (by positivity [hy.1])]
  have hsq := pow_le_pow_left₀ hx.1 hl 2
  exact ⟨by linarith, by linarith [hy.2, height_pos n]⟩

theorem Layer.region_near_sample {n : ℕ} (L : Layer n) (i : Cell n) (v : ℝ × ℝ)
    {p : ℝ × ℝ} (hp : p ∈ L.region i v) :
    dist p (L.sample i + v) ≤ 2*width n + height n := by
  have hleft := L.xbounds i
  change (L.left i ≤ p.1-v.1 ∧ p.1-v.1 ≤ L.left i + width n) ∧
    (L.bottom i ≤ p.2-v.2-(p.1-v.1)^2 ∧ p.2-v.2-(p.1-v.1)^2 < L.bottom i + height n) at hp
  have hdx : 0 ≤ p.1-v.1-L.left i := by linarith [hp.1.1]
  have hdx' : p.1-v.1-L.left i ≤ width n := by linarith [hp.1.2]
  have hsum : 0 ≤ p.1-v.1+L.left i := by linarith [hleft.1]
  have hsum' : p.1-v.1+L.left i ≤ 1 := by linarith [hp.1.2, hleft.2, width_pos n]
  have hprod : (p.1-v.1-L.left i)*(p.1-v.1+L.left i) ≤ width n := by
    simpa using mul_le_mul hdx' hsum' hsum (width_pos n).le
  have hprod0 : 0 ≤ (p.1-v.1-L.left i)*(p.1-v.1+L.left i) := mul_nonneg hdx hsum
  rw [dist_eq_norm, Prod.norm_def, max_le_iff]
  change |p.1-(L.left i+v.1)| ≤ _ ∧ |p.2-((L.left i)^2+L.bottom i+v.2)| ≤ _
  exact ⟨abs_le.2 ⟨by linarith [width_pos n, height_pos n], by linarith [height_pos n]⟩,
    abs_le.2 ⟨by nlinarith only [hp.2.1, hprod0, width_pos n, height_pos n],
      by nlinarith only [hp.2.2, hprod, width_pos n]⟩⟩

theorem exists_sample_not_packable (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hn : volume K = 0) :
    ∃ n : ℕ, ∃ L : Layer n, ¬ ∃ v : ℝ × ℝ, ∀ i, L.sample i + v ∈ K := by
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℝ × ℝ)
  obtain ⟨R, hR⟩ := exists_nat_gt (r+1)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 (eventually_grid_budget R)
  have hε : volume K < ENNReal.ofReal (height N / 32) := by
    rw [hn]
    exact ENNReal.ofReal_pos.2 (by positivity [height_pos N])
  obtain ⟨E,hKE,hE,hVE⟩ := K.exists_isOpen_lt_of_lt _ hε
  have hfinite : volume E ≠ ∞ := (hVE.trans ENNReal.ofReal_lt_top).ne
  have hsmall : volume.real E < height N / 32 := by
    rw [measureReal_def, ← ENNReal.toReal_ofReal (show 0 ≤ height N/32 by positivity [height_pos N])]
    exact ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hVE
  obtain ⟨η,hη,hηE⟩ := hK.exists_thickening_subset_open hE hKE
  have hW : Tendsto width atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => ((1/2 : ℝ)^n + (1/4 : ℝ)^n) / 8) atTop (𝓝 0)
    simpa only [zero_add, zero_div] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).add (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
      (by norm_num))).div_const 8
  have hH : Tendsto height atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => (1/64 : ℝ)^n / 256) atTop (𝓝 0)
    simpa only [zero_div] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/64)
      (by norm_num)).div_const 256
  have hlim : Tendsto (fun n => 2*width n + height n) atTop (𝓝 0) := by
    simpa using (hW.const_mul 2).add hH
  obtain ⟨m,hm,hmη⟩ := ((eventually_ge_atTop N).and (hlim.eventually_lt_const hη)).exists
  obtain ⟨L,hL⟩ := density_exists hN hE.measurableSet hfinite hsmall m hm
  refine ⟨m,L,?_⟩
  rintro ⟨v,hv⟩
  have hvnorm : ‖v‖ ≤ (R : ℝ) := by
    let i : Cell m := Classical.choice (inferInstance : Nonempty (Cell m))
    have hnorm : ‖L.sample i + v‖ ≤ r := by simpa using hr (hv i)
    have h' := norm_sub_le (L.sample i+v) (L.sample i)
    rw [show L.sample i+v-L.sample i = v by abel] at h'
    linarith [L.sample_norm i]
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hvnorm
  have hdense := hL v hvnorm.1 hvnorm.2
  have hcontain (i : Cell m) : L.region i v ⊆ E := by
    intro p hp
    apply hηE
    rw [Metric.mem_thickening_iff]
    exact ⟨L.sample i+v, hv i, (L.region_near_sample i v hp).trans_lt hmη⟩
  have heq : L.density E v = (2 : ℝ)^m * width m := by
    unfold Layer.density Layer.mass
    have hterm (i : Cell m) : volume.real (E ∩ L.region i v) = width m * height m := by
      rw [inter_eq_right.2 (hcontain i)]
      unfold Layer.region
      rw [volumeReal_tube (by linarith [width_pos m]) (by linarith [height_pos m])]
      ring
    simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cell_card, Nat.cast_pow,
      Nat.cast_ofNat]
    field_simp [(height_pos m).ne']
  rw [heq] at hdense
  have hlow := (total_width_bounds m).1
  unfold runningBudget at hdense
  linarith [show 0 ≤ (3/4 : ℝ)^m by positivity]

end Mo141353Disproof

namespace Mo141353Disproof

open Set MeasureTheory

theorem Layer.sample_frontier {n : ℕ} (L : Layer n) :
    ∃ C : Set Plane, IsCompact C ∧ Convex ℝ C ∧ Metric.diam C ≤ 1 ∧
      ∀ i, point (L.sample i).1 (L.sample i).2 ∈ frontier C := by
  have hinj : Function.Injective L.left := by
    intro i j h
    by_contra hne
    have hi : L.left i ∈ Icc (L.left i) (L.left i + width n) := ⟨le_rfl, by linarith [width_pos n]⟩
    exact Set.disjoint_left.1 (L.separate hne) hi (by rw [h]; exact ⟨le_rfl, by linarith [width_pos n]⟩)
  let u : ℝ → ℝ := fun x => L.bottom (Function.invFun L.left x)
  have hu (i : Cell n) : u (L.left i) = L.bottom i :=
    congrArg L.bottom (Function.leftInverse_invFun hinj i)
  have hx : range L.left ⊆ Icc 0 (1/4) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨(L.xbounds i).1, by linarith [(L.xbounds i).2, width_pos n]⟩
  have hy : ∀ x ∈ range L.left, u x ∈ Icc 0 (1/16) := by
    rintro _ ⟨i,rfl⟩
    rw [hu]
    exact ⟨(L.ybounds i).1, by linarith [(L.ybounds i).2, height_pos n]⟩
  have hs : ∀ x ∈ range L.left, ∀ y ∈ range L.left, u x - u y ≤ (y-x)^2 := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    rw [hu, hu]
    by_cases h : i = j
    · simp [h]
    exact L.support i j h _ ⟨le_rfl, by linarith [width_pos n]⟩
      _ ⟨le_rfl, by linarith [width_pos n]⟩ _ ⟨le_rfl, by linarith [height_pos n]⟩
      _ ⟨le_rfl, by linarith [height_pos n]⟩
  obtain ⟨C,hC,hCv,hDiam,hG⟩ := small_set_on_convex_frontier _ u hx hy hs
  refine ⟨C,hC,hCv,hDiam,fun i => hG ?_⟩
  refine ⟨L.left i, mem_range_self _, ?_⟩
  change point (L.left i) ((L.left i)^2+u (L.left i)) = _
  rw [hu]
  rfl

noncomputable def coordinates (p : Plane) : ℝ × ℝ := (p 0, p 1)

@[simp] theorem coordinates_point (x y : ℝ) : coordinates (point x y) = (x,y) := rfl

@[simp] theorem coordinates_add (p q : Plane) : coordinates (p+q) = coordinates p + coordinates q := rfl

theorem coordinates_injective : Function.Injective coordinates := by
  intro p q h
  ext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

theorem coordinates_continuous : Continuous coordinates :=
  (PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1)

theorem coordinates_measurePreserving : MeasurePreserving coordinates volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

theorem exists_untranslated_frontier (K : Set Plane) (hK : IsCompact K) (hnull : volume K = 0) :
    ∃ C : Set Plane, IsCompact C ∧ Convex ℝ C ∧ Metric.diam C ≤ 1 ∧
      ¬ ∃ v : Plane, (· + v) '' frontier C ⊆ K := by
  have hK' : IsCompact (coordinates '' K) := hK.image coordinates_continuous
  have hnull' : volume (coordinates '' K) = 0 := by
    rw [← coordinates_measurePreserving.measure_preimage hK'.isClosed.measurableSet.nullMeasurableSet,
      Set.preimage_image_eq _ coordinates_injective, hnull]
  obtain ⟨n,L,hL⟩ := exists_sample_not_packable (coordinates '' K) hK' hnull'
  obtain ⟨C,hC,hCv,hD,hG⟩ := L.sample_frontier
  refine ⟨C,hC,hCv,hD,?_⟩
  rintro ⟨v,hv⟩
  apply hL
  refine ⟨coordinates v, fun i => ?_⟩
  have hp := hv ⟨_, hG i, rfl⟩
  exact ⟨_, hp, by simp⟩

end Mo141353Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_141353.main) := by
  rintro ⟨K, hK, _, hnull, huniversal⟩
  obtain ⟨C, hC, hConv, hDiam, hAvoid⟩ :=
    Mo141353Disproof.exists_untranslated_frontier K hK hnull
  exact hAvoid (huniversal C hC hConv hDiam)
