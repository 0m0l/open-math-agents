import OMAReductions.R_Hilbert5_hilbert_smith_padic_formulation_R1_H2_R1

/-!
# Local degree and projections of orbit averages

Restrict to a small subgroup in a chart at a free point. Average each orbit
in chart coordinates. The average is continuous, close to the identity and
unchanged by the generator. Every fixed point of the generator is its own
average, by density. Thus an open ball of moved targets contains no value
attained at a fixed point.

The two remaining questions are a local degree assertion and a regularity
question about averages. For the first, the expected argument is to partition
a totally disconnected compact fiber without fixed points into clopen pieces
permuted in cycles of length divisible by p, and compare the local degrees
with the degree one on the ball. The second asks whether the average together
with one input coordinate can fill an open set in one higher dimension.

The bridge is proved here. Connected subsets of fibers give intervals in
coordinate projections. Compactness and a countable family of rational
intervals then give a common interval over a whole open set of targets.
-/

namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H2_R1_H2_R2

open Set Metric MeasureTheory Filter Topology

noncomputable section

variable {p n : ℕ} [Fact p.Prime]

/-- Degree one and prime power recurrence on a totally disconnected fiber. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ p : ℕ, p.Prime →
    ∀ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r → ∀ f T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
    ContinuousOn f (closedBall c r) → ContinuousOn T (closedBall c r) →
    InjOn T (closedBall c r) →
    (∀ x ∈ closedBall c r, dist (f x) x ≤ r / 8 ∧ dist (T x) x ≤ r / 8) →
    (∀ x ∈ ball c (r / 2), f (T x) = f x) →
    (∀ x ∈ ball c (r / 2), Tendsto (fun k : ℕ => T^[p ^ k] x) atTop (𝓝 x)) →
    ∀ y ∈ ball c (r / 4), IsTotallyDisconnected {x ∈ closedBall c r | f x = y} →
      ∃ x ∈ closedBall c r, f x = y ∧ T x = x

/-- A projection question for small local actions, with no freeness hypothesis. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ (p : ℕ) [Fact p.Prime] (c : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
    ∀ [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (μ : Measure ℤ_[p]),
      IsProbabilityMeasure μ → μ.IsAddHaarMeasure →
    ∀ g : ℤ_[p] → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContinuousOn (Function.uncurry g) (univ ×ˢ closedBall c r) →
      (∀ x ∈ closedBall c r, g 0 x = x) →
      (∀ x ∈ closedBall c r, ∀ a b, g a (g b x) = g (a + b) x) →
      (∀ x ∈ closedBall c r, ∀ a, dist (g a x) x ≤ r / 8) →
      ∀ i : Fin n, interior ((fun x => ((∫ a, g a x ∂μ), x i)) '' closedBall c r) = ∅

/-- If none of the coordinate projections fills an open set, a dense
set of target values has totally disconnected fiber. -/
theorem light {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContinuousOn f K)
    (thin : ∀ i : Fin n, interior ((fun x => (f x, x i)) '' K) = ∅) :
    Dense {y | IsTotallyDisconnected {x ∈ K | f x = y}} := by
  let J := Fin n × {q : ℚ × ℚ // q.1 < q.2}
  let G := fun i : Fin n => (fun x : EuclideanSpace ℝ (Fin n) => (f x, x i)) '' K
  let I := fun j : J => Ioo (j.2.val.1 : ℝ) (j.2.val.2 : ℝ)
  let A := fun j : J => ⋂ t ∈ I j, (fun y => (y,t)) ⁻¹' G j.1
  have hc (j : J) : IsClosed (A j) := by
    have hg : IsClosed (G j.1) :=
      (hK.image_of_continuousOn (hf.prodMk (EuclideanSpace.proj j.1).continuous.continuousOn)).isClosed
    exact isClosed_iInter fun t => isClosed_iInter fun _ =>
      hg.preimage (continuous_id.prodMk continuous_const)
  have hd (j : J) : Dense (A j)ᶜ := by
    intro y
    rw [closure_compl]
    intro hy
    have hn : (I j).Nonempty := nonempty_Ioo.mpr (by exact_mod_cast j.2.property)
    obtain ⟨t,ht⟩ := hn
    have hs : interior (A j) ×ˢ I j ⊆ G j.1 := by
      rintro ⟨z,u⟩ ⟨hz,hu⟩
      exact mem_iInter₂.mp (interior_subset hz : z ∈ A j) u hu
    have hm := interior_maximal hs (isOpen_interior.prod isOpen_Ioo)
      (show (y,t) ∈ interior (A j) ×ˢ I j from ⟨hy,ht⟩)
    rw [thin j.1] at hm
    exact hm
  apply (dense_iInter_of_isOpen (fun j => (hc j).isOpen_compl) hd).mono
  intro y hy S hS hp
  have aux (a b : EuclideanSpace ℝ (Fin n)) (ha : a ∈ S) (hb : b ∈ S) (i : Fin n) : b i ≤ a i := by
    by_contra! hab
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hab
    obtain ⟨s,hs,hs'⟩ := exists_rat_btwn hq'
    let j : J := (i, ⟨(q,s), by exact_mod_cast hs⟩)
    apply mem_iInter.mp hy j
    refine mem_iInter₂.mpr fun t ht => ?_
    change (q : ℝ) < t ∧ t < (s : ℝ) at ht
    obtain ⟨x,hx,hxt⟩ := hp.intermediate_value ha hb (EuclideanSpace.proj i).continuous.continuousOn
      (show t ∈ Icc (a i) (b i) from ⟨(hq.trans ht.1).le, (ht.2.trans hs').le⟩)
    exact ⟨x, (hS hx).1, Prod.ext (hS hx).2 hxt⟩
  intro a ha b hb
  ext i
  exact le_antisymm (aux b a hb ha i) (aux a b ha hb i)

theorem tend_pow (p : ℕ) [Fact p.Prime] :
    Tendsto (fun k : ℕ => (p : ℤ_[p]) ^ k) atTop (𝓝 0) := by
  apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  simpa using (show ‖(p : ℤ_[p]) ^ 1‖ < 1 by
    rw [PadicInt.norm_p_pow, zpow_neg, zpow_natCast, pow_one]
    exact inv_lt_one_of_one_lt₀ hp1)

/-- The two hypotheses force a small action to fix the center. -/
theorem center (h1 : H1) (h2 : H2) (hn : 4 ≤ n) {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (g : ℤ_[p] → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hc : ContinuousOn (Function.uncurry g) (univ ×ˢ closedBall c r))
    (hz : ∀ x ∈ closedBall c r, g 0 x = x)
    (ha : ∀ x ∈ closedBall c r, ∀ a b, g a (g b x) = g (a + b) x)
    (hs : ∀ x ∈ closedBall c r, ∀ a, dist (g a x) x ≤ r / 8) :
    g 1 c = c := by
  let : MeasurableSpace ℤ_[p] := borel _
  let : BorelSpace ℤ_[p] := ⟨rfl⟩
  let μ : Measure ℤ_[p] := Measure.addHaarMeasure ⟨⟨univ, isCompact_univ⟩, by simp⟩
  have hprob : IsProbabilityMeasure μ :=
    ⟨Measure.addHaarMeasure_self (K₀ := ⟨⟨univ, isCompact_univ⟩, by simp⟩)⟩
  have hhaar : μ.IsAddHaarMeasure := by unfold μ; infer_instance
  let avg := fun x => ∫ a, g a x ∂μ
  let K := closedBall c r
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall c r)
  have horb (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ K) : Continuous (fun a => g a x) :=
    hc.comp_continuous (continuous_id.prodMk continuous_const) (fun _ => ⟨mem_univ _,hx⟩)
  have ht : ContinuousOn (g 1) K :=
    hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨mem_univ _,hx⟩)
  have hf : ContinuousOn avg K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : Continuous (Function.uncurry (fun (x : K) a => g a x.val)) :=
      hc.comp_continuous (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
        (fun z => ⟨mem_univ _, z.1.property⟩)
    have hcont := continuous_parametric_integral_of_continuous (μ := μ) h isCompact_univ
    simp only [Measure.restrict_univ] at hcont
    exact hcont
  have hdist (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ K) : dist (avg x) x ≤ r / 8 := by
    have hi : Integrable (fun a => g a x) μ :=
      (horb x hx).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hb := norm_integral_le_of_norm_le_const (μ := μ) (f := fun a => g a x - x)
      (C := r / 8) (Eventually.of_forall fun a => by
        rw [← dist_eq_norm]; exact hs x hx a)
    rw [integral_sub hi (integrable_const x)] at hb
    simpa [dist_eq_norm, avg] using hb
  have hinj : InjOn (g 1) K := by
    intro x hx y hy hxy
    have e := congrArg (g (-1)) hxy
    rwa [ha x hx, ha y hy, neg_add_cancel, hz x hx, hz y hy] at e
  have he (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ K) : avg (g 1 x) = avg x := by
    unfold avg
    simp_rw [ha x hx]
    exact integral_add_right_eq_self (fun a => g a x) 1
  have iter (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ K) (m : ℕ) : (g 1)^[m] x = g m x := by
    induction m with
    | zero => simpa using (hz x hx).symm
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, ha x hx, Nat.cast_succ, add_comm]
  have hrec (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ K) :
      Tendsto (fun k : ℕ => (g 1)^[p ^ k] x) atTop (𝓝 x) := by
    simp_rw [iter x hx, Nat.cast_pow]
    simpa only [Function.comp_def, hz x hx] using
      ((horb x hx).tendsto 0).comp (tend_pow p)
  have hfix (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ K) (h : g 1 x = x) : avg x = x := by
    have hd : range (Nat.cast : ℕ → ℤ_[p]) ⊆ {a | g a x = x} := by
      rintro _ ⟨m,rfl⟩
      exact (iter x hx m).symm.trans (Function.iterate_fixed h m)
    have hall (a : ℤ_[p]) : g a x = x :=
      closure_minimal hd (isClosed_eq (horb x hx) continuous_const) (PadicInt.denseRange_natCast a)
    simp [avg, hall]
  have hsub : ball c (r / 2) ⊆ K :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hd := light (isCompact_closedBall c r) hf (h2 n hn p c r hr μ hprob hhaar g hc hz ha hs)
  by_contra hne
  have hcK : K ∈ 𝓝 c := closedBall_mem_nhds _ hr
  have hu : ball c (r / 4) ∩ {y | g 1 y ≠ y} ∈ 𝓝 c :=
    inter_mem (ball_mem_nhds _ (by positivity))
      (((ht.continuousAt hcK).prodMk_nhds continuousAt_id)
        (isClosed_diagonal.isOpen_compl.mem_nhds
          (show (g 1 c, c) ∈ (diagonal (EuclideanSpace ℝ (Fin n)))ᶜ from hne)))
  obtain ⟨y,hy,hy'⟩ := hd.inter_open_nonempty _ isOpen_interior
    ⟨c, mem_interior_iff_mem_nhds.mpr hu⟩
  obtain ⟨hyb,hym⟩ := interior_subset hy
  obtain ⟨x,hx,hxy,hxg⟩ := h1 n hn p Fact.out c r hr avg (g 1) hf ht hinj
    (fun x hx => ⟨hdist x hx,hs x hx 1⟩) (fun x hx => he x (hsub hx))
    (fun x hx => hrec x (hsub hx)) y hyb hy'
  have ey : y = x := hxy.symm.trans (hfix x hx hxg)
  exact hym (by rw [ey]; exact hxg)

/-- A single subgroup works uniformly over the closed coordinate ball. -/
theorem localize {Y : Type} [TopologicalSpace Y] [AddAction ℤ_[p] Y]
    [ContinuousVAdd ℤ_[p] Y] (e : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin n)))
    (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0 < r) (hb : closedBall c r ⊆ e.target) :
    ∃ k : ℕ, ∀ x ∈ closedBall c r, ∀ a : ℤ_[p],
      ((p : ℤ_[p]) ^ k * a) +ᵥ e.symm x ∈ e.source ∧
      dist (e (((p : ℤ_[p]) ^ k * a) +ᵥ e.symm x)) x ≤ r / 8 := by
  let F := fun z : ℤ_[p] × EuclideanSpace ℝ (Fin n) => z.1 +ᵥ e.symm z.2
  let U := {z : ℤ_[p] × EuclideanSpace ℝ (Fin n) | F z ∈ e.source ∧ dist (e (F z)) z.2 < r / 8}
  have hsub : {(0 : ℤ_[p])} ×ˢ closedBall c r ⊆ interior U := by
    rintro ⟨a,x⟩ ⟨ha,hx⟩
    change a = 0 at ha
    subst a
    have he : F (0,x) = e.symm x := zero_vadd _ _
    have hs : F (0,x) ∈ e.source := he.symm ▸ e.map_target (hb hx)
    have hF : ContinuousAt F (0,x) :=
      continuousAt_fst.vadd ((e.symm.continuousAt (hb hx)).comp continuousAt_snd)
    have hd : dist (e (F (0,x))) x < r / 8 := by
      rw [he, e.right_inv (hb hx), dist_self]
      positivity
    exact mem_interior_iff_mem_nhds.mpr (inter_mem
      (hF.preimage_mem_nhds (e.open_source.mem_nhds hs))
      ((((e.continuousAt hs).comp hF).dist continuousAt_snd) (gt_mem_nhds hd)))
  obtain ⟨A,B,hA,_,h0,hB,hAB⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall c r) isOpen_interior hsub
  obtain ⟨δ,hδ,hball⟩ := isOpen_iff.mp hA 0 (h0 rfl)
  obtain ⟨k,hk⟩ := ((tend_pow p).eventually (ball_mem_nhds 0 hδ)).exists
  refine ⟨k,fun x hx a => ?_⟩
  have hmem : (p : ℤ_[p]) ^ k * a ∈ A := by
    apply hball
    rw [mem_ball, dist_zero_right]
    calc
      _ ≤ ‖(p : ℤ_[p]) ^ k‖ * ‖a‖ := norm_mul_le _ _
      _ ≤ ‖(p : ℤ_[p]) ^ k‖ := mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one a)
      _ < δ := by simpa [mem_ball] using hk
  have h := interior_subset (hAB (show ((p : ℤ_[p]) ^ k * a,x) ∈ A ×ˢ B from ⟨hmem,hB hx⟩))
  exact ⟨h.1,h.2.le⟩

theorem main : H1 → H2 → OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H2_R1.H2 := by
  rintro h1 h2 n hn Y _ _ _ _ _ p _ _ _ _ ⟨y,hy⟩
  let e := chartAt (EuclideanSpace ℝ (Fin n)) y
  have hys : y ∈ e.source := mem_chart_source _ _
  let c := e y
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp
    (e.open_target.mem_nhds (e.map_source hys))
  obtain ⟨k,hk⟩ := localize (p := p) e c r hr hb
  let b := (p : ℤ_[p]) ^ k
  let g := fun (a : ℤ_[p]) (x : EuclideanSpace ℝ (Fin n)) => e ((b * a) +ᵥ e.symm x)
  have hc : ContinuousOn (Function.uncurry g) (univ ×ˢ closedBall c r) := by
    have hsym : ContinuousOn (fun z : ℤ_[p] × EuclideanSpace ℝ (Fin n) => e.symm z.2) (univ ×ˢ closedBall c r) :=
      e.continuousOn_invFun.comp continuous_snd.continuousOn (fun _ hz => hb hz.2)
    exact e.continuousOn.comp
      ((continuous_const.mul continuous_fst).continuousOn.vadd hsym)
      (fun z hz => (hk z.2 hz.2 z.1).1)
  have hz (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ closedBall c r) : g 0 x = x := by
    simp [g, e.right_inv (hb hx)]
  have ha (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ closedBall c r) (a d : ℤ_[p]) :
      g a (g d x) = g (a + d) x := by
    have hsrc : (b * d) +ᵥ e.symm x ∈ e.source := (hk x hx d).1
    unfold g
    rw [e.left_inv hsrc, mul_add, add_vadd]
  have hfix := center h1 h2 hn hr g hc hz ha (fun x hx a => (hk x hx a).2)
  have hm : b +ᵥ y ∈ e.source := by
    simpa only [c, mul_one, e.left_inv hys] using (hk c (mem_closedBall_self hr.le) 1).1
  have hby : b +ᵥ y = y := e.injOn hm hys (by
    simpa only [g,c,mul_one,e.left_inv hys] using hfix)
  exact pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) (hy b hby)

end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H2_R1_H2_R2
