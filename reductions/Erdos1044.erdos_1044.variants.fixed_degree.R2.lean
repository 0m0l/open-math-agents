import FormalConjectures.ErdosProblems.«1044»

-- Reduction Erdos1044.erdos_1044.variants.fixed_degree.R2 of Erdős Problem 1044 — fixed degree
-- Credit: @ksepehr
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-
# Tang's fixed-degree problem via the inverse of a central component

This reduction proves attainment. For the lower bound choose one component
whose closure contains zero, which is possible even if zero is on the unit
level. A simple zero with no companions gives an analytic inverse, including
a continuous extension to the circle. No regularity of the level set is
required. A Schwarz estimate for sums of weighted chords then controls the
integral means of the modulus of the inverse derivative by the original
one-dimensional Hausdorff measure.

The three remaining statements are the small degrees, the root count in a
short central component, and a lower bound for integral means in the
one-root case. The last statement quantifies over ordinary functions on
the complex plane. It has no component or rectifiability hypotheses.
-/
open Set MeasureTheory MeasureTheory.Measure Polynomial ENNReal Metric Filter Topology Erdos1044
open scoped Real

namespace OMA.R_Erdos1044_erdos_1044_variants_fixed_degree_R2

/-- Small degrees. The largest component boundary has the asserted length lower bound. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 7 →
  ∀ p : ℂ[X], IsAdmissible p → p.natDegree = n →
    maxBoundaryLength (X ^ n - 1) ≤ maxBoundaryLength p

/-- The root count required only for a component whose closure contains the origin.
It is enough to handle strict inequality in the perimeter test. -/
def H2 : Prop := ∀ n : ℕ, 8 ≤ n → ∀ p : ℂ[X], IsAdmissible p → p.natDegree = n →
  ∀ a : ℂ, p.eval a = 0 →
    let U := connectedComponentIn {w : ℂ | ‖p.eval w‖ < 1} a
    (0 : ℂ) ∈ closure U →
    Erdos1041.length (frontier U) < maxBoundaryLength (X ^ n - 1) →
    p.derivative.eval a ≠ 0 ∧ ∀ x ∈ U, p.eval x = 0 → x = a

/-- The analytic estimate. The right side uses only integrals on interior circles.
The expression omits the factor r from arc length, by the Schwarz lemma below. -/
def H3 : Prop := ∀ n : ℕ, 8 ≤ n → ∀ p : ℂ[X], IsAdmissible p → p.natDegree = n →
  ∀ g : ℂ → ℂ, ContinuousOn g (closedBall 0 1) → AnalyticOnNhd ℂ g (ball 0 1) →
  (∀ w ∈ closedBall (0 : ℂ) 1, p.eval (g w) = w) → g (p.eval 0) = 0 →
    maxBoundaryLength (X ^ n - 1) ≤
      ⨆ r ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (∫ t in (0 : ℝ)..2*π, ‖deriv g (circleMap 0 r t)‖)

lemma model (n : ℕ) (hn : 0 < n) :
    IsAdmissible (X ^ n - 1) ∧ (X ^ n - 1 : ℂ[X]).natDegree = n := by
  let p : ℂ[X] := X ^ n - 1
  have mon : p.Monic := by simpa [p] using monic_X_pow_sub_C (1 : ℂ) hn.ne'
  have deg : p.natDegree = n := by
    simpa [p] using (natDegree_X_pow_sub_C (n := n) (r := (1 : ℂ)))
  have sp := IsAlgClosed.splits p
  refine ⟨⟨p.roots.toList.length, ?_, p.roots.toList.get, ?_, ?_⟩, deg⟩
  · rw [Multiset.length_toList, ← sp.natDegree_eq_card_roots, deg]
    exact hn
  · intro i
    let z := p.roots.toList.get i
    have hz : z ∈ p.roots := Multiset.mem_toList.mp (List.get_mem _ _)
    have hz' : z ^ n = 1 := by
      simpa [IsRoot, p, sub_eq_zero] using (mem_roots mon.ne_zero).mp hz
    change ‖z‖ ≤ 1
    by_contra! gt
    have big := one_lt_pow₀ gt hn.ne'
    rw [← norm_pow, hz', norm_one] at big
    exact (lt_irrefl _) big
  · refine (sp.eq_prod_roots_of_monic mon).trans ?_
    rw [← Multiset.prod_map_toList, ← Fin.prod_ofFn]
    exact (congrArg List.prod (List.map_ofFn (f := p.roots.toList.get)
      (g := fun z => X - C z))).symm.trans (by rw [List.ofFn_get]) |>.symm

lemma polynomialOpen (p : ℂ[X]) (hn : 0 < p.natDegree) : IsOpenMap p.eval := by
  rcases (AnalyticOnNhd.eval_polynomial p).is_constant_or_isOpenMap with ⟨w, h⟩ | h
  · have hp : p = C w := Polynomial.funext (by simpa using h)
    simp [hp] at hn
  · exact h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c52913e9ca86b2b5676162851feb4bc34c55d936/proofs/Erdos1041.exists_connected_component_contains_two_roots.lean#L155-L187 (via LTS Wiki)
theorem polynomial_component_surj (p : ℂ[X]) (hdeg : 0 < p.natDegree)
    {z : ℂ} (hz : ‖p.eval z‖ < 1) :
    p.eval '' connectedComponentIn {q : ℂ | ‖p.eval q‖ < 1} z = Metric.ball 0 1 := by
  let S := {q : ℂ | ‖p.eval q‖ < 1}
  let D := Metric.ball (0 : ℂ) 1
  let U := connectedComponentIn S z
  have hzS : z ∈ S := hz
  have hUS : U ⊆ S := connectedComponentIn_subset S z
  have hzU : z ∈ U := mem_connectedComponentIn hzS
  have hU : IsConnected U := isConnected_connectedComponentIn_iff.mpr hzS
  have hD : IsPreconnected D := (convex_ball (0 : ℂ) 1).isPreconnected
  have hSopen : IsOpen S := isOpen_lt (p.continuous.norm) continuous_const
  have hmap : IsOpenMap p.eval := by
    rcases (AnalyticOnNhd.eval_polynomial p).is_constant_or_isOpenMap with ⟨w, heq⟩ | hopen
    · have hpconst : p = C w := Polynomial.funext (by simpa using heq)
      simp [hpconst] at hdeg
    · exact hopen
  have himage : p.eval '' U ⊆ D := by
    rintro w ⟨q, hq, rfl⟩
    simpa [S, D, Metric.mem_ball, dist_zero_right] using hUS hq
  have hpart : closure U ∩ S ⊆ U := by
    have hpre : IsPreconnected (closure U ∩ S) :=
      hU.isPreconnected.subset_closure
        (fun q hq => ⟨subset_closure hq, hUS hq⟩) inter_subset_left
    exact hpre.subset_connectedComponentIn ⟨subset_closure hzU, hzS⟩ inter_subset_right
  have hclSub := p.isClosedMap_eval.closure_image_subset U
  refine Subset.antisymm himage (hD.subset_of_closure_inter_subset
    (hmap _ hSopen.connectedComponentIn) ⟨p.eval z, himage ⟨z, hzU, rfl⟩, ⟨z, hzU, rfl⟩⟩ ?_)
  intro w hw
  obtain ⟨q, hq, rfl⟩ := hclSub hw.1
  have hqS : q ∈ S := by
    simpa [S, D, Metric.mem_ball, dist_zero_right] using hw.2
  exact ⟨q, hpart ⟨hq, hqS⟩, rfl⟩

/-- A central component can be chosen at an actual root. -/
lemma central (p : ℂ[X]) (hn : 0 < p.natDegree) (hp : IsAdmissible p) :
    ∃ a, p.eval a = 0 ∧ 0 ∈ closure (connectedComponentIn {w : ℂ | ‖p.eval w‖ < 1} a) := by
  have hp0 : ‖p.eval 0‖ ≤ 1 := by
    obtain ⟨m, _, z, hz, rfl⟩ := hp
    simp only [eval_prod, eval_sub, eval_X, eval_C, zero_sub, norm_prod, norm_neg]
    exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => hz i)
  let S := {z : ℂ | ‖p.eval z‖ < 1}
  let A := p.eval ⁻¹' {0}
  have hA : A.Finite :=
    (tendstoCofinite_iff_finite_preimage_singleton _).1
      (p.tendstoCofinite_of_natDegree_ne_zero hn.ne') 0
  have h0 : (0 : ℂ) ∈ closure S := by
    have hmem : p.eval 0 ∈ closure (ball (0 : ℂ) 1) := by
      rwa [closure_ball _ one_ne_zero, mem_closedBall, dist_zero_right]
    simpa only [S, preimage, mem_ball, dist_zero_right] using
      (polynomialOpen p hn).preimage_closure_subset_closure_preimage
        (s := ball (0 : ℂ) 1) (a := (0 : ℂ)) hmem
  have hsub : S ⊆ ⋃ a ∈ A, connectedComponentIn S a := by
    intro z hz
    have hm : (0 : ℂ) ∈ p.eval '' connectedComponentIn S z := by
      rw [polynomial_component_surj p hn hz]
      exact mem_ball_self one_pos
    obtain ⟨a, ha, he⟩ := hm
    refine mem_iUnion₂.mpr ⟨a, he, ?_⟩
    rw [← connectedComponentIn_eq ha]
    exact mem_connectedComponentIn hz
  have h := closure_mono hsub h0
  rw [hA.closure_biUnion] at h
  obtain ⟨a, ha, h'⟩ := mem_iUnion₂.mp h
  exact ⟨a, ha, h'⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c52913e9ca86b2b5676162851feb4bc34c55d936/reductions/mo-235589.R1.lean#L191-L223 (via LTS Wiki)
/-- The open disk with any finite set deleted is connected. -/
lemma regularDisk (B : Set ℂ) (hB : B.Finite) :
    IsConnected (ball (0 : ℂ) 1 \ B) := by
  let e : ℂ ≃ₜ ball (0 : ℂ) 1 := Homeomorph.unitBall
  let f : ℂ → ℂ := fun z => e z
  have cf : Continuous f := continuous_subtype_val.comp e.continuous
  have inj : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  have dim : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
    norm_num
  have hi : f '' (f ⁻¹' B)ᶜ = ball (0 : ℂ) 1 \ B := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(e x).2, hx⟩
    · rintro ⟨hy, hne⟩
      refine ⟨e.symm ⟨y, hy⟩, ?_, ?_⟩
      · change ¬f (e.symm ⟨y, hy⟩) ∈ B
        simpa [f] using hne
      · simp [f]
  rw [← hi]
  exact ((hB.preimage inj.injOn).countable.isConnected_compl_of_one_lt_rank dim).image _
    cf.continuousOn

/-- The restriction of the polynomial map is one-to-one on a component
if its zero fiber there consists of a single simple point. -/
lemma uniqueBranch (p : ℂ[X]) (hn : 0 < p.natDegree) {U : Set ℂ}
    (hu : IsOpen U) (surj : p.eval '' U = ball (0 : ℂ) 1)
    (closed : ∀ x ∈ closure U, p.eval x ∈ ball (0 : ℂ) 1 → x ∈ U)
    (a : ℂ) (da : p.derivative.eval a ≠ 0)
    (single : ∀ x ∈ U, p.eval x = 0 → x = a) : InjOn p.eval U := by
  let B := p.eval '' (U ∩ {x | p.derivative.IsRoot x})
  have hB : B.Finite :=
    ((finite_setOfPred_isRoot (derivative_ne_zero.mpr hn.ne')).subset
      inter_subset_right).image _
  let T := {w : ℂ | ∃ x ∈ U, ∃ y ∈ U, p.eval x = w ∧ p.eval y = w ∧ x ≠ y}
  have ho := polynomialOpen p hn
  have op : IsOpen T := by
    refine isOpen_iff_forall_mem_open.mpr ?_
    rintro w ⟨x, hx, y, hy, ex, ey, ne⟩
    obtain ⟨A, D, hA, hD, xa, yd, ad⟩ := t2_separation ne
    refine ⟨p.eval '' (A ∩ U) ∩ p.eval '' (D ∩ U), ?_,
      (ho _ (hA.inter hu)).inter (ho _ (hD.inter hu)),
      ⟨x, ⟨xa, hx⟩, ex⟩, y, ⟨yd, hy⟩, ey⟩
    rintro z ⟨⟨u, ⟨ua, us⟩, uz⟩, ⟨v, ⟨vd, vs⟩, vz⟩⟩
    exact ⟨u, us, v, vs, uz, vz, fun h => disjoint_left.mp ad ua (h.symm ▸ vd)⟩
  have contain : T ⊆ ball (0 : ℂ) 1 := by
    rintro w ⟨x, hx, y, hy, ex, _⟩
    rw [← surj]
    exact ⟨x, hx, ex⟩
  have stable : closure T ∩ (ball (0 : ℂ) 1 \ B) ⊆ T := by
    rintro w ⟨hw, wd, wb⟩
    by_contra bad
    obtain ⟨x, xu, ex⟩ : w ∈ p.eval '' U := surj.symm ▸ wd
    have reg : p.derivative.eval x ≠ 0 := fun h => wb ⟨x, ⟨xu, h⟩, ex⟩
    obtain ⟨V, hV, vo, xv⟩ :=
      _root_.mem_nhds_iff.mp ((p.hasStrictDerivAt x).eventually_left_inverse reg)
    have ic : InjOn p.eval V := by
      intro u h v k e
      exact (hV h).symm.trans ((congrArg _ e).trans (hV k))
    have hc := p.isClosedMap_eval _ ((isClosed_closure (s := U)).sdiff vo)
    have wn : w ∈ (p.eval '' (closure U \ V))ᶜ := by
      rintro ⟨y, ⟨yc, yn⟩, ey⟩
      have yu := closed y yc (by change p.eval y = w at ey; rwa [ey])
      have e : x = y := Classical.byContradiction fun h => bad ⟨x, xu, y, yu, ex, ey, h⟩
      exact yn (e ▸ xv)
    obtain ⟨w', wout, u, uu, v, vu, eu, ev, ne⟩ :=
      _root_.mem_closure_iff.mp hw _ hc.isOpen_compl wn
    have uv : u ∈ V :=
      Classical.byContradiction fun h => wout ⟨u, ⟨subset_closure uu, h⟩, eu⟩
    have vv : v ∈ V :=
      Classical.byContradiction fun h => wout ⟨v, ⟨subset_closure vu, h⟩, ev⟩
    exact ne (ic uv vv (eu.trans ev.symm))
  intro x hx y hy e
  by_contra ne
  have tx : p.eval x ∈ T := ⟨x, hx, y, hy, rfl, e.symm, ne⟩
  have hit : ((ball (0 : ℂ) 1 \ B) ∩ T).Nonempty := by
    obtain ⟨w, wt, wb⟩ := (infinite_of_mem_nhds _ (op.mem_nhds tx)).exists_notMem_finite hB
    exact ⟨w, ⟨contain wt, wb⟩, wt⟩
  have z : (0 : ℂ) ∈ ball (0 : ℂ) 1 \ B := by
    refine ⟨mem_ball_self one_pos, ?_⟩
    rintro ⟨u, ⟨hu', du⟩, eu⟩
    exact da (single u hu' eu ▸ du)
  obtain ⟨u, hu', v, hv, eu, ev, une⟩ :=
    (regularDisk B hB).isPreconnected.subset_of_closure_inter_subset op hit stable z
  exact une ((single u hu' eu).trans (single v hv ev).symm)

/-- The inverse cannot have two distinct limits at one boundary value.
A circle separating two limits and missing the finite fiber would have
to meet the lift of every sufficiently small disk about that value. -/
lemma closureBranch (p : ℂ[X]) (hn : 0 < p.natDegree) {U : Set ℂ}
    (hu : IsOpen U) (surj : p.eval '' U = ball (0 : ℂ) 1)
    (inj : InjOn p.eval U) : InjOn p.eval (closure U) := by
  let g := Function.invFunOn p.eval U
  have left : LeftInvOn g p.eval U := inj.leftInvOn_invFunOn
  have gc : ContinuousOn g (ball (0 : ℂ) 1) := by
    rw [← surj]
    exact ((polynomialOpen p hn).domRestrict hu).continuousOn_image_of_leftInvOn left
  have right : RightInvOn g p.eval (ball (0 : ℂ) 1) := by
    have hs : SurjOn p.eval U (ball (0 : ℂ) 1) := surj.ge
    exact hs.rightInvOn_invFunOn
  intro x hx y hy eq
  by_contra ne
  let w := p.eval x
  have fin : (p.eval ⁻¹' {w}).Finite :=
    (tendstoCofinite_iff_finite_preimage_singleton _).1
      (p.tendstoCofinite_of_natDegree_ne_zero hn.ne') w
  obtain ⟨r, ⟨hr, hr'⟩, miss⟩ :=
    (Ioo_infinite (dist_pos.mpr (Ne.symm ne))).exists_notMem_finite (fin.image (fun z => dist z x))
  have hw : w ∈ (p.eval '' sphere x r)ᶜ := by
    rintro ⟨z, hz, ez⟩
    exact miss ⟨z, ez, hz⟩
  obtain ⟨δ, hδ, avoid⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((p.isClosedMap_eval _ isClosed_sphere).isOpen_compl.mem_nhds hw)
  let D := ball (0 : ℂ) 1 ∩ ball w δ
  let V := g '' D
  have con : IsPreconnected V :=
    ((convex_ball (0 : ℂ) 1).inter (convex_ball w δ)).isPreconnected.image g
      (gc.mono inter_subset_left)
  have both : ∀ a ∈ closure U, p.eval a = w → a ∈ closure V := by
    intro a ha e
    refine _root_.mem_closure_iff.mpr fun O ho ao => ?_
    have mem : p.eval a ∈ ball w δ := e.symm ▸ mem_ball_self hδ
    obtain ⟨b, ⟨bo, bp⟩, bu⟩ := _root_.mem_closure_iff.mp ha _
      (ho.inter (isOpen_ball.preimage p.continuous)) ⟨ao, mem⟩
    have bd : p.eval b ∈ ball (0 : ℂ) 1 := surj.le ⟨b, bu, rfl⟩
    exact ⟨b, bo, p.eval b, ⟨bd, bp⟩, left bu⟩
  have sub : V ⊆ p.eval ⁻¹' closedBall w δ := by
    rintro _ ⟨u, ⟨ub, uw⟩, rfl⟩
    change p.eval (g u) ∈ closedBall w δ
    rw [show p.eval (g u) = u from right ub]
    exact ball_subset_closedBall uw
  obtain ⟨z, hz, ze⟩ := con.closure.intermediate_value (both x hx rfl) (both y hy eq.symm)
    (f := fun z => dist z x) (continuous_id.dist continuous_const).continuousOn
    (show r ∈ Icc (dist x x) (dist y x) by simpa using And.intro hr.le hr'.le)
  exact avoid (closure_minimal sub (isClosed_closedBall.preimage p.continuous) hz) ⟨z, ze, rfl⟩

/-- A closed inverse is continuous and analytic throughout the open disk. -/
lemma analyticBranch (p : ℂ[X]) (hn : 0 < p.natDegree) {U : Set ℂ}
    (hu : IsOpen U) (surj : p.eval '' U = ball (0 : ℂ) 1)
    (inj : InjOn p.eval (closure U)) (cen : (0 : ℂ) ∈ closure U) :
    ∃ g : ℂ → ℂ, ContinuousOn g (closedBall 0 1) ∧ AnalyticOnNhd ℂ g (ball 0 1) ∧
      (∀ w ∈ closedBall (0 : ℂ) 1, p.eval (g w) = w) ∧ g (p.eval 0) = 0 ∧
      g '' sphere 0 1 = frontier U := by
  have onto : p.eval '' closure U = closedBall (0 : ℂ) 1 := by
    rw [← p.isClosedMap_eval.closure_image_eq_of_continuous p.continuous, surj,
      closure_ball _ one_ne_zero]
  let g := Function.invFunOn p.eval (closure U)
  have left : LeftInvOn g p.eval (closure U) := inj.leftInvOn_invFunOn
  have hs : SurjOn p.eval (closure U) (closedBall (0 : ℂ) 1) := onto.ge
  have right : ∀ w ∈ closedBall (0 : ℂ) 1, p.eval (g w) = w :=
    fun _ hw => hs.rightInvOn_invFunOn hw
  have gc : ContinuousOn g (closedBall 0 1) := by
    rw [← onto]
    refine continuousOn_iff_isClosed.mpr fun t ht =>
      ⟨p.eval '' (t ∩ closure U), p.isClosedMap_eval _ (ht.inter isClosed_closure), ?_⟩
    rw [inter_eq_self_of_subset_left (image_mono inter_subset_right), left.image_inter']
  refine ⟨g, gc, ?_, right, left cen, ?_⟩
  · let B := p.eval '' {x | p.derivative.IsRoot x}
    have hb : B.Finite :=
      (finite_setOfPred_isRoot (derivative_ne_zero.mpr hn.ne')).image _
    have hd : ∀ z ∈ ball (0 : ℂ) 1 \ B, DifferentiableAt ℂ g z := by
      rintro z ⟨hz, hnz⟩
      have ca := gc.continuousAt (closedBall_mem_nhds_of_mem hz)
      have hder : p.derivative.eval (g z) ≠ 0 :=
        fun h => hnz ⟨g z, h, right z (ball_subset_closedBall hz)⟩
      exact (HasDerivAt.of_local_left_inverse ca (p.hasDerivAt _) hder
        (Filter.eventually_of_mem (closedBall_mem_nhds_of_mem hz) right)).differentiableAt
    have an := (Complex.hasFPowerSeriesOnBall_of_differentiable_off_countable (R := 1)
      hb.countable gc hd one_pos).analyticOnNhd
    rwa [Metric.eball_coe, NNReal.coe_one] at an
  · have eq : p.eval '' frontier U = sphere 0 1 := by
      rw [hu.frontier_eq, inj.image_sdiff, inter_eq_self_of_subset_right subset_closure,
        onto, surj, closedBall_sdiff_ball]
    rw [← eq]
    exact (left.mono frontier_subset_closure).image_image

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c52913e9ca86b2b5676162851feb4bc34c55d936/proofs/mo-453030.lean#L2145-L2154 (via LTS Wiki)
theorem chord_le_arc_length {A : Set ℂ} (conn : IsPreconnected A)
    {x y : ℂ} (hx : x ∈ A) (hy : y ∈ A) : edist x y ≤ μH[1] A := by
  let f := dist x
  have lip : LipschitzWith 1 f := LipschitzWith.dist_right x
  have c := conn.image f lip.continuous.continuousOn
  have h0 : (0:ℝ) ∈ f '' A := ⟨x,hx,dist_self x⟩
  have hd : dist x y ∈ f '' A := ⟨y,hy,rfl⟩
  have lower : μH[1] (Icc 0 (dist x y)) ≤ μH[1] (f '' A) := measure_mono (c.Icc_subset h0 hd)
  rw [hausdorffMeasure_real,Real.volume_Icc,sub_zero,← edist_dist] at lower
  exact lower.trans (by simpa using lip.hausdorffMeasure_image_le (d:=1) (by norm_num) A)

/-- Any nondecreasing list of parameters on an injective arc
gives a lower bound on the one-dimensional Hausdorff measure. -/
lemma chords {f : ℝ → ℂ} {u : ℕ → ℝ} (mono : Monotone u) (k : ℕ)
    (hc : ContinuousOn f (Icc (u 0) (u k))) (hi : InjOn f (Icc (u 0) (u k))) :
    ∑ j ∈ Finset.range k, edist (f (u (j+1))) (f (u j)) ≤ μH[1] (f '' Icc (u 0) (u k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have le1 : u 0 ≤ u k := mono (Nat.zero_le _)
    have le2 : u k ≤ u (k+1) := mono (Nat.le_succ _)
    have L : Icc (u 0) (u k) ⊆ Icc (u 0) (u (k+1)) := Icc_subset_Icc le_rfl le2
    have R : Icc (u k) (u (k+1)) ⊆ Icc (u 0) (u (k+1)) := Icc_subset_Icc le1 le_rfl
    let A := f '' Icc (u 0) (u k)
    let B := f '' Icc (u k) (u (k+1))
    have conn : IsPreconnected B := isPreconnected_Icc.image f (hc.mono R)
    have measurable : MeasurableSet B :=
      (isCompact_Icc.image_of_continuousOn (hc.mono R)).measurableSet
    have overlap : A ∩ B ⊆ {f (u k)} := by
      rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, he⟩⟩
      have e := hi (R hy) (L hx) he
      have xk : x = u k := le_antisymm hx.2 (e ▸ hy.1)
      exact congrArg f xk
    let _ := nullSingletonClass_hausdorff ℂ (d := 1) one_pos
    have zero : μH[1] (A ∩ B) = 0 := measure_mono_null overlap (measure_singleton _)
    have add := measure_union_add_inter (μ := μH[1]) A measurable
    rw [zero, add_zero] at add
    have cover : f '' Icc (u 0) (u (k+1)) = A ∪ B := by
      rw [← Icc_union_Icc_eq_Icc le1 le2, image_union]
    rw [Finset.sum_range_succ, cover, add]
    exact add_le_add (ih (hc.mono L) (hi.mono L))
      (chord_le_arc_length conn ⟨_, right_mem_Icc.mpr le2, rfl⟩ ⟨_, left_mem_Icc.mpr le2, rfl⟩)

lemma rotatedChords {g : ℂ → ℂ} (gc : ContinuousOn g (closedBall 0 1))
    (hi : InjOn g (closedBall 0 1)) (w : ℂ) (hw : w ∈ sphere (0 : ℂ) 1)
    {u : ℕ → ℝ} (mono : Monotone u) (mem : ∀ i, u i ∈ Ico 0 (2 * π)) (k : ℕ) :
    ∑ j ∈ Finset.range k, edist (g (w * Circle.exp (u (j+1)))) (g (w * Circle.exp (u j))) ≤
      μH[1] (g '' sphere 0 1) := by
  let v : ℝ → ℂ := fun t => w * Circle.exp t
  have vw : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  have vv (t : ℝ) : v t ∈ sphere (0 : ℂ) 1 := by
    simp [v, vw]
  have vo : MapsTo v (Icc (u 0) (u k)) (closedBall (0 : ℂ) 1) :=
    fun t _ => sphere_subset_closedBall (vv t)
  have vi : InjOn v (Icc (u 0) (u k)) := by
    have wne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [vw]; exact one_ne_zero)
    have ran : Icc (u 0) (u k) ⊆ Ico 0 (2*π) :=
      fun t ht => ⟨(mem 0).1.trans ht.1, ht.2.trans_lt (mem k).2⟩
    intro x hx y hy e
    exact (Circle.exp_injOn_Ico (by simp : 2*π - 0 ≤ 2*π)) (ran hx) (ran hy)
      (Subtype.ext (mul_left_cancel₀ wne e))
  have vc : Continuous v := continuous_const.mul (continuous_subtype_val.comp Circle.exp.continuous)
  refine (chords mono k (gc.comp vc.continuousOn vo) (hi.comp vi vo)).trans ?_
  exact measure_mono (fun _ ⟨t, _, e⟩ => ⟨v t, vv t, e⟩)

/-- A scalar supporting functional for the polygonal length. -/
lemma direction (u : ℂ) : ∃ c : ℂ, ‖c‖ ≤ 1 ∧ c * u = ↑‖u‖ := by
  by_cases h : u = 0
  · exact ⟨0, by simp, by simp [h]⟩
  exact ⟨↑‖u‖ / u, by simp [div_self (norm_ne_zero_iff.mpr h)], div_mul_cancel₀ _ h⟩

lemma diskSchwarz {f : ℂ → ℂ} (hd : DiffContOnCl ℂ f (ball 0 1)) (hz : f 0 = 0)
    {L : ℝ} (bd : ∀ w ∈ sphere (0 : ℂ) 1, ‖f w‖ ≤ L) {z : ℂ} (h : ‖z‖ < 1) :
    ‖f z‖ ≤ L * ‖z‖ := by
  have maps : MapsTo f (ball (0 : ℂ) 1) (closedBall (f 0) L) := by
    intro w hw
    rw [hz, mem_closedBall, dist_zero_right]
    exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd
      (fun x hx => bd x (frontier_ball_subset_sphere hx)) (subset_closure hw)
  have mem : z ∈ ball (0 : ℂ) 1 := by simpa using h
  simpa [hz] using Complex.dist_le_div_mul_dist_of_mapsTo_ball hd.1 maps mem

lemma innerChords {g : ℂ → ℂ} (gc : ContinuousOn g (closedBall 0 1))
    (ga : AnalyticOnNhd ℂ g (ball 0 1)) (hi : InjOn g (closedBall 0 1))
    {L : ℝ} (hL : μH[1] (g '' sphere 0 1) ≤ ENNReal.ofReal L) (nonneg : 0 ≤ L)
    {z : ℂ} (hz : ‖z‖ < 1) {u : ℕ → ℝ} (mono : Monotone u)
    (mem : ∀ i, u i ∈ Ico 0 (2 * π)) (k : ℕ) :
    ∑ j ∈ Finset.range k, edist (g (z * Circle.exp (u (j+1)))) (g (z * Circle.exp (u j))) ≤
      ENNReal.ofReal (L * ‖z‖) := by
  let a (j : ℕ) (w : ℂ) := g (w * Circle.exp (u j))
  let d (j : ℕ) (w : ℂ) := a (j+1) w - a j w
  choose c hc ec using fun i => direction (d i z)
  let F (w : ℂ) := ∑ i ∈ Finset.range k, c i * d i w
  have ca (i : ℕ) : DiffContOnCl ℂ (a i) (ball 0 1) := by
    have h : DiffContOnCl ℂ g (ball 0 1) :=
      ⟨ga.differentiableOn, by rwa [closure_ball _ one_ne_zero]⟩
    exact h.comp ((differentiable_id.mul_const (Circle.exp (u i) : ℂ)).diffContOnCl)
      (fun w hw => by simpa using hw)
  have cf : DiffContOnCl ℂ F (ball 0 1) := by
    refine ⟨DifferentiableOn.fun_sum (A := fun i w => c i * d i w) fun i _ => ?_, continuousOn_finsetSum (Finset.range k) fun i _ => ?_⟩
    · exact (((ca (i+1)).sub (ca i)).const_smul (c i)).1
    · exact continuousOn_const.mul ((ca (i+1)).2.sub (ca i).2)
  have f0 : F 0 = 0 := by simp [F, d, a]
  have bd (w : ℂ) (hw : w ∈ sphere (0 : ℂ) 1) : ‖F w‖ ≤ L := by
    calc
      ‖F w‖ ≤ ∑ i ∈ Finset.range k, ‖c i * d i w‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range k, ‖d i w‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hc i)
      _ ≤ L := by
        apply (ENNReal.ofReal_le_ofReal_iff nonneg).mp
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
        simpa only [edist_dist, dist_eq_norm, a, d] using
          (rotatedChords gc hi w hw mono mem k).trans hL
  have value : F z = ↑(∑ i ∈ Finset.range k, ‖d i z‖) := by
    simp only [F, ec, Complex.ofReal_sum]
  have v := diskSchwarz cf f0 bd hz
  rw [value, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
    (Finset.sum_nonneg (fun _ _ => norm_nonneg _))] at v
  have res := ENNReal.ofReal_le_ofReal v
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)] at res
  simpa only [edist_dist, dist_eq_norm, d, a] using res

/-- A local comparison of chord slopes controls the increment on a compact interval. -/
lemma slopeComparison {f : ℝ → ℂ} {G : ℝ → ℝ} (a b : ℝ) (ab : a ≤ b)
    (loc : ∀ x, ∀ᶠ y in 𝓝 x, slope G x y ≤ ‖slope f x y‖) :
    ENNReal.ofReal (G b - G a) ≤ eVariationOn f (Icc a b) := by
  let S := {x ∈ Icc a b | ENNReal.ofReal (G x - G a) ≤ eVariationOn f (Icc a x)}
  have start : a ∈ S := ⟨left_mem_Icc.mpr ab, by simp⟩
  have bdd : BddAbove S := ⟨b, fun _ h => h.1.2⟩
  have step {x y : ℝ} (hx : x ∈ S) (xy : x ≤ y) (yb : y ≤ b)
      (cmp : slope G x y ≤ ‖slope f x y‖) : y ∈ S := by
    have inc : G y - G x ≤ dist (f y) (f x) := by
      calc
        G y - G x = (y-x) * slope G x y := (sub_smul_slope G x y).symm
        _ ≤ (y-x) * ‖slope f x y‖ := mul_le_mul_of_nonneg_left cmp (sub_nonneg.mpr xy)
        _ = dist (f y) (f x) := by
          rw [dist_eq_norm, ← show (y-x) • slope f x y = f y - f x from sub_smul_slope f x y,
            norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr xy)]
    refine ⟨⟨hx.1.1.trans xy, yb⟩, ?_⟩
    have eq : eVariationOn f (Icc a x) + eVariationOn f (Icc x y) =
        eVariationOn f (Icc a y) := by
      simpa using eVariationOn.Icc_add_Icc f hx.1.1 xy (mem_univ x)
    rw [← eq, show G y - G a = (G x - G a) + (G y - G x) by ring]
    refine ENNReal.ofReal_add_le.trans (add_le_add hx.2 ((ENNReal.ofReal_le_ofReal inc).trans ?_))
    rw [← edist_dist]
    exact eVariationOn.edist_le f (right_mem_Icc.mpr xy) (left_mem_Icc.mpr xy)
  let c := sSup S
  have hcb : c ≤ b := csSup_le ⟨a, start⟩ (fun _ h => h.1.2)
  have hc : c ∈ S := by
    have hcl : c ∈ closure S := csSup_mem_closure ⟨a, start⟩ bdd
    obtain ⟨x, hx, cmp⟩ := ((mem_closure_iff_frequently.mp hcl).and_eventually (loc c)).exists
    exact step hx (le_csSup bdd hx) hcb (by rwa [slope_comm G, slope_comm f])
  have cb : b = c := by
    refine le_antisymm ?_ hcb
    by_contra! lt
    have h : ∀ᶠ y in 𝓝[>] c, y ∈ S ∧ c < y := by
      filter_upwards [self_mem_nhdsWithin, (loc c).filter_mono nhdsWithin_le_nhds,
        (eventually_lt_nhds lt).filter_mono nhdsWithin_le_nhds] with y cy cmp yb
      exact ⟨step hc (le_of_lt cy) yb.le cmp, cy⟩
    obtain ⟨y, hy, cy⟩ := h.exists
    exact (not_lt_of_ge (le_csSup bdd hy)) cy
  exact (show b ∈ S from cb.symm ▸ hc).2

/-- The length integral for a continuously differentiable arc is bounded above
by its metric variation. The local argument uses both one-sided slopes. -/
lemma integralLeVariation {f v : ℝ → ℂ} (df : ∀ t, HasDerivAt f (v t) t)
    (cv : Continuous v) (a b : ℝ) (ab : a ≤ b) :
    ENNReal.ofReal (∫ t in a..b, ‖v t‖) ≤ eVariationOn f (Icc a b) := by
  let F (x : ℝ) := ∫ t in a..x, ‖v t‖
  have fd (x : ℝ) : HasDerivAt F ‖v x‖ x :=
    intervalIntegral.integral_hasDerivAt_right (cv.norm.intervalIntegrable a x)
      cv.norm.aestronglyMeasurable.stronglyMeasurableAtFilter cv.norm.continuousAt
  let G (ε x : ℝ) := F x - ε*x
  have approx (ε : ℝ) (pos : 0 < ε) :
      ENNReal.ofReal (G ε b - G ε a) ≤ eVariationOn f (Icc a b) := by
    apply slopeComparison a b ab
    intro x
    have gd : HasDerivAt (G ε) (‖v x‖ - ε) x := by
      simpa only [mul_one] using! (fd x).sub ((hasDerivAt_id' x).const_mul ε)
    have near := gd.tendsto_slope.eventually_lt (df x).tendsto_slope.norm (sub_lt_self _ pos)
    filter_upwards [eventually_nhdsWithin_iff.mp near] with y hy
    by_cases ne : y = x
    · simp [ne]
    · exact (hy ne).le
  have ct : Continuous (fun ε => ENNReal.ofReal (G ε b - G ε a)) := by
    unfold G
    apply ENNReal.continuous_ofReal.comp
    fun_prop
  have h := le_of_tendsto (ct.continuousWithinAt (x := 0) (s := Ioi 0))
    (eventually_nhdsWithin_iff.mpr (Eventually.of_forall approx))
  simpa [G, F] using h

/-- Every circular mean of the modulus of the inverse derivative, in radians,
is controlled by the Hausdorff length of the trace. -/
lemma integralLeLength {g : ℂ → ℂ} (gc : ContinuousOn g (closedBall 0 1))
    (ga : AnalyticOnNhd ℂ g (ball 0 1)) (hi : InjOn g (closedBall 0 1))
    (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
    ENNReal.ofReal (∫ t in (0 : ℝ)..2*π, ‖deriv g (circleMap 0 r t)‖) ≤
      μH[1] (g '' sphere 0 1) := by
  by_cases huge : μH[1] (g '' sphere 0 1) = ∞
  · rw [huge]
    exact le_top
  let L := (μH[1] (g '' sphere 0 1)).toReal
  have l0 : 0 ≤ L := ENNReal.toReal_nonneg
  have len : μH[1] (g '' sphere 0 1) = ENNReal.ofReal L := (ENNReal.ofReal_toReal huge).symm
  let f := g ∘ circleMap 0 r
  let v : ℝ → ℂ := fun t => (circleMap 0 r t * Complex.I) * deriv g (circleMap 0 r t)
  have hg (t : ℝ) : circleMap 0 r t ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hr.1]
    exact hr.2
  have df (t : ℝ) : HasDerivAt f (v t) t :=
    (ga _ (hg t)).differentiableAt.hasDerivAt.scomp t (hasDerivAt_circleMap 0 r t)
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun t => (df t).continuousAt
  have cv : Continuous v :=
    ((differentiable_circleMap 0 r).continuous.mul continuous_const).mul
      (ga.deriv.continuousOn.comp_continuous (differentiable_circleMap 0 r).continuous hg)
  have var : eVariationOn f (Icc 0 (2*π)) ≤ ENNReal.ofReal (L * r) := by
    rw [← eVariationOn.eVariationOn_Ico_eq_Icc_of_continuousWithinAt
      (cf.continuousWithinAt (x := 2*π) (s := Iic (2*π)))]
    refine iSup_le fun p => ?_
    have zr : ‖(r : ℂ)‖ = r := by simp [abs_of_pos hr.1]
    have m := innerChords gc ga hi len.le l0
      (show ‖(r : ℂ)‖ < 1 by rw [zr]; exact hr.2) p.2.2.1 p.2.2.2 p.1
    rw [zr] at m
    simpa only [f, Function.comp_apply, circleMap_zero, Circle.coe_exp] using m
  have b := (integralLeVariation df cv 0 (2*π) Real.two_pi_pos.le).trans var
  have nv : (fun t => ‖v t‖) = fun t => ‖deriv g (circleMap 0 r t)‖ * r := by
    funext t
    simp only [v, norm_mul, Complex.norm_I, norm_circleMap_zero, abs_of_pos hr.1, mul_one]
    rw [mul_comm]
  rw [nv, intervalIntegral.integral_mul_const] at b
  have h := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg l0 hr.1.le)).mp b
  exact (ENNReal.ofReal_le_ofReal ((mul_le_mul_iff_left₀ hr.1).mp h)).trans_eq len.symm

theorem main : H1 → H2 → H3 → type_of% @Erdos1044.erdos_1044.variants.fixed_degree := by
  rintro small roots estimate n hn
  obtain ⟨had, hdeg⟩ := model n hn
  refine ⟨⟨X ^ n - 1, had, hdeg, rfl⟩, ?_⟩
  rintro _ ⟨p, hp, hd, rfl⟩
  by_cases low : n ≤ 7
  · exact small n hn low p hp hd
  have high : 8 ≤ n := by omega
  have hpos : 0 < p.natDegree := hd.symm ▸ hn
  obtain ⟨a, ha, cen⟩ := central p hpos hp
  let S := {z : ℂ | ‖p.eval z‖ < 1}
  let U := connectedComponentIn S a
  have aS : a ∈ S := by simp [S,ha]
  have aU : a ∈ U := mem_connectedComponentIn aS
  have hu : IsOpen U := (isOpen_lt p.continuous.norm continuous_const).connectedComponentIn
  have sub : Erdos1041.length (frontier U) ≤ maxBoundaryLength p :=
    le_iSup_of_le a (le_iSup_of_le aS le_rfl)
  apply le_of_not_gt
  intro bad
  obtain ⟨reg, unique⟩ := roots n high p hp hd a ha cen (sub.trans_lt bad)
  have surj : p.eval '' U = ball (0 : ℂ) 1 := polynomial_component_surj p hpos aS
  have closed : ∀ x ∈ closure U, p.eval x ∈ ball (0 : ℂ) 1 → x ∈ U := by
    have conn : IsConnected U := isConnected_connectedComponentIn_iff.mpr aS
    have inside : U ⊆ S := connectedComponentIn_subset S a
    have hc : IsPreconnected (closure U ∩ S) :=
      conn.isPreconnected.subset_closure
        (fun _ h => ⟨subset_closure h, inside h⟩) inter_subset_left
    intro x hx h
    exact hc.subset_connectedComponentIn ⟨subset_closure aU, aS⟩ inter_subset_right
      ⟨hx, by simpa [S] using h⟩
  have inj := uniqueBranch p hpos hu surj closed a reg unique
  obtain ⟨g, gc, ga, eq, zero, trace⟩ :=
    analyticBranch p hpos hu surj (closureBranch p hpos hu surj inj) cen
  have gi : InjOn g (closedBall 0 1) := by
    intro w hw z hz ew
    exact (eq w hw).symm.trans ((congrArg p.eval ew).trans (eq z hz))
  apply (not_le_of_gt bad)
  refine (estimate n high p hp hd g gc ga eq zero).trans (iSup₂_le fun r hr => ?_)
  have b := integralLeLength gc ga gi r hr
  rw [trace] at b
  exact b.trans sub

end OMA.R_Erdos1044_erdos_1044_variants_fixed_degree_R2
