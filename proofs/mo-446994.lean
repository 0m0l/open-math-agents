import OMAStatements.S_mo_446994

-- Problem: Is every weakly $1$-dimensional space embeddable in the plane?
-- Upstream: formal-conjectures statements/mo-446994.lean:0 (declaration OMA.S_mo_446994.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

open TopologicalSpace OMA.S_mo_446994 Topology

namespace OMA.P_mo_446994

/-- A space has a clopen basis iff it is zero-dimensional at every point. -/
theorem hasClopenBasis_iff {X : Type*} [TopologicalSpace X] :
    HasClopenBasis X ↔ ∀ x : X, ZeroDimensionalAt x := by
  constructor
  · intro hB x U hU hx
    obtain ⟨V, hV, hxV, hVU⟩ := hB.exists_subset_of_mem_open hx hU
    exact ⟨V, hV, hxV, hVU⟩
  · intro h
    refine isTopologicalBasis_of_isOpen_of_nhds (fun u hu => hu.isOpen) ?_
    intro a u ha hu
    obtain ⟨V, hV, haV, hVu⟩ := h a u hu ha
    exact ⟨V, hV, haV, hVu⟩

/-- Every point of a nondegenerate preconnected set fails to be zero-dimensional. -/
theorem not_zeroDimensionalAt_of_isPreconnected {X : Type*} [TopologicalSpace X] [T1Space X]
    {C : Set X} (hC : IsPreconnected C) {x y : X} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    ¬ ZeroDimensionalAt x := by
  intro h
  obtain ⟨V, hV, hxV, hVU⟩ := h {y}ᶜ isOpen_compl_singleton hxy
  have hsub : C ⊆ V := hC.subset_isClopen hV ⟨x, hx, hxV⟩
  exact hVU (hsub hy) rfl

/-- A weakly one-dimensional T1 space is totally disconnected: every nondegenerate
connected subset lies in the dimensional kernel, which is zero-dimensional. -/
theorem totallyDisconnected_of_weaklyOneDimensional {X : Type*} [TopologicalSpace X]
    [T1Space X] (hW : WeaklyOneDimensional X) : TotallyDisconnectedSpace X := by
  refine ⟨fun C _ hC => ?_⟩
  intro x hx y hy
  by_contra hxy
  have hΛ : ∀ z ∈ C, ¬ ZeroDimensionalAt z := by
    intro z hz
    by_cases hzx : z = x
    · subst hzx
      exact not_zeroDimensionalAt_of_isPreconnected hC hz hy hxy
    · exact not_zeroDimensionalAt_of_isPreconnected hC hz hx hzx
  let L := {z : X // ¬ ZeroDimensionalAt z}
  let C' : Set L := Subtype.val ⁻¹' C
  have himg : (Subtype.val : L → X) '' C' = C := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hz
      exact ⟨⟨z, hΛ z hz⟩, hz, rfl⟩
  have hC' : IsPreconnected C' := by
    have hind : Topology.IsInducing (Subtype.val : L → X) := ⟨rfl⟩
    have h := hind.isPreconnected_image (s := C')
    rw [himg] at h
    exact h.mp hC
  have hL := (hasClopenBasis_iff.mp hW.2.2) ⟨x, hΛ x hx⟩
  refine not_zeroDimensionalAt_of_isPreconnected hC' (x := ⟨x, hΛ x hx⟩)
    (y := ⟨y, hΛ y hy⟩) hx hy ?_ hL
  intro h
  exact hxy (congrArg Subtype.val h)

/-- The dimensional kernel of a weakly one-dimensional space is nonempty. -/
theorem exists_not_zeroDimensionalAt {X : Type*} [TopologicalSpace X]
    (hW : WeaklyOneDimensional X) : ∃ x : X, ¬ ZeroDimensionalAt x := by
  by_contra h
  push Not at h
  exact hW.2.1 (hasClopenBasis_iff.mpr h)

/-- Degenerate cases: no finite (in particular no empty) T1 space is weakly
one-dimensional, so there is no small counterexample. -/
theorem infinite_of_weaklyOneDimensional {X : Type*} [TopologicalSpace X] [T1Space X]
    (hW : WeaklyOneDimensional X) : Infinite X := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have : DiscreteTopology X :=
    DiscreteTopology.of_finite_of_isClosed_singleton (fun _ => isClosed_singleton)
  apply hW.2.1
  rw [hasClopenBasis_iff]
  intro x U _ hx
  exact ⟨{x}, isClopen_discrete _, rfl, Set.singleton_subset_iff.mpr hx⟩

/-- The set of points at which the space is zero-dimensional is itself a
zero-dimensional subspace (always true). Hence a weakly one-dimensional space is the
union of two zero-dimensional subspaces: the kernel and its complement. -/
theorem zeroDimPart_hasClopenBasis {X : Type*} [TopologicalSpace X] :
    HasClopenBasis {x : X // ZeroDimensionalAt x} := by
  rw [hasClopenBasis_iff]
  intro p U hU hp
  obtain ⟨U', hU', hUeq⟩ := isOpen_induced_iff.mp hU
  have hpU' : p.1 ∈ U' := by
    have : p ∈ Subtype.val ⁻¹' U' := by rw [hUeq]; exact hp
    exact this
  obtain ⟨V, hV, hpV, hVU⟩ := p.2 U' hU' hpU'
  refine ⟨Subtype.val ⁻¹' V, hV.preimage continuous_subtype_val, hpV, ?_⟩
  intro q hq
  rw [← hUeq]
  exact hVU hq

/-- Degenerate cases, continued: countable metric spaces are zero-dimensional, so a
weakly one-dimensional metrizable space is uncountable and no countable witness can
refute the statement. -/
theorem countable_hasClopenBasis {X : Type*} [MetricSpace X] [Countable X] :
    HasClopenBasis X := by
  rw [hasClopenBasis_iff]
  intro x U hU hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  have hS : (Set.range (dist x)).Countable := Set.countable_range _
  obtain ⟨r, hrS, hr⟩ := (hS.dense_compl ℝ).exists_mem_open
    (isOpen_Ioo : IsOpen (Set.Ioo (0 : ℝ) ε)) ⟨ε / 2, by constructor <;> linarith⟩
  have heq : Metric.ball x r = Metric.closedBall x r := by
    ext y
    simp only [Metric.mem_ball, Metric.mem_closedBall]
    constructor
    · exact le_of_lt
    · intro h
      rcases h.lt_or_eq with h | h
      · exact h
      · exact absurd ⟨y, by rw [dist_comm]; exact h⟩ hrS
  refine ⟨Metric.ball x r, ⟨?_, Metric.isOpen_ball⟩, Metric.mem_ball_self hr.1,
    (Metric.ball_subset_ball hr.2.le).trans hball⟩
  rw [heq]
  exact Metric.isClosed_closedBall

theorem not_countable_of_weaklyOneDimensional (X : Type) [TopologicalSpace X]
    [MetrizableSpace X] (hW : WeaklyOneDimensional X) : ¬ Countable X := by
  intro hc
  letI := metrizableSpaceMetric X
  exact hW.2.1 countable_hasClopenBasis

/-- Stronger degenerate case: a metric space with fewer than continuum many points
is zero-dimensional, because some radius in every interval is missed by the distances. -/
theorem small_hasClopenBasis {X : Type} [MetricSpace X]
    (low : Cardinal.mk X < Cardinal.continuum) : HasClopenBasis X := by
  rw [hasClopenBasis_iff]
  intro x U hU hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  have hS : Cardinal.mk (Set.range (dist x)) < Cardinal.continuum :=
    Cardinal.mk_range_le.trans_lt low
  have hr' : ∃ r ∈ Set.Ioo (0 : ℝ) ε, r ∉ Set.range (dist x) := by
    by_contra hcon
    push Not at hcon
    have hle : Cardinal.mk (Set.Ioo (0 : ℝ) ε) ≤ Cardinal.mk (Set.range (dist x)) :=
      Cardinal.mk_le_mk_of_subset hcon
    rw [Cardinal.mk_Ioo_real hε] at hle
    exact absurd (hle.trans_lt hS) (lt_irrefl _)
  obtain ⟨r, hr, hrS⟩ := hr'
  have heq : Metric.ball x r = Metric.closedBall x r := by
    ext y
    simp only [Metric.mem_ball, Metric.mem_closedBall]
    constructor
    · exact le_of_lt
    · intro h
      rcases h.lt_or_eq with h | h
      · exact h
      · exact absurd ⟨y, by rw [dist_comm]; exact h⟩ hrS
  refine ⟨Metric.ball x r, ⟨?_, Metric.isOpen_ball⟩, Metric.mem_ball_self hr.1,
    (Metric.ball_subset_ball hr.2.le).trans hball⟩
  rw [heq]
  exact Metric.isClosed_closedBall

/-- Hence a weakly one-dimensional metrizable space has at least continuum many points. -/
theorem continuum_le_of_weaklyOneDimensional (X : Type) [TopologicalSpace X]
    [MetrizableSpace X] (hW : WeaklyOneDimensional X) :
    Cardinal.continuum ≤ Cardinal.mk X := by
  by_contra hlt
  push Not at hlt
  letI := metrizableSpaceMetric X
  exact hW.2.1 (small_hasClopenBasis hlt)

/-- Special case of the core (zero-dimensional pieces): the Cantor-digit map
embeds the Cantor space into the real line, and every zero-dimensional second
countable Hausdorff space embeds into the Cantor space, hence into the real line. -/
theorem cantor_isEmbedding :
    Topology.IsEmbedding (fun s : ℕ → Bool => Real.ofDigits (fun n => if s n then (2 : Fin 3) else 0)) := by
  have hc : Continuous (fun s : ℕ → Bool => Real.ofDigits (fun n => if s n then (2 : Fin 3) else 0)) := by
    refine Real.continuous_ofDigits.comp ?_
    exact continuous_pi fun n =>
      (continuous_of_discreteTopology (f := fun b : Bool => if b then (2 : Fin 3) else 0)).comp
        (continuous_apply n)
  refine (hc.isClosedEmbedding ?_).isEmbedding
  intro s t hst
  have hne : ∀ u : ℕ → Bool, ∀ n, (fun n => if u n then (2 : Fin 3) else 0) n ≠ 1 := by
    intro u n
    dsimp only
    cases u n <;> decide
  have h := ofDigits_zero_two_sequence_unique (hne s) (hne t) hst
  funext n
  have hn := congrFun h n
  cases hs : s n <;> cases ht : t n <;> simp_all

theorem zeroDim_isEmbedding_cantor {X : Type*} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [Nonempty X] (h : HasClopenBasis X) :
    ∃ f : X → (ℕ → Bool), Topology.IsEmbedding f := by
  obtain ⟨B, hBsub, hBc, hB⟩ := h.exists_countable
  have hBne : B.Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty X›
    have hx : x ∈ ⋃₀ B := by rw [hB.sUnion_eq]; trivial
    obtain ⟨s, hs, -⟩ := hx
    exact ⟨s, hs⟩
  obtain ⟨C, hC⟩ := hBc.exists_eq_range hBne
  let g : ℕ → X → Bool := fun n => (C n).boolIndicator
  have hCB : ∀ n, C n ∈ B := fun n => by rw [hC]; exact ⟨n, rfl⟩
  have hgc : ∀ n, Continuous (g n) := fun n =>
    (continuous_boolIndicator_iff_isClopen _).mpr (hBsub (hCB n))
  have key : (‹TopologicalSpace X›) = ⨅ n, TopologicalSpace.induced (g n) inferInstance := by
    refine le_antisymm (le_iInf fun n => continuous_iff_le_induced.mp (hgc n)) ?_
    calc (⨅ n, TopologicalSpace.induced (g n) inferInstance)
        ≤ generateFrom B := by
          refine le_generateFrom ?_
          intro s hs
          rw [hC] at hs
          obtain ⟨n, rfl⟩ := hs
          have ho : IsOpen[TopologicalSpace.induced (g n) inferInstance] (C n) := by
            refine isOpen_induced_iff.mpr ⟨{true}, isOpen_discrete _, ?_⟩
            ext x
            simp [g, Set.boolIndicator]
          exact TopologicalSpace.le_def.mp (iInf_le _ n) _ ho
      _ = _ := hB.eq_generateFrom.symm
  have hind := inducing_iInf_to_pi g
  rw [← key] at hind
  refine ⟨fun x n => g n x, hind, ?_⟩
  intro x y hxy
  by_contra hne
  obtain ⟨V, hV, hxV, hVy⟩ := hB.exists_subset_of_mem_open (show x ∈ ({y}ᶜ : Set X) from hne)
    isOpen_compl_singleton
  rw [hC] at hV
  obtain ⟨n, rfl⟩ := hV
  have h1 := congrFun hxy n
  have hyC : y ∉ C n := fun hy => hVy hy rfl
  simp [g, Set.boolIndicator, hxV, hyC] at h1

theorem zeroDim_isEmbedding_real {X : Type*} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [Nonempty X] (h : HasClopenBasis X) :
    ∃ f : X → ℝ, Topology.IsEmbedding f := by
  obtain ⟨f, hf⟩ := zeroDim_isEmbedding_cantor h
  exact ⟨_, cantor_isEmbedding.comp hf⟩

/-- Plane analogue of the special case: a nonempty zero-dimensional separable
metrizable space embeds into the plane (along a horizontal line). -/
theorem zeroDim_isEmbedding_plane (X : Type) [TopologicalSpace X] [MetrizableSpace X]
    [SeparableSpace X] [Nonempty X] (h : HasClopenBasis X) :
    ∃ f : X → ℝ × ℝ, Topology.IsEmbedding f := by
  letI := metrizableSpaceMetric X
  obtain ⟨f, hf⟩ := zeroDim_isEmbedding_real h
  exact ⟨_, (isEmbedding_prodMkLeft (0 : ℝ)).comp hf⟩

/-- Separable metrizable spaces are second countable. -/
theorem secondCountable_of_sep (X : Type) [TopologicalSpace X] [MetrizableSpace X]
    [SeparableSpace X] : SecondCountableTopology X := by
  letI := metrizableSpaceMetric X
  infer_instance

/-- The special case applied to a weakly one-dimensional space: its nonempty
dimensional kernel embeds into the real line, and so does the set of points where
the space is zero-dimensional, whenever it is nonempty. -/
theorem pieces_isEmbedding_real (X : Type) [TopologicalSpace X] [MetrizableSpace X]
    [SeparableSpace X] (hW : WeaklyOneDimensional X) :
    (∃ f : {x : X // ¬ ZeroDimensionalAt x} → ℝ, Topology.IsEmbedding f) ∧
    (Nonempty {x : X // ZeroDimensionalAt x} →
      ∃ f : {x : X // ZeroDimensionalAt x} → ℝ, Topology.IsEmbedding f) := by
  have _ : SecondCountableTopology X := secondCountable_of_sep X
  have _ : SecondCountableTopology {x : X // ZeroDimensionalAt x} :=
    Topology.IsEmbedding.secondCountableTopology ⟨⟨rfl⟩, Subtype.val_injective⟩
  have _ : SecondCountableTopology {x : X // ¬ ZeroDimensionalAt x} :=
    Topology.IsEmbedding.secondCountableTopology ⟨⟨rfl⟩, Subtype.val_injective⟩
  refine ⟨?_, fun hne => zeroDim_isEmbedding_real zeroDimPart_hasClopenBasis⟩
  obtain ⟨x, hx⟩ := exists_not_zeroDimensionalAt hW
  have : Nonempty {x : X // ¬ ZeroDimensionalAt x} := ⟨⟨x, hx⟩⟩
  exact zeroDim_isEmbedding_real hW.2.2

/-- Universality property: every weakly one-dimensional separable metrizable space
embeds into `E`. -/
def IsUniversalW1 (E : Type) [TopologicalSpace E] : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [MetrizableSpace X] [SeparableSpace X],
    WeaklyOneDimensional X → ∃ f : X → E, Topology.IsEmbedding f

/-- Special case of Helper 1 (the universality half): the space of bounded real
sequences is universal for weakly one-dimensional spaces, via the Kuratowski
isometric embedding. It is not itself weakly one-dimensional, so the hard half of
Helper 1 is finding a universal space that is. -/
theorem isUniversalW1_linfty : IsUniversalW1 (lp (fun _ : ℕ => ℝ) ⊤) := by
  intro X _ _ _ _
  letI := metrizableSpaceMetric X
  exact ⟨_, (kuratowskiEmbedding.isometry X).isEmbedding⟩

/-!
The proposed planarity step fails. Below, a bridge has two marked points
in the same quasi-component, with a clopen local basis outside a countable
set. Replace each edge of the complete graph on five vertices by a bridge.
An embedding would give open plane neighborhoods of the edge images that
are disjoint for independent edges. The marked points would be joined by
paths in those neighborhoods, contradicting the logarithm calculation.
-/

open Set
open scoped unitInterval Real

/-- A continuous logarithm on a contractible parameter space. -/
private theorem liftLog {A : Type} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] (f : A → ℂ) (hf : Continuous f)
    (hn : ∀ a, f a ≠ 0) (a : A) :
    ∃ g : A → ℂ, Continuous g ∧ ∀ x, Complex.exp (g x) = f x := by
  let F : C(A, {z : ℂ // z ≠ 0}) := ⟨fun x => ⟨f x, hn x⟩, hf.subtype_mk hn⟩
  obtain ⟨g, ⟨-, hg⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    F a (Complex.log (f a)) (Subtype.ext (Complex.exp_log (hn a)))
  exact ⟨g, g.continuous, fun x => congrArg Subtype.val (congrFun hg x)⟩

/-- The increment of a logarithm is independent of a constant multiplier. -/
private theorem logInc_eq (g h : ℝ → ℂ) (cg : Continuous g) (ch : Continuous h)
    (he : ∀ t, Complex.exp (g t) / Complex.exp (g 0) =
      Complex.exp (h t) / Complex.exp (h 0)) :
    g 1 - g 0 = h 1 - h 0 := by
  have hs : (fun t => g t - g 0) = (fun t => h t - h 0) := by
    apply Complex.isCoveringMap_exp.eq_of_comp_eq (cg.sub continuous_const)
      (ch.sub continuous_const) _ 0 (by simp)
    funext t
    apply Subtype.ext
    exact (Complex.exp_sub _ _).trans ((he t).trans (Complex.exp_sub _ _).symm)
  exact congrFun hs 1

private noncomputable def windingInc (p : ℝ → ℂ) (z : ℂ) : ℂ := by
  classical
  exact if h : ∃ g : ℝ → ℂ, Continuous g ∧ ∀ t, Complex.exp (g t) = p t - z
    then h.choose 1 - h.choose 0 else 0

private theorem windingInc_spec (p : ℝ → ℂ) (z : ℂ) (g : ℝ → ℂ) (hg : Continuous g)
    (he : ∀ t, Complex.exp (g t) = p t - z) :
    windingInc p z = g 1 - g 0 := by
  have h : ∃ b : ℝ → ℂ, Continuous b ∧ ∀ t, Complex.exp (b t) = p t - z := ⟨g, hg, he⟩
  rw [windingInc, dif_pos h]
  exact logInc_eq _ _ h.choose_spec.1 hg fun t => by rw [h.choose_spec.2, h.choose_spec.2, he, he]

private theorem windingInc_shift (p : ℝ → ℂ) (hp : Continuous p) (z u v : ℂ)
    (hn : ∀ t, p t ≠ z) (hu : Complex.exp u = p 0 - z) (hv : Complex.exp v = p 1 - z) :
    ∃ n : ℤ, windingInc p z = v - u + n * (2 * π * Complex.I) := by
  obtain ⟨g, hg, he⟩ := liftLog (fun t => p t - z) (hp.sub continuous_const)
    (fun t => sub_ne_zero.mpr (hn t)) 0
  rw [windingInc_spec p z g hg he]
  apply Complex.exp_eq_exp_iff_exists_int.mp
  rw [Complex.exp_sub, Complex.exp_sub, he, he, hu, hv]

private theorem windingInc_square (p q : ℝ → ℂ) (hp : Continuous p) (hq : Continuous q)
    (hd : ∀ s t, p s ≠ q t) :
    windingInc p (q 1) - windingInc p (q 0) = windingInc q (p 1) - windingInc q (p 0) := by
  obtain ⟨g, hg, he⟩ := liftLog (fun x : ℝ × ℝ => p x.1 - q x.2)
    ((hp.comp continuous_fst).sub (hq.comp continuous_snd))
    (fun x => sub_ne_zero.mpr (hd x.1 x.2)) (0, 0)
  have hp' (t : ℝ) : windingInc p (q t) = g (1,t) - g (0,t) :=
    windingInc_spec p _ (fun s => g (s,t)) (hg.comp (continuous_id.prodMk continuous_const))
      fun s => he (s,t)
  have hq' (s : ℝ) : windingInc q (p s) = g (s,1) - g (s,0) := by
    rw [windingInc_spec q _ (fun t => g (s,t) + π * Complex.I)
      ((hg.comp (continuous_const.prodMk continuous_id)).add continuous_const) (by
        intro t
        rw [Complex.exp_add, he, Complex.exp_pi_mul_I]
        ring)]
    ring
  rw [hp', hp', hq', hq']
  ring

private abbrev Vertex := Fin 5

/-- Order the vertices, so reversing a chord changes our chosen logarithm by
exactly half a turn. -/
private noncomputable def chord (p : Vertex → ℂ) (i j : Vertex) : ℂ :=
  if i < j then Complex.log (p i - p j) else Complex.log (p j - p i) + π * Complex.I

private theorem exp_chord (p : Vertex → ℂ) (hp : Function.Injective p)
    {i j : Vertex} (h : i ≠ j) : Complex.exp (chord p i j) = p i - p j := by
  unfold chord
  split
  · exact Complex.exp_log (sub_ne_zero.mpr (hp.ne h))
  · rw [Complex.exp_add, Complex.exp_log (sub_ne_zero.mpr (hp.ne h.symm)),
      Complex.exp_pi_mul_I]
    ring

private theorem chord_identity (p : Vertex → ℂ) {i j k l : Vertex}
    (hkl : k < l) (hik : i < k) (hjk : j ≠ k) (hjl : j ≠ l) :
    chord p l j - chord p k j - (chord p l i - chord p k i) -
    (chord p j l - chord p i l - (chord p j k - chord p i k)) =
      ((if k < j ∧ j < l then 1 else 0 : ℤ) : ℂ) * (2 * π * Complex.I) := by
  rcases lt_or_gt_of_ne hjk with h | h
  · have hjl' := h.trans hkl
    simp only [chord, h, h.not_gt, hjl', hjl'.not_gt, hik, hik.not_gt, hik.trans hkl,
      (hik.trans hkl).not_gt, false_and, if_true, if_false, Int.cast_zero]
    ring
  rcases lt_or_gt_of_ne hjl with u | u
  · simp only [chord, h, h.not_gt, u, u.not_gt, hik, hik.not_gt, hik.trans hkl,
      (hik.trans hkl).not_gt, and_self, if_true, if_false, Int.cast_one]
    ring
  · simp only [chord, h, h.not_gt, u, u.not_gt, hik, hik.not_gt, hik.trans hkl,
      (hik.trans hkl).not_gt, and_false, if_true, if_false, Int.cast_zero]
    ring

/-- Disjoint opposite edges give an equation on the integer parts of the
logarithmic increments around the other vertices. -/
private theorem square_constraint (p : Vertex → ℂ) (e : Vertex → Vertex → ℝ → ℂ)
    (n : Vertex → Vertex → Vertex → ℤ)
    (c : ∀ i j, Continuous (e i j))
    (a : ∀ i j, e i j 0 = p i) (b : ∀ i j, e i j 1 = p j)
    (d : ∀ i j k l, i ≠ k → i ≠ l → j ≠ k → j ≠ l → ∀ s t, e i j s ≠ e k l t)
    (hn : ∀ i j k, i ≠ k → j ≠ k → windingInc (e i j) (p k) =
      chord p j k - chord p i k + n i j k * (2 * π * Complex.I))
    (i j k l : Vertex) (hkl : k < l) (hik : i < k)
    (hjk : j ≠ k) (hjl : j ≠ l) :
    n i j l - n i j k - n k l j + n k l i = if k < j ∧ j < l then 1 else 0 := by
  have hil := (hik.trans hkl).ne
  have he := windingInc_square _ _ (c i j) (c k l) (d i j k l hik.ne hil hjk hjl)
  rw [b, a, b, a, hn i j l hil hjl, hn i j k hik.ne hjk,
    hn k l j hjk.symm hjl.symm, hn k l i hik.ne.symm hil.symm] at he
  have ht : (2 * π * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_pos.ne')) Complex.I_ne_zero
  apply Int.cast_injective (α := ℂ)
  rw [Int.cast_add, Int.cast_sub, Int.cast_sub]
  apply mul_right_cancel₀ ht
  linear_combination he + chord_identity p hkl hik hjk hjl

/-- The fifteen pairs of disjoint edges cannot all satisfy the square constraint. -/
private theorem parity_obstruction (n : Vertex → Vertex → Vertex → ℤ)
    (h : ∀ i j k l : Vertex, k < l → i < k → j ≠ k → j ≠ l →
      n i j l - n i j k - n k l j + n k l i = if k < j ∧ j < l then 1 else 0) :
    False := by
  have step (i j k l : Vertex) (hkl : k < l := by decide) (hik : i < k := by decide)
      (hjk : j ≠ k := by decide) (hjl : j ≠ l := by decide) :=
    h i j k l hkl hik hjk hjl
  have ho : 2 * (n 2 3 1 + n 3 4 1 - n 1 3 2 - n 3 4 2 + n 1 3 4 - n 2 3 4) = 1 := by
    linear_combination (norm := (ring_nf; decide))
      - step 0 1 2 3 + step 0 1 2 4 - step 0 1 3 4 +
        step 0 2 1 3 - step 0 2 1 4 + step 0 2 3 4 -
        step 0 3 1 2 + step 0 3 1 4 - step 0 3 2 4 +
        step 0 4 1 2 - step 0 4 1 3 + step 0 4 2 3 +
        step 1 2 3 4 + step 1 3 2 4 + step 1 4 2 3
  omega

/-- Any drawing of the complete graph on five vertices in the plane has two
independent edges meeting, even when individual edges need not be simple. -/
private theorem noDrawing (p : Vertex → ℂ) (e : Vertex → Vertex → ℝ → ℂ)
    (hp : Function.Injective p) (c : ∀ i j, Continuous (e i j))
    (a : ∀ i j, e i j 0 = p i) (b : ∀ i j, e i j 1 = p j)
    (d : ∀ i j k l, i ≠ k → i ≠ l → j ≠ k → j ≠ l → ∀ s t, e i j s ≠ e k l t) :
    False := by
  have hi (i j k : Vertex) : ∃ n : ℤ, i ≠ k → j ≠ k →
      windingInc (e i j) (p k) = chord p j k - chord p i k + n * (2 * π * Complex.I) := by
    by_cases h : i ≠ k ∧ j ≠ k
    · have hn (s : ℝ) : e i j s ≠ p k := by
        simpa only [a] using d i j k k h.1 h.1 h.2 h.2 s 0
      obtain ⟨n, hn⟩ := windingInc_shift _ (c i j) (p k) (chord p i k) (chord p j k) hn
        (by rw [a, exp_chord p hp h.1]) (by rw [b, exp_chord p hp h.2])
      exact ⟨n, fun _ _ => hn⟩
    · exact ⟨0, fun x y => (h ⟨x,y⟩).elim⟩
  choose n hn using hi
  exact parity_obstruction n (square_constraint p e n c a b d hn)

/-- A code specifies countably many closed intervals. Use the discrete topology
on the possible specifications, even when their endpoints are very close. -/
private structure Band where
  lo : ℚ
  hi : ℚ
  deriving Countable

private instance : TopologicalSpace Band := ⊥
private instance : DiscreteTopology Band := ⟨rfl⟩

private abbrev Code := ℕ → Band

private def Fits (s : Code) (y : ℝ) : Prop :=
  ∀ n, ((s n).lo : ℝ) ≤ y ∧ y ≤ ((s n).hi : ℝ)

private def Narrow (s : Code) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n, ((s n).hi : ℝ) - (s n).lo < ε

private def Stops (s : Code) : Prop :=
  ∃ N, ∀ n ≥ N, s n = s N

private def Allowed (s : Code) (y : ℝ) : Prop :=
  Fits s y ∧ (Narrow s ∨ (Stops s ∧ ∃ r : ℚ, y = r))

private abbrev Bridge := {x : Code × ℝ // Allowed x.1 x.2}
private def rootCode : Code := fun _ => ⟨0, 1⟩
private def startPt : Bridge :=
  ⟨(rootCode, 0), fun n => by simp [rootCode], Or.inr ⟨⟨0, fun _ _ => rfl⟩, 0, by simp⟩⟩
private def endPt : Bridge :=
  ⟨(rootCode, 1), fun n => by simp [rootCode], Or.inr ⟨⟨0, fun _ _ => rfl⟩, 1, by simp⟩⟩

private theorem band_open (n : ℕ) (A : Set Band) : IsOpen {s : Code | s n ∈ A} := by
  have he : Continuous (fun s : Code => s n) := continuous_apply n
  exact (isOpen_discrete A).preimage he

private theorem code_basis {s : Code} {G : Set Code} (hG : IsOpen G) (hs : s ∈ G) :
    ∃ V : Set Code, IsClopen V ∧ s ∈ V ∧ V ⊆ G ∧
      ∃ N : ℕ, ∀ t : Code, (∀ n < N, t n = s n) → t ∈ V := by
  obtain ⟨F, u, hu, hsub⟩ := isOpen_pi_iff.mp hG s hs
  let V := ⋂ i ∈ F, (fun t : Code => t i) ⁻¹' u i
  have hm (t : Code) : t ∈ V ↔ ∀ i ∈ F, t i ∈ u i := by
    simp only [V, mem_iInter, mem_preimage]
  obtain ⟨N, hN⟩ := F.exists_nat_subset_range
  refine ⟨V, isClopen_biInter_finset fun i _ =>
    (isClopen_discrete (u i)).preimage (continuous_apply i),
    (hm s).mpr fun i hi => (hu i hi).2, fun t ht => hsub ((hm t).mp ht), N, ?_⟩
  intro t ht
  refine (hm t).mpr fun i hi => ?_
  rw [ht i (Finset.mem_range.mp (hN hi))]
  exact (hu i hi).2

private theorem bridge_nbhd {U : Set Bridge} (hU : IsOpen U) {s : Code} {y : ℝ}
    {hy : Allowed s y} (hw : (⟨(s,y), hy⟩ : Bridge) ∈ U) :
    ∃ G : Set Code, IsOpen G ∧ s ∈ G ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ t ∈ G, ∀ z : ℝ, dist z y < ε → ∀ h : Allowed t z, (⟨(t,z),h⟩ : Bridge) ∈ U := by
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨G, V, hG, hs, hV, hyv, hsub⟩ :=
    mem_nhds_prod_iff'.mp (hW.mem_nhds (show (s,y) ∈ W from hw))
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hV y hyv
  exact ⟨G, hG, hs, ε, hε, fun t ht z hz _ => hsub ⟨ht, hb hz⟩⟩

private theorem fits_close {s t : Code} {y z : ℝ} (hy : Fits s y) (hz : Fits t z)
    {ε : ℝ} {n : ℕ} (h : t n = s n) (hn : ((s n).hi : ℝ) - (s n).lo < ε) :
    dist z y < ε := by
  have h' := hz n
  rw [h] at h'
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hy n]

/-- At a narrow code, clopen conditions on the code alone give a local basis. -/
private theorem narrow_basis {U : Set Bridge} (hU : IsOpen U) {w : Bridge} (hw : w ∈ U)
    (h : Narrow w.1.1) :
    ∃ V : Set Code, IsClopen V ∧ w.1.1 ∈ V ∧ rootCode ∉ V ∧
      ∀ u : Bridge, u.1.1 ∈ V → u ∈ U := by
  rcases w with ⟨⟨s,y⟩,hy⟩
  obtain ⟨G, hG, hs, ε, hε, hsub⟩ := bridge_nbhd hU hw
  obtain ⟨n, hn⟩ := h (min ε 1) (by positivity)
  have hroot : s ≠ rootCode := by
    intro he
    have ha : ((s n).hi : ℝ) - (s n).lo < 1 := lt_of_lt_of_le hn (min_le_right _ _)
    simp [he, rootCode] at ha
  have hV : IsOpen (G ∩ {rootCode}ᶜ ∩ {t : Code | t n = s n}) :=
    (hG.inter isOpen_compl_singleton).inter
      (band_open n {s n})
  obtain ⟨V, hc, hv, hvs, -⟩ := code_basis hV (show s ∈ _ from ⟨⟨hs,hroot⟩, rfl⟩)
  refine ⟨V, hc, hv, fun hq => (hvs hq).1.2 rfl, ?_⟩
  rintro ⟨⟨t,z⟩,hz⟩ ht
  exact hsub t (hvs ht).1.1 z (fits_close hy.1 hz.1 (n := n) (hvs ht).2
    (lt_of_lt_of_le hn (min_le_left _ _))) hz

/-- Bisection needs no regularity assumption on the two colors. -/
private theorem small_gap (P : ℚ → Prop) {a b : ℚ} (hle : a ≤ b)
    (hd : ¬ (P a ↔ P b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c d : ℚ, a ≤ c ∧ c ≤ d ∧ d ≤ b ∧ ¬ (P c ↔ P d) ∧ (d : ℝ) - c < ε := by
  have aux (n : ℕ) :
      ∃ c d : ℚ, a ≤ c ∧ c ≤ d ∧ d ≤ b ∧ ¬ (P c ↔ P d) ∧
        (d : ℝ) - c ≤ (1 / 2 : ℝ) ^ n * ((b : ℝ) - a) := by
    induction n with
    | zero => exact ⟨a, b, le_rfl, hle, le_rfl, hd, by simp⟩
    | succ n ih =>
      obtain ⟨c,d,hac,hcd,hdb,hne,hw⟩ := ih
      let m := (c + d) / 2
      have hcm : c ≤ m := by unfold m; linarith
      have hmd : m ≤ d := by unfold m; linarith
      have hm : (m : ℝ) = ((c : ℝ) + d) / 2 := by unfold m; push_cast; rfl
      rw [pow_succ]
      by_cases hh : P c ↔ P m
      · exact ⟨m, d, hac.trans hcm, hmd, hdb, fun q => hne (hh.trans q), by linarith⟩
      · exact ⟨c, m, hac, hcm, hmd.trans hdb, hh, by linarith⟩
  have hab : a < b := lt_of_le_of_ne hle (fun e => hd (e ▸ Iff.rfl))
  have hpos : 0 < (b : ℝ) - a := sub_pos.mpr (by exact_mod_cast hab)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hpos) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨c,d,hac,hcd,hdb,hne,hw⟩ := aux n
  exact ⟨c,d,hac,hcd,hdb,hne,hw.trans_lt ((lt_div_iff₀ hpos).mp hn)⟩

private def Color (U : Set Bridge) (s : Code) (y : ℝ) : Prop :=
  ∃ h : Allowed s y, (⟨(s,y),h⟩ : Bridge) ∈ U

private theorem color_near {U : Set Bridge} (hU : IsClopen U)
    {s : Code} {y : ℝ} (hy : Allowed s y) :
    ∃ G : Set Code, IsOpen G ∧ s ∈ G ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ t ∈ G, ∀ z : ℝ, dist z y < ε → Allowed t z → (Color U t z ↔ Color U s y) := by
  by_cases hw : (⟨(s,y),hy⟩ : Bridge) ∈ U
  · obtain ⟨G, hG, hs, ε, hε, h⟩ := bridge_nbhd hU.isOpen hw
    exact ⟨G, hG, hs, ε, hε, fun t ht z hz ha =>
      ⟨fun _ => ⟨hy, hw⟩, fun _ => ⟨ha, h t ht z hz ha⟩⟩⟩
  · obtain ⟨G, hG, hs, ε, hε, h⟩ := bridge_nbhd hU.compl.isOpen
      (show (⟨(s,y),hy⟩ : Bridge) ∈ Uᶜ from hw)
    exact ⟨G, hG, hs, ε, hε, fun t ht z hz ha =>
      ⟨fun ⟨_,hu⟩ => (h t ht z hz ha hu).elim, fun ⟨_,hu⟩ => (hw hu).elim⟩⟩

private def Cuts (U : Set Bridge) : Set Code :=
  {s | Stops s ∧ ∃ a b : ℚ, a ≤ b ∧ Fits s a ∧ Fits s b ∧
    ¬ (Color U s a ↔ Color U s b)}

private def Thin (ε : ℝ) : Set Code :=
  {s | ∃ n, ((s n).hi : ℝ) - (s n).lo < ε}

private theorem thin_open (ε : ℝ) : IsOpen (Thin ε) := by
  rw [show Thin ε = ⋃ n : ℕ, {s : Code | ((s n).hi : ℝ) - (s n).lo < ε} from
    by ext; simp [Thin]]
  exact isOpen_iUnion fun n => band_open n {b | (b.hi : ℝ) - b.lo < ε}

private theorem fits_between {s : Code} {a b c : ℚ} (ha : Fits s a) (hb : Fits s b)
    (hac : a ≤ c) (hcb : c ≤ b) : Fits s c :=
  fun n => ⟨(ha n).1.trans (by exact_mod_cast hac), le_trans (by exact_mod_cast hcb) (hb n).2⟩

/-- A cut between two rational heights can be reproduced in any given cylinder,
with all further intervals arbitrarily short. -/
private theorem cut_thin {U : Set Bridge} (hU : IsClopen U) {G : Set Code}
    (hG : IsOpen G) {s : Code} (hs : s ∈ G) (hc : s ∈ Cuts U) {ε : ℝ} (hε : 0 < ε) :
    ∃ t ∈ G, t ∈ Cuts U ∧ t ∈ Thin ε := by
  obtain ⟨hs', a, b, hab, ha, hb, hd⟩ := hc
  obtain ⟨c, d, hac, hcd, hdb, hdiff, hw⟩ :=
    small_gap (fun q : ℚ => Color U s q) hab hd hε
  have hsc : Allowed s c :=
    ⟨fits_between ha hb hac (hcd.trans hdb), Or.inr ⟨hs', c, rfl⟩⟩
  have hsd : Allowed s d :=
    ⟨fits_between ha hb (hac.trans hcd) hdb, Or.inr ⟨hs', d, rfl⟩⟩
  obtain ⟨A, hA, hsa, δ, hδ, hcolorA⟩ := color_near hU hsc
  obtain ⟨B, hB, hsb, η, hη, hcolorB⟩ := color_near hU hsd
  obtain ⟨V, -, -, hv, N, hN⟩ :=
    code_basis (hG.inter (hA.inter hB)) (show s ∈ _ from ⟨hs,hsa,hsb⟩)
  let t : Code := fun n => if n < N then s n else ⟨c,d⟩
  have ht : t ∈ G ∩ (A ∩ B) := hv (hN t fun n hn => if_pos hn)
  have ht' : Stops t := ⟨N, fun n hn => by simp [t, not_lt.mpr hn]⟩
  have htcd : (c : ℝ) ≤ d := by exact_mod_cast hcd
  have htc : Allowed t c := by
    refine ⟨fun n => ?_, Or.inr ⟨ht', c, rfl⟩⟩
    by_cases hn : n < N
    · simpa only [t, if_pos hn] using hsc.1 n
    · simp only [t, if_neg hn]
      exact ⟨le_rfl, htcd⟩
  have htd : Allowed t d := by
    refine ⟨fun n => ?_, Or.inr ⟨ht', d, rfl⟩⟩
    by_cases hn : n < N
    · simpa only [t, if_pos hn] using hsd.1 n
    · simp only [t, if_neg hn]
      exact ⟨htcd, le_rfl⟩
  have ec := hcolorA t ht.2.1 c (by simpa using hδ) htc
  have ed := hcolorB t ht.2.2 d (by simpa using hη) htd
  refine ⟨t, ht.1, ⟨ht', c, d, hcd, htc.1, htd.1,
    fun h => hdiff (ec.symm.trans (h.trans ed))⟩, N, ?_⟩
  simpa only [t, if_neg (lt_irrefl N)] using hw

private theorem narrow_in_closure {U : Set Bridge} (hU : IsClopen U)
    (hne : (Cuts U).Nonempty) : ∃ s ∈ closure (Cuts U), Narrow s := by
  let K := closure (Cuts U)
  have : IsCompletelyMetrizableSpace K := isClosed_closure.isCompletelyMetrizableSpace
  have : Nonempty K := (hne.mono subset_closure).to_subtype
  let V (n : ℕ) : Set K := Subtype.val ⁻¹' Thin (1 / (n + 1 : ℝ))
  have ho (n : ℕ) : IsOpen (V n) := (thin_open _).preimage continuous_subtype_val
  have hd (n : ℕ) : Dense (V n) := by
    rw [dense_iff_inter_open]
    intro W hW hneW
    obtain ⟨G, hG, rfl⟩ := isOpen_induced_iff.mp hW
    obtain ⟨⟨s, hs⟩, hsG⟩ := hneW
    obtain ⟨u, hu, hu'⟩ := mem_closure_iff.mp hs G hG hsG
    obtain ⟨t, ht, ht', hw⟩ := cut_thin hU hG hu hu' (show 0 < 1 / (n + 1 : ℝ) by positivity)
    exact ⟨⟨t, subset_closure ht'⟩, ht, hw⟩
  obtain ⟨s, hs⟩ := (dense_iInter_of_isOpen ho hd).nonempty
  refine ⟨s.1, s.2, fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨k, hk⟩ := mem_iInter.mp hs n
  exact ⟨k, hk.trans hn⟩

private theorem fit_of_closure {U : Set Bridge} {s : Code} (hs : s ∈ closure (Cuts U)) :
    ∃ y : ℝ, Fits s y := by
  let L (n : ℕ) := ((s n).lo : ℝ)
  let H (n : ℕ) := ((s n).hi : ℝ)
  have h (i j : ℕ) : L i ≤ H j := by
    obtain ⟨t, ⟨hi,hj⟩, -, a, -, -, ha, -⟩ := mem_closure_iff.mp hs _
      ((band_open i {s i}).inter (band_open j {s j})) ⟨rfl,rfl⟩
    change t i = s i at hi
    change t j = s j at hj
    have ht := (ha i).1.trans (ha j).2
    rw [hi, hj] at ht
    exact ht
  obtain ⟨y, hl, hh⟩ := exists_between_of_forall_le (range_nonempty L) (range_nonempty H)
    (by rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩; exact h i j)
  exact ⟨y, fun n => ⟨hl (mem_range_self n), hh (mem_range_self n)⟩⟩

/-- No clopen set separates the two marked points of the bridge. Otherwise,
Baire's theorem gives a narrow code in the closure of the cut codes, but at its
unique height a neighborhood has constant color. -/
private theorem bridge_inseparable {U : Set Bridge} (hU : IsClopen U) (h0 : startPt ∈ U) :
    endPt ∈ U := by
  by_contra h1
  have hroot : rootCode ∈ Cuts U := by
    refine ⟨⟨0, fun _ _ => rfl⟩, 0, 1, zero_le_one, fun _ => by simp [rootCode],
      fun _ => by simp [rootCode], ?_⟩
    rw [Rat.cast_zero, Rat.cast_one]
    rintro h
    exact h1 (h.mp ⟨startPt.2, h0⟩).choose_spec
  obtain ⟨s, hs, hn⟩ := narrow_in_closure hU ⟨rootCode,hroot⟩
  obtain ⟨y, hy⟩ := fit_of_closure hs
  obtain ⟨G,hG,hg,ε,hε,hcolor⟩ := color_near hU (s := s) (y := y) ⟨hy,Or.inl hn⟩
  obtain ⟨n,hwidth⟩ := hn ε hε
  obtain ⟨t, ⟨ht, he⟩, hstop, a, b, -, ha, hb, hd⟩ :=
    mem_closure_iff.mp hs _ (hG.inter (band_open n {s n})) ⟨hg,rfl⟩
  have same (c : ℚ) (hc : Fits t c) : Color U t c ↔ Color U s y :=
    hcolor t ht c (fits_close hy hc he hwidth) ⟨hc, Or.inr ⟨hstop,c,rfl⟩⟩
  exact hd ((same a ha).trans (same b hb).symm)

/-- Only countably many points of the bridge can have a non-narrow code. -/
private theorem bridge_countable :
    {w : Bridge | ¬ Narrow w.1.1}.Countable := by
  let encode : (Σ N : ℕ, (Fin (N+1) → Band) × ℚ) → Code × ℝ := fun u =>
    (fun n => u.2.1 ⟨min n u.1, Nat.lt_succ_of_le (min_le_right _ _)⟩, u.2.2)
  refine ((Set.countable_range encode).preimage (show Function.Injective (Subtype.val : Bridge → Code × ℝ) from Subtype.val_injective)).mono ?_
  rintro ⟨⟨s,y⟩, hfit, hv⟩ hn
  obtain ⟨⟨N, hN⟩, q, rfl⟩ := hv.resolve_left hn
  refine ⟨⟨N,fun i => s i.val,q⟩, Prod.ext ?_ rfl⟩
  funext n
  change s (min n N) = s n
  rcases le_total n N with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    exact (hN n h).symm

/-- Tag each copy of the bridge by its ordered edge. The common root code
leaves the five vertices identified as prescribed by the coordinates. -/
private abbrev Ambient := ((Vertex × Vertex) → Code) × (Vertex → ℝ)

private def label (i j : Vertex) (w : Bridge) : Ambient :=
  (fun e => if e = (i,j) then w.1.1 else rootCode,
   fun k => (if k = i then 1 - w.1.2 else 0) + (if k = j then w.1.2 else 0))

private abbrev Web := {x : Ambient // ∃ i j w, label i j w = x}

private def edge (i j : Vertex) (w : Bridge) : Web :=
  ⟨label i j w, i,j,w,rfl⟩

private def node (i : Vertex) : Web := edge i i startPt

private theorem web_cases (x : Web) : ∃ i j w, x = edge i j w := by
  obtain ⟨i,j,w,h⟩ := x.2
  exact ⟨i,j,w,Subtype.ext h.symm⟩

private theorem edge_continuous (i j : Vertex) : Continuous (edge i j) := by
  have hc : Continuous (label i j) := by
    unfold label
    refine Continuous.prodMk (continuous_pi fun e => ?_) (continuous_pi fun k => ?_)
    · by_cases he : e = (i,j) <;> simp only [he, if_true, if_false] <;> fun_prop
    · apply Continuous.add
      · by_cases hi : k = i <;> simp only [hi, if_true, if_false] <;> fun_prop
      · by_cases hj : k = j <;> simp only [hj, if_true, if_false] <;> fun_prop
  exact hc.subtype_mk _

private theorem edge_start (i j : Vertex) : edge i j startPt = node i := by
  apply Subtype.ext
  apply Prod.ext <;> funext k <;> simp [node, edge, label, startPt]

private theorem edge_end (i j : Vertex) : edge i j endPt = node j := by
  apply Subtype.ext
  apply Prod.ext <;> funext k <;> simp [node, edge, label, startPt, endPt]

private theorem node_inj : Function.Injective node := by
  intro i j he
  by_contra h
  have hk := congrArg (fun x : Web => x.1.2 i) he
  simp [node, edge, label, startPt, h] at hk

private theorem edge_good (i j : Vertex) (w : Bridge) (hn : Narrow w.1.1) :
    ZeroDimensionalAt (edge i j w) := by
  intro U hU hw
  obtain ⟨V, hV, hv, hr, hsub⟩ :=
    narrow_basis (hU.preimage (edge_continuous i j)) (show w ∈ edge i j ⁻¹' U from hw) hn
  let f (x : Web) := x.1.1 (i,j)
  have cf : Continuous f := by unfold f; fun_prop
  refine ⟨f ⁻¹' V, hV.preimage cf, ?_, ?_⟩
  · change (if (i,j) = (i,j) then w.1.1 else rootCode) ∈ V
    rw [if_pos rfl]
    exact hv
  · intro x hx
    obtain ⟨k,l,u,rfl⟩ := web_cases x
    change (if (i,j) = (k,l) then u.1.1 else rootCode) ∈ V at hx
    split at hx
    · next he =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        exact hsub u hx
    · exact (hr hx).elim

private theorem web_countable : {x : Web | ¬ ZeroDimensionalAt x}.Countable := by
  have hc : (⋃ i : Vertex, ⋃ j : Vertex,
      edge i j '' {w : Bridge | ¬ Narrow w.1.1}).Countable :=
    countable_iUnion fun i => countable_iUnion fun j => bridge_countable.image _
  refine hc.mono ?_
  intro x hx
  obtain ⟨i,j,w,rfl⟩ := web_cases x
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,w,fun hn => hx (edge_good i j w hn),rfl⟩⟩

private theorem web_nonzero : ¬ HasClopenBasis Web := by
  intro h
  have hne : node 0 ≠ node 1 := node_inj.ne (by decide)
  obtain ⟨V,hV,hv,hs⟩ := h.exists_subset_of_mem_open
    (show node 0 ∈ ({node 1}ᶜ : Set Web) from hne) isOpen_compl_singleton
  have hu : IsClopen V := hV
  have hw : endPt ∈ edge 0 1 ⁻¹' V :=
    bridge_inseparable (hu.preimage (edge_continuous 0 1)) (by
      rw [mem_preimage, edge_start]; exact hv)
  rw [mem_preimage, edge_end] at hw
  exact hs hw rfl

/-- To find a basis with zero-dimensional boundaries, avoid the countably many
exceptional radii. -/
private theorem weak_of_countable_kernel (X : Type) [TopologicalSpace X] [MetrizableSpace X]
    (hc : {x : X | ¬ ZeroDimensionalAt x}.Countable) (hne : ¬ HasClopenBasis X) :
    WeaklyOneDimensional X := by
  let := metrizableSpaceMetric X
  have : Countable {x : X // ¬ ZeroDimensionalAt x} := hc
  refine ⟨isTopologicalBasis_of_isOpen_of_nhds (fun _ h => h.1) ?_, hne, countable_hasClopenBasis⟩
  intro x U hx hU
  obtain ⟨ε,hε,hb⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨r,hr,hr'⟩ := ((hc.image (fun y => dist y x)).dense_compl ℝ).exists_mem_open
    (isOpen_Ioo : IsOpen (Ioo (0 : ℝ) ε)) ⟨ε/2, by constructor <;> linarith⟩
  refine ⟨Metric.ball x r, ⟨Metric.isOpen_ball, hasClopenBasis_iff.mpr ?_⟩,
    Metric.mem_ball_self hr'.1, (Metric.ball_subset_ball hr'.2.le).trans hb⟩
  intro p V hV hp
  have hz : ZeroDimensionalAt p.val := by
    by_contra hn
    exact hr ⟨p.val, hn, Metric.mem_sphere.mp (Metric.frontier_ball_subset_sphere p.2)⟩
  obtain ⟨W,hW,rfl⟩ := isOpen_induced_iff.mp hV
  obtain ⟨Z,hZ,hpZ,hsub⟩ := hz W hW hp
  exact ⟨Subtype.val ⁻¹' Z, hZ.preimage continuous_subtype_val, hpZ, fun _ h => hsub h⟩

private theorem web_inclusion : Topology.IsEmbedding (Subtype.val : Web → Ambient) :=
  ⟨⟨rfl⟩,Subtype.val_injective⟩

private instance : MetrizableSpace Web := web_inclusion.metrizableSpace
private instance : SecondCountableTopology Web := web_inclusion.secondCountableTopology

private theorem web_weak : WeaklyOneDimensional Web :=
  weak_of_countable_kernel Web web_countable web_nonzero

/-- Each edge lies in a closed set determined by its two coordinates. -/
private def face (i j : Vertex) : Set Web :=
  {x | ∀ k, k ≠ i → k ≠ j → x.1.2 k = 0}

private theorem face_closed (i j : Vertex) : IsClosed (face i j) := by
  simp only [face, ofPred_forall]
  exact isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq (show Continuous (fun x : Web => x.1.2 k) from by fun_prop) continuous_const

private theorem edge_face (i j : Vertex) (w : Bridge) : edge i j w ∈ face i j := by
  intro k hk hk'
  simp [edge, label, hk, hk']

private theorem face_disjoint (i j k l : Vertex)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    Disjoint (face i j) (face k l) := by
  rw [Set.disjoint_left]
  intro x hx hy
  have h0 (v : Vertex) : x.1.2 v = 0 := by
    by_cases h : v = i
    · exact h ▸ hy i hik hil
    by_cases h' : v = j
    · exact h' ▸ hy j hjk hjl
    exact hx v h h'
  obtain ⟨a,b,w,rfl⟩ := web_cases x
  have ha := h0 a
  have hb := h0 b
  by_cases h : a = b
  · simp [edge, label, h] at ha
  · simp [edge, label, h, Ne.symm h] at ha hb
    linarith

/-- In any open neighborhood in the plane of the continuous image of a bridge,
its two marked points can be joined by a path. -/
private theorem path_of_bridge {g : Bridge → ℂ} (cg : Continuous g) {O : Set ℂ}
    (ho : IsOpen O) (hg : ∀ w, g w ∈ O) :
    ∃ p : ℝ → ℂ, Continuous p ∧ p 0 = g startPt ∧ p 1 = g endPt ∧ ∀ t, p t ∈ O := by
  let V := g ⁻¹' pathComponentIn O (g startPt)
  have hv : IsClopen V := by
    refine ⟨isOpen_compl_iff.mp ?_, (ho.pathComponentIn _).preimage cg⟩
    rw [isOpen_iff_forall_mem_open]
    intro w hw
    refine ⟨g ⁻¹' pathComponentIn O (g w), ?_, (ho.pathComponentIn _).preimage cg,
      JoinedIn.refl (hg w)⟩
    intro z hz hz'
    exact hw (JoinedIn.trans hz' (JoinedIn.symm hz))
  have hj : JoinedIn O (g startPt) (g endPt) :=
    bridge_inseparable hv (JoinedIn.refl (hg startPt))
  obtain ⟨p,hp⟩ := hj
  exact ⟨p.extend, p.continuous_extend, p.extend_zero, p.extend_one,
    fun t => hp (Set.projIcc 0 1 zero_le_one t)⟩

/-- Strict comparisons of distances give open neighborhoods of the edge
images. Neighborhoods belonging to independent edges are disjoint, even if
the closures of those images meet outside the embedded space. -/
private theorem no_web_embedding (f : Web → ℂ) (hf : Topology.IsEmbedding f) : False := by
  let D (i j : Vertex) (z : ℂ) := Metric.infDist z (f '' face i j)
  let O (i j : Vertex) : Set ℂ :=
    ⋂ k : Vertex, ⋂ l : Vertex, ⋂ (_ : i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l),
      {z | D i j z < D k l z}
  have ho (i j : Vertex) : IsOpen (O i j) := by
    exact isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun l =>
      isOpen_iInter_of_finite fun _ => isOpen_lt (Metric.continuous_infDist_pt _)
        (Metric.continuous_infDist_pt _)
  have hm (i j : Vertex) (w : Bridge) : f (edge i j w) ∈ O i j := by
    refine mem_iInter.mpr fun k => mem_iInter.mpr fun l => mem_iInter.mpr ?_
    rintro ⟨hik,hil,hjk,hjl⟩
    have hne : (f '' face k l).Nonempty :=
      ⟨_,edge k l startPt,edge_face k l startPt,rfl⟩
    have hnot : f (edge i j w) ∉ closure (f '' face k l) := by
      intro h
      have h' : edge i j w ∈ f ⁻¹' closure (f '' face k l) := h
      rw [← hf.closure_eq_preimage_closure_image, (face_closed k l).closure_eq] at h'
      exact Set.disjoint_left.mp (face_disjoint i j k l hik hil hjk hjl) (edge_face i j w) h'
    have hzero : D i j (f (edge i j w)) = 0 :=
      Metric.infDist_zero_of_mem ⟨_,edge_face i j w,rfl⟩
    exact hzero.trans_lt ((Metric.infDist_pos_iff_notMem_closure hne).mp hnot)
  have paths (i j : Vertex) :=
    path_of_bridge (hf.continuous.comp (edge_continuous i j)) (ho i j) (hm i j)
  choose e hc ha hb he using paths
  refine noDrawing (f ∘ node) e (hf.injective.comp node_inj) hc ?_ ?_ ?_
  · intro i j
    simpa only [Function.comp_apply, edge_start] using ha i j
  · intro i j
    simpa only [Function.comp_apply, edge_end] using hb i j
  · intro i j k l hik hil hjk hjl s t heq
    have h1 : D i j (e i j s) < D k l (e i j s) :=
      mem_iInter.mp (mem_iInter.mp (mem_iInter.mp (he i j s) k) l) ⟨hik,hil,hjk,hjl⟩
    have h2 : D k l (e k l t) < D i j (e k l t) :=
      mem_iInter.mp (mem_iInter.mp (mem_iInter.mp (he k l t) i) j)
        ⟨hik.symm,hjk.symm,hil.symm,hjl.symm⟩
    rw [heq] at h1
    exact lt_asymm h1 h2

theorem web_nonplanar : ¬ ∃ f : Web → ℝ × ℝ, Topology.IsEmbedding f := by
  rintro ⟨f,hf⟩
  exact no_web_embedding _ (Complex.equivRealProdCLM.symm.toHomeomorph.isEmbedding.comp hf)

/-- In particular, any universal space for this class is nonplanar. -/
theorem universal_nonplanar (E : Type) [TopologicalSpace E] (hU : IsUniversalW1 E) :
    ¬ ∃ f : E → ℝ × ℝ, Topology.IsEmbedding f := by
  rintro ⟨g,hg⟩
  obtain ⟨f,hf⟩ := hU Web web_weak
  exact web_nonplanar ⟨g ∘ f, hg.comp hf⟩

end OMA.P_mo_446994

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446994.main) := by
  intro h
  exact OMA.P_mo_446994.web_nonplanar (h _ OMA.P_mo_446994.web_weak)
