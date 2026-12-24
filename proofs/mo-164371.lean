import OMAStatements.S_mo_164371

open OMA.S_mo_164371
open Set Filter Topology
open scoped Classical

namespace RCProof

lemma natPower (J : Type) : RealcompactSpace (J → ℕ) := by
  exact ⟨J, _, IsClosedEmbedding.piMap (fun _ : J => Nat.isClosedEmbedding_coe_real)⟩

lemma closedSub {X : Type} [TopologicalSpace X] (h : RealcompactSpace X)
    {s : Set X} (hs : IsClosed s) : RealcompactSpace s := by
  obtain ⟨J, e, he⟩ := h
  exact ⟨J, _, he.comp hs.isClosedEmbedding_subtypeVal⟩

variable {I : Type} {U : Ultrafilter I}

lemma simultaneous (hc : CountablyCompleteUF U) {A : Type} [Countable A]
    (p : I → A → Prop) (hp : ∀ a, ∀ᶠ i in (U : Filter I), p i a) :
    ∀ᶠ i in (U : Filter I), ∀ a, p i a := by
  obtain ⟨c, hinj⟩ := Countable.exists_injective_nat A
  by_contra hn
  have bad : ∀ᶠ i in (U : Filter I), ∃ a, ¬ p i a := by
    simpa only [not_forall] using
      (Ultrafilter.eventually_not.mpr hn)
  let f (i : I) := if h : ∃ a, ¬ p i a then c h.choose else 0
  obtain ⟨n, h⟩ := hc f
  obtain ⟨j, hj, hj'⟩ := (bad.and h).exists
  simp only [f, dif_pos hj] at hj'
  obtain ⟨i, ⟨hi, hi'⟩, ha⟩ := ((bad.and h).and (hp hj.choose)).exists
  simp only [f, dif_pos hi] at hi'
  exact hi.choose_spec ((hinj (hi'.trans hj'.symm)).symm ▸ ha)

lemma realConstant (hc : CountablyCompleteUF U) (f : I → ℝ) :
    ∃ r, ∀ᶠ i in (U : Filter I), f i = r := by
  have h (q : ℚ) : ∀ᶠ i in (U : Filter I),
      (f i < q ↔ ∀ᶠ j in (U : Filter I), f j < q) := by
    by_cases hq : ∀ᶠ j in (U : Filter I), f j < q
    · exact hq.mono fun _ hi => iff_of_true hi hq
    · exact (Ultrafilter.eventually_not.mpr hq).mono fun _ hi => iff_of_false hi hq
  have hh := simultaneous hc _ h
  obtain ⟨j, hj⟩ := hh.exists
  refine ⟨f j, hh.mono fun i hi => ?_⟩
  rcases lt_trichotomy (f i) (f j) with hl | he | hg
  · obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn hl
    exact (not_lt_of_ge h₂.le ((hj q).mpr ((hi q).mp h₁))).elim
  · exact he
  · obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn hg
    exact (not_lt_of_ge h₂.le ((hi q).mpr ((hj q).mp h₁))).elim

lemma hasLimit (hc : CountablyCompleteUF U) {E : Type} [TopologicalSpace E]
    (hE : RealcompactSpace E) (a : I → E) :
    ∃ e, Tendsto a (U : Filter I) (𝓝 e) := by
  obtain ⟨J, b, hb⟩ := hE
  choose y hy using fun j : J => realConstant hc (fun i => b (a i) j)
  have ht : Tendsto (b ∘ a) (U : Filter I) (𝓝 y) :=
    tendsto_pi_nhds.mpr fun j => tendsto_const_nhds.congr' (EventuallyEq.symm (hy j))
  have hm : y ∈ range b := hb.isClosed_range.mem_of_tendsto ht
    (Eventually.of_forall fun i => ⟨a i, rfl⟩)
  obtain ⟨e, rfl⟩ := hm
  exact ⟨e, hb.tendsto_nhds_iff.mpr ht⟩

/-- Every countable family of indices has an upper bound, given by union. -/
abbrev Idx (I : Type) := {s : Set I // s.Countable}
abbrev Base (I : Type) := {x : Idx I → ℕ // Monotone x}

lemma baseReal (I : Type) : RealcompactSpace (Base I) :=
  closedSub (natPower _) (s := {x : Idx I → ℕ | Monotone x}) isClosed_monotone

lemma bounded (x : Base I) : ∃ n : ℕ, ∀ s, x.val s ≤ n := by
  by_contra! h
  choose s hs using h
  let t : Idx I := ⟨⋃ n, (s n).val, countable_iUnion fun n => (s n).property⟩
  have hle (n : ℕ) : s n ≤ t := subset_iUnion (fun m => (s m).val) n
  exact (hs (x.val t)).not_ge (x.property (hle _))

/-- The extra coordinate records a bound on all the others. -/
def bounds (I : Type) : Set (Option (Idx I) → ℕ) :=
  {y | Monotone (fun s : Idx I => y (some s)) ∧ ∀ s, y (some s) ≤ y none}

lemma boundsClosed (I : Type) : IsClosed (bounds I) := by
  apply IsClosed.inter
  · exact isClosed_monotone.preimage
      (show Continuous (fun y : Option (Idx I) → ℕ => fun s => y (some s)) from
        continuous_pi fun s => continuous_apply _)
  · change IsClosed {y : Option (Idx I) → ℕ | ∀ s, y (some s) ≤ y none}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun s => isClosed_le (continuous_apply _) (continuous_apply _)

lemma height {E : Type} [TopologicalSpace E] (p : E → Base I)
    (lift : ∀ (P : Type) [TopologicalSpace P], RealcompactSpace P →
      ∀ f : P → Base I, Continuous f → Function.Surjective f →
        ∃ g : E → P, Continuous g ∧ f ∘ g = p) :
    ∃ d : E → ℕ, Continuous d ∧ ∀ e s, (p e).val s ≤ d e := by
  let f : bounds I → Base I := fun y => ⟨fun s => y.val (some s), y.property.1⟩
  have cf : Continuous f :=
    (continuous_pi fun s => (continuous_apply (some s)).comp
      (continuous_subtype_val (p := fun y => y ∈ bounds I))).subtype_mk _
  have sf : Function.Surjective f := by
    intro x
    obtain ⟨n, hn⟩ := bounded x
    exact ⟨⟨fun o => o.elim n x.val, x.property, hn⟩, rfl⟩
  obtain ⟨g, cg, hg⟩ := lift _ (closedSub (natPower _) (boundsClosed I)) f cf sf
  refine ⟨fun e => (g e).val none, (continuous_apply none).comp
    (continuous_subtype_val.comp cg), fun e s => ?_⟩
  rw [← hg]
  exact (g e).property.2 s

noncomputable def bump (x : Base I) (n : ℕ) (i : I) : Base I :=
  ⟨fun s => if i ∈ s.val then max n (x.val s) else x.val s, by
    intro s t h
    dsimp
    split_ifs with hs ht
    · exact max_le_max le_rfl (x.property h)
    · exact (ht (h hs)).elim
    · exact (x.property h).trans (le_max_right _ _)
    · exact x.property h⟩

lemma bumpLimit (hc : CountablyCompleteUF U)
    (hf : ¬∃ a, ∀ᶠ i in (U : Filter I), i = a) (x : Base I) (n : ℕ) :
    Tendsto (bump x n) (U : Filter I) (𝓝 x) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro s
  have : Countable s.val := s.property
  have h := simultaneous hc (fun i (j : s.val) => i ≠ j.val)
    (fun j => Ultrafilter.eventually_not.mpr fun he => hf ⟨j.val, he⟩)
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with i hi
  have hn : i ∉ s.val := fun hm => hi ⟨i, hm⟩ rfl
  simp [bump, hn]
/-- If all countably complete ultrafilters are principal, the evaluation
image of any set in a power of the discrete naturals is closed and discrete. -/
lemma discreteCover (h : AllPrincipal) (X : Type) [TopologicalSpace X] :
    HasRealcompactCover X := by
  classical
  let ev : X → (X → ℕ) → ℕ := fun x f => f x
  have hclosed : IsClosed (range ev) := by
    apply isClosed_of_closure_subset
    intro y hy
    have : NeBot (comap ev (𝓝 y)) :=
      comap_neBot_iff_frequently.mpr (mem_closure_iff_frequently.mp hy)
    let U := Ultrafilter.of (comap ev (𝓝 y))
    have ht : Tendsto ev (U : Filter X) (𝓝 y) :=
      map_le_iff_le_comap.mpr (Ultrafilter.of_le _)
    have hc : CountablyCompleteUF U := by
      intro f
      refine ⟨y f, ?_⟩
      have hf := tendsto_pi_nhds.mp ht f
      rw [nhds_discrete, tendsto_pure] at hf
      exact hf
    obtain ⟨a, ha⟩ := h X U hc
    refine ⟨a, tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds ht ?_⟩
    exact ha.mono fun x hx => congrArg ev hx.symm
  have hi : Function.Injective ev := by
    intro x y he
    by_contra hxy
    have he' := congrFun he (fun t => if t = y then 1 else 0)
    simp [ev, hxy] at he'
  let e := Equiv.ofInjective ev hi
  have : DiscreteTopology (range ev) := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro z
    obtain ⟨x, rfl⟩ := e.surjective z
    let f : X → ℕ := fun t => if t = x then 1 else 0
    have heq : ({e x} : Set (range ev)) =
        (fun t : range ev => t.val f) ⁻¹' ({1} : Set ℕ) := by
      ext t
      obtain ⟨y, rfl⟩ := e.surjective t
      change e y = e x ↔ f y = 1
      simp [f, e.injective.eq_iff]
    rw [heq]
    exact (isOpen_discrete _).preimage ((continuous_apply f).comp continuous_subtype_val)
  refine ⟨range ev, inferInstance, closedSub (natPower (X → ℕ)) hclosed,
    e.symm, continuous_of_discreteTopology, e.symm.surjective, ?_, ?_⟩
  · intro P _ _ f _ hf
    obtain ⟨s, hs⟩ := hf.hasRightInverse
    exact ⟨s ∘ e.symm, continuous_of_discreteTopology, funext fun t => hs (e.symm t)⟩
  · intro g _ hg
    have hgid : g = id := funext fun t => e.symm.injective (congrFun hg t)
    rw [hgid]
    exact IsHomeomorph.id

/-- The closed part above any threshold still maps onto the whole base. -/
lemma highFiber (hc : CountablyCompleteUF U)
    (hf : ¬∃ a, ∀ᶠ i in (U : Filter I), i = a)
    {E : Type} [TopologicalSpace E] (hE : RealcompactSpace E)
    {p : E → Base I} (cp : Continuous p) (sp : Function.Surjective p)
    {d : E → ℕ} (cd : Continuous d) (hd : ∀ e s, (p e).val s ≤ d e)
    (n : ℕ) (x : Base I) : ∃ e, n ≤ d e ∧ p e = x := by
  choose a ha using fun i => sp (bump x n i)
  obtain ⟨e, he⟩ := hasLimit hc hE a
  refine ⟨e, ?_, tendsto_nhds_unique ((cp.tendsto e).comp he)
    (show Tendsto (p ∘ a) (U : Filter I) (𝓝 x) by
      rw [show p ∘ a = bump x n from funext ha]
      exact bumpLimit hc hf x n)⟩
  apply isClosed_Ici.mem_of_tendsto ((cd.tendsto e).comp he)
  apply Eventually.of_forall
  intro i
  let s : Idx I := ⟨{i}, countable_singleton _⟩
  apply le_trans _ (hd (a i) s)
  rw [ha]
  simp [bump, s]

lemma obstruction (hc : CountablyCompleteUF U)
    (hf : ¬∃ a, ∀ᶠ i in (U : Filter I), i = a) :
    ¬ HasRealcompactCover (Base I) := by
  rintro ⟨E, t, hE, p, cp, sp, lift, rigid⟩
  obtain ⟨d, cd, hd⟩ := height p lift
  obtain ⟨e, _⟩ := sp ⟨fun _ => 0, monotone_const⟩
  let n := d e + 1
  let S := d ⁻¹' Ici n
  have hs : IsClosed S := isClosed_Ici.preimage cd
  have sur : Function.Surjective (fun z : S => p z.val) := by
    intro x
    obtain ⟨a, ha, hx⟩ := highFiber hc hf hE cp sp cd hd n x
    exact ⟨⟨a, ha⟩, hx⟩
  obtain ⟨g, cg, hg⟩ := lift S (closedSub hE hs) _ (cp.comp continuous_subtype_val) sur
  have h := rigid (fun z => (g z).val) (continuous_subtype_val.comp cg) hg
  obtain ⟨z, hz⟩ := h.surjective e
  have hz' : n ≤ d e := hz ▸ (show n ≤ d (g z).val from (g z).property)
  exact Nat.not_succ_le_self _ hz'

end RCProof

theorem OMA.solution : type_of% @OMA.S_mo_164371.main := by
  constructor
  · intro h I U hc
    by_contra hf
    exact RCProof.obstruction hc hf (h _ (RCProof.baseReal I))
  · intro h X _ _
    exact RCProof.discreteCover h X
