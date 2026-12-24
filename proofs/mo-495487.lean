import OMAStatements.S_mo_495487

namespace OMA.S_mo_495487

open Set Topology Filter Cardinal
universe u

variable {X : Type u} [TopologicalSpace X]

/- Every point of an open set in the generated topology has a basic
   Gδ neighborhood there. All closures below use the original topology. -/
private theorem refine_gen {s : Set X} (hs : @IsOpen X (gdeltaTopology X) s)
    {x : X} (hx : x ∈ s) : ∃ t : Set X, IsGδ t ∧ x ∈ t ∧ t ⊆ s := by
  induction hs with
  | basic t ht => exact ⟨t, ht, hx, Subset.rfl⟩
  | univ => exact ⟨univ, isOpen_univ.isGδ, mem_univ _, subset_univ _⟩
  | inter s t _ _ ih jh =>
    obtain ⟨u, hu, hxu, hus⟩ := ih hx.1
    obtain ⟨v, hv, hxv, hvt⟩ := jh hx.2
    exact ⟨u ∩ v, hu.inter hv, ⟨hxu,hxv⟩, inter_subset_inter hus hvt⟩
  | sUnion T _ ih =>
    obtain ⟨t, ht, hxt⟩ := hx
    obtain ⟨u, hu, hxu, hut⟩ := ih t ht hxt
    exact ⟨u, hu, hxu, hut.trans (subset_sUnion_of_mem ht)⟩

private theorem refine_closed [RegularSpace X] {s : Set X} (hs : IsGδ s)
    {x : X} (hx : x ∈ s) :
    ∃ V : ℕ → Set X, (∀ n, IsOpen (V n)) ∧ (∀ n, x ∈ V n) ∧
      (⋂ n, closure (V n)) = (⋂ n, V n) ∧ (⋂ n, V n) ⊆ s := by
  obtain ⟨U, ho, rfl⟩ := isGδ_iff_eq_iInter_nat.mp hs
  have hp (n : ℕ) : U n ∈ 𝓝 x := (ho n).mem_nhds (mem_iInter.mp hx n)
  let B := {t : Set X // IsOpen t ∧ x ∈ t}
  have hstep (n : ℕ) (b : B) : ∃ c : B, closure c.val ⊆ b.val ∩ U n := by
    obtain ⟨t, ht, hc, hs'⟩ := exists_mem_nhds_isClosed_subset
      (inter_mem (b.property.1.mem_nhds b.property.2) (hp n))
    exact ⟨⟨interior t, isOpen_interior, mem_interior_iff_mem_nhds.mpr ht⟩,
      (closure_minimal interior_subset hc).trans hs'⟩
  choose step hstep' using hstep
  let W : ℕ → B := Nat.rec ⟨univ, isOpen_univ, mem_univ x⟩ step
  let V : ℕ → Set X := fun n => (W n).val
  have hsuc (n : ℕ) : closure (V (n+1)) ⊆ V n ∩ U n := hstep' n (W n)
  refine ⟨V, fun n => (W n).property.1, fun n => (W n).property.2, ?_, ?_⟩
  · exact Subset.antisymm (fun y hy => mem_iInter.mpr fun n =>
      (hsuc n (mem_iInter.mp hy (n+1))).1) (iInter_mono fun _ => subset_closure)
  · exact fun y hy => mem_iInter.mpr fun n =>
      (hsuc n (subset_closure (mem_iInter.mp hy (n+1)))).2

/- This is where hereditary normality enters. -/
private theorem sep [T5Space X] {K Z : Set X}
    (hK : IsClosed K) (hZ : IsClosed Z) :
    ∃ U : Set X, IsOpen U ∧ K \ Z ⊆ U ∧ closure U ∩ Z ⊆ K := by
  have h₁ : Disjoint (closure (K \ Z)) (Z \ K) := by
    exact disjoint_left.mpr fun _ ha hb => hb.2 (closure_minimal sdiff_subset hK ha)
  have h₂ : Disjoint (K \ Z) (closure (Z \ K)) := by
    exact disjoint_left.mpr fun _ ha hb => ha.2 (closure_minimal sdiff_subset hZ hb)
  have hs : SeparatedNhds (K \ Z) (Z \ K) := separatedNhds_iff_disjoint.mpr
    (CompletelyNormalSpace.completely_normal h₁ h₂)
  obtain ⟨U, V, hU, hV, hKU, hZV, hUV⟩ := hs
  refine ⟨U, hU, hKU, ?_⟩
  rintro x ⟨h, hx⟩
  by_contra h'
  have hsub : U ⊆ Vᶜ := fun _ h1 h2 => disjoint_left.mp hUV h1 h2
  exact (closure_minimal hsub hV.isClosed_compl h) (hZV ⟨hx, h'⟩)

/- Use well-founded countably branching terms to close one point under
   countably infinitary operations indexed by n and g. A list of naturals
   addresses a node or a coordinate of its label. -/
private inductive Term : Type
  | leaf
  | node (n : ℕ) (g : ℕ → ℕ) (f : ℕ → Term)

private def Term.encode : Term → List ℕ → ℕ
  | .leaf => fun _ => 0
  | .node n g f => fun l => match l with
    | [] => n+1
    | 0 :: t => g t.length
    | (i+1) :: t => (f i).encode t

private theorem Term.encode_inj : Function.Injective Term.encode := by
  intro a
  induction a with
  | leaf =>
    intro b h
    cases b with
    | leaf => rfl
    | node n g f => have := congrFun h []; simp [Term.encode] at this
  | node n g f ih =>
    intro b h
    cases b with
    | leaf => have := congrFun h []; simp [Term.encode] at this
    | node m k d =>
      have hn : n = m := by simpa [Term.encode] using congrFun h []
      have hg : g = k := by
        funext i
        have e := congrFun h (0 :: List.replicate i 0)
        simpa [Term.encode] using e
      have hf : f = d := by
        funext i
        apply ih i
        funext l
        simpa [Term.encode] using congrFun h ((i+1) :: l)
      rw [hn,hg,hf]

private def Term.value {Y : Type u} (a : Y)
    (op : ℕ → (ℕ → ℕ) → (ℕ → Y) → Y) : Term → Y
  | .leaf => a
  | .node n g f => op n g fun i => (f i).value a op

private theorem small_closed {Y : Type u} (a : Y)
    (op : ℕ → (ℕ → ℕ) → (ℕ → Y) → Y) :
    ∃ S : Set Y, S.Nonempty ∧ #S ≤ 𝔠 ∧
      ∀ (f : ℕ → Y), (∀ i, f i ∈ S) → ∀ n g, op n g f ∈ S := by
  have ht : #Term ≤ 𝔠 := by
    refine (mk_le_of_injective Term.encode_inj).trans ?_
    rw [mk_arrow, mk_list_eq_mk, mk_nat, lift_id]
    exact (power_le_power_right aleph0_le_continuum).trans continuum_power_aleph0.le
  let v := Term.value a op
  refine ⟨range v, ⟨_, mem_range_self Term.leaf⟩, ?_, ?_⟩
  · have hu : #(ULift.{u} Term) ≤ 𝔠 := by
      simpa using (Cardinal.lift_le.{u}.mpr ht)
    have he : range v = range (fun t : ULift.{u} Term => v t.down) := by
      ext y
      exact ⟨fun ⟨t,h⟩ => ⟨⟨t⟩,h⟩, fun ⟨t,h⟩ => ⟨t.down,h⟩⟩
    rw [he]
    exact mk_range_le.trans hu
  · intro f hf n g
    choose d hd using hf
    have hd' : (fun i => v (d i)) = f := funext hd
    refine ⟨.node n g d, ?_⟩
    change Term.value a op (.node n g d) = _
    rw [Term.value]
    exact congrArg (op n g) hd'

/- We use the entire cluster set of a sequence, with no assumption of
   sequential compactness. -/
private def adherent (f : ℕ → X) : Set X := ⋂ n, closure (f '' Ici n)

private theorem has_limit [CompactSpace X] (f : ℕ → X) :
    (adherent f).Nonempty := by
  apply IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
  · intro i j
    refine ⟨max i j, closure_mono (image_mono (Ici_subset_Ici.mpr (le_max_left _ _))),
      closure_mono (image_mono (Ici_subset_Ici.mpr (le_max_right _ _)))⟩
  · exact fun i => ⟨f i, subset_closure (mem_image_of_mem _ self_mem_Ici)⟩
  · exact fun i => isClosed_closure.isCompact
  · exact fun i => isClosed_closure

private theorem approach {A : Set X} {q : X} (hq : q ∈ closure A)
    {V : ℕ → Set X} (ho : ∀ i, IsOpen (V i)) (hv : ∀ i, q ∈ V i) :
    ∃ f : ℕ → X, (∀ i, f i ∈ A) ∧ adherent f ⊆ ⋂ n, closure (V n) := by
  have hp (n : ℕ) : ∃ y ∈ A, ∀ i ≤ n, y ∈ V i := by
    have h : (⋂ i ∈ Finset.range (n+1), V i) ∈ 𝓝 q :=
      (isOpen_biInter_finset fun i _ => ho i).mem_nhds
        (mem_iInter₂.mpr fun i _ => hv i)
    obtain ⟨y, hy, hA⟩ := mem_closure_iff_nhds.mp hq _ h
    exact ⟨y, hA, fun i hi =>
      mem_iInter₂.mp hy i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))⟩
  choose f hf hg using hp
  refine ⟨f, hf, fun y hy => mem_iInter.mpr fun n => ?_⟩
  apply closure_mono _ (mem_iInter.mp hy n)
  rintro _ ⟨k, hk, rfl⟩
  exact hg k n hk

/- A point of K lies in the core if every neighborhood still meets
   K outside each specified Z x. This condition is monotone in K. -/
private def core (Z : X → Set X) (K : Set X) : Set X :=
  K ∩ ⋂ x, closure (K \ Z x)

private theorem core_mono (Z : X → Set X) {K L : Set X} (h : K ⊆ L) :
    core Z K ⊆ core Z L :=
  inter_subset_inter h (iInter_mono fun _ => closure_mono (sdiff_subset_sdiff_left h))

private theorem choose_core (Z : X → Set X) (a : X) {K : Set X} (hK : IsCompact K) :
    ∃ f : ℕ → X, (f 0 ∈ core Z K) ∨ K ⊆ ⋃ i, Z (f i) := by
  by_cases h : (core Z K).Nonempty
  · obtain ⟨x, hx⟩ := h
    exact ⟨fun _ => x, Or.inl hx⟩
  let O := fun x => (closure (K \ Z x))ᶜ
  have hc : K ⊆ ⋃ x, O x := by
    intro y hy
    by_contra e
    refine h ⟨y, hy, mem_iInter.mpr fun x => ?_⟩
    by_contra d
    exact e (mem_iUnion.mpr ⟨x,d⟩)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover O (fun _ => isClosed_closure.isOpen_compl) hc
  obtain ⟨f, hf⟩ := ((t.finite_toSet.countable).insert a).exists_eq_range
    (insert_nonempty _ _)
  refine ⟨f, Or.inr ?_⟩
  intro y hy
  obtain ⟨x, hx, ho⟩ := mem_iUnion₂.mp (ht hy)
  have hr : x ∈ range f := hf ▸ (show x ∈ insert a (t : Set X) from Or.inr hx)
  obtain ⟨i, rfl⟩ := hr
  refine mem_iUnion.mpr ⟨i, ?_⟩
  by_contra e
  exact ho (subset_closure ⟨hy, e⟩)

private def omitOpen (W : X → Set X) (t : Set X) : Set X :=
  ⋂ x ∈ t, (W x)ᶜ

/- Close S under picking an index for a cluster set, and under picking
   either a core point or indices covering a countably constrained K. -/
private theorem select_points [CompactSpace X] (a : X) (Z : X → Set X)
    (V : X → ℕ → Set X) (ho : ∀ x i, IsOpen (V x i)) :
    ∃ S : Set X, S.Nonempty ∧ #S ≤ 𝔠 ∧
      (∀ f : ℕ → X, (∀ i, f i ∈ S) →
        (∃ x, adherent f ⊆ Z x) → ∃ x ∈ S, adherent f ⊆ Z x) ∧
      ∀ b : X → ℕ, ∀ t : Set X, t ⊆ S → t.Countable → t.Nonempty →
        let K := omitOpen (fun x => V x (b x)) t
        (S ∩ core Z K).Nonempty ∨ K ⊆ ⋃ x ∈ S, Z x := by
  have hc (f : ℕ → X) : ∃ x, (∃ y, adherent f ⊆ Z y) → adherent f ⊆ Z x := by
    by_cases h : ∃ y, adherent f ⊆ Z y
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨a, fun h' => (h h').elim⟩
  choose pick hpick using hc
  let D (f : ℕ → X) (g : ℕ → ℕ) := ⋂ i, (V (f i) (g i))ᶜ
  have hD (f : ℕ → X) (g : ℕ → ℕ) : IsCompact (D f g) :=
    (isClosed_iInter fun i => (ho (f i) (g i)).isClosed_compl).isCompact
  choose d hd using fun f g => choose_core Z a (hD f g)
  let op : ℕ → (ℕ → ℕ) → (ℕ → X) → X
    | 0, _, f => pick f
    | n+1, g, f => d f g n
  obtain ⟨S, hs, hm, hl⟩ := small_closed a op
  refine ⟨S, hs, hm, ?_, ?_⟩
  · intro f hf he
    exact ⟨pick f, hl f hf 0 id, hpick f he⟩
  intro b t ht htc htn K
  obtain ⟨f, hf⟩ := htc.exists_eq_range htn
  have hsf (i : ℕ) : f i ∈ S := ht (hf.symm ▸ mem_range_self i)
  have eq : K = D f (b ∘ f) := by
    ext y
    change y ∈ (⋂ x ∈ t, (V x (b x))ᶜ) ↔ _
    rw [hf]
    simp [D]
  rw [eq]
  have hsd (i : ℕ) : d f (b ∘ f) i ∈ S := hl f hsf (i+1) (b ∘ f)
  rcases hd f (b ∘ f) with h | h
  · exact Or.inl ⟨_, hsd 0, h⟩
  · right
    intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp (h hy)
    exact mem_iUnion₂.mpr ⟨_, hsd i, hi⟩

/- Finite unions of countable constraint sets give directedness. -/
private theorem common_point [CompactSpace X] (Z W : X → Set X)
    {S : Set X} (hs : S.Nonempty)
    (h : ∀ t : Set X, t ⊆ S → t.Countable → t.Nonempty →
      (S ∩ core Z (omitOpen W t)).Nonempty) :
    ∃ q : X, ∀ t : Set X, t ⊆ S → t.Countable → t.Nonempty →
      q ∈ closure (S ∩ core Z (omitOpen W t)) := by
  let T := {t : Set X // t ⊆ S ∧ t.Countable ∧ t.Nonempty}
  let F : T → Set X := fun t => closure (S ∩ core Z (omitOpen W t.val))
  obtain ⟨a, ha⟩ := hs
  have : Nonempty T := ⟨⟨{a}, singleton_subset_iff.mpr ha, countable_singleton _,
    singleton_nonempty _⟩⟩
  have hmono (t u : T) (htu : t.val ⊆ u.val) : F u ⊆ F t := by
    apply closure_mono
    refine inter_subset_inter Subset.rfl (core_mono Z ?_)
    exact fun y hy => mem_iInter₂.mpr fun x hx => mem_iInter₂.mp hy x (htu hx)
  have hd : Directed (· ⊇ ·) F := by
    intro t u
    let v : T := ⟨t.val ∪ u.val, union_subset t.property.1 u.property.1,
      t.property.2.1.union u.property.2.1, t.property.2.2.mono subset_union_left⟩
    exact ⟨v, hmono t v subset_union_left, hmono u v subset_union_right⟩
  have hn (t : T) : (F t).Nonempty :=
    (h t.val t.property.1 t.property.2.1 t.property.2.2).mono subset_closure
  obtain ⟨q, hq⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F
    hd hn (fun _ => isClosed_closure.isCompact) (fun _ => isClosed_closure)
  exact ⟨q, fun t ht hc he => mem_iInter.mp hq ⟨t, ht, hc, he⟩⟩

/- The region outside U and the given Gδ is a countable union of
   compact sets. This lets us retain just countably many W x. -/
private theorem thin_constraints [CompactSpace X] {W : X → Set X} (hw : ∀ x, IsOpen (W x))
    {S : Set X} (hs : S.Nonempty) {V : ℕ → Set X} (hv : ∀ i, IsOpen (V i))
    {U : Set X} (hu : IsOpen U) (h : omitOpen W S \ (⋂ i, V i) ⊆ U) :
    ∃ t : Set X, t ⊆ S ∧ t.Countable ∧ t.Nonempty ∧
      omitOpen W t \ (⋂ i, V i) ⊆ U := by
  have hc (i : ℕ) : (U ∪ V i)ᶜ ⊆ ⋃ x ∈ S, W x := by
    intro y hy
    by_contra e
    have hk : y ∈ omitOpen W S :=
      mem_iInter₂.mpr fun x hx hxy => e (mem_iUnion₂.mpr ⟨x, hx, hxy⟩)
    exact hy (Or.inl (h ⟨hk, fun h' => hy (Or.inr (mem_iInter.mp h' i))⟩))
  choose d hd hf hg using fun i =>
    (hu.union (hv i)).isClosed_compl.isCompact.elim_finite_subcover_image
      (fun x (_ : x ∈ S) => hw x) (hc i)
  obtain ⟨a, ha⟩ := hs
  refine ⟨insert a (⋃ i, d i), insert_subset ha (iUnion_subset hd),
    (countable_iUnion fun i => (hf i).countable).insert a, insert_nonempty _ _, ?_⟩
  rintro y ⟨hy, he⟩
  by_contra e
  apply he
  refine mem_iInter.mpr fun i => ?_
  by_contra h'
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp (hg i (show y ∈ (U ∪ V i)ᶜ from
    fun h'' => h''.elim e h'))
  exact mem_iInter₂.mp hy x (Or.inr (mem_iUnion.mpr ⟨i, hx⟩)) hxy

private theorem small_cover [CompactSpace X] [T5Space X] (a : X)
    (V : X → ℕ → Set X) (ho : ∀ x i, IsOpen (V x i)) (hv : ∀ x i, x ∈ V x i)
    (he : ∀ x, (⋂ i, closure (V x i)) = ⋂ i, V x i) :
    ∃ S : Set X, #S ≤ 𝔠 ∧ ∀ p : X, ∃ x ∈ S, p ∈ ⋂ i, V x i := by
  let Z (x : X) := ⋂ i, V x i
  obtain ⟨S, hs, hm, hc, hd⟩ := select_points a Z V ho
  refine ⟨S, hm, ?_⟩
  intro p
  by_contra hp
  have hmiss : p ∉ ⋃ x ∈ S, Z x := by
    intro h
    obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.mp h
    exact hp ⟨x, hx, hpx⟩
  have hoff (x : X) : ∃ i, x ∈ S → p ∉ V x i := by
    by_cases hx : x ∈ S
    · by_contra h
      exact hp ⟨x, hx, mem_iInter.mpr fun i => by
        by_contra h'
        exact h ⟨i, fun _ => h'⟩⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose b hb using hoff
  let W (x : X) := V x (b x)
  have hw (x : X) : IsOpen (W x) := ho x (b x)
  have hn (t : Set X) (ht : t ⊆ S) (htc : t.Countable) (hte : t.Nonempty) :
      (S ∩ core Z (omitOpen W t)).Nonempty := by
    have hpt : p ∈ omitOpen W t := mem_iInter₂.mpr fun x hx => hb x (ht hx)
    exact (hd b t ht htc hte).resolve_right (fun h => hmiss (h hpt))
  -- Choose q before using separation to find the relevant countable t.
  obtain ⟨q, hq⟩ := common_point Z W hs hn
  have hK : IsClosed (omitOpen W S) := isClosed_biInter fun x _ => (hw x).isClosed_compl
  have hZ : IsClosed (Z q) := by
    unfold Z
    rw [← he q]
    exact isClosed_iInter fun _ => isClosed_closure
  obtain ⟨U, hu, hsub, hsep⟩ := sep hK hZ
  obtain ⟨t, ht, htc, hte, htu⟩ := thin_constraints hw hs (ho q) hu hsub
  obtain ⟨f, hf, hfc⟩ := approach (hq t ht htc hte) (ho q) (hv q)
  have hfz : adherent f ⊆ Z q := hfc.trans (he q).subset
  have hfu : adherent f ⊆ closure U := by
    intro y hy
    apply closure_minimal _ isClosed_closure (mem_iInter.mp hy 0)
    rintro _ ⟨i, _, rfl⟩
    exact closure_mono htu (mem_iInter.mp (hf i).2.2 q)
  -- The nonempty cluster set is now trapped both in Z x for a selected
  -- index x, and in the complement of every selected W x.
  obtain ⟨x, hx, hfx⟩ := hc f (fun i => (hf i).1) ⟨q, hfz⟩
  obtain ⟨y, hy⟩ := has_limit f
  have hyK := hsep ⟨hfu hy, hfz hy⟩
  exact mem_iInter₂.mp hyK x hx (mem_iInter.mp (hfx hy) (b x))

theorem main_proof : type_of% @OMA.S_mo_495487.main.{u} := by
  intro Y _ _ _ 𝒰 ho hc
  rcases isEmpty_or_nonempty Y with h | hne
  · exact ⟨∅, empty_subset _, by simp, eq_univ_of_forall fun x => (h.false x).elim⟩
  obtain ⟨a⟩ := hne
  have h (x : Y) : ∃ U ∈ 𝒰, ∃ V : ℕ → Set Y, (∀ n, IsOpen (V n)) ∧
      (∀ n, x ∈ V n) ∧ (⋂ n, closure (V n)) = (⋂ n, V n) ∧ (⋂ n, V n) ⊆ U := by
    have hx : x ∈ ⋃₀ 𝒰 := by rw [hc]; exact mem_univ _
    obtain ⟨U, hu, hxu⟩ := hx
    obtain ⟨s, hs, hxs, hsu⟩ := refine_gen (ho U hu) hxu
    obtain ⟨V, hv, hp, he, hvs⟩ := refine_closed hs hxs
    exact ⟨U, hu, V, hv, hp, he, hvs.trans hsu⟩
  choose U hu V hv hp he hsub using h
  obtain ⟨S, hm, hs⟩ := small_cover a V hv hp he
  refine ⟨U '' S, image_subset_iff.mpr (fun x _ => hu x), mk_image_le.trans hm, ?_⟩
  apply eq_univ_of_forall
  intro y
  obtain ⟨x, hx, hy⟩ := hs y
  exact mem_sUnion.mpr ⟨U x, mem_image_of_mem U hx, hsub x hy⟩

end OMA.S_mo_495487
theorem OMA.solution : type_of% @OMA.S_mo_495487.main := OMA.S_mo_495487.main_proof
