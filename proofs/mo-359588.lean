import OMAStatements.S_mo_359588

-- Adapted from the Apache-2.0 open batch PR #192093 by xor2k.

/-!
Adjoin one point to Cantor space for each binary prefix. To form a basic open set,
start with a clopen set of Cantor points and include each added point whose two
locations belong to it. Then delete finitely many added points or their locations.
-/

open Set Topology TopologicalSpace Filter

namespace OMA.S_mo_359588

private abbrev Cantor := ℕ → Bool

private abbrev Edge := Σ n : ℕ, Fin n → Bool

private def endpoint (e : Edge) (b : Bool) : Cantor :=
  fun k => if h : k < e.1 then e.2 ⟨k, h⟩ else if k = e.1 then b else false

private inductive Space where
  | point : Cantor → Space
  | edge : Edge → Space

private theorem point_injective : Function.Injective Space.point :=
  fun _ _ h => Space.point.inj h

private def location (b : Bool) : Space → Cantor
  | .point x => x
  | .edge e => endpoint e b

private def Prefix (C : Set Cantor) : Prop :=
  ∃ n : ℕ, ∀ x y : Cantor, (∀ k < n, x k = y k) → (x ∈ C ↔ y ∈ C)

private theorem prefix_univ : Prefix univ :=
  ⟨0, fun _ _ _ => Iff.rfl⟩

private theorem Prefix.inter {C D : Set Cantor} (hC : Prefix C) (hD : Prefix D) :
    Prefix (C ∩ D) := by
  obtain ⟨m, hm⟩ := hC
  obtain ⟨n, hn⟩ := hD
  exact ⟨max m n, fun x y hxy =>
    (hm x y fun k hk => hxy k (hk.trans_le (le_max_left _ _))).and
      (hn x y fun k hk => hxy k (hk.trans_le (le_max_right _ _)))⟩

private theorem Prefix.union {C D : Set Cantor} (hC : Prefix C) (hD : Prefix D) :
    Prefix (C ∪ D) := by
  obtain ⟨m, hm⟩ := hC
  obtain ⟨n, hn⟩ := hD
  exact ⟨max m n, fun x y hxy =>
    (hm x y fun k hk => hxy k (hk.trans_le (le_max_left _ _))).or
      (hn x y fun k hk => hxy k (hk.trans_le (le_max_right _ _)))⟩

private theorem prefix_cylinder (x : Cantor) (n : ℕ) :
    Prefix (PiNat.cylinder x n) :=
  ⟨n, fun y z h => by
    simp only [PiNat.mem_cylinder_iff]
    exact ⟨fun hy k hk => (h k hk).symm.trans (hy k hk),
      fun hz k hk => (h k hk).trans (hz k hk)⟩⟩

private theorem exists_prefix {x : Cantor} {U : Set Cantor} (hx : x ∈ U) (hU : IsOpen U) :
    ∃ C, Prefix C ∧ x ∈ C ∧ C ⊆ U := by
  obtain ⟨_, ⟨y, n, rfl⟩, hx, hsub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open hx hU
  exact ⟨_, prefix_cylinder y n, hx, hsub⟩

private theorem Prefix.isClopen {C : Set Cantor} (hC : Prefix C) : IsClopen C := by
  obtain ⟨n, hn⟩ := hC
  have h : ∀ x : Cantor, ∀ y ∈ PiNat.cylinder x n, (y ∈ C ↔ x ∈ C) :=
    fun x y hy => hn y x (PiNat.mem_cylinder_iff.mp hy)
  constructor
  · apply isOpen_compl_iff.mp
    refine isOpen_iff_forall_mem_open.mpr fun x hx => ⟨PiNat.cylinder x n, ?_, ?_, ?_⟩
    · exact fun y hy hyC => hx ((h x y hy).mp hyC)
    · exact PiNat.isOpen_cylinder _ _ _
    · exact PiNat.self_mem_cylinder _ _
  · refine isOpen_iff_forall_mem_open.mpr fun x hx => ⟨PiNat.cylinder x n, ?_, ?_, ?_⟩
    · exact fun y hy => (h x y hy).mpr hx
    · exact PiNat.isOpen_cylinder _ _ _
    · exact PiNat.self_mem_cylinder _ _

private theorem prefix_countable : {C : Set Cantor | Prefix C}.Countable := by
  let evalPrefix (n : ℕ) (x : Cantor) : Fin n → Bool := fun k => x k
  let fromPrefix (q : Σ n : ℕ, Set (Fin n → Bool)) : Set Cantor := evalPrefix q.1 ⁻¹' q.2
  apply (countable_range fromPrefix).mono
  rintro C ⟨n, hn⟩
  refine ⟨⟨n, evalPrefix n '' C⟩, ?_⟩
  ext x
  change (∃ y ∈ C, evalPrefix n y = evalPrefix n x) ↔ x ∈ C
  exact ⟨fun ⟨y, hy, he⟩ => (hn y x fun k hk => congrFun he ⟨k, hk⟩).mp hy,
    fun hx => ⟨x, hx, rfl⟩⟩

private theorem Prefix.infinite {C : Set Cantor} (hC : Prefix C) (hne : C.Nonempty) :
    C.Infinite := by
  classical
  obtain ⟨n, hn⟩ := hC
  obtain ⟨x, hx⟩ := hne
  let u (i : ℕ) : Cantor := Function.update x (n + i) (!x (n + i))
  have hinj : Function.Injective u := by
    intro i j hij
    by_contra hne
    have hne' : n + i ≠ n + j := by omega
    have h := congrFun hij (n + i)
    simp [u, Function.update_of_ne hne'] at h
  have hsub : range u ⊆ C := by
    rintro _ ⟨i, rfl⟩
    apply (hn (u i) x (fun k hk => ?_)).mpr hx
    exact Function.update_of_ne (by omega) _ _
  exact (infinite_range_of_injective hinj).mono hsub

private def removable : Set Space :=
  range Space.edge ∪
    (range (Space.point ∘ fun e => endpoint e false) ∪
      range (Space.point ∘ fun e => endpoint e true))

private theorem removable_countable : removable.Countable :=
  (countable_range _).union ((countable_range _).union (countable_range _))

private def core (C : Set Cantor) : Set Space :=
  {z | location false z ∈ C ∧ location true z ∈ C}

private def basic (C : Set Cantor) (F : Set Space) : Set Space := core C \ F

private def basis : Set (Set Space) :=
  {U | ∃ C F, Prefix C ∧ F.Finite ∧ F ⊆ removable ∧ U = basic C F}

private instance : TopologicalSpace Space := generateFrom basis

private theorem basic_mem {C : Set Cantor} {F : Set Space} (hC : Prefix C)
    (hF : F.Finite) (hFr : F ⊆ removable) : basic C F ∈ basis :=
  ⟨C, F, hC, hF, hFr, rfl⟩

private theorem space_basis : IsTopologicalBasis basis where
  exists_subset_inter := by
    rintro _ ⟨C, F, hC, hF, hFr, rfl⟩ _ ⟨D, G, hD, hG, hGr, rfl⟩ x hx
    refine ⟨basic (C ∩ D) (F ∪ G), basic_mem (hC.inter hD) (hF.union hG)
      (union_subset hFr hGr), ?_, ?_⟩
    · exact ⟨⟨⟨hx.1.1.1, hx.2.1.1⟩, ⟨hx.1.1.2, hx.2.1.2⟩⟩,
        fun h => h.elim hx.1.2 hx.2.2⟩
    · intro z hz
      exact ⟨⟨⟨hz.1.1.1, hz.1.2.1⟩, fun h => hz.2 (Or.inl h)⟩,
        ⟨⟨hz.1.1.2, hz.1.2.2⟩, fun h => hz.2 (Or.inr h)⟩⟩
  sUnion_eq := sUnion_eq_univ_iff.mpr fun x =>
    ⟨_, basic_mem prefix_univ finite_empty (empty_subset _), ⟨⟨trivial, trivial⟩, nofun⟩⟩
  eq_generateFrom := rfl

private theorem basic_open {C : Set Cantor} {F : Set Space} (hC : Prefix C)
    (hF : F.Finite) (hFr : F ⊆ removable) : IsOpen (basic C F) :=
  space_basis.isOpen (basic_mem hC hF hFr)

private theorem exists_basic {z : Space} {U : Set Space} (hz : z ∈ U) (hU : IsOpen U) :
    ∃ C F, Prefix C ∧ F.Finite ∧ F ⊆ removable ∧ z ∈ basic C F ∧ basic C F ⊆ U := by
  obtain ⟨_, ⟨C, F, hC, hF, hFr, rfl⟩, hz, hsub⟩ :=
    space_basis.exists_subset_of_mem_open hz hU
  exact ⟨C, F, hC, hF, hFr, hz, hsub⟩

private theorem space_secondCountable : SecondCountableTopology Space := by
  apply space_basis.secondCountableTopology
  have h := (prefix_countable.prod (countable_ofPred_finite_subset removable_countable)).image
    (fun p => basic p.1 p.2)
  apply h.mono
  rintro _ ⟨C, F, hC, hF, hFr, rfl⟩
  exact ⟨(C, F), ⟨hC, hF, hFr⟩, rfl⟩

private theorem exists_prefix_for_locations {z : Space} {U : Set Cantor}
    (hU : IsOpen U) (hl : location false z ∈ U) (hr : location true z ∈ U) :
    ∃ C, Prefix C ∧ z ∈ core C ∧ C ⊆ U := by
  obtain ⟨C, hC, hl, hCU⟩ := exists_prefix hl hU
  obtain ⟨D, hD, hr, hDU⟩ := exists_prefix hr hU
  exact ⟨C ∪ D, hC.union hD, ⟨Or.inl hl, Or.inr hr⟩, union_subset hCU hDU⟩

private theorem space_t1 : T1Space Space := by
  classical
  refine t1Space_iff_exists_open.mpr ?_
  intro z w hne
  by_cases hw : w ∈ removable
  · exact ⟨basic univ {w}, basic_open prefix_univ (finite_singleton _) (singleton_subset_iff.mpr hw),
      ⟨⟨trivial, trivial⟩, hne⟩, fun h => h.2 rfl⟩
  cases w with
  | edge e => exact (hw (Or.inl (mem_range_self e))).elim
  | point x =>
    have hloc (b : Bool) : location b z ∈ ({x} : Set Cantor)ᶜ := by
      cases z with
      | point y => exact fun h => hne (congrArg Space.point h)
      | edge e =>
        intro h
        have he : Space.point x ∈ range (Space.point ∘ fun e => endpoint e b) :=
          ⟨e, congrArg Space.point h⟩
        cases b
        · exact hw (Or.inr (Or.inl he))
        · exact hw (Or.inr (Or.inr he))
    obtain ⟨C, hC, hz, hsub⟩ :=
      exists_prefix_for_locations isClosed_singleton.isOpen_compl (hloc false) (hloc true)
    exact ⟨basic C ∅, basic_open hC finite_empty (empty_subset _), ⟨hz, nofun⟩,
      fun h => hsub h.1.1 rfl⟩

private theorem finite_short_edges (n : ℕ) : {e : Edge | e.1 < n}.Finite := by
  let embed (e : {e : Edge // e.1 < n}) : Σ k : Fin n, Fin (k : ℕ) → Bool :=
    ⟨⟨e.1.1, e.2⟩, e.1.2⟩
  have hinj : Function.Injective embed := by
    intro a b h
    apply Subtype.ext
    exact congrArg (fun e : Σ k : Fin n, Fin (k : ℕ) → Bool => (⟨e.1, e.2⟩ : Edge)) h
  let : Finite ↥({e : Edge | e.1 < n} : Set Edge) := Finite.of_injective embed hinj
  exact Set.toFinite _

-- A cover of the locations has a finite subcover in Cantor space. All sufficiently
-- long prefixes give edges whose endpoints lie together in one member of that subcover.
private theorem basic_compact {C : Set Cantor} {F : Set Space} (hC : Prefix C)
    (hsupport : ∀ x ∈ C, ∃ z ∈ basic C F, location false z = x ∨ location true z = x) :
    IsCompact (basic C F) := by
  classical
  apply isCompact_of_finite_subcover
  intro ι U hU hcover
  have hchoose (z : basic C F) :
      ∃ (i : ι) (D : Set Cantor) (G : Set Space),
        Prefix D ∧ G.Finite ∧ z.val ∈ basic D G ∧ basic D G ⊆ U i := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover z.property)
    obtain ⟨D, G, hD, hG, _, hz, hsub⟩ := exists_basic hi (hU i)
    exact ⟨i, D, G, hD, hG, hz, hsub⟩
  choose i D G hD hG hz hsub using hchoose
  have hDcover : C ⊆ ⋃ z, D z := by
    intro x hx
    obtain ⟨z, hzB, he | he⟩ := hsupport x hx
    · exact mem_iUnion.mpr ⟨⟨z, hzB⟩, he ▸ (hz ⟨z, hzB⟩).1.1⟩
    · exact mem_iUnion.mpr ⟨⟨z, hzB⟩, he ▸ (hz ⟨z, hzB⟩).1.2⟩
  obtain ⟨t, ht⟩ := hC.isClopen.isClosed.isCompact.elim_finite_subcover D
    (fun z => (hD z).isClopen.isOpen) hDcover
  choose n hn using hD
  let N := t.sup n
  let E := (⋃ z ∈ (t : Set (basic C F)), G z) ∪ Space.edge '' {e : Edge | e.1 < N}
  have hE : E.Finite :=
    (t.finite_toSet.biUnion fun z _ => hG z).union ((finite_short_edges N).image Space.edge)
  obtain ⟨v, hv⟩ := (hE.inter_of_right (basic C F)).isCompact.elim_finite_subcover U hU
    (inter_subset_left.trans hcover)
  refine ⟨t.image i ∪ v, ?_⟩
  intro w hw
  by_cases hwE : w ∈ E
  · obtain ⟨j, hj⟩ := mem_iUnion.mp (hv ⟨hw, hwE⟩)
    obtain ⟨hjv, hUw⟩ := mem_iUnion.mp hj
    exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨Finset.mem_union_right _ hjv, hUw⟩⟩
  · obtain ⟨z, hzUnion⟩ := mem_iUnion.mp (ht hw.1.1)
    obtain ⟨hzt, hwD⟩ := mem_iUnion.mp hzUnion
    have hwG : w ∉ G z := fun hwG =>
      hwE (Or.inl (mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨hzt, hwG⟩⟩))
    have hagree : ∀ k < n z, location false w k = location true w k := by
      intro k hk
      cases w with
      | point x => rfl
      | edge e =>
        have he : N ≤ e.1 := Nat.le_of_not_gt fun h =>
          hwE (Or.inr ⟨e, h, rfl⟩)
        have hk' : k < e.1 := hk.trans_le ((Finset.le_sup (f := n) hzt).trans he)
        simp [location, endpoint, hk']
    have hwD' := (hn z _ _ hagree).mp hwD
    exact mem_iUnion.mpr ⟨i z, mem_iUnion.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem i hzt), hsub z ⟨⟨hwD, hwD'⟩, hwG⟩⟩⟩

private theorem space_compact : CompactSpace Space := by
  constructor
  have h : basic univ ∅ = (univ : Set Space) := by
    ext z
    change ((True ∧ True) ∧ ¬ False) ↔ True
    simp
  rw [← h]
  exact basic_compact prefix_univ fun x _ =>
    ⟨Space.point x, ⟨⟨trivial, trivial⟩, nofun⟩, Or.inl rfl⟩

private theorem space_locallyCompact : LocallyCompactSpace Space := by
  classical
  constructor
  intro z U hU
  obtain ⟨V, hVU, hVo, hzV⟩ := mem_nhds_iff.mp hU
  obtain ⟨C, F, hC, hF, hFr, hz, hCV⟩ := exists_basic hzV hVo
  let bad : Set Cantor := (Space.point ⁻¹' F) \ {location false z, location true z}
  have hbad : IsClosed bad := ((hF.preimage point_injective.injOn).subset sdiff_subset).isClosed
  obtain ⟨D, hD, hzD, hDC⟩ := exists_prefix_for_locations (hC.isClopen.isOpen.sdiff hbad)
    ⟨hz.1.1, fun h => h.2 (Or.inl rfl)⟩ ⟨hz.1.2, fun h => h.2 (Or.inr rfl)⟩
  have hzB : z ∈ basic D F := ⟨hzD, hz.2⟩
  refine ⟨basic D F, (basic_open hD hF hFr).mem_nhds hzB, ?_, basic_compact hD ?_⟩
  · exact (fun _ hw => hVU (hCV ⟨⟨(hDC hw.1.1).1, (hDC hw.1.2).1⟩, hw.2⟩))
  · intro x hx
    by_cases h : Space.point x ∈ F
    · have he : x = location false z ∨ x = location true z := by
        by_contra hne
        exact (hDC hx).2 ⟨h, hne⟩
      exact ⟨z, hzB, he.elim (fun hl => Or.inl hl.symm) (fun hr => Or.inr hr.symm)⟩
    · exact ⟨Space.point x, ⟨⟨hx, hx⟩, h⟩, Or.inl rfl⟩

private theorem point_continuous : Continuous Space.point := by
  classical
  apply space_basis.continuous_iff.mpr
  rintro _ ⟨C, F, hC, hF, _, rfl⟩
  have hpre : Space.point ⁻¹' basic C F = C \ (Space.point ⁻¹' F) := by
    ext x
    change (x ∈ C ∧ x ∈ C) ∧ Space.point x ∉ F ↔ _
    simp
  rw [hpre]
  exact hC.isClopen.isOpen.sdiff (hF.preimage point_injective.injOn).isClosed

private theorem exists_point_in_basic {C : Set Cantor} {F : Set Space}
    (hC : Prefix C) (hne : C.Nonempty) (hF : F.Finite) :
    ∃ x, Space.point x ∈ basic C F := by
  obtain ⟨x, hx, hnot⟩ := (hC.infinite hne).exists_notMem_finite
    (hF.preimage point_injective.injOn)
  exact ⟨x, ⟨⟨hx, hx⟩, hnot⟩⟩

private theorem point_dense : DenseRange Space.point := by
  apply dense_iff_inter_open.mpr
  rintro U hU ⟨z, hz⟩
  obtain ⟨C, F, hC, hF, _, hz, hsub⟩ := exists_basic hz hU
  obtain ⟨x, hx⟩ := exists_point_in_basic hC ⟨_, hz.1.1⟩ hF
  exact ⟨Space.point x, hsub hx, mem_range_self x⟩

private theorem space_baire : BaireSpace Space := by
  constructor
  intro U hUo hUd
  have hd (n : ℕ) : Dense (Space.point ⁻¹' U n) := by
    apply dense_iff_inter_open.mpr
    rintro V hV ⟨x, hx⟩
    obtain ⟨C, hC, hxC, hCV⟩ := exists_prefix hx hV
    have hopen := basic_open hC finite_empty (empty_subset _)
    have hne : (basic C ∅).Nonempty := ⟨Space.point x, ⟨⟨hxC, hxC⟩, nofun⟩⟩
    obtain ⟨_, ⟨hyC, hyU⟩, ⟨y, rfl⟩⟩ :=
      point_dense.inter_open_nonempty (basic C ∅ ∩ U n) (hopen.inter (hUo n))
        ((hUd n).inter_open_nonempty _ hopen hne)
    exact ⟨y, hCV hyC.1.1, hyU⟩
  have h := BaireSpace.baire_property (fun n => Space.point ⁻¹' U n)
    (fun n => (hUo n).preimage point_continuous) hd
  apply dense_iff_inter_open.mpr
  intro V hV hne
  obtain ⟨_, ⟨hxV, x, rfl⟩⟩ := point_dense.inter_open_nonempty V hV hne
  obtain ⟨y, hyV, hy⟩ := h.inter_open_nonempty (Space.point ⁻¹' V)
    (hV.preimage point_continuous) ⟨x, hxV⟩
  exact ⟨Space.point y, hyV, mem_iInter.mpr fun n => mem_iInter.mp hy n⟩

-- The added point and either of its locations have intersecting open neighborhoods.
private theorem continuous_eq_location {f : Space → ℝ} (hf : Continuous f)
    (z : Space) (b : Bool) : f z = f (Space.point (location b z)) := by
  by_contra hne
  obtain ⟨U, V, hU, hV, hz, hz', hd⟩ := t2_separation hne
  obtain ⟨C, F, hC, hF, _, hzC, hCU⟩ := exists_basic hz (hU.preimage hf)
  obtain ⟨D, G, hD, hG, _, hzD, hDV⟩ := exists_basic hz' (hV.preimage hf)
  have hloc : location b z ∈ C := by
    cases b
    · exact hzC.1.1
    · exact hzC.1.2
  obtain ⟨x, hx⟩ := exists_point_in_basic (hC.inter hD) ⟨_, hloc, hzD.1.1⟩ (hF.union hG)
  have hxU : f (Space.point x) ∈ U := hCU ⟨⟨hx.1.1.1, hx.1.1.1⟩, fun h => hx.2 (Or.inl h)⟩
  have hxV : f (Space.point x) ∈ V := hDV ⟨⟨hx.1.1.2, hx.1.1.2⟩, fun h => hx.2 (Or.inr h)⟩
  exact (Set.disjoint_left.mp hd) hxU hxV

private def trunc (x : Cantor) (n : ℕ) : Cantor :=
  fun k => if k < n then x k else false

private theorem dense_trunc (x : Cantor) : x ∈ closure (range (trunc x)) := by
  rw [mem_closure_iff]
  intro U hU hx
  obtain ⟨C, ⟨n, hn⟩, hxC, hCU⟩ := exists_prefix hx hU
  have ht : trunc x n ∈ C := (hn (trunc x n) x (fun k hk => if_pos hk)).mpr hxC
  exact ⟨trunc x n, hCU ht, mem_range_self n⟩

private theorem continuous_constant {f : Space → ℝ} (hf : Continuous f) (a b : Space) :
    f a = f b := by
  have hpoint (x : Cantor) : f (Space.point x) = f (Space.point (fun _ => false)) := by
    have ht (n : ℕ) : f (Space.point (trunc x n)) = f (Space.point (fun _ => false)) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        let e : Edge := ⟨n, fun k => x k⟩
        have hleft : endpoint e false = trunc x n := by
          funext k
          by_cases hk : k < n <;> simp [endpoint, e, trunc, hk]
        have hright : endpoint e (x n) = trunc x (n + 1) := by
          funext k
          by_cases hk : k < n
          · simp [endpoint, e, trunc, hk, hk.trans (Nat.lt_succ_self n)]
          · by_cases heq : k = n
            · subst k
              simp [endpoint, e, trunc]
            · have hkn : ¬ k < n + 1 := by omega
              simp [endpoint, e, trunc, hk, heq, hkn]
        calc
          f (Space.point (trunc x (n + 1))) = f (Space.point (endpoint e (x n))) :=
            congrArg (f ∘ Space.point) hright.symm
          _ = f (.edge e) := (continuous_eq_location hf (.edge e) (x n)).symm
          _ = f (Space.point (endpoint e false)) := continuous_eq_location hf (.edge e) false
          _ = f (Space.point (trunc x n)) := congrArg (f ∘ Space.point) hleft
          _ = f (Space.point (fun _ => false)) := ih
    have hclosed : IsClosed {y : Cantor | f (Space.point y) = f (Space.point (fun _ => false))} :=
      isClosed_eq (hf.comp point_continuous) continuous_const
    have hsub : range (trunc x) ⊆ {y : Cantor | f (Space.point y) = f (Space.point (fun _ => false))} := by
      rintro _ ⟨n, rfl⟩
      exact ht n
    exact closure_minimal hsub hclosed (dense_trunc x)
  calc
    f a = f (Space.point (location false a)) := continuous_eq_location hf a false
    _ = f (Space.point (fun _ => false)) := hpoint _
    _ = f (Space.point (location false b)) := (hpoint _).symm
    _ = f b := (continuous_eq_location hf b false).symm

end OMA.S_mo_359588

open OMA.S_mo_359588 in
theorem OMA.solution : type_of% @OMA.S_mo_359588.main := by
  intro h
  let : CompactSpace Space := space_compact
  let : T1Space Space := space_t1
  let : LocallyCompactSpace Space := space_locallyCompact
  let : SecondCountableTopology Space := space_secondCountable
  let : BaireSpace Space := space_baire
  let : Nontrivial Space :=
    ⟨⟨Space.point (fun _ => false), Space.point (fun _ => true), fun h =>
      Bool.false_ne_true (congrFun (Space.point.inj h) 0)⟩⟩
  obtain ⟨f, hf, a, b, hab⟩ := h Space
  exact hab (continuous_constant hf a b)
