import OMAReductions.R_opg_seymours_self_minor_conjecture_R2_H2_R2_H2_R3

-- Reduction opg-seymours-self-minor-conjecture.R2.H2.R2.H2.R3.H4.R1 of step opg-seymours-self-minor-conjecture.R2.H2.R2.H2.R3.H4
-- Credit: @treybeathard-jpg

namespace OMA.R_opg_seymours_self_minor_conjecture_R2_H2_R2_H2_R3_H4_R1

open OMA.S_opg_seymours_self_minor_conjecture
open scoped Classical

/-!
# Separating a common finite boundary from all moving boundaries

A region is an infinite component outside a finite vertex deletion. Its
boundary is its actual exterior neighborhood. A vertex is persistent
on a region if it touches every subregion. If every region can be
refined to make an additional internal vertex persistent, connected
finite branches through the successive vertices form a countable clique
minor. Otherwise a finite set D accounts for all persistent contacts
on a smaller region. Below that region we can move all other boundary
vertices inside any prescribed subregion.

Measure width by the size of the actual exterior boundary. Either a
minimum width k is attained below every subregion of one region, or
arbitrarily large uniform lower bounds can be forced. Both alternatives
allow two separated refinements at once with exact boundary intersection
D, and a nested sequence escaping every finite set with pairwise
boundary intersection D. In the second case each new width is a strict
lower barrier for all subsequent widths.

In every subregion a continuum of ends have precisely D as the set of
vertices adjacent to the selected component at every finite deletion.

The lemmas establish the structural assertions. Producing the model
in each of the two restricted classes is still open. The starting end
hypothesis and the three ambient graph assumptions come from Ethant35,
PR 264550. No assertion of historical priority is intended.
-/

/-- Every subregion contains two separately realizable minimum-width cuts. -/
def H1 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V), G.Connected →
    (¬∃ C : ℕ → Set V,
      (∀ i, (G.induce (C i)).Connected ∧ (C i).Nonempty) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      (∀ i j, i≠j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y)) →
    (∀ K : Finset V,
      {v | ∃ C : G.ComponentCompl K, v ∈ C ∧ (C : Set V).Finite}.Finite) →
    (∀ (K : Finset V) (C : G.ComponentCompl K), (C : Set V).Infinite →
      {x ∈ (C : Set V) | (G.neighborSet x ∩ (C : Set V)).Infinite}.Infinite) →
    (∀ (K : Finset V) (C : G.ComponentCompl K), (C : Set V).Infinite →
      ∃ e : (ℕ → Bool) ↪ G.end, (∀ f, (e f).val (Opposite.op K) = C) ∧
        ∀ F : Finset V, ∃ n : ℕ, ∀ f g : ℕ → Bool, (∀ i < n, f i = g i) →
          (e f).val (Opposite.op F) = (e g).val (Opposite.op F)) →
    let R := fun A : Set V => A.Infinite ∧ ∃ K : Finset V, ∃ C : G.ComponentCompl K, A = (C : Set V)
    let bd := fun A : Set V => {v | v ∉ A ∧ ∃ x ∈ A, G.Adj v x}
    ∀ U D : Set V, R U → D.Finite →
    (∀ B, R B → B ⊆ U → D ⊆ bd B) →
    (∀ B, R B → B ⊆ U → ∃ e : (ℕ → Bool) ↪ G.end, ∀ s,
      (∃ K : Finset V, B = SimpleGraph.ComponentCompl.supp ((e s).val (Opposite.op K))) ∧
      ∀ v, v ∈ D ↔ ∀ F : Finset V,
        ∃ x ∈ SimpleGraph.ComponentCompl.supp ((e s).val (Opposite.op F)), G.Adj v x) →
    ∀ k : ℕ, (bd U).ncard = k → (∀ B, R B → B ⊆ U → k ≤ (bd B).ncard) →
    let P := fun (_ : ℕ) (C : Set V) => (bd C).ncard = k
    ((∀ B, R B → B ⊆ U → ∀ F : Set V, F.Finite → ∀ n, ∃ C E,
      R C ∧ R E ∧ C ⊆ B ∧ E ⊆ B ∧ Disjoint (C ∪ E) F ∧
      Disjoint C E ∧ (∀ x ∈ C, ∀ y ∈ E, ¬ G.Adj x y) ∧
      bd C ∪ bd E ⊆ B ∪ D ∧ bd C ∩ bd E = D ∧ P n C ∧ P n E) ∧
    (∃ A : ℕ → Set V, A 0 = U ∧ Antitone A ∧
      (∀ n, R (A n) ∧ bd (A (n+1)) ⊆ A n ∪ D ∧
        P (bd (A n)).ncard (A (n+1))) ∧
      (∀ F : Set V, F.Finite → ∃ n, Disjoint (A n) F) ∧
      ∀ i j, i ≠ j → bd (A i) ∩ bd (A j) = D)) →
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B

/-- In each of two children, all further regions have width above the prescribed threshold. -/
def H2 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V), G.Connected →
    (¬∃ C : ℕ → Set V,
      (∀ i, (G.induce (C i)).Connected ∧ (C i).Nonempty) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      (∀ i j, i≠j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y)) →
    (∀ K : Finset V,
      {v | ∃ C : G.ComponentCompl K, v ∈ C ∧ (C : Set V).Finite}.Finite) →
    (∀ (K : Finset V) (C : G.ComponentCompl K), (C : Set V).Infinite →
      {x ∈ (C : Set V) | (G.neighborSet x ∩ (C : Set V)).Infinite}.Infinite) →
    (∀ (K : Finset V) (C : G.ComponentCompl K), (C : Set V).Infinite →
      ∃ e : (ℕ → Bool) ↪ G.end, (∀ f, (e f).val (Opposite.op K) = C) ∧
        ∀ F : Finset V, ∃ n : ℕ, ∀ f g : ℕ → Bool, (∀ i < n, f i = g i) →
          (e f).val (Opposite.op F) = (e g).val (Opposite.op F)) →
    let R := fun A : Set V => A.Infinite ∧ ∃ K : Finset V, ∃ C : G.ComponentCompl K, A = (C : Set V)
    let bd := fun A : Set V => {v | v ∉ A ∧ ∃ x ∈ A, G.Adj v x}
    ∀ U D : Set V, R U → D.Finite →
    (∀ B, R B → B ⊆ U → D ⊆ bd B) →
    (∀ B, R B → B ⊆ U → ∃ e : (ℕ → Bool) ↪ G.end, ∀ s,
      (∃ K : Finset V, B = SimpleGraph.ComponentCompl.supp ((e s).val (Opposite.op K))) ∧
      ∀ v, v ∈ D ↔ ∀ F : Finset V,
        ∃ x ∈ SimpleGraph.ComponentCompl.supp ((e s).val (Opposite.op F)), G.Adj v x) →
    let P := fun (n : ℕ) (C : Set V) => ∀ E, R E → E ⊆ C → n < (bd E).ncard
    ((∀ B, R B → B ⊆ U → ∀ F : Set V, F.Finite → ∀ n, ∃ C E,
      R C ∧ R E ∧ C ⊆ B ∧ E ⊆ B ∧ Disjoint (C ∪ E) F ∧
      Disjoint C E ∧ (∀ x ∈ C, ∀ y ∈ E, ¬ G.Adj x y) ∧
      bd C ∪ bd E ⊆ B ∪ D ∧ bd C ∩ bd E = D ∧ P n C ∧ P n E) ∧
    (∃ A : ℕ → Set V, A 0 = U ∧ Antitone A ∧
      (∀ n, R (A n) ∧ bd (A (n+1)) ⊆ A n ∪ D ∧
        P (bd (A n)).ncard (A (n+1))) ∧
      (∀ F : Set V, F.Finite → ∃ n, Disjoint (A n) F) ∧
      ∀ i j, i ≠ j → bd (A i) ∩ bd (A j) = D)) →
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B

lemma components {V : Type} [Infinite V] (G : SimpleGraph V) (hc : G.Connected)
    (hf : ∀ K : Finset V,
      {v | ∃ C : G.ComponentCompl K, v ∈ C ∧ (C : Set V).Finite}.Finite) :
    let R := fun A : Set V => A.Infinite ∧ ∃ K : Finset V, ∃ C : G.ComponentCompl K, A = (C : Set V)
    R Set.univ ∧ (∀ A, R A → (G.induce A).Connected) ∧
    (∀ A, R A → ∀ F : Set V, F.Finite → ∃ B, R B ∧ B ⊆ A ∧ Disjoint B F) ∧
    (∀ A, R A → {v | v ∉ A ∧ ∃ x ∈ A, G.Adj v x}.Finite) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨a⟩ := (inferInstance : Nonempty V)
    let K : Finset V := ∅
    have none (x : V) : x ∉ (K : Set V) := by simp [K]
    let φ : G →g G.induce (K : Set V)ᶜ :=
      { toFun := fun x => ⟨x, none x⟩
        map_rel' := fun h => h }
    refine ⟨Set.infinite_univ, K, G.componentComplMk (none a), ?_⟩
    symm
    apply Set.eq_univ_of_forall
    intro x
    refine ⟨none x, ?_⟩
    unfold SimpleGraph.componentComplMk
    rw [SimpleGraph.ConnectedComponent.eq]
    exact (hc x a).map φ
  · rintro _ ⟨_, K, C, rfl⟩
    let D : (G.induce (K : Set V)ᶜ).ConnectedComponent := C
    let ψ : D.toSimpleGraph →g G.induce (C : Set V) :=
      { toFun := fun z => ⟨z.val.val, z.val.property, z.property⟩
        map_rel' := fun h => h }
    apply D.connected_toSimpleGraph.map ψ
    rintro ⟨x, hx, e⟩
    exact ⟨⟨⟨x, hx⟩, e⟩, rfl⟩
  · rintro _ ⟨hi, K, C, rfl⟩ F hF
    let J := K ∪ hF.toFinset
    have hKJ : (K : Set V) ⊆ (J : Set V) := Finset.subset_union_left
    obtain ⟨x, hxC, hx⟩ := hi.exists_notMem_finite (J.finite_toSet.union (hf J))
    have hxJ : x ∉ (J : Set V) := fun h => hx (Or.inl h)
    let D : G.ComponentCompl J := G.componentComplMk hxJ
    have hxD : x ∈ D := G.componentComplMk_mem _
    refine ⟨(D : Set V), ⟨?_, J, D, rfl⟩, ?_, ?_⟩
    · exact fun hfD => hx (Or.inr ⟨D, hxD, hfD⟩)
    · exact (D.hom_eq_iff_le hKJ C).mp ((D.hom_eq_iff_not_disjoint hKJ C).mpr
        (Set.not_disjoint_iff.mpr ⟨x, hxD, hxC⟩))
    · apply Set.disjoint_left.mpr
      intro y hyD hyF
      exact SimpleGraph.ComponentCompl.notMem_of_mem (C := D) hyD
        (Finset.mem_union_right K (hF.mem_toFinset.mpr hyF))
  · rintro _ ⟨_, K, C, rfl⟩
    apply K.finite_toSet.subset
    rintro v ⟨hv, x, hx, hvx⟩
    by_contra h
    exact hv (SimpleGraph.ComponentCompl.mem_of_adj x v hx h hvx.symm)

lemma clean_region {V : Type} (G : SimpleGraph V) (R : Set V → Prop)
    (root : R Set.univ)
    (hconn : ∀ A, R A → (G.induce A).Connected)
    (avoid : ∀ A, R A → ∀ F : Set V, F.Finite → ∃ B, R B ∧ B ⊆ A ∧ Disjoint B F)
    (no : ¬∃ C : ℕ → Set V,
      (∀ i, (G.induce (C i)).Connected ∧ (C i).Nonempty) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      (∀ i j, i≠j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y)) :
    ∃ A, R A ∧ ∀ x ∈ A, ∀ B, R B → B ⊆ A →
      ∃ C, R C ∧ C ⊆ B ∧ ∀ y ∈ C, ¬ G.Adj x y := by
  classical
  by_contra! bad
  apply no
  -- Each vertex in the finite list touches every smaller region.
  let S := {s : Set V × Finset V // R s.1 ∧
    ∀ x ∈ s.2, ∀ B, R B → B ⊆ s.1 → ∃ y ∈ B, G.Adj x y}
  let A : S → Set V := fun s => s.val.1
  let F : S → Finset V := fun s => s.val.2
  have step (s : S) : ∃ (t : S) (D : Set V),
      ((G.induce D).Connected ∧ D.Nonempty) ∧ D ⊆ A s ∧
      (∀ x ∈ F s, ∃ y ∈ D, G.Adj x y) ∧
      A t ⊆ A s ∧ Disjoint (A t) D ∧ F s ⊆ F t ∧ ∃ x ∈ D, x ∈ F t := by
    obtain ⟨x,hx,Y,hY,hsub,hxY⟩ := bad (A s) s.property.1
    let v : A s := ⟨x,hx⟩
    have next : ∀ u : V, ∃ y : A s, u ∈ F s → G.Adj u y := by
      intro u
      by_cases hu : u ∈ F s
      · obtain ⟨y,hy,huy⟩ := s.property.2 u hu (A s) s.property.1 (Set.Subset.rfl)
        exact ⟨⟨y,hy⟩,fun _ => huy⟩
      · exact ⟨v,fun h => (hu h).elim⟩
    choose f hf using next
    have hn : (insert v ((F s).image f)).Nonempty := ⟨v, Finset.mem_insert_self _ _⟩
    obtain ⟨T,hT,hcon⟩ :=
      SimpleGraph.extend_finset_to_connected (hconn (A s) s.property.1).preconnected hn
    let D : Set V := Subtype.val '' (T : Set (A s))
    have hxD : x ∈ D := ⟨v,hT (Finset.mem_insert_self _ _),rfl⟩
    obtain ⟨Z,hZ,hZY,hdis⟩ := avoid Y hY D (T.finite_toSet.image _)
    have hZA : Z ⊆ A s := hZY.trans hsub
    have inv : ∀ u ∈ insert x (F s), ∀ B, R B → B ⊆ Z → ∃ y ∈ B, G.Adj u y := by
      intro u hu B hB hBZ
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hxY B hB (hBZ.trans hZY)
      · exact s.property.2 u hu B hB (hBZ.trans hZA)
    let t : S := ⟨(Z,insert x (F s)),hZ,inv⟩
    refine ⟨t,D,⟨?_,x,hxD⟩,?_,?_,hZA,hdis,Finset.subset_insert _ _,x,hxD,Finset.mem_insert_self _ _⟩
    · let φ : ((G.induce (A s)).induce (T : Set (A s))) →g (G.induce D) :=
        { toFun := fun z => ⟨z.val.val, z.val, z.property, rfl⟩
          map_rel' := fun h => h }
      apply hcon.map φ
      rintro ⟨_,y,hy,rfl⟩
      exact ⟨⟨y,hy⟩,rfl⟩
    · rintro _ ⟨y,_,rfl⟩
      exact y.property
    · intro u hu
      exact ⟨(f u).val, ⟨f u,hT (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f hu)),rfl⟩,
        hf u hu⟩
  choose next D spec using step
  let start : S := ⟨(Set.univ,∅),root,by simp⟩
  let s : ℕ → S := Nat.rec start (fun _ a => next a)
  let C := fun n => D (s n)
  have down : Antitone fun i => A (s i) :=
    antitone_nat_of_succ_le fun i => (spec (s i)).2.2.2.1
  have up : Monotone fun i => F (s i) :=
    monotone_nat_of_le_succ fun i => (spec (s i)).2.2.2.2.2.1
  have sep {i j : ℕ} (h : i < j) : Disjoint (C i) (C j) := by
    have sub : A (s j) ⊆ A (s (i+1)) := down (Nat.succ_le_iff.mpr h)
    have hd : Disjoint (A (s (i+1))) (C i) := (spec (s i)).2.2.2.2.1
    exact hd.symm.mono_right ((spec (s j)).2.1.trans sub)
  have edge {i j : ℕ} (h : i < j) : ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y := by
    obtain ⟨x,hx,hF⟩ := (spec (s i)).2.2.2.2.2.2
    have sub : F (s (i+1)) ⊆ F (s j) := up (Nat.succ_le_iff.mpr h)
    exact ⟨x,hx,(spec (s j)).2.2.1 x (sub hF)⟩
  refine ⟨C,fun i => (spec (s i)).1,?_,?_⟩
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact sep h
    · exact (sep h).symm
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact edge h
    · obtain ⟨x,hx,y,hy,hxy⟩ := edge h
      exact ⟨y,hy,x,hx,hxy.symm⟩

lemma stable_exterior {V : Type} (G : SimpleGraph V) (R : Set V → Prop)
    (avoid : ∀ A, R A → ∀ F : Set V, F.Finite → ∃ B, R B ∧ B ⊆ A ∧ Disjoint B F)
    (bfin : ∀ A, R A → {v | v ∉ A ∧ ∃ x ∈ A, G.Adj v x}.Finite)
    (A : Set V) (hA : R A)
    (clean : ∀ x ∈ A, ∀ B, R B → B ⊆ A →
      ∃ C, R C ∧ C ⊆ B ∧ ∀ y ∈ C, ¬ G.Adj x y) :
    let bd := fun B : Set V => {v | v ∉ B ∧ ∃ x ∈ B, G.Adj v x}
    ∃ U D : Set V, R U ∧ D.Finite ∧
      (∀ B, R B → B ⊆ U → D ⊆ bd B) ∧
      ∀ B, R B → B ⊆ U → ∀ F : Set V, F.Finite →
        ∃ C, R C ∧ C ⊆ B ∧ Disjoint C F ∧ bd C ⊆ B ∪ D := by
  classical
  intro bd
  let outside := fun B : Set V => bd B \ A
  have ex : ∃ n : ℕ, ∃ U, R U ∧ U ⊆ A ∧ (outside U).ncard = n :=
    ⟨_, A, hA, Set.Subset.rfl, rfl⟩
  obtain ⟨U, hU, hUA, hmin⟩ := Nat.find_spec ex
  have fin : (outside U).Finite := (bfin U hU).subset Set.sdiff_subset
  have mono {B : Set V} (hBU : B ⊆ U) : outside B ⊆ outside U := by
    rintro v ⟨⟨_, x, hx, hvx⟩, hv⟩
    exact ⟨⟨fun hu => hv (hUA hu), x, hBU hx, hvx⟩, hv⟩
  refine ⟨U, outside U, hU, fin, ?_, ?_⟩
  · intro B hB hBU
    have hle : (outside U).ncard ≤ (outside B).ncard :=
      hmin.le.trans (Nat.find_min' ex ⟨B, hB, hBU.trans hUA, rfl⟩)
    rw [← Set.eq_of_subset_of_ncard_le (mono hBU) hle fin]
    exact Set.sdiff_subset
  · intro B hB hBU F hF
    obtain ⟨E, hE, hEB, hEF⟩ := avoid B hB F hF
    have hEA := hEB.trans (hBU.trans hUA)
    have refine_all (S : Set V) (hs : S.Finite) (hSA : S ⊆ A) :
        ∃ C, R C ∧ C ⊆ E ∧ ∀ x ∈ S, ∀ y ∈ C, ¬ G.Adj x y := by
      induction S, hs using Set.Finite.induction_on with
      | empty => exact ⟨E, hE, Set.Subset.rfl, fun _ hx => hx.elim⟩
      | @insert x S _ _ ih =>
        obtain ⟨T, hT, hTE, hTS⟩ := ih (Set.subset_insert x S |>.trans hSA)
        obtain ⟨C, hC, hCT, hxC⟩ :=
          clean x (hSA (Set.mem_insert x S)) T hT (hTE.trans hEA)
        refine ⟨C, hC, hCT.trans hTE, ?_⟩
        rintro z (rfl | hz) y hy
        · exact hxC y hy
        · exact hTS z hz y (hCT hy)
    obtain ⟨C, hC, hCE, hclean⟩ :=
      refine_all (bd B ∩ A) ((bfin B hB).inter_of_left A) Set.inter_subset_right
    have hCB := hCE.trans hEB
    refine ⟨C, hC, hCB, hEF.mono_left hCE, ?_⟩
    rintro v ⟨hv, y, hy, hvy⟩
    by_cases hvB : v ∈ B
    · exact Or.inl hvB
    · have hvA : v ∉ A := fun ha => hclean v ⟨⟨hvB, y, hCB hy, hvy⟩, ha⟩ y hy hvy
      exact Or.inr (mono (hCB.trans hBU) ⟨⟨hv, y, hy, hvy⟩, hvA⟩)

lemma rank_split {V : Type} (R : Set V → Prop) (w : Set V → ℕ)
    (U : Set V) :
    (∃ T, R T ∧ T ⊆ U ∧ ∃ k : ℕ, ∀ B, R B → B ⊆ T →
      k ≤ w B ∧ ∃ C, R C ∧ C ⊆ B ∧ w C = k) ∨
    (∀ B, R B → B ⊆ U → ∀ n : ℕ, ∃ C, R C ∧ C ⊆ B ∧
      ∀ E, R E → E ⊆ C → n < w E) := by
  classical
  -- Failure of the second case already supplies a region inside U.
  apply or_iff_not_imp_right.mpr
  intro h
  push Not at h
  obtain ⟨A, hA, hAU, n, hn⟩ := h
  let P := fun m : ℕ => ∃ T, R T ∧ T ⊆ A ∧ ∀ B, R B → B ⊆ T → m ≤ w B
  have h0 : P 0 := ⟨A, hA, Set.Subset.rfl, fun _ _ _ => Nat.zero_le _⟩
  let k := Nat.findGreatest P n
  obtain ⟨T, hT, hTA, hlower⟩ := Nat.findGreatest_spec (Nat.zero_le n) h0
  refine ⟨T, hT, hTA.trans hAU, k, ?_⟩
  intro B hB hBT
  refine ⟨hlower B hB hBT, ?_⟩
  by_contra! hmiss
  have hnext : ∀ C, R C → C ⊆ B → k + 1 ≤ w C := by
    intro C hC hCB
    exact Nat.succ_le_of_lt (lt_of_le_of_ne (hlower C hC (hCB.trans hBT))
      (Ne.symm (hmiss C hC hCB)))
  obtain ⟨E, hE, hEB, hsmall⟩ := hn B hB (hBT.trans hTA)
  have hbound := (hnext E hE hEB).trans hsmall
  exact Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self k) hbound
    ⟨B, hB, hBT.trans hTA, hnext⟩

lemma descend {V : Type} [Countable V] (R : Set V → Prop) (bd : Set V → Set V)
    (U D : Set V) (hu : R U)
    (out : ∀ A, Disjoint (bd A) A)
    (fixed : ∀ B, R B → B ⊆ U → D ⊆ bd B)
    (P : Set V → Set V → Prop)
    (step : ∀ B, R B → B ⊆ U → ∀ F : Set V, F.Finite →
      ∃ C, R C ∧ C ⊆ B ∧ Disjoint C F ∧ bd C ⊆ B ∪ D ∧ P B C) :
    ∃ A : ℕ → Set V, A 0 = U ∧ Antitone A ∧
      (∀ n, R (A n) ∧ bd (A (n+1)) ⊆ A n ∪ D ∧ P (A n) (A (n+1))) ∧
      (∀ F : Set V, F.Finite → ∃ n, Disjoint (A n) F) ∧
      ∀ i j, i ≠ j → bd (A i) ∩ bd (A j) = D := by
  classical
  obtain ⟨E,hE⟩ := exists_surjective_nat (Finset V)
  let S := {B : Set V // R B ∧ B ⊆ U}
  have go (n : ℕ) (B : S) : ∃ C : S,
      C.val ⊆ B.val ∧ Disjoint C.val (E n : Set V) ∧
      bd C.val ⊆ B.val ∪ D ∧ P B.val C.val := by
    obtain ⟨C,hC,hCB,hdis,hbd,hP⟩ :=
      step B.val B.property.1 B.property.2 _ (E n).finite_toSet
    exact ⟨⟨C,hC,hCB.trans B.property.2⟩,hCB,hdis,hbd,hP⟩
  choose f hf using go
  let s : ℕ → S := Nat.rec ⟨U,hu,Set.Subset.rfl⟩ f
  let A := fun n => (s n).val
  have down : Antitone A := antitone_nat_of_succ_le fun i => (hf i (s i)).1
  have incl (i : ℕ) : D ⊆ bd (A i) :=
    fixed _ (s i).property.1 (s i).property.2
  have inter {i j : ℕ} (h : i < j) : bd (A i) ∩ bd (A j) = D := by
    refine Set.Subset.antisymm ?_ (Set.subset_inter (incl i) (incl j))
    cases j with
    | zero => omega
    | succ j =>
      rintro x ⟨hx,hy⟩
      rcases (hf j (s j)).2.2.1 hy with hz | hz
      · exact (Set.disjoint_left.mp (out (A i)) hx (down (Nat.le_of_lt_succ h) hz)).elim
      · exact hz
  refine ⟨A,rfl,down,fun n => ⟨(s n).property.1,(hf n (s n)).2.2⟩,?_,?_⟩
  · intro F hF
    obtain ⟨n,hn⟩ := hE hF.toFinset
    have hd : Disjoint (A (n+1)) (E n : Set V) := (hf n (s n)).2.1
    rw [hn,Set.Finite.coe_toFinset] at hd
    exact ⟨n+1,hd⟩
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact inter h
    · rw [Set.inter_comm]
      exact inter h

lemma split_region {V : Type} (G : SimpleGraph V)
    (many : ∀ (K : Finset V) (C : G.ComponentCompl K), (C : Set V).Infinite →
      ∃ e : (ℕ → Bool) ↪ G.end, ∀ f, (e f).val (Opposite.op K) = C) :
    let R := fun A : Set V => A.Infinite ∧ ∃ K : Finset V, ∃ C : G.ComponentCompl K, A = (C : Set V)
    ∀ A, R A → ∃ B C, R B ∧ R C ∧ B ⊆ A ∧ C ⊆ A ∧ Disjoint B C ∧
      ∀ x ∈ B, ∀ y ∈ C, ¬ G.Adj x y := by
  dsimp only
  rintro _ ⟨hi, K, C, rfl⟩
  obtain ⟨e, he⟩ := many K C hi
  let a : Bool → G.end := fun b => e (fun _ => b)
  have hne : a true ≠ a false := by
    intro h
    have hh : true = false := congrFun (e.injective h) 0
    cases hh
  have diff : ∃ J : Finset V, (a true).val (Opposite.op J) ≠ (a false).val (Opposite.op J) := by
    by_contra! h
    apply hne
    apply Subtype.ext
    funext j
    exact h j.unop
  obtain ⟨J, hJ⟩ := diff
  let L := K ∪ J
  let D : Bool → G.ComponentCompl L := fun b => (a b).val (Opposite.op L)
  have proj (b : Bool) (F : Finset V) (h : F ⊆ L) :
      (D b).hom (Finset.coe_subset.mpr h) = (a b).val (Opposite.op F) :=
    (a b).prop (CategoryTheory.opHomOfLE h)
  have hsep : D true ≠ D false := by
    intro h
    apply hJ
    rw [← proj true J Finset.subset_union_right, ← proj false J Finset.subset_union_right, h]
  have sub (b : Bool) : (D b : Set V) ⊆ (C : Set V) := by
    have hKL : K ⊆ L := Finset.subset_union_left
    exact ((D b).hom_eq_iff_le (Finset.coe_subset.mpr hKL) C).mp
      ((proj b K hKL).trans (he _))
  have inf (b : Bool) : (D b : Set V).Infinite :=
    G.end_componentCompl_infinite (a b) (Opposite.op L)
  have hd : Disjoint (D true : Set V) (D false : Set V) :=
    SimpleGraph.ComponentCompl.pairwise_disjoint hsep
  refine ⟨(D true : Set V), (D false : Set V), ⟨inf true, L, D true, rfl⟩,
    ⟨inf false, L, D false, rfl⟩, sub true, sub false, hd, ?_⟩
  intro x hx y hy hxy
  exact Set.disjoint_left.mp hd
    (SimpleGraph.ComponentCompl.mem_of_adj x y hx
      (SimpleGraph.ComponentCompl.notMem_of_mem hy) hxy) hy

/-- After specifying the width test we can satisfy it in two separated
subregions at once, with disjoint moving boundaries, avoiding any finite set. -/
lemma arrange {V : Type} [Countable V] (G : SimpleGraph V) (R : Set V → Prop)
    (bd : Set V → Set V) (hbd : ∀ B, bd B = {v | v ∉ B ∧ ∃ x ∈ B, G.Adj v x})
    (U D : Set V) (hu : R U)
    (fixed : ∀ B, R B → B ⊆ U → D ⊆ bd B)
    (refineCut : ∀ B, R B → B ⊆ U → ∀ F : Set V, F.Finite →
       ∃ C, R C ∧ C ⊆ B ∧ Disjoint C F ∧ bd C ⊆ B ∪ D)
    (divide : ∀ A, R A → ∃ B C, R B ∧ R C ∧ B ⊆ A ∧ C ⊆ A ∧ Disjoint B C ∧
      ∀ x ∈ B, ∀ y ∈ C, ¬ G.Adj x y)
    (P : ℕ → Set V → Prop)
    (attain : ∀ B, R B → B ⊆ U → ∀ n, ∃ C, R C ∧ C ⊆ B ∧ P n C) :
    (∀ B, R B → B ⊆ U → ∀ F : Set V, F.Finite → ∀ n, ∃ C E,
      R C ∧ R E ∧ C ⊆ B ∧ E ⊆ B ∧ Disjoint (C ∪ E) F ∧
      Disjoint C E ∧ (∀ x ∈ C, ∀ y ∈ E, ¬ G.Adj x y) ∧
      bd C ∪ bd E ⊆ B ∪ D ∧ bd C ∩ bd E = D ∧ P n C ∧ P n E) ∧
    (∃ A : ℕ → Set V, A 0 = U ∧ Antitone A ∧
      (∀ n, R (A n) ∧ bd (A (n+1)) ⊆ A n ∪ D ∧
        P (bd (A n)).ncard (A (n+1))) ∧
      (∀ F : Set V, F.Finite → ∃ n, Disjoint (A n) F) ∧
      ∀ i j, i ≠ j → bd (A i) ∩ bd (A j) = D) := by
  have out (A : Set V) : Disjoint (bd A) A := by
    rw [hbd]
    exact Set.disjoint_left.mpr fun _ hx ha => hx.1 ha
  have step (B : Set V) (hb : R B) (hbu : B ⊆ U) (F : Set V) (hf : F.Finite) (n : ℕ) :
      ∃ C, R C ∧ C ⊆ B ∧ Disjoint C F ∧ bd C ⊆ B ∪ D ∧ P n C := by
    obtain ⟨A,ha,hab,hd,hba⟩ := refineCut B hb hbu F hf
    obtain ⟨C,hc,hca,hp⟩ := attain A ha (hab.trans hbu) n
    refine ⟨C,hc,hca.trans hab,hd.mono_left hca,?_,hp⟩
    intro v hv
    by_cases hva : v ∈ A
    · exact Or.inl (hab hva)
    apply hba
    rw [hbd] at hv ⊢
    obtain ⟨_,x,hx,he⟩ := hv
    exact ⟨hva,x,hca hx,he⟩
  refine ⟨?_, descend R bd U D hu out fixed (fun B C => P (bd B).ncard C)
    (fun B hb hbu F hf => step B hb hbu F hf _)⟩
  intro B hb hbu F hf n
  obtain ⟨L,M,hl,hm,hlb,hmb,hsep,hno⟩ := divide B hb
  obtain ⟨C,hc,hcl,hcf,hbc,hpc⟩ := step L hl (hlb.trans hbu) F hf n
  obtain ⟨E,he,hem,hef,hbe,hpe⟩ := step M hm (hmb.trans hbu) F hf n
  refine ⟨C,E,hc,he,hcl.trans hlb,hem.trans hmb,Set.disjoint_union_left.mpr ⟨hcf,hef⟩,
    hsep.mono hcl hem,fun x hx y hy => hno x (hcl hx) y (hem hy),
    Set.union_subset (hbc.trans (Set.union_subset_union hlb Set.Subset.rfl))
      (hbe.trans (Set.union_subset_union hmb Set.Subset.rfl)),?_,hpc,hpe⟩
  refine Set.Subset.antisymm ?_ (Set.subset_inter (fixed _ hc (hcl.trans (hlb.trans hbu)))
    (fixed _ he (hem.trans (hmb.trans hbu))))
  rintro x ⟨hx,hy⟩
  rcases hbc hx with hxl|hxd
  · exact (hbe hy).resolve_left (Set.disjoint_left.mp hsep hxl)
  · exact hxd

lemma stream_paths {V : Type} [Countable V] (G : SimpleGraph V) (R : Set V → Prop)
    (bd : Set V → Set V) (B D : Set V) (hb : R B)
    (divide : ∀ A, R A → ∃ L M, R L ∧ R M ∧ L ⊆ A ∧ M ⊆ A ∧ Disjoint L M ∧
      ∀ x ∈ L, ∀ y ∈ M, ¬ G.Adj x y)
    (refineCut : ∀ A, R A → A ⊆ B → ∀ F : Set V, F.Finite →
       ∃ C, R C ∧ C ⊆ A ∧ Disjoint C F ∧ bd C ⊆ A ∪ D) :
    ∃ P : (ℕ → Bool) → ℕ → Set V, (∀ s, P s 0 = B ∧ Antitone (P s) ∧
      (∀ n, R (P s n) ∧ bd (P s (n+1)) ⊆ P s n ∪ D) ∧
      (∀ F : Finset V, ∃ n, Disjoint (P s n) (F : Set V))) ∧
      ∀ s t, s ≠ t → ∃ n, Disjoint (P s n) (P t n) := by
  classical
  obtain ⟨E,hE⟩ := exists_surjective_nat (Finset V)
  let S := {A : Set V // R A ∧ A ⊆ B}
  have split (a : S) : ∃ f : Bool → S,
      Disjoint (f false).val (f true).val ∧ ∀ b, (f b).val ⊆ a.val := by
    obtain ⟨L,M,hL,hM,hLa,hMa,hd,_⟩ := divide _ a.property.1
    let l : S := ⟨L,hL,hLa.trans a.property.2⟩
    let m : S := ⟨M,hM,hMa.trans a.property.2⟩
    refine ⟨fun b => cond b m l,hd,?_⟩
    intro b
    cases b
    · exact hLa
    · exact hMa
  choose child hc using split
  have go (n : ℕ) (a : S) (b : Bool) : ∃ c : S,
      c.val ⊆ (child a b).val ∧ Disjoint c.val (E n : Set V) ∧ bd c.val ⊆ a.val ∪ D := by
    obtain ⟨C,hC,hs,hd,hbd⟩ := refineCut _ (child a b).property.1
      (child a b).property.2 _ (E n).finite_toSet
    refine ⟨⟨C,hC,hs.trans (child a b).property.2⟩,hs,hd,hbd.trans ?_⟩
    rintro x (hx | hx)
    · exact Or.inl ((hc a).2 b hx)
    · exact Or.inr hx
  choose next hn using go
  let start : S := ⟨B,hb,Set.Subset.rfl⟩
  let path (s : ℕ → Bool) : ℕ → S := Nat.rec start (fun n a => next n a (s n))
  let P (s : ℕ → Bool) (n : ℕ) := (path s n).val
  have advance (s : ℕ → Bool) (n : ℕ) : path s (n+1) = next n (path s n) (s n) := rfl
  refine ⟨P,?_,?_⟩
  · intro s
    refine ⟨rfl,antitone_nat_of_succ_le ?_,?_,?_⟩
    · intro n
      exact (hn n (path s n) (s n)).1.trans ((hc (path s n)).2 (s n))
    · intro n
      exact ⟨(path s n).property.1,(hn n (path s n) (s n)).2.2⟩
    · intro F
      obtain ⟨n,rfl⟩ := hE F
      exact ⟨n+1,(hn n (path s n) (s n)).2.1⟩
  · intro s t hst
    by_contra! overlap
    have together (n : ℕ) (ha : path s n = path t n) : s n = t n := by
      have h : ¬Disjoint (child (path t n) (s n)).val (child (path t n) (t n)).val := by
        intro dis
        have left := (hn n (path s n) (s n)).1
        have right := (hn n (path t n) (t n)).1
        rw [← ha] at dis right
        apply overlap (n+1)
        unfold P
        rw [advance,advance,← ha]
        exact dis.mono left right
      have hsep := (hc (path t n)).1
      cases hs : s n <;> cases ht : t n <;> first | rfl | (rw [hs,ht] at h; exact (h hsep).elim) |
        (rw [hs,ht] at h; exact (h hsep.symm).elim)
    have same (n : ℕ) : path s n = path t n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [advance,advance,together n ih,ih]
    exact hst (funext fun n => together n (same n))

lemma path_end {V : Type} (G : SimpleGraph V) (P : ℕ → Set V)
    (anti : Antitone P)
    (reg : ∀ n, (P n).Infinite ∧ ∃ K : Finset V, ∃ C : G.ComponentCompl K, P n = (C : Set V))
    (escape : ∀ F : Finset V, ∃ n, Disjoint (P n) (F : Set V)) :
    ∃ e : G.end,
      (∀ F : Finset V, ∃ n, P n ⊆ (SimpleGraph.ComponentCompl.supp (e.val (Opposite.op F)))) ∧
      (∀ n, ∃ F : Finset V, P n = (SimpleGraph.ComponentCompl.supp (e.val (Opposite.op F)))) := by
  have pick (F : Finset V) : ∃ D : G.ComponentCompl F, ∃ n, P n ⊆ (D : Set V) := by
    obtain ⟨n, hn⟩ := escape F
    obtain ⟨K, C, he⟩ := (reg n).2
    rw [he] at hn
    have away (x : V) (hx : x ∈ C) : x ∉ (F : Set V) := Set.disjoint_left.mp hn hx
    let H : (G.induce (K : Set V)ᶜ).ConnectedComponent := C
    let φ : H.toSimpleGraph →g G.induce (F : Set V)ᶜ :=
      { toFun := fun z => ⟨z.val.val, away _ ⟨z.val.property, z.property⟩⟩
        map_rel' := fun h => h }
    obtain ⟨x, hx⟩ := C.nonempty
    refine ⟨G.componentComplMk (away x hx), n, ?_⟩
    rw [he]
    intro y hy
    refine ⟨away y hy, ?_⟩
    unfold SimpleGraph.componentComplMk
    rw [SimpleGraph.ConnectedComponent.eq]
    exact (H.connected_toSimpleGraph
      ⟨⟨y, hy.choose⟩, hy.choose_spec⟩ ⟨⟨x, hx.choose⟩, hx.choose_spec⟩).map φ
  choose D m hm using pick
  have common (i j : ℕ) : ∃ x, x ∈ P i ∧ x ∈ P j := by
    obtain ⟨x, hx⟩ := (reg (max i j)).1.nonempty
    exact ⟨x, anti (le_max_left i j) hx, anti (le_max_right i j) hx⟩
  refine ⟨⟨fun F => D F.unop, ?_⟩, fun F => ⟨m F, hm F⟩, ?_⟩
  · intro F H h
    change (D F.unop).hom (CategoryTheory.le_of_op_hom h) = D H.unop
    apply (SimpleGraph.ComponentCompl.hom_eq_iff_not_disjoint _ _ _).mpr
    obtain ⟨x, hx, hy⟩ := common (m F.unop) (m H.unop)
    exact Set.not_disjoint_iff.mpr ⟨x, hm _ hx, hm _ hy⟩
  · intro n
    obtain ⟨K, C, he⟩ := (reg n).2
    obtain ⟨x, hx, hy⟩ := common n (m K)
    rw [he] at hx
    have h : C = D K := SimpleGraph.ComponentCompl.pairwise_disjoint.eq
      (Set.not_disjoint_iff.mpr ⟨x, hx, hm K hy⟩)
    exact ⟨K, he.trans (congrArg (fun B : G.ComponentCompl K => (B : Set V)) h)⟩

lemma path_dominators {V : Type} (G : SimpleGraph V) (P : ℕ → Set V) (D : Set V)
    (e : G.end) (hd : ∀ n, D ⊆ {v | v ∉ P n ∧ ∃ x ∈ P n, G.Adj v x})
    (move : ∀ n, {v | v ∉ P (n+1) ∧ ∃ x ∈ P (n+1), G.Adj v x} ⊆ P n ∪ D)
    (anti : Antitone P)
    (escape : ∀ F : Finset V, ∃ n, Disjoint (P n) (F : Set V))
    (cof : ∀ F : Finset V, ∃ n, P n ⊆ (SimpleGraph.ComponentCompl.supp (e.val (Opposite.op F))))
    (real : ∀ n, ∃ F : Finset V, P n = (SimpleGraph.ComponentCompl.supp (e.val (Opposite.op F)))) :
    ∀ v, v ∈ D ↔ ∀ F : Finset V,
      ∃ x ∈ (SimpleGraph.ComponentCompl.supp (e.val (Opposite.op F))), G.Adj v x := by
  classical
  intro v
  constructor
  · intro hv F
    obtain ⟨n, hsub⟩ := cof F
    obtain ⟨x, hx, hvx⟩ := (hd n hv).2
    exact ⟨x, hsub hx, hvx⟩
  · intro hv
    obtain ⟨n, hesc⟩ := escape {v}
    have hnot : v ∉ P n := fun h => Set.disjoint_left.mp hesc h (Finset.mem_singleton_self _)
    obtain ⟨F, hF⟩ := real (n+1)
    obtain ⟨x, hx, hvx⟩ := hv F
    have hx' : x ∈ P (n+1) := by rw [hF]; exact hx
    exact (move n ⟨fun h => hnot (anti n.le_succ h), x, hx', hvx⟩).resolve_left hnot

lemma overlap {V : Type} {G : SimpleGraph V} (e : G.end) (F K : Finset V) :
    ¬ Disjoint (SimpleGraph.ComponentCompl.supp (e.val (Opposite.op F)))
      (SimpleGraph.ComponentCompl.supp (e.val (Opposite.op K))) := by
  classical
  let L := F ∪ K
  let D : G.ComponentCompl L := e.val (Opposite.op L)
  have sub (J : Finset V) (h : J ⊆ L) :
      (SimpleGraph.ComponentCompl.supp D) ⊆ (SimpleGraph.ComponentCompl.supp (e.val (Opposite.op J))) :=
    (D.hom_eq_iff_le (Finset.coe_subset.mpr h) _).mp (e.prop (CategoryTheory.opHomOfLE h))
  obtain ⟨x, hx⟩ := SimpleGraph.ComponentCompl.nonempty D
  exact Set.not_disjoint_iff.mpr ⟨x, sub F Finset.subset_union_left hx,
    sub K Finset.subset_union_right hx⟩

theorem main : H1 → H2 → OMA.R_opg_seymours_self_minor_conjecture_R2_H2_R2_H2_R3.H4 := by
  intro small large V instV infV G hc no hf high many
  let R := fun A : Set V => A.Infinite ∧ ∃ K : Finset V, ∃ C : G.ComponentCompl K, A = (C : Set V)
  let bd := fun A : Set V => {v | v ∉ A ∧ ∃ x ∈ A, G.Adj v x}
  let w := fun A => (bd A).ncard
  obtain ⟨hroot,hconn,havoid,hfin⟩ := components G hc hf
  obtain ⟨A,ha,hclean⟩ := clean_region G R hroot hconn havoid no
  obtain ⟨U,D,hu,hd,hfix,href⟩ := stable_exterior G R havoid hfin A ha hclean
  have hs := split_region G (fun K C hC => by
    obtain ⟨e,he,_⟩ := many K C hC
    exact ⟨e,he⟩)
  have common (B : Set V) (hb : R B) (hbu : B ⊆ U) :
      ∃ e : (ℕ → Bool) ↪ G.end, ∀ s,
        (∃ K : Finset V, B = SimpleGraph.ComponentCompl.supp ((e s).val (Opposite.op K))) ∧
        ∀ v, v ∈ D ↔ ∀ F : Finset V,
          ∃ x ∈ SimpleGraph.ComponentCompl.supp ((e s).val (Opposite.op F)), G.Adj v x := by
    obtain ⟨P,hp,sep⟩ := stream_paths G R bd B D hb hs
      (fun C hC hCB => href C hC (hCB.trans hbu))
    choose e he using fun s => path_end G (P s) (hp s).2.1
      (fun n => ((hp s).2.2.1 n).1) (hp s).2.2.2
    have inj : Function.Injective e := by
      intro s t heq
      by_contra h
      obtain ⟨n,hdn⟩ := sep s t h
      obtain ⟨F,hF⟩ := (he s).2 n
      obtain ⟨K,hK⟩ := (he t).2 n
      rw [hF,hK,heq] at hdn
      exact overlap (e t) F K hdn
    refine ⟨⟨e,inj⟩,?_⟩
    intro s
    obtain ⟨K,hK⟩ := (he s).2 0
    refine ⟨⟨K,(hp s).1.symm.trans hK⟩,?_⟩
    apply path_dominators G (P s) D (e s) _ (fun n => ((hp s).2.2.1 n).2)
      (hp s).2.1 (hp s).2.2.2 (he s).1 (he s).2
    intro n
    apply hfix _ ((hp s).2.2.1 n).1
    have sub : P s n ⊆ P s 0 := (hp s).2.1 (Nat.zero_le n)
    rw [(hp s).1] at sub
    exact sub.trans hbu
  rcases rank_split R w U with ⟨T,ht,htu,k,hk⟩ | hbig
  · obtain ⟨S,hS,hst,heq⟩ := (hk T ht Set.Subset.rfl).2
    have hsu := hst.trans htu
    have hfixS : ∀ B, R B → B ⊆ S → D ⊆ bd B :=
      fun B hB hBS => hfix B hB (hBS.trans hsu)
    apply small V G hc no hf high many S D hS hd hfixS
      (fun B hb hbs => common B hb (hbs.trans hsu)) k heq
      (fun B hB hBS => (hk B hB (hBS.trans hst)).1)
    exact arrange G R bd (fun _ => rfl) S D hS hfixS
      (fun B hB hBS => href B hB (hBS.trans hsu)) hs (fun _ C => w C = k)
      (fun B hB hBS _ => (hk B hB (hBS.trans hst)).2)
  · apply large V G hc no hf high many U D hu hd hfix common
    exact arrange G R bd (fun _ => rfl) U D hu hfix href hs
      (fun n C => ∀ E, R E → E ⊆ C → n < w E) hbig

end OMA.R_opg_seymours_self_minor_conjecture_R2_H2_R2_H2_R3_H4_R1
