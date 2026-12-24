import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R2_H3_R1


namespace BK.Lemma38

open SimpleGraph

noncomputable def potential {V : Type} (G : SimpleGraph V) (R : Set V) : ℤ :=
  18 * (R.ncard : ℤ) - 8 * ((G.induce R).edgeSet.ncard : ℤ)

theorem ncard_edges_eq_card {V : Type} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.edgeSet.ncard = G.edgeFinset.card := by
  rw [G.edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

theorem potential_even {V : Type} (G : SimpleGraph V) (R : Set V) :
    2 ∣ potential G R := by
  refine ⟨9 * (R.ncard : ℤ) - 4 * ((G.induce R).edgeSet.ncard : ℤ), ?_⟩
  unfold potential
  ring

theorem small_set_bound {V : Type} [Finite V] (G : SimpleGraph V) (R : Set V)
    (h₂ : 2 ≤ R.ncard) (h₄ : R.ncard ≤ 4) :
    24 ≤ potential G R ∧ (potential G R = 24 → R.ncard = 4 ∧ G.IsClique R) := by
  classical
  let _ : Fintype R := Fintype.ofFinite _
  have hcard : Fintype.card R = R.ncard := by rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hedge := (G.induce R).card_edgeFinset_le_card_choose_two
  rw [← ncard_edges_eq_card, hcard] at hedge
  have hChoosePairs : (2 : ℕ).choose 2 = 1 ∧ (3 : ℕ).choose 2 = 3 ∧ (4 : ℕ).choose 2 = 6 := by decide
  have bound : 24 ≤ potential G R := by
    unfold potential
    interval_cases h : R.ncard <;> simp only [hChoosePairs.1, hChoosePairs.2.1, hChoosePairs.2.2] at hedge <;> omega
  refine ⟨bound, fun hEq => ?_⟩
  have hR : R.ncard = 4 := by
    unfold potential at hEq
    interval_cases h : R.ncard <;> norm_num [hChoosePairs.1, hChoosePairs.2.1, hChoosePairs.2.2] at hedge hEq <;> omega
  refine ⟨hR, ?_⟩
  have htop : G.induce R = ⊤ := by
    apply SimpleGraph.edgeFinset_inj.mp
    apply Finset.eq_of_subset_of_card_le (SimpleGraph.edgeFinset_mono le_top)
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, ← ncard_edges_eq_card, hcard, hR]
    norm_num [Nat.choose]
    unfold potential at hEq
    rw [hR] at hEq
    omega
  intro a ha b hb hab
  have h := congrArg (fun K : SimpleGraph R => K.Adj ⟨a, ha⟩ ⟨b, hb⟩) htop
  exact h.mpr (fun he => hab (congrArg Subtype.val he))

/-- The two-edge estimate in Case 1 has a single surviving potential at k = 5. -/
theorem ore_witness_potential {V : Type} (G : SimpleGraph V) (S : Set V)
    {criticalEdges : ℕ}
    (hOre : 18 * S.ncard = 8 * criticalEdges + 10)
    (hAdded : criticalEdges ≤ (G.induce S).edgeSet.ncard + 2)
    (hMinimumIndex : 20 < potential G S) :
    potential G S = 26 ∧
      criticalEdges = (G.induce S).edgeSet.ncard + 2 ∧ S.ncard % 4 = 1 := by
  unfold potential at *
  omega

/-- The residue obstruction prevents the Ore witness from spanning the original set. -/
theorem ore_witness_ne_original {V : Type} (G : SimpleGraph V) {S R : Set V}
    (hS : potential G S = 26) (hR : potential G R ≤ 24) : S ≠ R := by
  rintro rfl
  omega

private def inducedEdges {V : Type} (G : SimpleGraph V) (S : Set V) : Set (Sym2 V) :=
  {e ∈ G.edgeSet | ∀ v ∈ e, v ∈ S}

private theorem mem_inducedEdges {V : Type} {G : SimpleGraph V} {S : Set V} {a b : V} :
    s(a, b) ∈ inducedEdges G S ↔ G.Adj a b ∧ a ∈ S ∧ b ∈ S := by
  simp [inducedEdges, Sym2.mem_iff, or_imp, forall_and]

theorem inducedEdges_card {V : Type} [Finite V] (G : SimpleGraph V) (S : Set V) :
    (inducedEdges G S).ncard = (G.induce S).edgeSet.ncard := by
  have h : Sym2.map (Subtype.val : S → V) '' (G.induce S).edgeSet = inducedEdges G S := by
    ext e
    induction e using Sym2.ind with
    | h a b =>
      rw [mem_inducedEdges]
      constructor
      · rintro ⟨e, he, heq⟩
        induction e using Sym2.ind with
        | h u v =>
          rw [Sym2.map_mk, Sym2.eq_iff] at heq
          change G.Adj u.val v.val at he
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨he, u.2, v.2⟩
          · exact ⟨he.symm, v.2, u.2⟩
      · rintro ⟨hab, ha, hb⟩
        exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hab, rfl⟩
  rw [← h, Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.coe_injective)]

open Set

noncomputable def cut {V : Type} (G : SimpleGraph V) (A B : Set V) : ℕ :=
  {p : V × V | p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2}.ncard

private theorem edge_count_union {V : Type} [Finite V] (G : SimpleGraph V) (A B : Set V) :
    ((G.induce (A ∪ B)).edgeSet.ncard : ℤ) + (G.induce (A ∩ B)).edgeSet.ncard =
      (G.induce A).edgeSet.ncard + (G.induce B).edgeSet.ncard + cut G (A \ B) (B \ A) := by
  let cutPairs : Set (V × V) := {p | p.1 ∈ A \ B ∧ p.2 ∈ B \ A ∧ G.Adj p.1 p.2}
  let edge : V × V → Sym2 V := fun p => s(p.1, p.2)
  have hInj : Set.InjOn edge cutPairs := by
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd h
    change a ∈ A \ B ∧ b ∈ B \ A ∧ G.Adj a b at hab
    change c ∈ A \ B ∧ d ∈ B \ A ∧ G.Adj c d at hcd
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact (hab.1.2 hcd.2.1.1).elim
  have hDisj : Disjoint (inducedEdges G A ∪ inducedEdges G B) (edge '' cutPairs) := by
    refine Set.disjoint_left.mpr ?_
    rintro e he ⟨⟨a,b⟩, hab, rfl⟩
    change a ∈ A \ B ∧ b ∈ B \ A ∧ G.Adj a b at hab
    rcases he with he | he
    · exact hab.2.1.2 (mem_inducedEdges.mp he).2.2
    · exact hab.1.2 (mem_inducedEdges.mp he).2.1
  have hUnion : inducedEdges G (A ∪ B) =
      (inducedEdges G A ∪ inducedEdges G B) ∪ edge '' cutPairs := by
    ext e
    induction e using Sym2.ind with
    | h a b =>
      simp only [Set.mem_union, mem_inducedEdges]
      constructor
      · rintro ⟨hab, ha, hb⟩
        by_cases haa : a ∈ A <;> by_cases hba : b ∈ A
        · exact Or.inl (Or.inl ⟨hab, haa, hba⟩)
        · have hbb := hb.resolve_left hba
          by_cases hab' : a ∈ B
          · exact Or.inl (Or.inr ⟨hab, hab', hbb⟩)
          · exact Or.inr ⟨(a,b), ⟨⟨haa,hab'⟩, ⟨hbb,hba⟩, hab⟩, rfl⟩
        · have hab' := ha.resolve_left haa
          by_cases hbb : b ∈ B
          · exact Or.inl (Or.inr ⟨hab, hab', hbb⟩)
          · exact Or.inr ⟨(b,a), ⟨⟨hba,hbb⟩, ⟨hab',haa⟩, hab.symm⟩,
              Sym2.eq_swap⟩
        · exact Or.inl (Or.inr ⟨hab, ha.resolve_left haa, hb.resolve_left hba⟩)
      · rintro ((⟨hab, ha, hb⟩ | ⟨hab, ha, hb⟩) | ⟨⟨x,y⟩, hxy, he⟩)
        · exact ⟨hab, Or.inl ha, Or.inl hb⟩
        · exact ⟨hab, Or.inr ha, Or.inr hb⟩
        · change x ∈ A \ B ∧ y ∈ B \ A ∧ G.Adj x y at hxy
          rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact ⟨hxy.2.2, Or.inl hxy.1.1, Or.inr hxy.2.1.1⟩
          · exact ⟨hxy.2.2.symm, Or.inr hxy.2.1.1, Or.inl hxy.1.1⟩
  have hInter : inducedEdges G A ∩ inducedEdges G B = inducedEdges G (A ∩ B) := by
    ext e
    induction e using Sym2.ind with
    | h a b => simp only [Set.mem_inter_iff, mem_inducedEdges]; tauto
  have hSum := Set.ncard_union_add_ncard_inter (inducedEdges G A) (inducedEdges G B)
  rw [hInter] at hSum
  rw [← inducedEdges_card, ← inducedEdges_card, ← inducedEdges_card, ← inducedEdges_card,
    hUnion, Set.ncard_union_eq hDisj, hInj.ncard_image]
  have hCut : cutPairs.ncard = cut G (A \ B) (B \ A) := rfl
  omega

theorem potential_union_inter {V : Type} [Finite V] (G : SimpleGraph V) (A B : Set V) :
    potential G (A ∪ B) + potential G (A ∩ B) +
      8 * (cut G (A \ B) (B \ A) : ℤ) = potential G A + potential G B := by
  have hv := Set.ncard_union_add_ncard_inter A B
  have he := edge_count_union G A B
  unfold potential
  omega

theorem potential_empty {V : Type} (G : SimpleGraph V) :
    potential G ∅ = 0 := by
  have h : (G.induce (∅ : Set V)).edgeSet = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    intro e
    induction e using Sym2.ind with
    | h a _ => exact a.property.elim
  rw [potential, h]; simp

theorem potential_singleton {V : Type} (G : SimpleGraph V) (x : V) :
    potential G {x} = 18 := by
  have h : (G.induce ({x} : Set V)).edgeSet = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    intro e
    induction e using Sym2.ind with
    | h a b =>
      have he : a = b := Subtype.ext ((mem_singleton_iff.mp a.2).trans
        (mem_singleton_iff.mp b.2).symm)
      subst b
      exact (G.induce _).irrefl
  rw [potential, h]; simp

theorem potential_disjoint_union {V : Type} [Finite V] (G : SimpleGraph V) {A B : Set V}
    (h : Disjoint A B) :
    potential G (A ∪ B) = potential G A + potential G B - 8 * (cut G A B : ℤ) := by
  have he := potential_union_inter G A B
  have hDiff {S T : Set V} (hd : Disjoint S T) : S \ T = S :=
    Set.Subset.antisymm Set.sdiff_subset (fun x hx => ⟨hx, Set.disjoint_left.mp hd hx⟩)
  rw [Set.disjoint_iff_inter_eq_empty.mp h, potential_empty, hDiff h, hDiff h.symm] at he
  omega

/-- The two Ore supports give a second minimum-size set with a three-vertex complement. -/
theorem second_minimum_set {V : Type} [Fintype V] (G : SimpleGraph V)
    {R Q A B : Set V} {a b : V}
    (hR : R.ncard % 4 = 0) (hQ : Q = Rᶜ)
    (hQcard : Q.ncard = 3) (hQpot : potential G Q = 30)
    (hA : A ⊆ R) (hB : B ⊆ R) (haA : a ∈ A) (haB : a ∈ B)
    (hbR : b ∈ R) (hbA : b ∉ A) (hbB : b ∉ B)
    (hAcard : A.ncard % 4 = 1) (hBcard : B.ncard % 4 = 1) (hAsize : 5 ≤ A.ncard)
    (hApot : potential G A = 26) (hBpot : potential G B = 26)
    (hCut : 5 ≤ cut G (A ∪ B) Q)
    (hLower : ∀ S : Set V, S ≠ univ → 5 ≤ S.ncard → 20 ≤ potential G S)
    (hIntersection : 2 ≤ (A ∩ B).ncard → 24 ≤ potential G (A ∩ B))
    (hSmallest : ∀ S : Set V, 5 ≤ S.ncard → S.ncard + 2 ≤ Fintype.card V →
      potential G S ≤ 24 → R.ncard ≤ S.ncard) :
    A ∩ B = {a} ∧
      ((A ∪ B) ∪ Q).ncard = R.ncard ∧
      (((A ∪ B) ∪ Q)ᶜ : Set V).ncard = 3 ∧
      potential G ((A ∪ B) ∪ Q) = 24 ∧ potential G (A ∪ B) = 34 := by
  have hProper : (A ∪ B) ∪ Q ≠ univ := by
    intro h
    have : b ∈ (A ∪ B) ∪ Q := h ▸ (mem_univ b)
    rcases this with (hb | hb) | hb
    · exact hbA hb
    · exact hbB hb
    · exact (hQ ▸ hb) hbR
  have hLarge : 5 ≤ ((A ∪ B) ∪ Q).ncard :=
    hAsize.trans (Set.ncard_le_ncard (fun _ hx => Or.inl (Or.inl hx)))
  have hUnionQ := potential_disjoint_union G
    (show Disjoint (A ∪ B) Q from hQ.symm ▸ disjoint_left.mpr
      (fun _ hx hy => hy (hx.elim (hA ·) (hB ·))))
  have hUnionAB := potential_union_inter G A B
  have hLift := hLower ((A ∪ B) ∪ Q) hProper hLarge
  have hInterSize : (A ∩ B).ncard = 1 := by
    have hp := Set.ncard_le_ncard (show ({a} : Set V) ⊆ A ∩ B from Set.singleton_subset_iff.mpr ⟨haA, haB⟩); rw [Set.ncard_singleton] at hp
    by_contra hn
    have h := hIntersection (by omega)
    omega
  obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp hInterSize
  have hxEq : a = x := Set.mem_singleton_iff.mp (hx ▸ (show a ∈ A ∩ B from ⟨haA,haB⟩))
  subst x
  have hInterPot : potential G (A ∩ B) = 18 := by rw [hx, potential_singleton]
  have hUnionCard := Set.ncard_union_add_ncard_inter A B
  have hRQ : R.ncard + Q.ncard = Fintype.card V := by
    rw [hQ, Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card]
  have hBoth : ((A ∪ B) ∪ Q).ncard = (A ∪ B).ncard + Q.ncard := by
    apply Set.ncard_union_eq (hs := Set.toFinite _) (ht := Set.toFinite _)
    rw [hQ]
    exact disjoint_left.mpr (fun _ hx hy => hy (hx.elim (hA ·) (hB ·)))
  have hCardLe := Set.ncard_le_ncard (show A ∪ B ⊆ R from fun _ h => h.elim (hA ·) (hB ·))
  have hCardGap : (A ∪ B).ncard + 3 ≤ R.ncard := by omega
  have hPotLe : potential G ((A ∪ B) ∪ Q) ≤ 24 := by omega
  have hCardGe := hSmallest _ hLarge (by omega) hPotLe
  have hCompl : ((A ∪ B) ∪ Q).ncard + (((A ∪ B) ∪ Q)ᶜ : Set V).ncard = Fintype.card V := by
    rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card]
  exact ⟨hx, by omega, by omega, by omega, by omega⟩

theorem cut_comm {V : Type} (G : SimpleGraph V) (A B : Set V) :
    cut G A B = cut G B A := by
  let E : Set (V × V) := {p | p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2}
  let F : Set (V × V) := {p | p.1 ∈ B ∧ p.2 ∈ A ∧ G.Adj p.1 p.2}
  have h : Prod.swap '' E = F := by
    ext p
    rcases p with ⟨x,y⟩
    constructor
    · rintro ⟨⟨u,v⟩, ⟨hu,hv,huv⟩, he⟩
      change (v,u) = (x,y) at he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨hv, hu, huv.symm⟩
    · rintro ⟨hx,hy,hxy⟩
      exact ⟨(y,x), ⟨hy,hx,hxy.symm⟩, rfl⟩
  change E.ncard = F.ncard
  rw [← h, Set.ncard_image_of_injective _ Prod.swap_injective]

theorem cut_singleton {V : Type} (G : SimpleGraph V) (A : Set V) (v : V) :
    cut G {v} A = (G.neighborSet v ∩ A).ncard := by
  let E : Set (V × V) := {p | p.1 ∈ ({v} : Set V) ∧ p.2 ∈ A ∧ G.Adj p.1 p.2}
  have h : (fun x => (v,x)) '' (G.neighborSet v ∩ A) = E := by
    ext p
    rcases p with ⟨a,b⟩
    constructor
    · rintro ⟨u, ⟨hu, huA⟩, he⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨rfl, huA, hu⟩
    · rintro ⟨h, hb, hab⟩
      obtain rfl := Set.mem_singleton_iff.mp h
      exact ⟨b, ⟨hab,hb⟩, rfl⟩
  change E.ncard = _
  rw [← h, Set.ncard_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]

theorem potential_add_vertex {V : Type} [Finite V] (G : SimpleGraph V)
    {A : Set V} {v : V} (hv : v ∉ A) :
    potential G (insert v A) = potential G A + 18 - 8 * ((G.neighborSet v ∩ A).ncard : ℤ) := by
  have h := potential_disjoint_union G
    (show Disjoint ({v} : Set V) A from disjoint_left.mpr
      (fun _ hs hx => hv ((Set.mem_singleton_iff.mp hs) ▸ hx)))
  rw [Set.singleton_union, potential_singleton, cut_singleton] at h
  omega

theorem potential_of_missing_one {V : Type} [Finite V] (G : SimpleGraph V) (v : V) :
    potential G ({v} : Set V)ᶜ = potential G univ - 18 + 8 * ((G.neighborSet v).ncard : ℤ) := by
  have h := potential_add_vertex G (A := ({v} : Set V)ᶜ) (v := v) (by simp)
  have hn : G.neighborSet v ∩ ({v} : Set V)ᶜ = G.neighborSet v := by
    apply Set.inter_eq_left.mpr
    intro x hx
    exact Set.mem_compl_singleton_iff.mpr (G.ne_of_adj hx).symm
  have hu : insert v (({v} : Set V)ᶜ) = univ := by
    ext x
    by_cases hx : x = v <;> simp [hx]
  rw [hn, hu] at h
  omega

theorem cut_degree_sum {V : Type} [Finite V] (G : SimpleGraph V) (A B : Set V)
    [Fintype A] : cut G A B = ∑ a : A, (G.neighborSet a ∩ B).ncard := by
  classical
  let Cuts := {p : V × V | p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2}
  let N : A → Type := fun a => ↥(G.neighborSet a ∩ B)
  let iN : ∀ a, Fintype (N a) := fun _ => Fintype.ofFinite _
  let e : Cuts ≃ (Σ a : A, N a) :=
    { toFun := fun p => ⟨⟨p.val.1,p.property.1⟩,⟨p.val.2,p.property.2.2,p.property.2.1⟩⟩
      invFun := fun p => ⟨(p.1.val,p.2.val),p.1.property,p.2.property.2,p.2.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun ⟨a,b⟩ => rfl }
  change Nat.card Cuts = _
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

theorem degree_sum_cut {V : Type} [Finite V] (G : SimpleGraph V) (A : Set V)
    [Fintype A] :
    (∑ a : A, (G.neighborSet a).ncard) =
      2 * (G.induce A).edgeSet.ncard + cut G A Aᶜ := by
  classical
  rw [cut_degree_sum G A Aᶜ]
  have hInside (a : A) : (G.induce A).degree a = (G.neighborSet a ∩ A).ncard := by
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset, ← Set.ncard_eq_toFinset_card']
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨hv,v.property⟩
    · rintro ⟨h,ha⟩
      exact ⟨⟨x,ha⟩,h,rfl⟩
  have hPart (a : A) :
      (G.neighborSet a).ncard = (G.neighborSet a ∩ A).ncard + (G.neighborSet a ∩ Aᶜ).ncard := by
    rw [← Set.ncard_union_eq (hs := Set.toFinite _) (ht := Set.toFinite _)
      (Set.disjoint_left.mpr (fun _ h₁ h₂ => h₂.2 h₁.2))]
    simp [← Set.inter_union_distrib_left]
  simp_rw [hPart, ← hInside, Finset.sum_add_distrib, SimpleGraph.sum_degrees_eq_twice_card_edges,
    ncard_edges_eq_card]
  
theorem potential_clique {V : Type} [Finite V] {G : SimpleGraph V}
    {S : Set V} (h : G.IsClique S) :
    potential G S = 18 * (S.ncard : ℤ) - 8 * (S.ncard.choose 2 : ℤ) := by
  classical
  let _ : Fintype S := Fintype.ofFinite _
  have he : G.induce S = ⊤ := by
    refine le_antisymm le_top ?_
    intro x y hxy
    exact h x.property y.property (fun he => hxy (Subtype.ext he))
  unfold potential
  rw [he, ncard_edges_eq_card, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

theorem potential_univ {V : Type} [Fintype V] (G : SimpleGraph V) :
    potential G Set.univ = 18 * (Fintype.card V : ℤ) - 8 * (G.edgeSet.ncard : ℤ) := by
  have h : inducedEdges G Set.univ = G.edgeSet := by ext; simp [inducedEdges]
  simp [potential, ← inducedEdges_card, h, Set.ncard_univ, Nat.card_eq_fintype_card]

theorem potential_univ_partition {V : Type} [Finite V] (G : SimpleGraph V) (R : Set V) :
    potential G Set.univ = potential G R + potential G Rᶜ - 8 * (cut G Rᶜ R : ℤ) := by
  have h := potential_disjoint_union G (show Disjoint R Rᶜ from Set.disjoint_left.mpr (fun _ hx hy => hy hx))
  rwa [Set.union_compl_self, cut_comm] at h

theorem potential_iso {V W : Type} {G : SimpleGraph V} {J : SimpleGraph W}
    {A : Set V} {B : Set W} (e : G.induce A ≃g J.induce B) :
    potential G A = potential J B := by
  have hV := Nat.card_congr e.toEquiv
  have hE := Nat.card_congr (SimpleGraph.Iso.mapEdgeSet e)
  simp only [Nat.card_coe_set_eq] at hV hE
  simp only [potential, hV, hE]

theorem potential_on_image {V W : Type} {G : SimpleGraph V} {J : SimpleGraph W}
    (f : V ↪ W) (hadj : ∀ x y, J.Adj (f x) (f y) ↔ G.Adj x y) (A : Set V) :
    potential J (f '' A) = potential G A := by
  symm
  apply potential_iso
  let e : A ≃ (f '' A : Set W) := Equiv.ofBijective
    (fun x => ⟨f x,⟨x,x.property,rfl⟩⟩)
    ⟨fun _ _ h => Subtype.ext (f.injective (congrArg Subtype.val h)),
      fun y => by
        obtain ⟨x,hx,he⟩ := y.property
        exact ⟨⟨x,hx⟩,Subtype.ext he⟩⟩
  exact ⟨e, fun {x y} => hadj x y⟩

end BK.Lemma38


namespace BK.Lemma38

open Set SimpleGraph
open OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R2
theorem proper_color {V : Type} (G : SimpleGraph V) (R : Set V) (hR : R ≠ univ)
    (hc : Classical.choose criticalSpec G) : (G.induce R).Colorable 4 := by
  rw [Classical.choose_spec criticalSpec] at hc
  rw [G.induce_eq_coe_induce_top]
  apply hc.2
  intro h
  exact hR (congrArg SimpleGraph.Subgraph.verts h)

theorem free_color {V : Type} [Finite V] (f : V → Fin 4) (S : Set V) (hS : S.ncard ≤ 3) :
    ∃ c, ∀ x ∈ S, f x ≠ c := by
  by_contra! h
  have he : f '' S = univ := eq_univ_of_forall fun c => by simpa [eq_comm] using h c
  have hle := Set.ncard_image_le (s := S) (f := f)
  simp [he, Set.ncard_univ, Nat.card_eq_fintype_card] at hle
  omega

theorem critical_degree {V : Type} [Finite V] (G : SimpleGraph V)
    (hG : Classical.choose criticalSpec G) (v : V) : 4 ≤  (G.neighborSet v).ncard := by
  classical
  by_contra! hv
  obtain ⟨f⟩ := proper_color G ({v}ᶜ) (by simp) hG
  let g (z : V) : Fin 4 := if h : z ≠ v then f ⟨z, h⟩ else 0
  obtain ⟨c, hc⟩ := free_color g (G.neighborSet v) (by omega)
  have hn := (Classical.choose_spec criticalSpec ▸ hG).1
  refine hn ⟨SimpleGraph.Coloring.mk (fun z => if z = v then c else g z) ?_⟩
  intro a b hab
  by_cases ha : a = v
  · subst a
    simpa [hab.ne.symm] using (hc b hab).symm
  by_cases hb : b = v
  · subst b
    simpa [ha] using hc a hab.symm
  simpa [g, ha, hb] using f.valid (show (G.induce ({v}ᶜ : Set V)).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)

theorem critical_witness {V : Type} [Finite V] (J : SimpleGraph V)
    (hJ : ¬ J.Colorable 4) : ∃ T : J.Subgraph, Classical.choose criticalSpec T.coe := by
  classical
  let S : Set J.Subgraph := {T | ¬ T.coe.Colorable 4}
  have hs : (⊤ : J.Subgraph) ∈ S := by
    intro h
    exact hJ (h.of_hom (SimpleGraph.Subgraph.topIso (G := J)).symm.toHom)
  obtain ⟨T, hT, hmin⟩ := (Finite.wellFounded_of_trans_of_irrefl (· < · : J.Subgraph → J.Subgraph → Prop)).has_min S ⟨⊤, hs⟩
  refine ⟨T, ?_⟩
  rw [Classical.choose_spec criticalSpec]
  refine ⟨hT, ?_⟩
  intro H hH
  by_contra hh
  let K := H.map T.hom
  have hle : K ≤ T := by simpa [K, SimpleGraph.Subgraph.map_hom_top] using
    (SimpleGraph.Subgraph.map_mono (f := T.hom) (show H ≤ ⊤ from le_top))
  have hKt : K < T := by
    refine lt_of_le_of_ne hle ?_
    intro he
    apply hH
    have hm : H.map T.hom = (⊤ : T.coe.Subgraph).map T.hom := by simpa [K] using he
    apply SimpleGraph.Subgraph.ext
    · have h := congrArg SimpleGraph.Subgraph.verts hm
      exact Set.image_injective.mpr T.hom_injective h
    · funext a b
      have h := congrArg (fun L : J.Subgraph => L.Adj (T.hom a) (T.hom b)) hm
      simp only [SimpleGraph.Subgraph.map_adj, Relation.Map, T.hom_injective.eq_iff, exists_eq_right_right] at h
      simpa using h
  exact hmin K (fun hc => hh (hc.of_hom (by
    refine { toFun := fun z => ⟨T.hom z, ⟨z, z.property, rfl⟩⟩, map_rel' := ?_ }
    intro a b hab
    exact ⟨a,b,hab,rfl,rfl⟩))) hKt

theorem critical_size {V : Type} [Fintype V] (G : SimpleGraph V)
    (hc : Classical.choose criticalSpec G) : 5 ≤ Fintype.card V := by
  have h := (Classical.choose_spec criticalSpec ▸ hc).1
  by_contra! hh
  exact h (G.colorable_of_fintype.mono (by omega))

noncomputable def augment {V : Type} (G : SimpleGraph V) (a b c : V) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromEdgeSet {s(a,b), s(a,c)}

theorem augment_edge {V : Type} {G : SimpleGraph V} {a b c x y : V}
    (h : (augment G a b c).Adj x y) :
    G.Adj x y ∨ s(x,y) = s(a,b) ∨ s(x,y) = s(a,c) := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (show s(x,y) ∈ ({s(a,b), s(a,c)} : Set (Sym2 V)) from h.1)

private theorem support_edges {V : Type} [Finite V] {G : SimpleGraph V} {R : Set V}
    {a b c : V} (T : ((augment G a b c).induce R).Subgraph) :
    let f : T.verts → V := fun v => v.val.val
    let A := f '' univ
    let E := Sym2.map f '' T.coe.edgeSet
    E ⊆ {e | e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ A} ∪ {s(a,b), s(a,c)} := by
  classical
  dsimp only
  rintro e ⟨e', he, rfl⟩
  induction e' using Sym2.ind with
  | h x y =>
    rcases augment_edge (show (augment G a b c).Adj x.val.val y.val.val from T.adj_sub he) with h | h | h
    · left
      refine ⟨h, fun z hz => ?_⟩
      rw [Sym2.map_mk, Sym2.mem_iff] at hz
      rcases hz with rfl | rfl
      · exact ⟨x, trivial, rfl⟩
      · exact ⟨y, trivial, rfl⟩
    · right
      exact Or.inl h
    · right
      exact Or.inr h

/-- A two-edge star obstruction on a set of potential at most 24 has a smaller Ore support. -/
theorem ore_support {V : Type} [Fintype V] (G : SimpleGraph V)
    (hMin : Classical.choose minimalSpec G) (hBounds : Classical.choose oreBoundsSpec)
    {R : Set V} (hR : R ≠ univ) (hRpot : potential G R ≤ 24)
    (hLower : ∀ S ⊆ R, 5 ≤ S.ncard → 20 < potential G S)
    {a b c : V} (hNo : ¬ ((augment G a b c).induce R).Colorable 4) :
    ∃ A ⊆ R, A ≠ R ∧ 5 ≤ A.ncard ∧ potential G A = 26 ∧ A.ncard % 4 = 1 ∧
      a ∈ A ∧ b ∈ A ∧ c ∈ A ∧ 2 ≤ (G.neighborSet a ∩ A).ncard := by
  classical
  obtain ⟨T, hT⟩ := critical_witness _ hNo
  let _ : Fintype T.verts := Fintype.ofFinite _
  let f : T.verts → V := fun v => v.val.val
  have hf : Function.Injective f := Subtype.val_injective.comp Subtype.val_injective
  let A := f '' (univ : Set T.verts)
  let E := Sym2.map f '' T.coe.edgeSet
  let D : Set (Sym2 V) := {s(a,b), s(a,c)}
  let E₀ : Set (Sym2 V) := {e | e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ A}
  have hE₀ : E₀.ncard = (G.induce A).edgeSet.ncard := by
    exact inducedEdges_card G A
  have hEA : E ⊆ E₀ ∪ D := support_edges T
  have hE : E.ncard = T.coe.edgeSet.ncard := Set.ncard_image_of_injective _ (Sym2.map.injective hf)
  have hACard : A.ncard = Fintype.card T.verts := by
    rw [Set.ncard_image_of_injective _ hf, Set.ncard_univ, Nat.card_eq_fintype_card]
  have hSize : 5 ≤ A.ncard := hACard.symm ▸ critical_size _ hT
  have hAR : A ⊆ R := by rintro _ ⟨v, _, rfl⟩; exact v.val.property
  have hLT : Fintype.card T.verts < Fintype.card V := by
    rw [← hACard, ← Nat.card_eq_fintype_card]
    exact (Set.ncard_le_ncard hAR).trans_lt (Set.ncard_lt_card hR)
  have hD : D.ncard ≤ 2 := by
    exact (Set.ncard_insert_le s(a,b) {s(a,c)}).trans (by simp)
  have hEdgeBound : T.coe.edgeSet.ncard ≤ (G.induce A).edgeSet.ncard + 2 := by
    rw [← hE, ← hE₀]
    exact (Set.ncard_le_ncard hEA).trans ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left hD _))
  have hPot := hLower A hAR hSize
  have hNotBad := hMin
  rw [Classical.choose_spec minimalSpec] at hNotBad
  have hNotBadT := hNotBad.2 T.verts T.coe (by
    simp only [Classical.choose_spec lexSpec, Classical.choose_spec keySpec]
    exact Prod.Lex.left _ _ hLT)
  rw [Classical.choose_spec badSpec] at hNotBadT
  have hOre : Classical.choose oreSpec T.coe := by
    by_contra h
    apply hNotBadT
    refine ⟨hT, h, ?_⟩
    rw [← hACard]
    unfold potential at hPot
    omega
  rw [Classical.choose_spec oreBoundsSpec] at hBounds
  have hTot := (hBounds T.verts T.coe univ hOre).1
  rw [← hACard] at hTot
  obtain ⟨hPotA, hCount, hMod⟩ := ore_witness_potential G A hTot hEdgeBound hPot
  have hDmem : ∀ e ∈ D, e ∈ E := by
    intro e he
    by_contra hn
    have hsub : E ⊆ E₀ ∪ (D \ {e}) := by
      intro z hz
      rcases hEA hz with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, fun heq => hn ((Set.mem_singleton_iff.mp heq) ▸ hz)⟩
    have hle := (Set.ncard_le_ncard hsub).trans (Set.ncard_union_le _ _)
    have hminus := Set.ncard_sdiff_singleton_add_one he
    omega
  obtain ⟨e₁, he₁, eq₁⟩ := hDmem s(a,b) (by simp [D])
  obtain ⟨e₂, he₂, eq₂⟩ := hDmem s(a,c) (by simp [D])
  have hEnds {e : Sym2 T.verts} {u v : V} (he : Sym2.map f e = s(u,v)) :
      ∃ z : T.verts, f z = u ∧ v ∈ A := by
    induction e using Sym2.ind with
    | h x y =>
      rw [Sym2.map_mk, Sym2.eq_iff] at he
      rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨x,rfl,⟨y,trivial,rfl⟩⟩
      · exact ⟨y,rfl,⟨x,trivial,rfl⟩⟩
  obtain ⟨v, hv, hb⟩ := hEnds eq₁
  obtain ⟨_, _, hc⟩ := hEnds eq₂
  have ha : a ∈ A := ⟨v,trivial,hv⟩
  have hNeighbors : f '' T.coe.neighborSet v ⊆ (G.neighborSet a ∩ A) ∪ {b,c} := by
    rintro _ ⟨z,hz,rfl⟩
    rcases augment_edge (show (augment G a b c).Adj (f v) (f z) from T.adj_sub hz) with h | h | h
    · exact Or.inl ⟨hv ▸ h, ⟨z,trivial,rfl⟩⟩
    all_goals
      right
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_,he⟩ | ⟨_,he⟩
      · simp [he]
      · exact ((T.coe.ne_of_adj hz) (hf (hv.trans he.symm))).elim
  have hDeg := critical_degree T.coe hT v
  have hLe := (Set.ncard_le_ncard hNeighbors).trans (Set.ncard_union_le _ _)
  rw [Set.ncard_image_of_injective _ hf] at hLe
  have hPair : ({b,c} : Set V).ncard ≤ 2 :=
    (Set.ncard_insert_le b {c}).trans (by simp)
  exact ⟨A, hAR, ore_witness_ne_original G hPotA hRpot, hSize, hPotA, hMod, ha, hb, hc, by omega⟩

end BK.Lemma38


namespace BK.Lemma38

open Set SimpleGraph
open OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R2
noncomputable section

private abbrev rho {V : Type} (G : SimpleGraph V) (R : Set V) : ℤ := potential G R
abbrev C {V : Type} {G : SimpleGraph V} {R : Set V}
    (f : (G.induce R).Coloring (Fin 4)) := ↥(Classical.choose colorsSpec f)

abbrev YVert {V : Type} {G : SimpleGraph V} {R : Set V}
    (f : (G.induce R).Coloring (Fin 4)) := ↥(Rᶜ : Set V) ⊕ C f

abbrev outside {V : Type} {G : SimpleGraph V} {R : Set V}
    {f : (G.induce R).Coloring (Fin 4)} (W : Set (YVert f)) : Set V :=
  {x | ∃ u : ↥(Rᶜ : Set V), ↑u = x ∧ Sum.inl u ∈ W}

abbrev omitted {V : Type} {G : SimpleGraph V} {R : Set V}
    (f : (G.induce R).Coloring (Fin 4)) (W : Set (YVert f)) : Set V :=
  {x | ∃ v : R, ↑v = x ∧ ∀ c : C f, Sum.inr c ∈ W → f v ≠ c}

abbrev X {V : Type} {G : SimpleGraph V} {R : Set V}
    (f : (G.induce R).Coloring (Fin 4)) : Set (YVert f) := range Sum.inr

theorem active_color {V : Type} {G : SimpleGraph V} {R : Set V}
    (f : (G.induce R).Coloring (Fin 4)) (v : R) (u : ↥(Rᶜ : Set V))
    (h : G.Adj v u) : f v ∈ Classical.choose colorsSpec f := by
  rw [Classical.choose_spec colorsSpec]
  refine ⟨v, ?_, rfl⟩
  rw [Classical.choose_spec borderSpec]
  exact ⟨v.2, u, u.2, h⟩

set_option maxHeartbeats 1200000 in
theorem color_part_potential {V : Type} [Finite V] {G : SimpleGraph V} {R : Set V}
    (f : (G.induce R).Coloring (Fin 4)) (W : Set (YVert f)) (h : (W ∩ X f).Nonempty) :
    18 ≤ rho (Classical.choose replaceSpec f) (W ∩ X f) ∧
      (2 ≤ (W ∩ X f).ncard → 24 ≤ rho (Classical.choose replaceSpec f) (W ∩ X f)) := by
  classical
  let Z := W ∩ X f
  let _ : Fintype Z := Fintype.ofFinite _
  let Y := Classical.choose replaceSpec f
  have hX : (X f).ncard = (Classical.choose colorsSpec f).ncard := by
    dsimp only [X]
    rw [← Set.image_univ, Set.ncard_image_of_injective _ Sum.inr_injective,
      Set.ncard_univ, Nat.card_coe_set_eq]
  have hZ : Z.ncard ≤ 4 := by
    have h₁ : Z.ncard ≤ (X f).ncard := Set.ncard_le_ncard inter_subset_right
    have h₂ := Set.ncard_le_card (Classical.choose colorsSpec f)
    rw [Nat.card_fin] at h₂
    omega
  have hp : 1 ≤ Z.ncard := h.ncard_pos
  have hv : Fintype.card Z = Z.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have he : (Y.induce Z).edgeSet.ncard ≤ Z.ncard.choose 2 := by
    let _ : DecidableRel (Y.induce Z).Adj := Classical.decRel _
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, ← hv]
    exact SimpleGraph.card_edgeFinset_le_card_choose_two
  change 18 ≤ rho Y Z ∧ (2 ≤ Z.ncard → 24 ≤ rho Y Z)
  dsimp only [rho, potential]
  have h₁ : Nat.choose 1 2 = 0 := by decide
  have h₂ : Nat.choose 2 2 = 1 := by decide
  have h₃ : Nat.choose 3 2 = 3 := by decide
  have h₄ : Nat.choose 4 2 = 6 := by decide
  interval_cases Z.ncard <;> (try simp only [h₁,h₂,h₃,h₄] at he) <;> constructor <;> omega

abbrev Y {V : Type} {G : SimpleGraph V} {R : Set V}
    (f : (G.induce R).Coloring (Fin 4)) := Classical.choose replaceSpec f

theorem outside_all {V : Type} {G : SimpleGraph V} {R : Set V}
    (f : (G.induce R).Coloring (Fin 4)) {W : Set (YVert f)}
    (h : outside (f := f) W ∪ R = univ) (u : (Rᶜ : Set V)) : Sum.inl u ∈ W := by
  have hu : u.val ∈ outside (f := f) W ∪ R := h.symm ▸ trivial
  obtain ⟨v,hv,hvW⟩ := hu.resolve_right u.property
  have he : u = v := Subtype.ext hv.symm
  exact he ▸ hvW

theorem full_of_potential_lift {V : Type} [Fintype V] (G : SimpleGraph V)
    {R S : Set V} {i : ℕ} (hR : 5 ≤ R.ncard) (hRS : R ⊆ S)
    (hRhi : potential G R ≤ 4 + 8 * ((i : ℤ) + 1)) (hRmax : potential G R ≤ 24)
    (hLocal : ∀ U : Set V, 5 ≤ U.ncard → U.ncard + 2 ≤ Fintype.card V →
      4 + 8 * (i : ℤ) < potential G U)
    (hG : 6 ≤ potential G univ) (hDeg : ∀ v, 4 ≤ (G.neighborSet v).ncard)
    (hLift : potential G S ≤ potential G R - 8) : S = univ := by
  classical
  have hs : 5 ≤ S.ncard := hR.trans (Set.ncard_le_ncard hRS)
  by_contra hp
  have hcard := Set.ncard_lt_card hp
  rw [Nat.card_eq_fintype_card] at hcard
  by_cases hh : S.ncard + 2 ≤ Fintype.card V
  · have := hLocal S hs hh
    omega
  · have hComp := Set.ncard_add_ncard_compl S
    rw [Nat.card_eq_fintype_card] at hComp
    have he : Sᶜ.ncard = 1 := by omega
    obtain ⟨v,hv⟩ := Set.ncard_eq_one.mp he
    have hS : S = ({v} : Set V)ᶜ := compl_injective (by simpa using hv)
    rw [hS, potential_of_missing_one] at hLift
    have := hDeg v
    omega

theorem color_part_le_four {V : Type} {G : SimpleGraph V} {R : Set V}
    (f : (G.induce R).Coloring (Fin 4)) (W : Set (YVert f)) :
    (W ∩ X f).ncard ≤ 4 := by
  classical
  have hX : (X f).ncard = (Classical.choose colorsSpec f).ncard := by
    dsimp only [X]
    rw [← Set.image_univ, Set.ncard_image_of_injective _ Sum.inr_injective,
      Set.ncard_univ, Nat.card_coe_set_eq]
  exact (Set.ncard_le_ncard inter_subset_right).trans (by
    rw [hX]
    have hc : Nat.card (Fin 4) = 4 := Nat.card_fin 4
    exact (Set.ncard_le_card _).trans_eq hc)

theorem color_part_clique {V : Type} {G : SimpleGraph V} {R : Set V}
    (f : (G.induce R).Coloring (Fin 4)) (W : Set (YVert f)) :
    (Y f).IsClique (W ∩ X f) := by
  rintro _ ⟨_, ⟨x,rfl⟩⟩ _ ⟨_, ⟨y,rfl⟩⟩ h
  change (Classical.choose replaceSpec f).Adj (Sum.inr x) (Sum.inr y)
  rw [Classical.choose_spec replaceSpec]
  exact fun he => h (congrArg Sum.inr he)

theorem color_part_potential_three {V : Type} [Finite V] {G : SimpleGraph V} {R : Set V}
    (f : (G.induce R).Coloring (Fin 4)) (W : Set (YVert f))
    (h : (W ∩ X f).ncard = 3) : potential (Y f) (W ∩ X f) = 30 := by
  classical
  let U := W ∩ X f
  let _ : Fintype U := Fintype.ofFinite _
  have hc : (Y f).induce U = ⊤ := by
    apply le_antisymm le_top
    intro a b hab
    exact color_part_clique f W a.property b.property
      (fun he => hab (Subtype.ext he))
  have hU : Fintype.card U = U.ncard := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  unfold potential
  rw [hc, ncard_edges_eq_card, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, hU]
  rw [show U.ncard = 3 from h]
  decide

/-- The index-one boundary certificate supplies a pair that can be separated by Basic. -/
theorem two_active_colors {V : Type} [Finite V] {G : SimpleGraph V} {R : Set V}
    (certificate : ∀ (V : Type) [DecidableEq V] (B : Finset V) (w : V → ℕ) (i : ℕ),
      3 ≤ B.card → (∀ x ∈ B, 1 ≤ w x) → 5 ≤ ∑ x ∈ B, w x → (i = 1 ∨ i = 2) →
      (∃ E T : Finset V, E ⊆ B ∧ T ⊆ B ∧ (E.card = 0 ∨ E.card = 2) ∧
        (T.card = 0 ∨ T.card = 3) ∧ (E.Nonempty → i = 2) ∧
        (∀ x ∈ E ∩ T, 2 ≤ w x) ∧
        ∀ C ⊆ B, 2 ≤ C.card → (E.Nonempty → ¬ E ⊆ C) → (T.Nonempty → ¬ T ⊆ C) →
          i ≤ ∑ x ∈ B \ C, w x) ∨
      (i = 2 ∧ B.card = 3 ∧ ∃ x ∈ B, 2 ≤ w x ∧ ∀ y ∈ B.erase x, w y = 1))
    (hBorder : 3 ≤ (Classical.choose borderSpec G R).ncard)
    (hAdd : ∀ x y : R, (Classical.choose addSpec (G.induce R) x y).Colorable 4) :
    ∃ f : (G.induce R).Coloring (Fin 4), 2 ≤ (Classical.choose colorsSpec f).ncard := by
  classical
  let _ : Fintype (Classical.choose borderSpec G R) := Fintype.ofFinite _
  let B := (Classical.choose borderSpec G R).toFinset
  have hB : 3 ≤ B.card := by
    dsimp only [B]
    rwa [← Set.ncard_eq_toFinset_card']
  have hSum : 5 ≤ ∑ _x ∈ B, (5 : ℕ)  := by rw [Finset.sum_const_nat (fun _ _ => rfl)]; omega
  rcases certificate V B (fun _ => 5) 1 hB (by simp) hSum (Or.inl rfl) with h | h
  · obtain ⟨E,T,_,hTB,_,ht,hE,_,hCert⟩ := h
    have hEn : ¬ E.Nonempty := by simpa using hE
    have hTn : T.Nonempty := by
      by_contra hn
      have hb := hCert B Finset.Subset.rfl (by omega) (fun h => (hEn h).elim)
        (fun h => (hn h).elim)
      simp at hb
    have hT : T.card = 3 := ht.resolve_left (by have := hTn.card_pos; omega)
    obtain ⟨x,hx⟩ := hTn
    have hErase : (T.erase x).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx]; omega)
    obtain ⟨y,hy⟩ := hErase
    have hyx := (Finset.mem_erase.mp hy).1
    have hxB : x ∈ Classical.choose borderSpec G R := Set.mem_toFinset.mp (hTB hx)
    have hyB : y ∈ Classical.choose borderSpec G R := Set.mem_toFinset.mp (hTB (Finset.mem_of_mem_erase hy))
    obtain ⟨hxR,u,hu,huAdj⟩ := Classical.choose_spec borderSpec ▸ hxB
    obtain ⟨hyR,v,hv,hvAdj⟩ := Classical.choose_spec borderSpec ▸ hyB
    let xR : R := ⟨x,hxR⟩
    let yR : R := ⟨y,hyR⟩
    obtain ⟨g⟩ := hAdd xR yR
    rw [Classical.choose_spec addSpec] at g
    let f : (G.induce R).Coloring (Fin 4) := g.comp ⟨id, fun h => Or.inl h⟩
    have hxy : f xR ≠ f yR :=
      g.valid (Or.inr ⟨rfl, fun h => hyx (congrArg Subtype.val h.symm)⟩)
    have hSub : ({f xR, f yR} : Set (Fin 4)) ⊆ Classical.choose colorsSpec f := by
      rintro _ (rfl | rfl)
      · exact active_color f xR ⟨u,hu⟩ huAdj
      · exact active_color f yR ⟨v,hv⟩ hvAdj
    exact ⟨f, (Set.ncard_pair hxy).symm ▸ Set.ncard_le_ncard hSub⟩
  · omega

theorem ore_of_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (h : (Classical.choose oreSpec) G) : (Classical.choose oreSpec) H := by
  rw [Classical.choose_spec oreSpec] at *
  intro P base step
  let Q := fun U (K : SimpleGraph U) => ∀ Z (D : SimpleGraph Z), (K ≃g D) → P Z D
  apply h Q _ _ W H f
  · intro U K hc Z D g
    rw [Classical.choose_spec completeSpec] at hc
    obtain ⟨hc⟩ := hc
    apply base
    rw [Classical.choose_spec completeSpec]
    exact ⟨g.symm.trans hc⟩
  · intro M N U A B K x y z S e ha hb hxy hl hr hm hn hmn Z D g
    refine step M N Z A B D x y z S (e.trans g.toEquiv)
      (ha M A (SimpleGraph.Iso.refl : A ≃g A)) (hb N B (SimpleGraph.Iso.refl : B ≃g B)) hxy hl hr ?_ ?_ ?_
    · intro a b
      exact (g.map_rel_iff).trans (hm a b)
    · intro a b
      exact (g.map_rel_iff).trans (hn a b)
    · intro a b
      exact (g.map_rel_iff).trans (hmn a b)
theorem omitted_cut_pos {V : Type} [Finite V] {G : SimpleGraph V} {R : Set V}
    (f : (G.induce R).Coloring (Fin 4)) (W : Set (YVert f))
    (hOut : outside (f := f) W ∪ R = univ)
    (hMiss : ∃ c : C f, Sum.inr c ∉ W) :
    1 ≤ cut G (outside (f := f) W) (omitted f W) := by
  obtain ⟨c,hc⟩ := hMiss
  have unpack (d : Fin 4) (hd : d ∈ Classical.choose colorsSpec f) :
      ∃ v : R, v.val ∈ Classical.choose borderSpec G R ∧ f v = d := by
    rw [Classical.choose_spec colorsSpec] at hd
    exact hd
  obtain ⟨v,hv,hcEq⟩ := unpack c.val c.property
  rw [Classical.choose_spec borderSpec] at hv
  obtain ⟨_,u,hu,hedge⟩ := hv
  let uQ : (Rᶜ : Set V) := ⟨u,hu⟩
  have hou : u ∈ outside (f := f) W := ⟨uQ,rfl,outside_all f hOut uQ⟩
  have hov : v.val ∈ omitted f W := by
    refine ⟨v,rfl,fun d hd he => ?_⟩
    have hdc : d = c := Subtype.ext (he.symm.trans hcEq)
    exact hc (hdc ▸ hd)
  have h := Set.ncard_le_ncard (show ({(u,v.val)} : Set (V × V)) ⊆
    {p | p.1 ∈ outside (f := f) W ∧ p.2 ∈ omitted f W ∧ G.Adj p.1 p.2} from
      Set.singleton_subset_iff.mpr ⟨hou,hov,hedge.symm⟩)
  rwa [Set.ncard_singleton] at h

/-- Potential accounting narrows the critical witness to two possibilities. -/
theorem replacement_cases {V : Type} [Fintype V] (G : SimpleGraph V) {R : Set V}
    (f : (G.induce R).Coloring (Fin 4))
    (hBasic : Classical.choose basicSpec G)
    (hR : R ≠ univ) (hs : 5 ≤ R.ncard)
    (hLocal : ∀ U : Set V, 5 ≤ U.ncard → U.ncard + 2 ≤ Fintype.card V →
      4 + 8 * (if potential G R ≤ 20 then (1 : ℤ) else 2) < potential G U)
    (hRpot : potential G R ≤ 24) (hG : 6 ≤ potential G univ)
    (hTwo : 2 ≤ (Classical.choose colorsSpec f).ncard) :
    Classical.choose completeSpec (Y f) 5 ∨
      ∃ T : (Y f).Subgraph, Classical.choose criticalSpec T.coe ∧
        T.IsInduced ∧ Classical.choose oreSpec T.coe ∧
        outside (f := f) T.verts ∪ R = univ ∧ (T.verts ∩ X f).ncard = 1 ∧
        cut G (outside (f := f) T.verts) (omitted f T.verts) = 1 ∧ 20 < potential G R := by
  classical
  have hB := hBasic
  rw [Classical.choose_spec basicSpec] at hB
  have hRne : R.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have hr := hB.2.2.2.2.2.2.2.1 R hRne hR f
  rw [Classical.choose_spec replacementFactsSpec] at hr
  obtain ⟨_,hCompare,hExist,hComplete⟩ := hr
  obtain ⟨T,hCrit,hTen,hNX,hAlt⟩ := hExist
  let W := T.verts
  let Z := W ∩ X f
  let m := cut G (outside (f := f) W) (omitted f W)
  have hlift := hCompare W
  change Classical.choose rhoSpec G (outside (f := f) W ∪ R) ≤
    Classical.choose rhoSpec (Y f) W - Classical.choose rhoSpec (Y f) Z +
      Classical.choose rhoSpec G R - 8 * (Classical.choose cutSpec G
        (outside (f := f) W) (omitted f W) : ℤ) at hlift
  simp only [Classical.choose_spec rhoSpec, Classical.choose_spec cutSpec] at hlift
  change potential G (outside (f := f) W ∪ R) ≤
    potential (Y f) W - potential (Y f) Z + potential G R - 8 * (m : ℤ) at hlift
  rw [Classical.choose_spec rhoSpec] at hTen
  change potential (Y f) W ≤ 10 at hTen
  obtain ⟨hZ18,hZ24⟩ := color_part_potential f W hNX
  change 18 ≤ potential (Y f) Z at hZ18
  change 2 ≤ Z.ncard → 24 ≤ potential (Y f) Z at hZ24
  have hDeg : ∀ v, 4 ≤ (G.neighborSet v).ncard := by
    simpa only [Classical.choose_spec degreeSpec] using hB.1
  have hFull : outside (f := f) W ∪ R = univ := by
    by_cases h : potential G R ≤ 20
    · have hl := hLocal
      simp only [if_pos h] at hl
      exact full_of_potential_lift G (i := 1) hs Set.subset_union_right (by omega)
        hRpot hl hG hDeg (by omega)
    · have hl := hLocal
      simp only [if_neg h] at hl
      exact full_of_potential_lift G (i := 2) hs Set.subset_union_right (by omega)
        hRpot hl hG hDeg (by omega)
  rw [hFull] at hlift
  have hAlt' : (T.IsInduced ∧ Classical.choose oreSpec T.coe) ∨ potential (Y f) W ≤ 4 := by
    simpa only [Classical.choose_spec rhoSpec, potential] using hAlt hs
  have hBlack : Z.Nonempty := hNX
  by_cases hZsmall : Z.ncard = 1
  · obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp hZsmall
    have hxZ : x ∈ Z := hx.symm ▸ Set.mem_singleton _
    obtain ⟨c, rfl⟩ := hxZ.2
    have hMiss : ∃ d : C f, Sum.inr d ∉ W := by
      by_contra! ha
      have hSub : X f ⊆ Z := fun x ⟨d,hd⟩ => hd ▸ ⟨ha d, ⟨d,rfl⟩⟩
      have he := Set.ncard_le_ncard hSub
      have hX : (X f).ncard = (Classical.choose colorsSpec f).ncard := by
        dsimp only [X]
        rw [← Set.image_univ, Set.ncard_image_of_injective _ Sum.inr_injective,
          Set.ncard_univ, Nat.card_coe_set_eq]
      omega
    have hm : 1 ≤ m := omitted_cut_pos f W hFull hMiss
    have hZrho : potential (Y f) Z = 18 := hx.symm ▸ potential_singleton _ _
    have hGood : T.IsInduced ∧ Classical.choose oreSpec T.coe := hAlt'.resolve_right (by omega)
    have hmEq : m = 1 := by omega
    have hR20 : 20 < potential G R := by omega
    exact Or.inr ⟨T,hCrit,hGood.1,hGood.2,hFull,hZsmall,hmEq,hR20⟩
  · have hn : 1 ≤ Z.ncard := hBlack.ncard_pos
    have hBound := hZ24 (by omega)
    have hGood : T.IsInduced ∧ Classical.choose oreSpec T.coe := hAlt'.resolve_right (by omega)
    have hAll : W = univ := by
      apply Set.eq_univ_of_forall
      rintro (u | c)
      · exact outside_all f hFull u
      · by_contra hMiss
        have hm : 1 ≤ m := omitted_cut_pos f W hFull ⟨c,hMiss⟩
        omega
    have hTop : T = ⊤ := by
      apply SimpleGraph.Subgraph.ext
      · exact hAll
      · funext a b
        apply propext
        exact ⟨T.adj_sub, fun h => hGood.1 (show a ∈ W by rw [hAll]; trivial) (show b ∈ W by rw [hAll]; trivial) h⟩
    subst T
    left
    -- The vertex set of the top subgraph is the original vertex type.
    apply hComplete (by
      simpa only [Classical.choose_spec rhoSpec, potential] using hRpot.trans (by decide : (24 : ℤ) ≤ 26))
    exact ore_of_iso (SimpleGraph.Subgraph.topIso (G := Y f)) hGood.2

end

end BK.Lemma38


namespace BK.Lemma38

open Set SimpleGraph
open OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R2
private theorem three_list_choice (a b c d e f : Fin 4)
    (h : a = b ∨ c = d ∨ e = f ∨
      ¬ (a = c ∧ b = d ∨ a = d ∧ b = c) ∨
      ¬ (a = e ∧ b = f ∨ a = f ∧ b = e)) :
    ∃ x y z : Fin 4, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      x ≠ a ∧ x ≠ b ∧ y ≠ c ∧ y ≠ d ∧ z ≠ e ∧ z ≠ f := by
  let P : Fin 3 → Finset (Fin 4) := ![{a,b},{c,d},{e,f}]
  let L : Fin 3 → Finset (Fin 4) := fun i => Finset.univ \ P i
  have hP (i : Fin 3) : (P i).card ≤ 2 := by
    fin_cases i
    · change ({a,b} : Finset (Fin 4)).card ≤ 2; exact (Finset.card_insert_le _ _).trans (by simp)
    · change ({c,d} : Finset (Fin 4)).card ≤ 2; exact (Finset.card_insert_le _ _).trans (by simp)
    · change ({e,f} : Finset (Fin 4)).card ≤ 2; exact (Finset.card_insert_le _ _).trans (by simp)
  have hL (i : Fin 3) : 2 ≤ (L i).card := by
    have hi := hP i
    dsimp [L]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hIncl (i : Fin 3) (s : Finset (Fin 3)) (hi : i ∈ s) : L i ⊆ s.biUnion L :=
    fun _ hx => Finset.mem_biUnion.mpr ⟨i,hi,hx⟩
  have hThree : 3 ≤ ((Finset.univ : Finset (Fin 3)).biUnion L).card := by
    by_contra! hb
    have hEq (i : Fin 3) : L i = Finset.univ.biUnion L :=
      Finset.eq_of_subset_of_card_le (hIncl i Finset.univ (Finset.mem_univ i)) (by have := hL i; omega)
    have hNe (i : Fin 3) : (P i).card = 2 := by
      have he := congrArg Finset.card (hEq i)
      dsimp only [L] at he
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin] at he
      change 4 - (P i).card = (Finset.univ.biUnion L).card at he
      have := hL i
      rw [hEq i] at this
      have hp := hP i
      omega
    have hab : a ≠ b := Finset.card_pair_eq_two_iff.mp (hNe 0)
    have hcd : c ≠ d := Finset.card_pair_eq_two_iff.mp (hNe 1)
    have hef : e ≠ f := Finset.card_pair_eq_two_iff.mp (hNe 2)
    have hP0 (i : Fin 3) : P 0 = P i := by
      have he := (hEq 0).trans (hEq i).symm
      have hh := congrArg (fun s => Finset.univ \ s) he
      simpa only [L, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using hh
    have ordered {a b c d : Fin 4} (hn : a ≠ b) (he : ({a,b} : Finset (Fin 4)) = {c,d}) :
        a = c ∧ b = d ∨ a = d ∧ b = c := by
      have ha : a = c ∨ a = d := by
        have ha : a ∈ ({c,d} : Finset (Fin 4)) := he ▸ (by simp)
        simpa using ha
      have hb : b = c ∨ b = d := by
        have hb : b ∈ ({c,d} : Finset (Fin 4)) := he ▸ (by simp)
        simpa using hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact (hn (ha.trans hb.symm)).elim
      · exact Or.inl ⟨ha,hb⟩
      · exact Or.inr ⟨ha,hb⟩
      · exact (hn (ha.trans hb.symm)).elim
    rcases h with h | h | h | h | h
    · exact hab h
    · exact hcd h
    · exact hef h
    · exact h (ordered hab (hP0 1))
    · exact h (ordered hab (hP0 2))
  have hHall (s : Finset (Fin 3)) : s.card ≤ (s.biUnion L).card := by
    by_cases hSmall : s.card ≤ 2
    · by_cases hs : s.Nonempty
      · obtain ⟨i,hi⟩ := hs
        exact hSmall.trans ((hL i).trans (Finset.card_le_card (hIncl i s hi)))
      · simp [Finset.not_nonempty_iff_eq_empty.mp hs]
    · have hMax : s.card ≤ 3 := by simpa using Finset.card_le_univ s
      have hEq : s = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_univ,Fintype.card_fin]; omega)
      exact hMax.trans (hEq.symm ▸ hThree)
  obtain ⟨g, hg, hgL⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective L).mp hHall
  have h0 : g 0 ≠ a ∧ g 0 ≠ b := by simpa [L,P] using hgL 0
  have h1 : g 1 ≠ c ∧ g 1 ≠ d := by simpa [L,P] using hgL 1
  have h2 : g 2 ≠ e ∧ g 2 ≠ f := by simpa [L,P] using hgL 2
  exact ⟨g 0,g 1,g 2,fun he => (show (0 : Fin 3) ≠ 1 by decide) (hg he),
    fun he => (show (0 : Fin 3) ≠ 2 by decide) (hg he),
    fun he => (show (1 : Fin 3) ≠ 2 by decide) (hg he),h0.1,h0.2,h1.1,h1.2,h2.1,h2.2⟩

structure TriangleBoundary {V : Type} (G : SimpleGraph V) (R : Set V) where
  q : Fin 3 ↪ V
  p : Fin 3 → Fin 2 → R
  q_range : range q = Rᶜ
  p_injective : ∀ i, Function.Injective (p i)
  neighbors : ∀ (i : Fin 3) (v : R), G.Adj (q i) v ↔ ∃ j, p i j = v

theorem TriangleBoundary.color_pairs {V : Type} {G : SimpleGraph V} {R : Set V}
    (T : TriangleBoundary G R) (hn : ¬ G.Colorable 4)
    (f : (G.induce R).Coloring (Fin 4)) :
    (∀ i, f (T.p i 0) ≠ f (T.p i 1)) ∧
      ∀ i j, ({f (T.p i 0), f (T.p i 1)} : Set (Fin 4)) =
        {f (T.p j 0), f (T.p j 1)} := by
  classical
  let a := f (T.p 0 0)
  let b := f (T.p 0 1)
  let c := f (T.p 1 0)
  let d := f (T.p 1 1)
  let e := f (T.p 2 0)
  let g := f (T.p 2 1)
  have h : ¬ (a = b ∨ c = d ∨ e = g ∨
        ¬ (a = c ∧ b = d ∨ a = d ∧ b = c) ∨
        ¬ (a = e ∧ b = g ∨ a = g ∧ b = e)) := by
    intro hBad
    obtain ⟨x,y,z,hxy,hxz,hyz,hxa,hxb,hyc,hyd,hze,hzf⟩ := three_list_choice _ _ _ _ _ _ hBad
    let col : Fin 3 → Fin 4 := ![x,y,z]
    have hCol : Function.Injective col := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp [col, hxy, hxz, hyz, Ne.symm hxy, Ne.symm hxz, Ne.symm hyz] at h ⊢
    have hAvoid : ∀ i j, col i ≠ f (T.p i j) := by
      intro i j
      fin_cases i <;> fin_cases j <;> assumption
    let i (v : V) (hv : v ∉ R) : Fin 3 := Classical.choose (show v ∈ range T.q from T.q_range.symm ▸ hv)
    have hi (v : V) (hv : v ∉ R) : T.q (i v hv) = v := Classical.choose_spec
      (show v ∈ range T.q from T.q_range.symm ▸ hv)
    apply hn
    refine ⟨Coloring.mk (fun v => if hv : v ∈ R then f ⟨v,hv⟩ else col (i v hv)) ?_⟩
    intro u v huv
    by_cases hu : u ∈ R <;> by_cases hv : v ∈ R
    · simpa [hu,hv] using f.valid (show (G.induce R).Adj ⟨u,hu⟩ ⟨v,hv⟩ from huv)
    · simp only [dif_pos hu, dif_neg hv]
      obtain ⟨j,hj⟩ := (T.neighbors (i v hv) ⟨u,hu⟩).mp (by rw [hi v hv]; exact huv.symm)
      exact (hj ▸ hAvoid (i v hv) j).symm
    · simp only [dif_neg hu, dif_pos hv]
      obtain ⟨j,hj⟩ := (T.neighbors (i u hu) ⟨v,hv⟩).mp (by rw [hi u hu]; exact huv)
      exact hj ▸ hAvoid (i u hu) j
    · simp only [dif_neg hu, dif_neg hv]
      intro he
      apply huv.ne
      rw [← hi u hu, ← hi v hv, hCol he]
  push Not at h
  obtain ⟨hab,hcd,heg,hac,hae⟩ := h
  have h₁ : ({a,b} : Set (Fin 4)) = {c,d} := by
    rcases hac with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · rw [h₁, h₂]
    · rw [h₁, h₂]; exact Set.pair_comm _ _
  have h₂ : ({a,b} : Set (Fin 4)) = {e,g} := by
    rcases hae with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · rw [h₁, h₂]
    · rw [h₁, h₂]; exact Set.pair_comm _ _
  constructor
  · intro i
    fin_cases i <;> assumption
  · suffices hBase : ∀ i, ({a,b} : Set (Fin 4)) = {f (T.p i 0), f (T.p i 1)} by
      exact fun i j => (hBase i).symm.trans (hBase j)
    intro i
    fin_cases i
    · rfl
    · exact h₁
    · exact h₂

def TriangleBoundary.pair {V : Type} {G : SimpleGraph V} {R : Set V}
    (T : TriangleBoundary G R) (i : Fin 3) : Set R :=
  {T.p i 0, T.p i 1}

theorem TriangleBoundary.mem_pair {V : Type} {G : SimpleGraph V} {R : Set V}
    (T : TriangleBoundary G R) {i : Fin 3} {v : R} :
    v ∈ T.pair i ↔ ∃ j, T.p i j = v := by
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  · rintro ⟨j,rfl⟩
    fin_cases j <;> simp [pair]

theorem TriangleBoundary.distinct_colors_of_pair {V : Type} {G : SimpleGraph V} {R : Set V}
    (T : TriangleBoundary G R) (hn : ¬ G.Colorable 4)
    (f : (G.induce R).Coloring (Fin 4)) (i : Fin 3) {x y : R}
    (hx : x ∈ T.pair i) (hy : y ∈ T.pair i) (hne : x ≠ y) : f x ≠ f y := by
  obtain ⟨u,rfl⟩ := T.mem_pair.mp hx
  obtain ⟨v,rfl⟩ := T.mem_pair.mp hy
  have h := (T.color_pairs hn f).1 i
  fin_cases u <;> fin_cases v
  · exact (hne rfl).elim
  · exact h
  · exact h.symm
  · exact (hne rfl).elim

theorem TriangleBoundary.image_pair_eq {V : Type} {G : SimpleGraph V} {R : Set V}
    (T : TriangleBoundary G R) (hn : ¬ G.Colorable 4)
    (f : (G.induce R).Coloring (Fin 4)) (i j : Fin 3) :
    f '' T.pair i = f '' T.pair j := by
  simpa only [pair, Set.image_insert_eq, Set.image_singleton] using (T.color_pairs hn f).2 i j

theorem TriangleBoundary.pair_eq_or_disjoint {V : Type} {G : SimpleGraph V} {R : Set V}
    (T : TriangleBoundary G R) (hn : ¬ G.Colorable 4)
    (hAdd : ∀ x y : R, (Classical.choose addSpec (G.induce R) x y).Colorable 4) (i j : Fin 3) :
    T.pair i = T.pair j ∨ Disjoint (T.pair i) (T.pair j) := by
  classical
  by_cases hEq : T.pair i = T.pair j
  · exact Or.inl hEq
  · right
    refine Set.disjoint_left.mpr ?_
    intro x hxi hxj
    obtain ⟨u,hu⟩ := T.mem_pair.mp hxi
    obtain ⟨v,hv⟩ := T.mem_pair.mp hxj
    let y := T.p i (1-u)
    let z := T.p j (1-v)
    have hi : T.pair i = {x,y} := by
      fin_cases u
      · simpa [pair, y] using congrArg (fun w => ({w,T.p i 1} : Set R)) hu
      · simpa [pair, y, Set.pair_comm] using
          congrArg (fun w => ({T.p i 0,w} : Set R)) hu
    have hj : T.pair j = {x,z} := by
      fin_cases v
      · simpa [pair, z] using congrArg (fun w => ({w,T.p j 1} : Set R)) hv
      · simpa [pair, z, Set.pair_comm] using
          congrArg (fun w => ({T.p j 0,w} : Set R)) hv
    have hyz : y ≠ z := by rintro h; exact hEq (hi.trans (h ▸ hj.symm))
    have hxy : x ≠ y := by
      unfold y
      rw [← hu]
      intro he
      have h := T.p_injective i he
      fin_cases u <;> contradiction
    obtain ⟨f⟩ := hAdd y z
    rw [Classical.choose_spec addSpec] at f
    let g : (G.induce R).Coloring (Fin 4) :=
      f.comp ⟨id, fun h => (Or.inl h : (G.induce R ⊔ SimpleGraph.fromEdgeSet {s(y,z)}).Adj _ _)⟩
    have hPair := T.image_pair_eq hn g i j
    rw [hi, hj, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, Set.image_singleton] at hPair
    have hy : g y ∈ ({g x,g z} : Set (Fin 4)) := hPair ▸ (by simp)
    have hxyCol := T.distinct_colors_of_pair hn g i hxi (hi.symm ▸ (by simp)) hxy
    have he : g y = g z := ((Set.mem_insert_iff.mp hy).resolve_left hxyCol.symm)
    apply f.valid (show (G.induce R ⊔ SimpleGraph.fromEdgeSet {s(y,z)}).Adj y z from
      Or.inr ⟨rfl, hyz⟩)
    exact he

theorem complete_replacement_triangle {V : Type} [Fintype V] (G : SimpleGraph V)
    {R : Set V} (f : (G.induce R).Coloring (Fin 4))
    (hY : Classical.choose completeSpec (Y f) 5)
    (hTwo : 2 ≤ (Classical.choose colorsSpec f).ncard)
    (hQ : 2 ≤ (Rᶜ : Set V).ncard)
    (hG : 6 ≤ potential G univ) (hR : potential G R ≤ 24) :
    potential G R = 24 ∧ potential G univ = 6 ∧
      ∃ T : TriangleBoundary G R, G.IsClique (Rᶜ : Set V) ∧
        ∀ i, (G.neighborSet (T.q i)).ncard = 4 := by
  classical
  let Q := (Rᶜ : Set V)
  let _ : Fintype Q := Fintype.ofFinite _
  let _ : Fintype (C f) := Fintype.ofFinite _
  rw [Classical.choose_spec completeSpec] at hY
  obtain ⟨e⟩ := hY
  have h5 := Fintype.card_congr e.toEquiv
  change Fintype.card (Q ⊕ C f) = Fintype.card (Fin 5) at h5
  have hcQ : Fintype.card Q = Q.ncard := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hcC : Fintype.card (C f) = (Classical.choose colorsSpec f).ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  rw [Fintype.card_sum, Fintype.card_fin, hcQ, hcC] at h5
  have hAdj : ∀ (x y : YVert f), x ≠ y → (Y f).Adj x y :=
    fun x y h => e.map_rel_iff.mp (fun he => h (e.injective he))
  have hClique : G.IsClique Q := by
    intro x hx y hy hxy
    have h := hAdj (Sum.inl ⟨x,hx⟩) (Sum.inl ⟨y,hy⟩)
      (fun he => hxy (congrArg Subtype.val (Sum.inl.inj he)))
    change (Classical.choose replaceSpec f).Adj _ _ at h
    rw [Classical.choose_spec replaceSpec] at h
    exact h
  have hxCut (u : Q) : (Classical.choose colorsSpec f).ncard ≤ (G.neighborSet u ∩ R).ncard := by
    let N := (G.neighborSet u ∩ R)
    let g : N → Fin 4 := fun v => f ⟨v.val,v.property.2⟩
    have hsub : Classical.choose colorsSpec f ⊆ g '' (Set.univ : Set N) := by
      intro c hc
      have h := hAdj (Sum.inl u) (Sum.inr ⟨c,hc⟩) (by simp)
      change (Classical.choose replaceSpec f).Adj _ _ at h
      rw [Classical.choose_spec replaceSpec] at h
      obtain ⟨v,hv,he⟩ := h
      exact ⟨⟨v.val,hv.symm,v.2⟩,trivial,he⟩
    have hle := (Set.ncard_le_ncard hsub).trans Set.ncard_image_le
    rwa [Set.ncard_univ, Nat.card_coe_set_eq] at hle
  have hCut := cut_degree_sum G Q R
  have hLowerCut : Q.ncard * (Classical.choose colorsSpec f).ncard ≤ cut G Q R := by
    rw [hCut, ← hcQ]
    simpa only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset Q)) (fun q _ => hxCut q))
  have hPot := potential_univ_partition G R
  change potential G univ = potential G R + potential G Q - 8 * (cut G Q R : ℤ) at hPot
  change 2 ≤ Q.ncard at hQ
  have hPotQ := potential_clique hClique
  have hQ3 : Q.ncard = 3 := by
    by_contra hn
    have he : Q.ncard = 2 := by omega
    have hthree : (Classical.choose colorsSpec f).ncard = 3 := by omega
    have hCut6 := hLowerCut
    rw [he, hthree] at hCut6
    have hChoose : (2 : ℕ).choose 2 = 1 := by decide
    rw [he, hChoose] at hPotQ
    omega
  have hC2 : (Classical.choose colorsSpec f).ncard = 2 := by omega
  rw [hQ3, hC2] at hLowerCut
  have hChoose : (3 : ℕ).choose 2 = 3 := by decide
  rw [hQ3, hChoose] at hPotQ
  have hR24 : potential G R = 24 := by omega
  have hG6 : potential G univ = 6 := by omega
  have hCut6 : cut G Q R = 6 := by omega
  have hTwoAt (u : Q) : (G.neighborSet u ∩ R).ncard = 2 := by
    have hleast := hxCut u
    rw [hC2] at hleast
    by_contra! hn
    have hle : ∑ v : Q, (2 : ℕ) < ∑ v : Q, (G.neighborSet v ∩ R).ncard := by
      apply Finset.sum_lt_sum
      · intro v _
        have h := hxCut v
        omega
      · exact ⟨u, Finset.mem_univ _, by omega⟩
    rw [← hCut, hCut6, Finset.sum_const, Finset.card_univ, hcQ, hQ3, Nat.nsmul_eq_mul] at hle
    omega
  let q : Fin 3 ≃ Q := (Fintype.equivFinOfCardEq (hcQ.trans hQ3)).symm
  let P (i : Fin 3) := G.neighborSet (q i) ∩ R
  let _ (i : Fin 3) : Fintype (P i) := Fintype.ofFinite _
  have hpCard (i : Fin 3) : Fintype.card (P i) = 2 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hTwoAt (q i)
  let p (i : Fin 3) : Fin 2 ≃ P i := (Fintype.equivFinOfCardEq (hpCard i)).symm
  let T : TriangleBoundary G R :=
    { q := ⟨fun i => (q i).val, Subtype.val_injective.comp q.injective⟩
      p := fun i j => ⟨(p i j).val,(p i j).property.2⟩
      q_range := by
        ext x
        constructor
        · rintro ⟨i,rfl⟩
          exact (q i).property
        · intro hx
          obtain ⟨i,hi⟩ := q.surjective ⟨x,hx⟩
          exact ⟨i, congrArg Subtype.val hi⟩
      p_injective := fun i _ _ h => (p i).injective (Subtype.ext (congrArg (Subtype.val : R → V) h))
      neighbors := by
        intro i v
        constructor
        · intro h
          obtain ⟨j,hj⟩ := (p i).surjective ⟨v.val,h,v.property⟩
          exact ⟨j,Subtype.ext (congrArg (Subtype.val : P i → V) hj)⟩
        · rintro ⟨j,hj⟩
          exact (congrArg Subtype.val hj) ▸ (p i j).property.1 }
  refine ⟨hR24,hG6,T,hClique,?_⟩
  intro i
  have hWithin : (G.neighborSet (q i) ∩ Q).ncard = 2 := by
    have hn : G.neighborSet (q i) ∩ Q = Q \ {(q i).val} := by
      ext x
      constructor
      · rintro ⟨h,hx⟩
        exact ⟨hx, (G.ne_of_adj h).symm⟩
      · intro hx
        exact ⟨hClique (q i).property hx.1 (fun h => hx.2 h.symm), hx.1⟩
    rw [hn, Set.ncard_sdiff_singleton_of_mem (q i).property, hQ3]
  have hPart : (G.neighborSet (q i)).ncard =
      (G.neighborSet (q i) ∩ R).ncard + (G.neighborSet (q i) ∩ Q).ncard := by
    rw [← Set.ncard_union_eq (hs := Set.toFinite _) (ht := Set.toFinite _)
      (Set.disjoint_left.mpr (fun _ h₁ h₂ => h₂.2 h₁.2))]
    simp [Q, ← Set.inter_union_distrib_left]
  change (G.neighborSet (q i)).ncard = 4
  rw [hPart, hTwoAt, hWithin]

theorem TriangleBoundary.augmented_noncolorable {V : Type} {G : SimpleGraph V} {R : Set V}
    (T : TriangleBoundary G R) (hn : ¬ G.Colorable 4)
    (i j : Fin 3) (b : Fin 2) (ha : ¬ T.p i b ∈ T.pair j) :
    ¬ ((augment G (T.p i b) (T.p j 0) (T.p j 1)).induce R).Colorable 4 := by
  rintro ⟨f⟩
  let g : (G.induce R).Coloring (Fin 4) := f.comp ⟨id, fun h => Or.inl h⟩
  have hh := T.image_pair_eq hn g i j
  have he : g (T.p i b) ∈ g '' T.pair j := by
    rw [← hh]
    exact ⟨T.p i b, T.mem_pair.mpr ⟨b,rfl⟩, rfl⟩
  obtain ⟨u,hu,he⟩ := he
  obtain ⟨v,rfl⟩ := T.mem_pair.mp hu
  have hne : T.p i b ≠ T.p j v := fun h => ha (T.mem_pair.mpr ⟨v,h.symm⟩)
  apply f.valid (v := T.p i b) (w := T.p j v) ?_ he.symm
  right
  refine ⟨?_, fun he => hne (Subtype.ext he)⟩
  fin_cases v
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem TriangleBoundary.cut_enum {V : Type} [Finite V] {G : SimpleGraph V} {R : Set V}
    (T : TriangleBoundary G R) (I : Set (Fin 3)) {S : Set V} (hS : S ⊆ R) :
    cut G (T.q '' I) S =
      {p : Fin 3 × Fin 2 | p.1 ∈ I ∧ (T.p p.1 p.2).val ∈ S}.ncard := by
  classical
  let P : Set (Fin 3 × Fin 2) := {p | p.1 ∈ I ∧ (T.p p.1 p.2).val ∈ S}
  let e (p : Fin 3 × Fin 2) : V × V := (T.q p.1, (T.p p.1 p.2).val)
  have he : Function.Injective e := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    have hi : i = k := T.q.injective (congrArg Prod.fst h)
    subst k
    have hj : j = l := T.p_injective i (Subtype.ext (congrArg Prod.snd h))
    subst l
    rfl
  have hImage : e '' P = {p : V × V | p.1 ∈ T.q '' I ∧ p.2 ∈ S ∧ G.Adj p.1 p.2} := by
    ext x
    rcases x with ⟨u,v⟩
    constructor
    · rintro ⟨⟨i,j⟩,⟨hi,hj⟩,hx⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hx
      exact ⟨⟨i,hi,rfl⟩,hj,(T.neighbors i _).mpr ⟨j,rfl⟩⟩
    · rintro ⟨⟨i,hi,rfl⟩,hv,hadj⟩
      obtain ⟨j,hj⟩ := (T.neighbors i ⟨v,hS hv⟩).mp hadj
      refine ⟨(i,j),⟨hi,?_⟩,?_⟩
      · simpa [hj] using hv
      · exact Prod.ext rfl (congrArg Subtype.val hj)
  change _ = P.ncard
  rw [cut, ← hImage, Set.ncard_image_of_injective _ he]

theorem TriangleBoundary.cut_two_pairs {V : Type} [Finite V] {G : SimpleGraph V} {R : Set V}
    (T : TriangleBoundary G R) {S : Set V} (hS : S ⊆ R) {i j : Fin 3} (hij : i ≠ j)
    (hi : ∀ k, (T.p i k).val ∈ S) (hj : ∀ k, (T.p j k).val ∈ S) :
    4 ≤ cut G ({T.q i, T.q j} : Set V) S := by
  have hImage : T.q '' ({i,j} : Set (Fin 3)) = {T.q i,T.q j} := by
    rw [Set.image_insert_eq, Set.image_singleton]
  rw [← hImage, T.cut_enum _ hS]
  have he : {p : Fin 3 × Fin 2 | p.1 ∈ ({i,j} : Set (Fin 3)) ∧ (T.p p.1 p.2).val ∈ S} =
      ({i,j} : Set (Fin 3)) ×ˢ (univ : Set (Fin 2)) := by
    ext p
    constructor
    · exact fun h => ⟨h.1,trivial⟩
    · rintro ⟨h,_⟩
      refine ⟨h,?_⟩
      rcases h with h | h
      · exact h.symm ▸ hi p.2
      · exact h.symm ▸ hj p.2
  rw [he, Set.ncard_prod, Set.ncard_pair hij, Set.ncard_univ, Nat.card_fin]

theorem TriangleBoundary.cut_all_but_one {V : Type} [Finite V] {G : SimpleGraph V} {R : Set V}
    (T : TriangleBoundary G R) {S : Set V} (hS : S ⊆ R) (x : Fin 3 × Fin 2)
    (hPresent : ∀ i j, (i,j) ≠ x → (T.p i j).val ∈ S) :
    5 ≤ cut G Rᶜ S := by
  rw [← T.q_range, ← Set.image_univ, T.cut_enum _ hS]
  have h : ({x} : Set (Fin 3 × Fin 2))ᶜ ⊆
      {p | p.1 ∈ (univ : Set (Fin 3)) ∧ (T.p p.1 p.2).val ∈ S} := by
    rintro ⟨i,j⟩ hx
    exact ⟨trivial,hPresent i j hx⟩
  have hl := Set.ncard_le_ncard h
  have hcard := Set.ncard_add_ncard_compl ({x} : Set (Fin 3 × Fin 2))
  rw [Set.ncard_singleton, Nat.card_prod, Nat.card_fin, Nat.card_fin] at hcard
  omega

end BK.Lemma38


namespace BK.Lemma38

open Set SimpleGraph
open OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R2

/-- A one-color Ore replacement can lose at most one degree over its outside vertices. -/
theorem singleton_ore_impossible {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (F : SimpleGraph W) {R : Set V} (x : W)
    (e : (Rᶜ : Set V) ↪ W) (hRange : Set.range e = ({x} : Set W)ᶜ)
    (hAdj : ∀ u v : (Rᶜ : Set V), F.Adj (e u) (e v) ↔ G.Adj u v)
    (hCross : ∀ u : (Rᶜ : Set V), F.Adj (e u) x → ∃ v ∈ R, G.Adj u v)
    (hOre : Classical.choose oreSpec F)
    (hBounds : Classical.choose oreBoundsSpec) (hClique : Classical.choose oreCliqueSpec)
    (hBasic : Classical.choose basicSpec G)
    (hR : potential G R ≤ 24) (hGlobal : 6 ≤ potential G univ)
    (hLow : ∀ A ⊆ (Rᶜ : Set V), 2 ≤ A.ncard → 18 < potential G A) : False := by
  classical
  let Q := (Rᶜ : Set V)
  let QF := Set.range e
  let _ : Fintype Q := Fintype.ofFinite _
  let _ : Fintype QF := Fintype.ofFinite _
  let eqQ : Q ≃ QF := Equiv.ofInjective e e.injective
  have hIso : G.induce Q ≃g F.induce QF := ⟨eqQ, fun {u v} => hAdj u v⟩
  have hPot := potential_iso hIso
  have hGPart := potential_univ_partition G R
  have hFPart := potential_univ_partition F ({x} : Set W)
  rw [potential_singleton, ← hRange, ← hPot] at hFPart
  rw [Classical.choose_spec oreBoundsSpec] at hBounds
  have hFPot : potential F univ = 10 := by
    rw [potential_univ]
    have := (hBounds W F univ hOre).1
    omega
  change potential G univ = potential G R + potential G Q - 8 * (cut G Q R : ℤ) at hGPart
  change potential F univ = 18 + potential G Q - 8 * (cut F QF {x} : ℤ) at hFPart
  have hLoss : cut G Q R ≤ cut F QF {x} + 1 := by omega
  have hCrossLe (u : Q) :
      (F.neighborSet (e u) ∩ ({x} : Set W)).ncard ≤ (G.neighborSet u ∩ R).ncard := by
    by_cases h : F.Adj (e u) x
    · obtain ⟨z,hzR,huz⟩ := hCross u h
      have hsingleton : F.neighborSet (e u) ∩ ({x} : Set W) = {x} :=
        Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr h)
      rw [hsingleton, Set.ncard_singleton, ← Set.ncard_singleton z]
      exact Set.ncard_le_ncard (Set.singleton_subset_iff.mpr ⟨huz,hzR⟩)
    · have he : F.neighborSet (e u) ∩ ({x} : Set W) = ∅ := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hz,rfl⟩
        exact h hz
      simp [he]
  have hInside (u : Q) :
      (F.neighborSet (e u) ∩ QF).ncard = (G.neighborSet u ∩ Q).ncard := by
    let v : Q ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    let A : Set Q := {q | G.Adj u q}
    have h₁ : e '' A = F.neighborSet (e u) ∩ QF := by
      ext w
      constructor
      · rintro ⟨a,ha,rfl⟩
        exact ⟨(hAdj u a).mpr ha,⟨a,rfl⟩⟩
      · rintro ⟨ha,⟨a,rfl⟩⟩
        exact ⟨a,(hAdj u a).mp ha,rfl⟩
    have h₂ : v '' A = G.neighborSet u ∩ Q := by
      ext w
      constructor
      · rintro ⟨a,ha,rfl⟩
        exact ⟨ha,a.property⟩
      · rintro ⟨ha,hq⟩
        exact ⟨⟨w,hq⟩,ha,rfl⟩
    rw [← h₁, ← h₂, Set.ncard_image_of_injective _ e.injective,
      Set.ncard_image_of_injective _ v.injective]
  have hPart {U : Type} [Finite U] (K : SimpleGraph U) (v : U) (S : Set U) :
      (K.neighborSet v).ncard =
      (K.neighborSet v ∩ S).ncard + (K.neighborSet v ∩ Sᶜ).ncard := by
    rw [← Set.ncard_union_eq (hs := Set.toFinite _) (ht := Set.toFinite _)
      (Set.disjoint_left.mpr (fun _ ha hb => hb.2 ha.2))]
    simp [← Set.inter_union_distrib_left]
  have hFPartDegree (u : Q) : (F.neighborSet (e u)).ncard =
      (F.neighborSet (e u) ∩ QF).ncard + (F.neighborSet (e u) ∩ {x}).ncard := by
    rw [hPart F (e u) QF, show QFᶜ = ({x} : Set W) by simp [QF,hRange]]
  have hDegLe (u : Q) : (F.neighborSet (e u)).ncard ≤ (G.neighborSet u).ncard := by
    rw [hFPartDegree u, hInside u, hPart G u R]
    have := hCrossLe u
    change (G.neighborSet u ∩ R).ncard + (G.neighborSet u ∩ Q).ncard ≥ _
    omega
  have hLossDef : (∑ u : Q, ((G.neighborSet u).ncard - (F.neighborSet (e u)).ncard)) ≤ 1 := by
    have hSum1 := degree_sum_cut G Q
    have hSum2 := degree_sum_cut F QF
    have hEdges := Nat.card_congr (SimpleGraph.Iso.mapEdgeSet hIso)
    simp only [Nat.card_coe_set_eq] at hEdges
    have heq : (∑ u : Q, (F.neighborSet (e u)).ncard) = ∑ w : QF, (F.neighborSet w).ncard :=
      Fintype.sum_equiv eqQ _ _ (fun _ => rfl)
    have hCrossEq : QFᶜ = ({x} : Set W) := by simp [QF,hRange]
    rw [hCrossEq] at hSum2
    have hSub : ∑ u : Q, ((G.neighborSet u).ncard - (F.neighborSet (e u)).ncard) =
        (∑ u : Q, (G.neighborSet u).ncard) - ∑ u : Q, (F.neighborSet (e u)).ncard :=
      Finset.sum_tsub_distrib _ (fun u _ => hDegLe u)
    rw [hSub, heq, hSum1, hSum2]
    change cut G Q R ≤ cut F QF {x} + 1 at hLoss
    have hQ : Qᶜ = R := compl_compl R
    rw [hQ]
    omega
  rw [Classical.choose_spec oreCliqueSpec] at hClique
  have hAvoid (A : Set W) (hx : x ∉ A) (hA : 2 ≤ A.ncard) : 18 < Classical.choose rhoSpec F A := by
    let B := e ⁻¹' A
    have he : e '' B = A := by
      ext w
      constructor
      · rintro ⟨u,hu,rfl⟩
        exact hu
      · intro hw
        have hwq : w ∈ Set.range e := hRange.symm ▸ (show w ∈ ({x} : Set W)ᶜ from
          fun hwx => hx ((Set.mem_singleton_iff.mp hwx) ▸ hw))
        obtain ⟨u,rfl⟩ := hwq
        exact ⟨u,hw,rfl⟩
    let v : Q ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    have hB : 2 ≤ (v '' B).ncard := by
      rw [Set.ncard_image_of_injective _ v.injective, ← Set.ncard_image_of_injective _ e.injective, he]
      exact hA
    have hSub : v '' B ⊆ Q := by rintro _ ⟨u,_,rfl⟩; exact u.property
    have hP := hLow _ hSub hB
    rw [potential_on_image v (G := G.induce Q) (fun _ _ => Iff.rfl) B,
      ← potential_on_image e hAdj B, he] at hP
    simpa only [Classical.choose_spec rhoSpec, potential] using hP
  obtain ⟨S,hS,hCard,hxS,hAll,_⟩ := hClique W F hOre x hAvoid
  let L : Finset Q := Finset.univ.filter fun u => e u ∈ S
  let K : Finset Q := L.filter fun u => (G.neighborSet u).ncard = 4
  have hL : L.card = 4 := by
    have hImage : e '' (L : Set Q) = S := by
      ext w
      constructor
      · rintro ⟨u,hu,rfl⟩
        exact (Finset.mem_filter.mp hu).2
      · intro hw
        have hRangeW : w ∈ Set.range e := hRange.symm ▸ (show w ∉ ({x} : Set W) from
          fun h => hxS ((Set.mem_singleton_iff.mp h) ▸ hw))
        obtain ⟨u,rfl⟩ := hRangeW
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩, rfl⟩
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ e.injective,
      hImage, Set.ncard_coe_finset, hCard]
  have hSmall : (L \ K).card ≤ 1 := by
    have hLower : (L \ K).card ≤ ∑ u : Q, ((G.neighborSet u).ncard - (F.neighborSet (e u)).ncard) := by
      calc
        (L \ K).card = ∑ _u ∈ L \ K, (1 : ℕ) := by simp
        _ ≤ ∑ u ∈ L \ K, ((G.neighborSet u).ncard - (F.neighborSet (e u)).ncard) := by
          apply Finset.sum_le_sum
          intro u hu
          have huL := (Finset.mem_sdiff.mp hu).1
          have huS : e u ∈ S := by simpa [L] using huL
          have hu4 : (F.neighborSet (e u)).ncard = 4 := by
            simpa only [Classical.choose_spec degreeSpec] using hAll _ huS
          have hn : (G.neighborSet u).ncard ≠ 4 := by
            intro he
            exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨huL,he⟩)
          have := hDegLe u
          omega
        _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    exact hLower.trans hLossDef
  have hKL : K ⊆ L := Finset.filter_subset _ _
  have hK : 3 ≤ K.card := by
    rw [Finset.card_sdiff_of_subset hKL] at hSmall
    have := Finset.card_le_card hKL
    omega
  let v : Q ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let L' := L.map v
  let K' := K.map v
  have hL' : G.IsClique (L' : Set V) := by
    intro a ha b hb hab
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hb
    exact (hAdj u w).mp (hS (by simpa [L] using hu) (by simpa [L] using hw)
      (fun he => hab (congrArg Subtype.val (e.injective he))))
  have hL'Card : L'.card = 4 := by simpa [L'] using hL
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < K.card by omega)
  have huL' : u.val ∈ L' := Finset.mem_map.mpr ⟨u,hKL hu,rfl⟩
  have hu4 : Classical.choose degreeSpec G u.val = 4 := by
    rw [Classical.choose_spec degreeSpec]
    exact (Finset.mem_filter.mp hu).2
  rw [Classical.choose_spec basicSpec] at hBasic
  have hCluster := hBasic.2.2.2.2.2.2.1 L' hL' hL'Card u.val huL' hu4
  have hClusterBound := hBasic.2.2.2.2.2.1 u.val hu4
  have hSub : (K' : Set V) ⊆ Classical.choose clusterSpec G u.val := by
    rw [hCluster]
    intro z hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hz
    exact ⟨Finset.mem_map.mpr ⟨w,hKL hw,rfl⟩,
      by rw [Classical.choose_spec degreeSpec]; exact (Finset.mem_filter.mp hw).2⟩
  have hLe := Set.ncard_le_ncard hSub
  rw [Set.ncard_coe_finset, Finset.card_map] at hLe
  omega

theorem rule_out_singleton_replacement {V : Type} [Fintype V]
    (G : SimpleGraph V) {R : Set V} (f : (G.induce R).Coloring (Fin 4))
    (T : (Y f).Subgraph) (hInd : T.IsInduced) (hOre : Classical.choose oreSpec T.coe)
    (hFull : outside (f := f) T.verts ∪ R = univ) (hSingle : (T.verts ∩ X f).ncard = 1)
    (hBounds : Classical.choose oreBoundsSpec) (hClique : Classical.choose oreCliqueSpec)
    (hBasic : Classical.choose basicSpec G)
    (hR : potential G R ≤ 24) (hGlobal : 6 ≤ potential G univ)
    (hLow : ∀ A ⊆ (Rᶜ : Set V), 2 ≤ A.ncard → 18 < potential G A) : False := by
  classical
  let _ : Fintype T.verts := Fintype.ofFinite _
  obtain ⟨z,hz⟩ := Set.ncard_eq_one.mp hSingle
  have hm : z ∈ T.verts ∩ X f := hz.symm ▸ Set.mem_singleton _
  obtain ⟨c,rfl⟩ := hm.2
  let x : T.verts := ⟨Sum.inr c,hm.1⟩
  let e : (Rᶜ : Set V) ↪ T.verts :=
    ⟨fun u => ⟨Sum.inl u,outside_all f hFull u⟩,
      fun _ _ h => Sum.inl.inj (congrArg Subtype.val h)⟩
  have hRange : Set.range e = ({x} : Set T.verts)ᶜ := by
    ext w
    constructor
    · rintro ⟨u,rfl⟩ hw
      have he := congrArg Subtype.val (Set.mem_singleton_iff.mp hw)
      change Sum.inl u = Sum.inr c at he
      exact Sum.inl_ne_inr he
    · intro hw
      rcases w with ⟨u | d,hd⟩
      · exact ⟨u,rfl⟩
      · have he : Sum.inr d = Sum.inr c := Set.mem_singleton_iff.mp
          (hz ▸ (show Sum.inr d ∈ T.verts ∩ X f from ⟨hd,⟨d,rfl⟩⟩))
        exact (hw (Set.mem_singleton_iff.mpr (Subtype.ext he))).elim
  have hAdj (u v : (Rᶜ : Set V)) : T.coe.Adj (e u) (e v) ↔ G.Adj u v := by
    have hbase : (Y f).Adj (Sum.inl u) (Sum.inl v) ↔ G.Adj u v := by
      change (Classical.choose replaceSpec f).Adj (Sum.inl u) (Sum.inl v) ↔ _
      rw [Classical.choose_spec replaceSpec]
    constructor
    · intro h
      exact hbase.mp (T.adj_sub h)
    · intro h
      exact hInd (e u).property (e v).property (hbase.mpr h)
  have hCross (u : (Rᶜ : Set V)) (h : T.coe.Adj (e u) x) : ∃ v ∈ R, G.Adj u v := by
    have h' := T.adj_sub h
    change (Classical.choose replaceSpec f).Adj (Sum.inl u) (Sum.inr c) at h'
    rw [Classical.choose_spec replaceSpec] at h'
    obtain ⟨v,hv,_⟩ := h'
    exact ⟨v,v.property,hv.symm⟩
  exact singleton_ore_impossible G T.coe x e hRange hAdj hCross hOre hBounds hClique hBasic hR hGlobal hLow

end BK.Lemma38


namespace BK.Lemma38

open Set SimpleGraph
open OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R2

structure MinimumSide {V : Type} [Fintype V] (G : SimpleGraph V) (R : Set V) : Prop where
  size : 5 ≤ R.ncard
  coSize : R.ncard + 2 ≤ Fintype.card V
  pot : potential G R = 24
  smallest : ∀ S : Set V, 5 ≤ S.ncard → S.ncard + 2 ≤ Fintype.card V →
    potential G S ≤ 24 → R.ncard ≤ S.ncard

theorem MinimumSide.mod_four {V : Type} [Fintype V] {G : SimpleGraph V} {R : Set V}
    (h : MinimumSide G R) : R.ncard % 4 = 0 := by
  have hp := h.pot
  unfold potential at hp
  omega

theorem MinimumSide.proper {V : Type} [Fintype V] {G : SimpleGraph V} {R : Set V}
    (h : MinimumSide G R) : R ≠ univ := by
  intro he
  have hc := h.coSize
  rw [he, Set.ncard_univ, Nat.card_eq_fintype_card] at hc
  omega

theorem MinimumSide.lower_intersection {V : Type} [Fintype V] {G : SimpleGraph V} {R : Set V}
    (h : MinimumSide G R) {S : Set V} (hS : S ⊆ R) (hNe : S ≠ R) (hs : 2 ≤ S.ncard) :
    24 ≤ potential G S := by
  by_cases hSmall : S.ncard ≤ 4
  · exact (small_set_bound G S hs hSmall).1
  · by_contra! hLow
    have hLt := Set.ncard_lt_ncard (lt_of_le_of_ne hS hNe)
    have hContra := h.smallest S (by omega) (by have := h.coSize; omega) (by omega)
    omega

theorem TriangleBoundary.q_card {V : Type} {G : SimpleGraph V} {R : Set V}
    (T : TriangleBoundary G R) : (Rᶜ : Set V).ncard = 3 := by
  rw [← T.q_range, ← Set.image_univ, Set.ncard_image_of_injective _ T.q.injective,
    Set.ncard_univ, Nat.card_fin]

private theorem two_is_all (i j : Fin 2) : j = i ∨ j = 1-i := by
  fin_cases i <;> fin_cases j <;> decide

private theorem other_slot_ne (j : Fin 2) : 1-j ≠ j := by fin_cases j <;> decide

private theorem three_is_all (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∀ l : Fin 3, l = i ∨ l = j ∨ l = k := by
  intro l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> first | contradiction | decide

theorem TriangleBoundary.no_two_complete_pairs {V : Type} [Fintype V] {G : SimpleGraph V} {R : Set V}
    (hR : MinimumSide G R) (T : TriangleBoundary G R) (hClique : G.IsClique (Rᶜ : Set V))
    {A : Set V} (hA : A ⊆ R) (hAc : A.ncard % 4 = 1) (hAp : potential G A = 26)
    (hAs : 5 ≤ A.ncard) {i j : Fin 3} (hij : i ≠ j)
    (hi : ∀ k, (T.p i k).val ∈ A) (hj : ∀ k, (T.p j k).val ∈ A) : False := by
  let D : Set V := {T.q i, T.q j}
  have hD : D.ncard = 2 := Set.ncard_pair (fun h => hij (T.q.injective h))
  have hQR (k : Fin 3) : T.q k ∈ (Rᶜ : Set V) := T.q_range ▸ ⟨k,rfl⟩
  have hDQ : D ⊆ (Rᶜ : Set V) := by rintro _ (rfl | rfl) <;> exact hQR _
  have hDis : Disjoint A D := Set.disjoint_left.mpr (fun _ ha hd => hDQ hd (hA ha))
  have hPotD := potential_clique (show G.IsClique D from fun _ ha _ hb he => hClique (hDQ ha) (hDQ hb) he)
  rw [hD, show (2 : ℕ).choose 2 = 1 by decide] at hPotD
  have hCut := T.cut_two_pairs hA hij hi hj
  change 4 ≤ cut G D A at hCut
  have hP := potential_disjoint_union G hDis
  rw [cut_comm G A D] at hP
  have hSize := Set.ncard_union_eq hDis
  rw [hD] at hSize
  have hLe := Set.ncard_le_ncard hA
  have hMod := hR.mod_four
  have hCo := hR.coSize
  have hLt : (A ∪ D).ncard < R.ncard := by omega
  have hTooSmall := hR.smallest (A ∪ D) (by omega) (by omega) (by omega)
  omega

theorem TriangleBoundary.ore_witness_for_pair {V : Type} [Fintype V] {G : SimpleGraph V}
    {R : Set V} (T : TriangleBoundary G R) (hR : MinimumSide G R)
    (hMin : Classical.choose minimalSpec G) (hBounds : Classical.choose oreBoundsSpec)
    (hNo : ¬ G.Colorable 4)
    (hLow : ∀ A : Set V, 5 ≤ A.ncard → A.ncard + 2 ≤ Fintype.card V → 20 < potential G A)
    (i j : Fin 3) (l : Fin 2) (ha : T.p i l ∉ T.pair j) :
    ∃ A ⊆ R, A ≠ R ∧ 5 ≤ A.ncard ∧ potential G A = 26 ∧ A.ncard % 4 = 1 ∧
      (T.p i l).val ∈ A ∧ (∀ k, (T.p j k).val ∈ A) ∧
      2 ≤ (G.neighborSet (T.p i l) ∩ A).ncard := by
  obtain ⟨A,hAR,hNe,hSize,hPot,hMod,haA,h0,h1,hDegree⟩ :=
    ore_support G hMin hBounds hR.proper hR.pot.le
      (fun A hAR hAs => hLow A hAs (by
        have hle := Set.ncard_le_ncard hAR
        have := hR.coSize
        omega))
      (T.augmented_noncolorable hNo i j l ha)
  exact ⟨A,hAR,hNe,hSize,hPot,hMod,haA,fun k => by fin_cases k <;> assumption,hDegree⟩

theorem TriangleBoundary.three_distinct_pairs {V : Type} [Fintype V] {G : SimpleGraph V}
    {R : Set V} (T : TriangleBoundary G R) (hR : MinimumSide G R)
    (hMin : Classical.choose minimalSpec G) (hBounds : Classical.choose oreBoundsSpec)
    (hBasic : Classical.choose basicSpec G) (hNo : ¬ G.Colorable 4)
    (hLow : ∀ A : Set V, 5 ≤ A.ncard → A.ncard + 2 ≤ Fintype.card V → 20 < potential G A)
    (hClique : G.IsClique (Rᶜ : Set V)) :
    ∀ i j, i ≠ j → Disjoint (T.pair i) (T.pair j) := by
  classical
  have hBc := hBasic
  rw [Classical.choose_spec basicSpec] at hBc
  have hAdd := hBc.2.2.2.1 R hR.proper
  have hRB := hBc.2.1 R hR.proper (by have := hR.size; omega)
  intro i j hij
  rcases T.pair_eq_or_disjoint hNo hAdd i j with hEq | hDis
  · exfalso
    have hk : ∃ k, T.pair k ≠ T.pair i := by
      by_contra! hh
      have hSub : Classical.choose borderSpec G R ⊆ {(T.p i 0).val,(T.p i 1).val} := by
        intro v hv
        rw [Classical.choose_spec borderSpec] at hv
        obtain ⟨hvR,q,hqR,hvq⟩ := hv
        obtain ⟨k,hk⟩ := (T.q_range.symm ▸ (show q ∈ (Rᶜ : Set V) from hqR))
        have hp : ⟨v,hvR⟩ ∈ T.pair k :=
          T.mem_pair.mpr ((T.neighbors k ⟨v,hvR⟩).mp (hk ▸ hvq.symm))
        rw [hh k] at hp
        obtain ⟨l,hl⟩ := T.mem_pair.mp hp
        fin_cases l
        · exact Or.inl (congrArg Subtype.val hl.symm)
        · exact Or.inr (congrArg Subtype.val hl.symm)
      have hLe := Set.ncard_le_ncard hSub
      have he : (T.p i 0).val ≠ (T.p i 1).val := fun h =>
        (show (0 : Fin 2) ≠ 1 by decide) (T.p_injective i (Subtype.ext h))
      rw [Set.ncard_pair he] at hLe
      omega
    obtain ⟨k,hk⟩ := hk
    have hki : k ≠ i := by rintro rfl; exact hk rfl
    have hkj : k ≠ j := by rintro rfl; exact hk hEq.symm
    have hD := (T.pair_eq_or_disjoint hNo hAdd k i).resolve_left hk
    have ha : T.p k 0 ∉ T.pair i :=
      fun h => Set.disjoint_left.mp hD (T.mem_pair.mpr ⟨0,rfl⟩) h
    obtain ⟨A,hAR,hNe,hAs,hAp,hAm,haA,hPi,_⟩ :=
      T.ore_witness_for_pair hR hMin hBounds hNo hLow k i 0 ha
    have hPj (l : Fin 2) : (T.p j l).val ∈ A := by
      have hp := (T.mem_pair (i := j)).mpr ⟨l,rfl⟩
      rw [← hEq] at hp
      obtain ⟨s,hs⟩ := T.mem_pair.mp hp
      exact (congrArg Subtype.val hs) ▸ hPi s
    have hCut : 5 ≤ cut G Rᶜ A := T.cut_all_but_one hAR (k,1) (fun u v hn => by
      rcases three_is_all i j k hij hki.symm hkj.symm u with rfl | rfl | rfl
      · exact hPi v
      · exact hPj v
      · fin_cases v
        · exact haA
        · exact (hn rfl).elim)
    have hDisj : Disjoint A (Rᶜ : Set V) := Set.disjoint_left.mpr (fun _ ha hq => hq (hAR ha))
    have hUnion := potential_disjoint_union G hDisj
    rw [cut_comm] at hUnion
    have hPQ := potential_clique hClique
    rw [T.q_card, show (3 : ℕ).choose 2 = 3 by decide] at hPQ
    have hCard := Set.ncard_union_eq hDisj
    have hQCard := T.q_card
    have hRMod := hR.mod_four
    have hRCard := Set.ncard_add_ncard_compl R
    rw [Nat.card_eq_fintype_card] at hRCard
    have hlt := Set.ncard_lt_ncard (lt_of_le_of_ne hAR hNe)
    have hBig := hLow (A ∪ Rᶜ) (by omega) (by omega)
    omega
  · exact hDis

structure CenterSupports {V : Type} [Fintype V] {G : SimpleGraph V} {R : Set V}
    (T : TriangleBoundary G R) (i : Fin 3) (l : Fin 2) where
  A : Set V
  B : Set V
  aSubset : A ⊆ R
  bSubset : B ⊆ R
  aPotential : potential G A = 26
  bPotential : potential G B = 26
  aMod : A.ncard % 4 = 1
  bMod : B.ncard % 4 = 1
  aSize : 5 ≤ A.ncard
  aCenter : (T.p i l).val ∈ A
  bCenter : (T.p i l).val ∈ B
  aOther : (T.p i (1-l)).val ∉ A
  bOther : (T.p i (1-l)).val ∉ B
  aDegree : 2 ≤ (G.neighborSet (T.p i l) ∩ A).ncard
  bDegree : 2 ≤ (G.neighborSet (T.p i l) ∩ B).ncard
  covered : ∀ j k, (j,k) ≠ (i,1-l) → (T.p j k).val ∈ A ∪ B

theorem TriangleBoundary.center_supports {V : Type} [Fintype V] {G : SimpleGraph V}
    {R : Set V} (T : TriangleBoundary G R) (hR : MinimumSide G R)
    (hMin : Classical.choose minimalSpec G) (hBounds : Classical.choose oreBoundsSpec)
    (hNo : ¬ G.Colorable 4)
    (hLow : ∀ A : Set V, 5 ≤ A.ncard → A.ncard + 2 ≤ Fintype.card V → 20 < potential G A)
    (hClique : G.IsClique (Rᶜ : Set V))
    (hDistinct : ∀ i j, i ≠ j → Disjoint (T.pair i) (T.pair j))
    (i : Fin 3) (l : Fin 2) : Nonempty (CenterSupports T i l) := by
  let j := i+1
  let k := i+2
  have hne : i ≠ j ∧ i ≠ k ∧ j ≠ k := by fin_cases i <;> decide
  obtain ⟨hij,hik,hjk⟩ := hne
  have ha (s : Fin 3) (his : i ≠ s) : T.p i l ∉ T.pair s := fun h =>
    Set.disjoint_left.mp (hDistinct i s his) (T.mem_pair.mpr ⟨l,rfl⟩) h
  obtain ⟨A,hAR,_,hAs,hAp,hAm,haA,hPj,hDegA⟩ :=
    T.ore_witness_for_pair hR hMin hBounds hNo hLow i j l (ha j hij)
  obtain ⟨B,hBR,_,hBs,hBp,hBm,haB,hPk,hDegB⟩ :=
    T.ore_witness_for_pair hR hMin hBounds hNo hLow i k l (ha k hik)
  have hOmit (D : Set V) (s : Fin 3) (hs : i ≠ s)
      (hD : D ⊆ R) (hDm : D.ncard % 4 = 1) (hDp : potential G D = 26)
      (hDs : 5 ≤ D.ncard) (haD : (T.p i l).val ∈ D)
      (hPs : ∀ q, (T.p s q).val ∈ D) : (T.p i (1-l)).val ∉ D := by
    intro hOther
    apply T.no_two_complete_pairs hR hClique hD hDm hDp hDs hs _ hPs
    intro q
    rcases two_is_all l q with rfl | rfl
    · exact haD
    · exact hOther
  refine ⟨⟨A,B,hAR,hBR,hAp,hBp,hAm,hBm,hAs,haA,haB,
    hOmit A j hij hAR hAm hAp hAs haA hPj,hOmit B k hik hBR hBm hBp hBs haB hPk,
    hDegA,hDegB,?_⟩⟩
  intro s q h
  rcases three_is_all i j k hij hik hjk s with rfl | rfl | rfl
  · rcases two_is_all l q with rfl | rfl
    · exact Or.inl haA
    · exact (h rfl).elim
  · exact Or.inl (hPj q)
  · exact Or.inr (hPk q)

theorem CenterSupports.transition_count {V : Type} [Fintype V] {G : SimpleGraph V}
    {R : Set V} {T : TriangleBoundary G R} {i : Fin 3} {l : Fin 2}
    (S : CenterSupports T i l) (hR : MinimumSide G R)
    (hClique : G.IsClique (Rᶜ : Set V))
    (hLower : ∀ A : Set V, A ≠ univ → 5 ≤ A.ncard → 20 ≤ potential G A) :
    S.A ∩ S.B = {(T.p i l).val} ∧ MinimumSide G ((S.A ∪ S.B) ∪ Rᶜ) ∧
      (((S.A ∪ S.B) ∪ Rᶜ)ᶜ : Set V).ncard = 3 ∧ potential G (S.A ∪ S.B) = 34 := by
  have hPQ := potential_clique hClique
  rw [T.q_card, show (3 : ℕ).choose 2 = 3 by decide] at hPQ
  have hCut := T.cut_all_but_one (Set.union_subset S.aSubset S.bSubset) (i,1-l) S.covered
  rw [cut_comm] at hCut
  obtain ⟨hInt,hSize,hCo,hPot,hUnion⟩ :=
    second_minimum_set G hR.mod_four rfl T.q_card (by omega)
      S.aSubset S.bSubset S.aCenter S.bCenter (T.p i (1-l)).property S.aOther S.bOther
      S.aMod S.bMod S.aSize S.aPotential S.bPotential hCut hLower
      (fun h => hR.lower_intersection (Set.inter_subset_left.trans S.aSubset)
        (fun he => S.aOther (he.symm ▸ (T.p i (1-l)).property : _ ∈ S.A ∩ S.B).1) h)
      hR.smallest
  exact ⟨hInt,⟨hSize.symm ▸ hR.size,hSize.symm ▸ hR.coSize,hPot,
    fun A ha hco hp => hSize.symm ▸ hR.smallest A ha hco hp⟩,hCo,hUnion⟩

theorem CenterSupports.center_degree {V : Type} [Fintype V] {G : SimpleGraph V}
    {R : Set V} {T : TriangleBoundary G R} {i : Fin 3} {l : Fin 2}
    (S : CenterSupports T i l) (hInt : S.A ∩ S.B = {(T.p i l).val}) :
    4 ≤ (G.neighborSet (T.p i l) ∩ R).ncard := by
  have hD : Disjoint (G.neighborSet (T.p i l) ∩ S.A) (G.neighborSet (T.p i l) ∩ S.B) :=
    Set.disjoint_left.mpr (fun v hv hw =>
      G.irrefl (show G.Adj (T.p i l).val (T.p i l).val from
        (Set.mem_singleton_iff.mp (hInt ▸ (show v ∈ S.A ∩ S.B from ⟨hv.2,hw.2⟩))) ▸ hv.1))
  have hU := Set.ncard_union_eq hD
  have hLe := Set.ncard_le_ncard
    (show (G.neighborSet (T.p i l) ∩ S.A) ∪ (G.neighborSet (T.p i l) ∩ S.B) ⊆
      G.neighborSet (T.p i l) ∩ R from fun _ h => h.elim
        (fun h => ⟨h.1,S.aSubset h.2⟩) (fun h => ⟨h.1,S.bSubset h.2⟩))
  have hA := S.aDegree
  have hB := S.bDegree
  omega

private theorem cut_union_right {V : Type} [Finite V] (G : SimpleGraph V)
    (D A B : Set V) (h : Disjoint A B) : cut G D (A ∪ B) = cut G D A + cut G D B := by
  let P (S : Set V) : Set (V × V) := {p | p.1 ∈ D ∧ p.2 ∈ S ∧ G.Adj p.1 p.2}
  have he : P (A ∪ B) = P A ∪ P B := by
    ext p
    simp only [P, Set.mem_ofPred_eq, Set.mem_union]
    tauto
  change (P (A ∪ B)).ncard = (P A).ncard + (P B).ncard
  rw [he, Set.ncard_union_eq]
  exact Set.disjoint_left.mpr (fun _ ha hb => Set.disjoint_left.mp h ha.2.1 hb.2.1)

theorem TriangleBoundary.of_clique_degree {V : Type} [Fintype V] {G : SimpleGraph V}
    {R : Set V} (hCard : (Rᶜ : Set V).ncard = 3) (hClique : G.IsClique (Rᶜ : Set V))
    (hDeg : ∀ v ∈ (Rᶜ : Set V), (G.neighborSet v).ncard = 4) :
    Nonempty (TriangleBoundary G R) := by
  classical
  let Q := (Rᶜ : Set V)
  let _ : Fintype Q := Fintype.ofFinite _
  have hQ : Fintype.card Q = 3 := by rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hp (v : Q) : (G.neighborSet v ∩ R).ncard = 2 := by
    have hA : G.neighborSet v ∩ Q = Q \ {v.val} := by
      ext u
      constructor
      · rintro ⟨h,hu⟩
        exact ⟨hu, (G.ne_of_adj h).symm⟩
      · rintro ⟨hu,hn⟩
        exact ⟨hClique v.property hu (fun he => hn he.symm),hu⟩
    have hN : (G.neighborSet v).ncard =
        (G.neighborSet v ∩ Q).ncard + (G.neighborSet v ∩ R).ncard := by
      rw [← Set.ncard_union_eq (hs := Set.toFinite _) (ht := Set.toFinite _)
        (Set.disjoint_left.mpr (fun _ ha hb => ha.2 hb.2))]
      simp [Q, ← Set.inter_union_distrib_left]
    rw [hDeg v v.property, hA, Set.ncard_sdiff_singleton_of_mem v.property, hCard] at hN
    omega
  let q : Fin 3 ≃ Q := (Fintype.equivFinOfCardEq hQ).symm
  let P (i : Fin 3) := G.neighborSet (q i) ∩ R
  let _ (i : Fin 3) : Fintype (P i) := Fintype.ofFinite _
  have hpCard (i : Fin 3) : Fintype.card (P i) = 2 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hp (q i)
  let p (i : Fin 3) : Fin 2 ≃ P i := (Fintype.equivFinOfCardEq (hpCard i)).symm
  exact ⟨{
    q := ⟨fun i => (q i).val, Subtype.val_injective.comp q.injective⟩
    p := fun i j => ⟨(p i j).val,(p i j).property.2⟩
    q_range := by
      ext x
      constructor
      · rintro ⟨i,rfl⟩
        exact (q i).property
      · intro hx
        obtain ⟨i,hi⟩ := q.surjective ⟨x,hx⟩
        exact ⟨i, congrArg Subtype.val hi⟩
    p_injective := fun i _ _ h => (p i).injective (Subtype.ext (congrArg (Subtype.val : R → V) h))
    neighbors := by
      intro i v
      constructor
      · intro h
        obtain ⟨j,hj⟩ := (p i).surjective ⟨v.val,h,v.property⟩
        exact ⟨j,Subtype.ext (congrArg (Subtype.val : P i → V) hj)⟩
      · rintro ⟨j,hj⟩
        exact (congrArg Subtype.val hj) ▸ (p i j).property.1 }⟩

theorem CenterSupports.next_triangle {V : Type} [Fintype V] {G : SimpleGraph V}
    {R : Set V} {T : TriangleBoundary G R} {i : Fin 3} {l : Fin 2}
    (S : CenterSupports T i l) (hR : MinimumSide G R) (hClique : G.IsClique (Rᶜ : Set V))
    (hLower : ∀ A : Set V, A ≠ univ → 5 ≤ A.ncard → 20 ≤ potential G A)
    (hDeg : ∀ v, 4 ≤ (G.neighborSet v).ncard) :
    ∃ R' : Set V, MinimumSide G R' ∧ G.IsClique (R'ᶜ : Set V) ∧
      (∀ v ∈ (R'ᶜ : Set V), (G.neighborSet v).ncard = 4) ∧ T.q i ∈ R' ∧
      ∃ z ∉ R', G.Adj (T.q i) z := by
  classical
  obtain ⟨_,hSmall,hCo,hUPot⟩ := S.transition_count hR hClique hLower
  let U := S.A ∪ S.B
  let R' := U ∪ Rᶜ
  let D := R'ᶜ
  have hUR : U ⊆ R := Set.union_subset S.aSubset S.bSubset
  have hDR : D ⊆ R := fun x hx => by by_contra h; exact hx (Or.inr h)
  have hDU : Disjoint U D := Set.disjoint_left.mpr (fun _ ha hd => hd (Or.inl ha))
  have hDQ : Disjoint U (Rᶜ : Set V) := Set.disjoint_left.mpr (fun _ ha hq => hq (hUR ha))
  have hRpart : U ∪ D = R := by
    ext x
    constructor
    · exact fun h => h.elim (hUR ·) (hDR ·)
    · intro hx
      by_cases hu : x ∈ U
      · exact Or.inl hu
      · exact Or.inr (fun h => h.elim hu (fun h => h hx))
  have hbD : (T.p i (1-l)).val ∈ D :=
    fun h => h.elim (fun hu => hu.elim S.aOther S.bOther) (fun h => h (T.p i (1-l)).property)
  have hCutOne : cut G Rᶜ D = 1 := by
    rw [← T.q_range, ← Set.image_univ, T.cut_enum _ hDR]
    have he : {p : Fin 3 × Fin 2 | p.1 ∈ (univ : Set (Fin 3)) ∧ (T.p p.1 p.2).val ∈ D} =
        {(i,1-l)} := by
      ext p
      rcases p with ⟨j,k⟩
      constructor
      · rintro ⟨_,hD⟩
        apply Set.mem_singleton_iff.mpr
        by_contra hn
        exact hD (Or.inl (S.covered j k hn))
      · rintro h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp h)
        exact ⟨trivial,hbD⟩
    rw [he, Set.ncard_singleton]
  have hDComp : Dᶜ = U ∪ (Rᶜ : Set V) := compl_compl R'
  have hCutD : cut G D Dᶜ = cut G U D + 1 := by
    rw [hDComp, cut_union_right G _ _ _ hDQ, cut_comm G D U, cut_comm G D Rᶜ, hCutOne]
  let _ : Fintype D := Fintype.ofFinite _
  have hcD : Fintype.card D = 3 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hCo
  have hEdges := (G.induce D).card_edgeFinset_le_card_choose_two
  rw [← ncard_edges_eq_card, hcD, show (3 : ℕ).choose 2 = 3 by decide] at hEdges
  have hPot := potential_disjoint_union G hDU
  rw [hRpart] at hPot
  change potential G U = 34 at hUPot
  rw [hUPot, hR.pot] at hPot
  unfold potential at hPot
  change D.ncard = 3 at hCo
  rw [hCo] at hPot
  have hDegreeSum := degree_sum_cut G D
  rw [hCutD] at hDegreeSum
  have hTwelve : 12 ≤ ∑ d : D, (G.neighborSet d).ncard := by
    simpa only [Finset.sum_const, Finset.card_univ, hcD, Nat.nsmul_eq_mul] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset D)) (fun d _ => hDeg d))
  have hThree : (G.induce D).edgeSet.ncard = 3 := by omega
  have hAll (v : D) : (G.neighborSet v).ncard = 4 := by
    have h := hDeg v
    by_contra! hn
    have hlt : (∑ _d : D, (4 : ℕ)) < ∑ d : D, (G.neighborSet d).ncard :=
      Finset.sum_lt_sum (fun d _ => hDeg d) ⟨v,Finset.mem_univ _,by omega⟩
    rw [Finset.sum_const, Finset.card_univ, hcD, Nat.nsmul_eq_mul] at hlt
    omega
  have hTop : G.induce D = ⊤ := by
    apply SimpleGraph.edgeFinset_inj.mp
    apply Finset.eq_of_subset_of_card_le (SimpleGraph.edgeFinset_mono le_top)
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, ← ncard_edges_eq_card, hcD, hThree]
    decide
  have hDClique : G.IsClique D := by
    intro a ha b hb hab
    have h := congrArg (fun K : SimpleGraph D => K.Adj ⟨a,ha⟩ ⟨b,hb⟩) hTop
    exact h.mpr (fun he => hab (congrArg Subtype.val he))
  have hqi : T.q i ∈ (Rᶜ : Set V) := T.q_range ▸ ⟨i,rfl⟩
  exact ⟨R',hSmall,hDClique,fun v hv => hAll ⟨v,hv⟩,Or.inr hqi,
    (T.p i (1-l)).val,hbD,(T.neighbors i _).mpr ⟨1-l,rfl⟩⟩

theorem rule_out_residual_triangle {V : Type} [Fintype V] {G : SimpleGraph V}
    {R : Set V} (T : TriangleBoundary G R) (hR : MinimumSide G R)
    (hMin : Classical.choose minimalSpec G) (hBounds : Classical.choose oreBoundsSpec)
    (hBasic : Classical.choose basicSpec G) (hNo : ¬ G.Colorable 4)
    (hLow : ∀ A : Set V, 5 ≤ A.ncard → A.ncard + 2 ≤ Fintype.card V → 20 < potential G A)
    (hLower : ∀ A : Set V, A ≠ univ → 5 ≤ A.ncard → 20 ≤ potential G A)
    (hClique : G.IsClique (Rᶜ : Set V)) (hDegTri : ∀ i, (G.neighborSet (T.q i)).ncard = 4) :
    False := by
  have hd := T.three_distinct_pairs hR hMin hBounds hBasic hNo hLow hClique
  obtain ⟨S⟩ := T.center_supports hR hMin hBounds hNo hLow hClique hd 0 0
  have hB := hBasic
  rw [Classical.choose_spec basicSpec] at hB
  have hDeg : ∀ v, 4 ≤ (G.neighborSet v).ncard := by
    simpa only [Classical.choose_spec degreeSpec] using hB.1
  obtain ⟨R',hR',hCl',hd',hq,z,hz,hqz⟩ := S.next_triangle hR hClique hLower hDeg
  have he := Set.ncard_add_ncard_compl R'
  rw [Nat.card_eq_fintype_card] at he
  have hSizes := S.transition_count hR hClique hLower
  -- Count the complement of R' through the degree-four triangle constructed above.
  have hR'3 : (R'ᶜ : Set V).ncard = 3 := by
    have hq3 := T.q_card
    have heR := Set.ncard_add_ncard_compl R
    rw [Nat.card_eq_fintype_card] at heR
    have hEq := hR.smallest R' hR'.size hR'.coSize hR'.pot.le
    have hEq' := hR'.smallest R hR.size hR.coSize hR.pot.le
    omega
  obtain ⟨T'⟩ := TriangleBoundary.of_clique_degree hR'3 hCl' hd'
  obtain ⟨j,hj⟩ := T'.q_range.symm ▸ (show z ∈ (R'ᶜ : Set V) from hz)
  obtain ⟨l,hl⟩ := (T'.neighbors j ⟨T.q 0,hq⟩).mp (by rw [hj]; exact hqz.symm)
  have hD' := T'.three_distinct_pairs hR' hMin hBounds hBasic hNo hLow hCl'
  obtain ⟨S'⟩ := T'.center_supports hR' hMin hBounds hNo hLow hCl' hD' j l
  have hInside := S'.center_degree (S'.transition_count hR' hCl' hLower).1
  have hl' : (T'.p j l).val = T.q 0 := congrArg Subtype.val hl
  rw [hl'] at hInside
  have hNe : z ∉ G.neighborSet (T.q 0) ∩ R' := fun h => hz h.2
  have hLe := Set.ncard_le_ncard
    (show insert z (G.neighborSet (T.q 0) ∩ R') ⊆ G.neighborSet (T.q 0) from
      Set.insert_subset hqz Set.inter_subset_left)
  rw [Set.ncard_insert_of_notMem hNe, hDegTri] at hLe
  omega

end BK.Lemma38


open Set SimpleGraph BK.Lemma38
open OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R2

theorem OMA.solution : OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R2_H3_R1.H2 := by
  classical
  intro certificate _ bounds _ oreClique V _ G hMin hBasic
  have hB := hBasic
  rw [Classical.choose_spec basicSpec] at hB
  have hBad := hMin
  rw [Classical.choose_spec minimalSpec, Classical.choose_spec badSpec] at hBad
  have hNo := (Classical.choose_spec criticalSpec ▸ hBad.1.1).1
  have hGlobal : 6 ≤ potential G univ := by
    have hBadPot := hBad.1.2.2
    rw [potential_univ]
    omega
  have hDeg : ∀ v, 4 ≤ (G.neighborSet v).ncard := by
    simpa only [Classical.choose_spec degreeSpec] using hB.1
  have hProper {S : Set V} (hCo : S.ncard + 2 ≤ Fintype.card V) : S ≠ univ := by
    intro he
    rw [he, Set.ncard_univ, Nat.card_eq_fintype_card] at hCo
    omega
  have hSimpleLower (S : Set V) (hs : 5 ≤ S.ncard) (hCo : S.ncard + 2 ≤ Fintype.card V) :
      12 < potential G S := by
    have hn : S.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    have hl := hB.2.2.1 S hn (hProper hCo)
    simp only [Classical.choose_spec rhoSpec] at hl
    change potential G univ + 8 ≤ potential G S at hl
    omega
  have hChoose (S : Set V) (hs : 5 ≤ S.ncard) (hCo : S.ncard + 2 ≤ Fintype.card V) :
      ∃ f : (G.induce S).Coloring (Fin 4), 2 ≤ (Classical.choose colorsSpec f).ncard :=
    two_active_colors certificate (hB.2.1 S (hProper hCo) (by omega)) (hB.2.2.2.1 S (hProper hCo))
  have hLow (S : Set V) (hs : 5 ≤ S.ncard) (hCo : S.ncard + 2 ≤ Fintype.card V) :
      20 < potential G S := by
    by_contra! hPot
    obtain ⟨f,hf⟩ := hChoose S hs hCo
    have hLocal : ∀ U : Set V, 5 ≤ U.ncard → U.ncard + 2 ≤ Fintype.card V →
      4 + 8 * (if potential G S ≤ 20 then (1 : ℤ) else 2) < potential G U := by
      simp only [if_pos hPot]
      exact hSimpleLower
    rcases replacement_cases G f hBasic (hProper hCo) hs hLocal (by omega) hGlobal hf with hY | h
    · have hQ : 2 ≤ (Sᶜ : Set V).ncard := by
        have he := Set.ncard_add_ncard_compl S
        rw [Nat.card_eq_fintype_card] at he
        omega
      have ht := (complete_replacement_triangle G f hY hf hQ hGlobal (by omega)).1
      omega
    · obtain ⟨_,_,_,_,_,_,_,hh⟩ := h
      omega
  have hLower (S : Set V) (hp : S ≠ univ) (hs : 5 ≤ S.ncard) : 20 ≤ potential G S := by
    by_cases hCo : S.ncard + 2 ≤ Fintype.card V
    · exact (hLow S hs hCo).le
    · have hLt := Set.ncard_lt_card hp
      have he := Set.ncard_add_ncard_compl S
      rw [Nat.card_eq_fintype_card] at hLt he
      have hCard : Sᶜ.ncard = 1 := by omega
      obtain ⟨v,hv⟩ := Set.ncard_eq_one.mp hCard
      have hEq : S = ({v} : Set V)ᶜ := compl_injective (by simpa using hv)
      rw [hEq, potential_of_missing_one]
      have := hDeg v
      omega
  have hNone : ¬ ∃ S : Set V, 5 ≤ S.ncard ∧ S.ncard + 2 ≤ Fintype.card V ∧ potential G S ≤ 24 := by
    rintro ⟨S,hS,hCo,hPot⟩
    let P (n : ℕ) := ∃ A : Set V, 5 ≤ A.ncard ∧ A.ncard + 2 ≤ Fintype.card V ∧
      potential G A ≤ 24 ∧ A.ncard = n
    have hp : ∃ n, P n := ⟨S.ncard,S,hS,hCo,hPot,rfl⟩
    obtain ⟨R,hRs,hRCo,hRp,hRCard⟩ := Nat.find_spec hp
    have hSmallest (A : Set V) (hs : 5 ≤ A.ncard) (hc : A.ncard + 2 ≤ Fintype.card V)
        (hpot : potential G A ≤ 24) : R.ncard ≤ A.ncard :=
      hRCard.symm ▸ Nat.find_min' hp ⟨A,hs,hc,hpot,rfl⟩
    obtain ⟨f,hf⟩ := hChoose R hRs hRCo
    have hR20 := hLow R hRs hRCo
    have hLocal : ∀ U : Set V, 5 ≤ U.ncard → U.ncard + 2 ≤ Fintype.card V →
      4 + 8 * (if potential G R ≤ 20 then (1 : ℤ) else 2) < potential G U := by
      simp only [if_neg (not_le.mpr hR20)]
      exact hLow
    have hQ : 2 ≤ (Rᶜ : Set V).ncard := by
      have he := Set.ncard_add_ncard_compl R
      rw [Nat.card_eq_fintype_card] at he
      omega
    rcases replacement_cases G f hBasic (hProper hRCo) hRs hLocal hRp hGlobal hf with hY | h
    · obtain ⟨hR24,_,T,hClique,hDegT⟩ := complete_replacement_triangle G f hY hf hQ hGlobal hRp
      exact rule_out_residual_triangle T ⟨hRs,hRCo,hR24,hSmallest⟩ hMin bounds hBasic hNo
        hLow hLower hClique hDegT
    · obtain ⟨T,_,hInd,hOre,hFull,hSingle,_,_⟩ := h
      apply rule_out_singleton_replacement G f T hInd hOre hFull hSingle bounds oreClique hBasic hRp hGlobal
      intro A hAQ hA
      have hCard := Set.ncard_le_ncard hAQ
      have hTot := Set.ncard_add_ncard_compl R
      rw [Nat.card_eq_fintype_card] at hTot
      by_cases hSmall : A.ncard ≤ 4
      · have := (small_set_bound G A hA hSmall).1
        omega
      · have := hLow A (by omega) (by omega)
        omega
  intro R hside
  rw [Classical.choose_spec sideSpec] at hside
  simp only [Classical.choose_spec rhoSpec]
  change 24 ≤ potential G R ∧ (potential G R = 24 → R.ncard = 4 ∧ G.IsClique R)
  by_cases hSmall : R.ncard ≤ 4
  · exact small_set_bound G R hside.1 hSmall
  · have hLarge : 24 < potential G R := by
      by_contra! hp
      exact hNone ⟨R,by omega,hside.2,hp⟩
    exact ⟨hLarge.le, fun h => (hLarge.ne h.symm).elim⟩

