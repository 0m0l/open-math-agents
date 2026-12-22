import OMAReductions.R_mo_42187_R1

/-!
# Proof of mo-42187.R1.H1 (Dirac prism-free nonplanar theorem and spanning-tree bound)

Proves `OMA.R_mo_42187_R1.H1`: any edge-minimal 3-connected nonplanar prism-free graph on
`Fin n` has strictly more spanning trees than some 3-connected graph on `Fin n`.
-/

namespace OMA.Mo42187H1

open SimpleGraph Finset
open OMA.S_mo_42187

private abbrev Prism : SimpleGraph (Fin 3 × Fin 2) :=
  SimpleGraph.boxProd (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 2))

private def SetAdj {V : Type*} (G : SimpleGraph V) (A B : Set V) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, G.Adj a b

private def ConnSet {V : Type*} (G : SimpleGraph V) (A : Set V) : Prop :=
  A.Nonempty ∧ (G.induce A).Connected

private lemma setAdj_symm {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (h : SetAdj G A B) : SetAdj G B A := by
  obtain ⟨a, ha, b, hb, hab⟩ := h
  exact ⟨b, hb, a, ha, hab.symm⟩

private lemma setAdj_mono {V : Type*} {G : SimpleGraph V} {A A' B B' : Set V}
    (hA : A ⊆ A') (hB : B ⊆ B') (h : SetAdj G A B) : SetAdj G A' B' := by
  obtain ⟨a, ha, b, hb, hab⟩ := h
  exact ⟨a, hA ha, b, hB hb, hab⟩

private lemma connSet_singleton {V : Type*} (G : SimpleGraph V) (v : V) :
    ConnSet G {v} := by
  refine ⟨⟨v, Set.mem_singleton v⟩, @SimpleGraph.Connected.mk _ _ ?_ ⟨⟨v, Set.mem_singleton v⟩⟩⟩
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  have h1 : a = v := Set.mem_singleton_iff.mp ha
  have h2 : b = v := Set.mem_singleton_iff.mp hb
  subst h1; subst h2; exact SimpleGraph.Reachable.refl _

private lemma walk_induce_mono {V : Type*} {G : SimpleGraph V} {A B : Set V} (hAB : A ⊆ B)
    {x y : A} (w : (G.induce A).Walk x y) :
    (G.induce B).Reachable ⟨x.val, hAB x.property⟩ ⟨y.val, hAB y.property⟩ := by
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v z huv _ ih =>
    have hadj : (G.induce B).Adj ⟨u.val, hAB u.property⟩ ⟨v.val, hAB v.property⟩ := huv
    exact (SimpleGraph.Adj.reachable hadj).trans ih

private lemma connSet_union_of_setAdj {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (hA : ConnSet G A) (hB : ConnSet G B) (hAB : SetAdj G A B) :
    ConnSet G (A ∪ B) := by
  obtain ⟨a0, ha0, b0, hb0, hab⟩ := hAB
  refine ⟨⟨a0, Or.inl ha0⟩, @SimpleGraph.Connected.mk _ _ ?_ ⟨⟨a0, Or.inl ha0⟩⟩⟩
  have hlink : (G.induce (A ∪ B)).Reachable ⟨a0, Or.inl ha0⟩ ⟨b0, Or.inr hb0⟩ :=
    SimpleGraph.Adj.reachable (G := G.induce (A ∪ B)) (u := ⟨a0, Or.inl ha0⟩) (v := ⟨b0, Or.inr hb0⟩) hab
  have hreach_a0 : ∀ x : (A ∪ B : Set V), (G.induce (A ∪ B)).Reachable ⟨a0, Or.inl ha0⟩ x := by
    rintro ⟨x, hx | hx⟩
    · exact walk_induce_mono Set.subset_union_left (hA.2 ⟨a0, ha0⟩ ⟨x, hx⟩).some
    · exact hlink.trans (walk_induce_mono Set.subset_union_right (hB.2 ⟨b0, hb0⟩ ⟨x, hx⟩).some)
  intro x y
  exact (hreach_a0 x).symm.trans (hreach_a0 y)

private lemma connSet_union_of_inter {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (hA : ConnSet G A) (hB : ConnSet G B) (hI : (A ∩ B).Nonempty) :
    ConnSet G (A ∪ B) := by
  obtain ⟨m, hmA, hmB⟩ := hI
  refine ⟨⟨m, Or.inl hmA⟩, @SimpleGraph.Connected.mk _ _ ?_ ⟨⟨m, Or.inl hmA⟩⟩⟩
  have hreach_m : ∀ x : (A ∪ B : Set V), (G.induce (A ∪ B)).Reachable ⟨m, Or.inl hmA⟩ x := by
    rintro ⟨x, hx | hx⟩
    · exact walk_induce_mono Set.subset_union_left (hA.2 ⟨m, hmA⟩ ⟨x, hx⟩).some
    · exact walk_induce_mono Set.subset_union_right (hB.2 ⟨m, hmB⟩ ⟨x, hx⟩).some
  intro x y
  exact (hreach_m x).symm.trans (hreach_m y)

private lemma hasMinor_prism_of_six {n : ℕ} {G : SimpleGraph (Fin n)}
    {U0 U1 U2 V0 V1 V2 : Set (Fin n)}
    (hU0 : ConnSet G U0) (hU1 : ConnSet G U1) (hU2 : ConnSet G U2)
    (hV0 : ConnSet G V0) (hV1 : ConnSet G V1) (hV2 : ConnSet G V2)
    (d01 : Disjoint U0 U1) (d02 : Disjoint U0 U2) (d12 : Disjoint U1 U2)
    (dv01 : Disjoint V0 V1) (dv02 : Disjoint V0 V2) (dv12 : Disjoint V1 V2)
    (du0v0 : Disjoint U0 V0) (du0v1 : Disjoint U0 V1) (du0v2 : Disjoint U0 V2)
    (du1v0 : Disjoint U1 V0) (du1v1 : Disjoint U1 V1) (du1v2 : Disjoint U1 V2)
    (du2v0 : Disjoint U2 V0) (du2v1 : Disjoint U2 V1) (du2v2 : Disjoint U2 V2)
    (eU01 : SetAdj G U0 U1) (eU02 : SetAdj G U0 U2) (eU12 : SetAdj G U1 U2)
    (eV01 : SetAdj G V0 V1) (eV02 : SetAdj G V0 V2) (eV12 : SetAdj G V1 V2)
    (eM0 : SetAdj G U0 V0) (eM1 : SetAdj G U1 V1) (eM2 : SetAdj G U2 V2) :
    HasMinor G Prism := by
  let f : Fin 3 × Fin 2 → Set (Fin n) := fun p =>
    match p.2.val, p.1.val with
    | 0, 0 => U0
    | 0, 1 => U1
    | 0, _ => U2
    | _, 0 => V0
    | _, 1 => V1
    | _, _ => V2
  refine ⟨f, ?_, ?_, ?_⟩
  · rintro ⟨i, s⟩
    fin_cases s <;> fin_cases i
    · exact hU0
    · exact hU1
    · exact hU2
    · exact hV0
    · exact hV1
    · exact hV2
  · rintro ⟨i, s⟩ ⟨j, t⟩ hne
    fin_cases s <;> fin_cases t <;> fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hne
      | exact d01 | exact d01.symm | exact d02 | exact d02.symm | exact d12 | exact d12.symm
      | exact dv01 | exact dv01.symm | exact dv02 | exact dv02.symm | exact dv12 | exact dv12.symm
      | exact du0v0 | exact du0v0.symm | exact du0v1 | exact du0v1.symm | exact du0v2 | exact du0v2.symm
      | exact du1v0 | exact du1v0.symm | exact du1v1 | exact du1v1.symm | exact du1v2 | exact du1v2.symm
      | exact du2v0 | exact du2v0.symm | exact du2v1 | exact du2v1.symm | exact du2v2 | exact du2v2.symm
  · rintro ⟨i, s⟩ ⟨j, t⟩ hadj
    fin_cases s <;> fin_cases t <;> fin_cases i <;> fin_cases j <;> dsimp only [f]
    all_goals first
      | (solve | simp [Prism, SimpleGraph.boxProd_adj] at hadj)
      | exact eU01 | exact setAdj_symm eU01 | exact eU02 | exact setAdj_symm eU02
      | exact eU12 | exact setAdj_symm eU12
      | exact eV01 | exact setAdj_symm eV01 | exact eV02 | exact setAdj_symm eV02
      | exact eV12 | exact setAdj_symm eV12
      | exact eM0 | exact setAdj_symm eM0 | exact eM1 | exact setAdj_symm eM1
      | exact eM2 | exact setAdj_symm eM2

private lemma exists_escape_set_aux {V : Type*} {G : SimpleGraph V} :
    ∀ (k : ℕ) {A Y Z : Set V} (hAZ : Disjoint A Z) (hYZ : Disjoint Y Z), Disjoint A Y →
      ∀ {a0 : V} (ha0 : a0 ∈ A) {y0 : V} (hy0 : y0 ∈ Y)
        (w : (G.induce Zᶜ).Walk ⟨a0, Set.disjoint_left.mp hAZ ha0⟩
          ⟨y0, Set.disjoint_left.mp hYZ hy0⟩),
      w.length = k →
      ∃ (Q : Set V) (a y : V),
        a ∈ A ∧ a ∈ Q ∧ y ∈ Y ∧ ConnSet G Q ∧ SetAdj G Q {y} ∧
        Disjoint Q Y ∧ Disjoint Q Z ∧ (∀ v ∈ Q, v ∈ A → v = a) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro A Y Z hAZ hYZ hAY a0 ha0 y0 hy0 w hwlen
    cases w with
    | nil =>
      exact absurd ha0 (Set.disjoint_right.mp hAY hy0)
    | @cons u v z huv w' =>
      have hk' : w'.length < k := by rw [← hwlen]; simp
      by_cases hvY : v.val ∈ Y
      · refine ⟨{a0}, a0, v.val, ha0, Set.mem_singleton a0, hvY,
          connSet_singleton G a0, ⟨a0, Set.mem_singleton a0, v.val, Set.mem_singleton _, huv⟩,
          Set.disjoint_singleton_left.mpr (Set.disjoint_left.mp hAY ha0),
          Set.disjoint_singleton_left.mpr (Set.disjoint_left.mp hAZ ha0),
          fun x hx _ => Set.mem_singleton_iff.mp hx⟩
      · by_cases hvA : v.val ∈ A
        · exact ih w'.length hk' hAZ hYZ hAY hvA hy0 w' rfl
        · have hA'Z : Disjoint (A ∪ {v.val}) Z :=
            hAZ.union_left (Set.disjoint_singleton_left.mpr v.property)
          have hA'Y : Disjoint (A ∪ {v.val}) Y :=
            hAY.union_left (Set.disjoint_singleton_left.mpr hvY)
          obtain ⟨Q', a', y', ha', ha'Q', hy'Y, hQ'c, hQ'adj, hQ'Y, hQ'Z, hQ'uniq⟩ :=
            ih w'.length hk' hA'Z hYZ hA'Y (Or.inr (Set.mem_singleton v.val)) hy0 w' rfl
          rcases ha' with ha'A | ha'v
          · exact ⟨Q', a', y', ha'A, ha'Q', hy'Y, hQ'c, hQ'adj, hQ'Y, hQ'Z,
              fun x hx hxA => hQ'uniq x hx (Or.inl hxA)⟩
          · have hav : a' = v.val := Set.mem_singleton_iff.mp ha'v
            subst hav
            refine ⟨{a0} ∪ Q', a0, y', ha0, Or.inl (Set.mem_singleton a0), hy'Y,
              connSet_union_of_setAdj (connSet_singleton G a0) hQ'c
                ⟨a0, Set.mem_singleton a0, v.val, ha'Q', huv⟩,
              setAdj_mono Set.subset_union_right Set.Subset.rfl hQ'adj,
              (Set.disjoint_singleton_left.mpr (Set.disjoint_left.mp hAY ha0)).union_left hQ'Y,
              (Set.disjoint_singleton_left.mpr (Set.disjoint_left.mp hAZ ha0)).union_left hQ'Z,
              ?_⟩
            rintro x (hx0 | hxQ') hxA
            · exact Set.mem_singleton_iff.mp hx0
            · have hxeq : x = v.val := hQ'uniq x hxQ' (Or.inl hxA)
              exact absurd (hxeq ▸ hxA) hvA

private lemma exists_escape_set {V : Type*} {G : SimpleGraph V}
    {A Y Z : Set V} (hAZ : Disjoint A Z) (hYZ : Disjoint Y Z) (hAY : Disjoint A Y)
    {a0 : V} (ha0 : a0 ∈ A) {y0 : V} (hy0 : y0 ∈ Y)
    (hreach : (G.induce Zᶜ).Reachable ⟨a0, Set.disjoint_left.mp hAZ ha0⟩
      ⟨y0, Set.disjoint_left.mp hYZ hy0⟩) :
    ∃ (Q : Set V) (a y : V),
      a ∈ A ∧ a ∈ Q ∧ y ∈ Y ∧ ConnSet G Q ∧ SetAdj G Q {y} ∧
      Disjoint Q Y ∧ Disjoint Q Z ∧ (∀ v ∈ Q, v ∈ A → v = a) := by
  obtain ⟨w⟩ := hreach
  exact exists_escape_set_aux w.length hAZ hYZ hAY ha0 hy0 w rfl

private lemma exists_escape_of_threeConn {n : ℕ} {G : SimpleGraph (Fin n)}
    (h3 : IsThreeConnected G) {S : Finset (Fin n)} (hS : S.card ≤ 2)
    {A Y : Set (Fin n)} (hAS : Disjoint A (S : Set (Fin n))) (hYS : Disjoint Y (S : Set (Fin n)))
    (hAY : Disjoint A Y) (hAne : A.Nonempty) (hYne : Y.Nonempty) :
    ∃ (Q : Set (Fin n)) (a y : Fin n),
      a ∈ A ∧ a ∈ Q ∧ y ∈ Y ∧ ConnSet G Q ∧ SetAdj G Q {y} ∧
      Disjoint Q Y ∧ Disjoint Q (S : Set (Fin n)) ∧ (∀ v ∈ Q, v ∈ A → v = a) := by
  obtain ⟨a0, ha0⟩ := hAne
  obtain ⟨y0, hy0⟩ := hYne
  have hconn := h3.2 S hS
  have hreach : (G.induce (S : Set (Fin n))ᶜ).Reachable
      ⟨a0, Set.disjoint_left.mp hAS ha0⟩ ⟨y0, Set.disjoint_left.mp hYS hy0⟩ :=
    hconn _ _
  exact exists_escape_set hAS hYS hAY ha0 hy0 hreach

/- Tree edge splitting, vertex components, and sink vertex for oriented finite trees. -/
private lemma walk_no_sym2_induce {V : Type*} {T : SimpleGraph V} {x y u v : V}
    (w : (T.deleteEdges {s(x, y)}).Walk u v) :
    (T.induce {z | (T.deleteEdges {s(x, y)}).Reachable u z}).Reachable
      ⟨u, SimpleGraph.Reachable.refl _⟩ ⟨v, ⟨w⟩⟩ := by
  have hstep : ∀ {a b : V} (p : (T.deleteEdges {s(x, y)}).Walk a b)
      (ha : (T.deleteEdges {s(x, y)}).Reachable u a),
      (T.induce {z | (T.deleteEdges {s(x, y)}).Reachable u z}).Reachable ⟨a, ha⟩ ⟨b, ha.trans ⟨p⟩⟩ := by
    intro a b p
    induction p with
    | nil => intro ha; exact SimpleGraph.Reachable.refl _
    | @cons p1 p2 p3 hp _ ih =>
      intro ha
      have ha2 : (T.deleteEdges {s(x, y)}).Reachable u p2 := ha.trans (SimpleGraph.Adj.reachable hp)
      have hadj : (T.induce {z | (T.deleteEdges {s(x, y)}).Reachable u z}).Adj ⟨p1, ha⟩ ⟨p2, ha2⟩ :=
        hp.1
      exact (SimpleGraph.Adj.reachable hadj).trans (ih ha2)
  exact hstep w (SimpleGraph.Reachable.refl _)

private lemma isCycle_cons_of_isPath {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : G.Adj u v) {p : G.Walk v u} (hp : p.IsPath) (he : s(u, v) ∉ p.edges) :
    (SimpleGraph.Walk.cons h p).IsCycle :=
  ⟨⟨⟨List.nodup_cons.mpr ⟨he, hp.edges_nodup⟩⟩, by simp⟩, hp.support_nodup⟩

private lemma tree_not_reachable_deleteEdge {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {x y : V} (hxy : T.Adj x y) :
    ¬ (T.deleteEdges {s(x, y)}).Reachable x y := by
  classical
  intro hr
  obtain ⟨w⟩ := hr
  let p := w.toPath
  have hno_e : ∀ {a b : V} (q : (T.deleteEdges {s(x, y)}).Walk a b), s(x, y) ∉ q.edges := by
    intro a b q
    induction q with
    | nil => simp
    | @cons u1 u2 u3 hu _ ih =>
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or]
      exact ⟨fun h => (SimpleGraph.deleteEdges_adj.mp hu).2 (Set.mem_singleton_iff.mpr h.symm), ih⟩
  have hp_edges : s(x, y) ∉ p.val.edges := hno_e p.val
  let hpT : T.Walk x y := p.val.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _))
  have hpT_path : hpT.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
    exact p.property.support_nodup.map Function.injective_id
  have hpT_edges : s(x, y) ∉ hpT.edges := by
    intro hm
    rw [SimpleGraph.Walk.edges_map, List.mem_map] at hm
    obtain ⟨e, he, heq⟩ := hm
    have he' : e = s(x, y) := by
      simpa using heq
    exact hp_edges (he' ▸ he)
  have hcyc : (SimpleGraph.Walk.cons hxy.symm hpT).IsCycle :=
    isCycle_cons_of_isPath hxy.symm hpT_path (by simpa [Sym2.eq_swap] using hpT_edges)
  exact hT.isAcyclic _ hcyc

private lemma tree_deleteEdge_reachable_either {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {x y : V} (hxy : T.Adj x y) (v : V) :
    (T.deleteEdges {s(x, y)}).Reachable x v ∨ (T.deleteEdges {s(x, y)}).Reachable y v := by
  have hwalk : ∀ {a : V} (w : T.Walk a v),
      (T.deleteEdges {s(x, y)}).Reachable a v ∨
      (T.deleteEdges {s(x, y)}).Reachable x v ∨
      (T.deleteEdges {s(x, y)}).Reachable y v := by
    intro a w
    induction w with
    | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
    | @cons u1 u2 u3 hu _ ih =>
      rcases ih with h1 | h2 | h3
      · by_cases he : s(u1, u2) = s(x, y)
        · rw [Sym2.eq_iff] at he
          rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inr h1)
          · exact Or.inr (Or.inl h1)
        · have hadj : (T.deleteEdges {s(x, y)}).Adj u1 u2 :=
            SimpleGraph.deleteEdges_adj.mpr ⟨hu, fun h => he (Set.mem_singleton_iff.mp h)⟩
          exact Or.inl ((SimpleGraph.Adj.reachable hadj).trans h1)
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
  rcases hwalk (hT.connected x v).some with h | h | h
  · exact Or.inl h
  · exact Or.inl h
  · exact Or.inr h

private lemma connSet_deleteEdge_comp {V : Type*} (T : SimpleGraph V) (x y : V) :
    ConnSet T {z | (T.deleteEdges {s(x, y)}).Reachable x z} := by
  refine ⟨⟨x, SimpleGraph.Reachable.refl _⟩,
    @SimpleGraph.Connected.mk _ _ ?_ ⟨⟨x, SimpleGraph.Reachable.refl _⟩⟩⟩
  intro a b
  exact (walk_no_sym2_induce a.property.some).symm.trans (walk_no_sym2_induce b.property.some)

private lemma tree_edge_split {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {x y : V} (hxy : T.Adj x y) :
    let T' := T.deleteEdges {s(x, y)}
    let A := {v : V | T'.Reachable x v}
    let B := {v : V | T'.Reachable y v}
    x ∈ A ∧ y ∈ B ∧ Disjoint A B ∧ A ∪ B = Set.univ ∧ ConnSet T A ∧ ConnSet T B := by
  intro T' A B
  have hnr : ¬ T'.Reachable x y := tree_not_reachable_deleteEdge hT hxy
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro v hvA hvB
    exact hnr (hvA.trans hvB.symm)
  have hunion : A ∪ B = Set.univ := by
    ext v; simp only [Set.mem_union, Set.mem_univ, iff_true]
    exact tree_deleteEdge_reachable_either hT hxy v
  have hconnA : ConnSet T A := connSet_deleteEdge_comp T x y
  have hconnB : ConnSet T B := by
    have hB : B = {z | (T.deleteEdges {s(y, x)}).Reachable y z} := by
      ext z; simp [B, T', Sym2.eq_swap]
    rw [hB]
    exact connSet_deleteEdge_comp T y x
  exact ⟨SimpleGraph.Reachable.refl _, SimpleGraph.Reachable.refl _, hdisj, hunion, hconnA, hconnB⟩

private lemma tree_comp_disjoint {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {c y1 y2 : V} (h1 : T.Adj c y1) (h2 : T.Adj c y2) (hne : y1 ≠ y2) :
    Disjoint {v : V | (T.deleteEdges {s(c, y1)}).Reachable y1 v}
      {v : V | (T.deleteEdges {s(c, y2)}).Reachable y2 v} := by
  classical
  rw [Set.disjoint_left]
  intro v hv1 hv2
  -- Walk from y1 to v avoiding s(c, y1) cannot pass through c (else y1 reaches c avoiding s(c, y1))
  have hno_c1 : ∀ (w : (T.deleteEdges {s(c, y1)}).Walk y1 v), c ∉ w.support := by
    intro w hc
    have hrc : (T.deleteEdges {s(c, y1)}).Reachable y1 c := ⟨w.takeUntil c hc⟩
    exact tree_not_reachable_deleteEdge hT h1 hrc.symm
  have hno_c2 : ∀ (w : (T.deleteEdges {s(c, y2)}).Walk y2 v), c ∉ w.support := by
    intro w hc
    have hrc : (T.deleteEdges {s(c, y2)}).Reachable y2 c := ⟨w.takeUntil c hc⟩
    exact tree_not_reachable_deleteEdge hT h2 hrc.symm
  obtain ⟨w1⟩ := hv1
  obtain ⟨w2⟩ := hv2
  -- Combine w1 and w2.reverse in T \ {c} to get a path from y1 to y2 avoiding c, then close via c!
  have hreach_noc : (T.induce ({c} : Set V)ᶜ).Reachable
      ⟨y1, Set.mem_compl_singleton_iff.mpr h1.ne.symm⟩
      ⟨y2, Set.mem_compl_singleton_iff.mpr h2.ne.symm⟩ := by
    have hlift : ∀ {a b : V} (w : T.Walk a b) (hc : c ∉ w.support),
        (T.induce ({c} : Set V)ᶜ).Reachable
          ⟨a, Set.mem_compl_singleton_iff.mpr (fun h => hc (h ▸ SimpleGraph.Walk.start_mem_support w))⟩
          ⟨b, Set.mem_compl_singleton_iff.mpr (fun h => hc (h ▸ SimpleGraph.Walk.end_mem_support w))⟩ := by
      intro a b w
      induction w with
      | nil => intro _; exact SimpleGraph.Reachable.refl _
      | @cons u1 u2 u3 hu w' ih =>
        intro hc
        have hc1 : u1 ∈ ({c} : Set V)ᶜ := Set.mem_compl_singleton_iff.mpr (fun h => hc (by simp [h]))
        have hc' : c ∉ w'.support := fun h => hc (by simp [h])
        have hc2 : u2 ∈ ({c} : Set V)ᶜ :=
          Set.mem_compl_singleton_iff.mpr (fun h => hc' (h ▸ SimpleGraph.Walk.start_mem_support w'))
        exact (SimpleGraph.Adj.reachable (G := T.induce ({c} : Set V)ᶜ) (u := ⟨u1, hc1⟩) (v := ⟨u2, hc2⟩) hu).trans (ih hc')
    let w1T : T.Walk y1 v := w1.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _))
    let w2T : T.Walk y2 v := w2.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _))
    have hc1 : c ∉ w1T.support := by simpa [w1T, SimpleGraph.Walk.support_map] using hno_c1 w1
    have hc2 : c ∉ w2T.support := by simpa [w2T, SimpleGraph.Walk.support_map] using hno_c2 w2
    exact (hlift w1T hc1).trans (hlift w2T hc2).symm
  obtain ⟨p0⟩ := hreach_noc
  let p := p0.toPath
  let hpT : T.Walk y1 y2 := p.val.map (SimpleGraph.Embedding.induce _).toHom
  have hpT_path : hpT.IsPath := by
    have h : (p.val.map (SimpleGraph.Embedding.induce _).toHom).support.Nodup := by
      rw [SimpleGraph.Walk.support_map]
      exact p.property.support_nodup.map Subtype.val_injective
    exact (SimpleGraph.Walk.isPath_def _).mpr h
  have hc_not : c ∉ hpT.support := by
    intro hm
    change c ∈ (p.val.map (SimpleGraph.Embedding.induce _).toHom).support at hm
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hm
    obtain ⟨x, _, hxc⟩ := hm
    exact x.property hxc
  have hcyc : (SimpleGraph.Walk.cons h1 (hpT.concat h2.symm)).IsCycle := by
    have hpath2 : (hpT.concat h2.symm).IsPath := by
      rw [SimpleGraph.Walk.concat_isPath_iff]
      exact ⟨hpT_path, hc_not⟩
    have hedge : s(c, y1) ∉ (hpT.concat h2.symm).edges := by
      rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton, not_or]
      refine ⟨?_, ?_⟩
      · intro hm
        have := SimpleGraph.Walk.fst_mem_support_of_mem_edges _ hm
        exact hc_not this
      · rw [Sym2.eq_iff]; rintro (⟨h1', _⟩ | ⟨_, h2'⟩)
        · exact h2.ne h1'
        · exact hne h2'
    exact isCycle_cons_of_isPath h1 hpath2 hedge
  exact hT.isAcyclic _ hcyc

private lemma tree_mem_some_comp {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {c v : V} (hvc : v ≠ c) :
    ∃ y : V, T.Adj c y ∧ (T.deleteEdges {s(c, y)}).Reachable y v := by
  classical
  obtain ⟨w⟩ := hT.connected c v
  let p := w.toPath
  have hp := p.property
  cases hpw : p.val with
  | nil => exact absurd rfl hvc
  | @cons _ y _ hcy w' =>
    rw [hpw] at hp
    have hcn : c ∉ w'.support := by
      have hnd := hp.support_nodup
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    refine ⟨y, hcy, ?_⟩
    have hdel : ∀ {a b : V} (q : T.Walk a b), c ∉ q.support → (T.deleteEdges {s(c, y)}).Reachable a b := by
      intro a b q
      induction q with
      | nil => intro _; exact SimpleGraph.Reachable.refl _
      | @cons u1 u2 u3 hu q' ih =>
        intro hc
        have hu1 : u1 ≠ c := fun h => hc (by simp [h])
        have hc' : c ∉ q'.support := fun h => hc (by simp [h])
        have hu2 : u2 ≠ c := fun h => hc' (h ▸ SimpleGraph.Walk.start_mem_support q')
        have hne_e : s(u1, u2) ≠ s(c, y) := by
          intro h
          rw [Sym2.eq_iff] at h
          rcases h with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact hu1 rfl
          · exact hu2 rfl
        have hadj : (T.deleteEdges {s(c, y)}).Adj u1 u2 :=
          SimpleGraph.deleteEdges_adj.mpr ⟨hu, fun h => hne_e (Set.mem_singleton_iff.mp h)⟩
        exact (SimpleGraph.Adj.reachable hadj).trans (ih hc')
    exact hdel w' hcn

private lemma tree_compl_two_comps_conn {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {c y1 y2 : V} (h1 : T.Adj c y1) (h2 : T.Adj c y2) :
    let D1 := {v : V | (T.deleteEdges {s(c, y1)}).Reachable y1 v}
    let D2 := {v : V | (T.deleteEdges {s(c, y2)}).Reachable y2 v}
    ConnSet T (D1 ∪ D2)ᶜ := by
  intro D1 D2
  have hc1 : c ∉ D1 := fun h => tree_not_reachable_deleteEdge hT h1 h.symm
  have hc2 : c ∉ D2 := fun h => tree_not_reachable_deleteEdge hT h2 h.symm
  have hc : c ∈ (D1 ∪ D2)ᶜ := fun h => h.elim hc1 hc2
  refine ⟨⟨c, hc⟩, @SimpleGraph.Connected.mk _ _ ?_ ⟨⟨c, hc⟩⟩⟩
  have hreach_c : ∀ x : ((D1 ∪ D2)ᶜ : Set V), (T.induce (D1 ∪ D2)ᶜ).Reachable ⟨c, hc⟩ x := by
    rintro ⟨v, hv⟩
    by_cases hvc : v = c
    · subst hvc; exact SimpleGraph.Reachable.refl _
    · obtain ⟨y, hcy, hyrv⟩ := tree_mem_some_comp hT hvc
      have hy1 : y ≠ y1 := fun h => hv (Or.inl (by subst h; exact hyrv))
      have hy2 : y ≠ y2 := fun h => hv (Or.inr (by subst h; exact hyrv))
      have hdisj1 := tree_comp_disjoint hT hcy h1 hy1
      have hdisj2 := tree_comp_disjoint hT hcy h2 hy2
      have hsub : {z | (T.deleteEdges {s(c, y)}).Reachable y z} ⊆ (D1 ∪ D2)ᶜ := by
        rintro z hz (h | h)
        · exact Set.disjoint_left.mp hdisj1 hz h
        · exact Set.disjoint_left.mp hdisj2 hz h
      have hcy_in : y ∈ (D1 ∪ D2)ᶜ := hsub (SimpleGraph.Reachable.refl _)
      have hstep1 : (T.induce (D1 ∪ D2)ᶜ).Reachable ⟨c, hc⟩ ⟨y, hcy_in⟩ :=
        SimpleGraph.Adj.reachable hcy
      have hstep2 := walk_induce_mono hsub (walk_no_sym2_induce hyrv.some).some
      exact hstep1.trans hstep2
  intro a b
  exact (hreach_c a).symm.trans (hreach_c b)

private lemma tree_sink_of_orient {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (dir : V → V → Prop)
    (hdir : ∀ u v, T.Adj u v → (dir u v ∨ dir v u) ∧ ¬ (dir u v ∧ dir v u)) :
    ∃ c : V, ∀ y : V, T.Adj c y → dir y c := by
  classical
  have hne : Nonempty V := hT.connected.nonempty
  -- Directed simple paths have length < Fintype.card V
  let IsDirPath : List V → Prop := fun L =>
    L ≠ [] ∧ L.Nodup ∧ L.IsChain (fun u v => T.Adj u v ∧ dir u v)
  have hex : ∃ L : List V, IsDirPath L :=
    ⟨[Classical.arbitrary V], List.cons_ne_nil _ _, List.nodup_singleton _, List.isChain_singleton _⟩
  have hle : ∀ L : List V, IsDirPath L → L.length ≤ Fintype.card V := fun L hL =>
    hL.2.1.length_le_card
  -- Pick a directed simple path of maximum length
  let S := (Finset.range (Fintype.card V + 1)).filter (fun k => ∃ L, IsDirPath L ∧ L.length = k)
  have hSne : S.Nonempty := by
    obtain ⟨L, hL⟩ := hex
    exact ⟨L.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hle L hL; omega), L, hL, rfl⟩⟩
  let m := S.max' hSne
  have hm_mem : m ∈ S := Finset.max'_mem S hSne
  obtain ⟨L, ⟨hLne, hLnd, hLch⟩, hLlen⟩ := (Finset.mem_filter.mp hm_mem).2
  refine ⟨L.getLast hLne, fun y hcy => ?_⟩
  rcases (hdir (L.getLast hLne) y hcy).1 with hdir_cy | hdir_yc
  · exfalso
    -- If y ∉ L, L ++ [y] is a longer directed path, contradicting maximality of m.
    -- If y ∈ L, then L has a suffix from y to L.getLast, plus edge to y gives a cycle in T!
    by_cases hyL : y ∈ L
    · have hwalk_of_chain : ∀ (M : List V) (hM : M ≠ []), M.Nodup →
          M.IsChain (fun u v => T.Adj u v ∧ dir u v) →
          ∃ p : T.Walk (M.head hM) (M.getLast hM), p.IsPath ∧ p.support = M := by
        intro M
        induction M with
        | nil => intro h; exact absurd rfl h
        | cons a rest ih =>
          intro _ hnd hch
          cases rest with
          | nil => exact ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, rfl⟩
          | cons b rest' =>
            have hnd' : (b :: rest').Nodup := (List.nodup_cons.mp hnd).2
            have hnot : a ∉ (b :: rest') := (List.nodup_cons.mp hnd).1
            rw [List.isChain_cons_cons] at hch
            obtain ⟨⟨hab, _⟩, hch'⟩ := hch
            obtain ⟨p', hp', hsupp'⟩ := ih (List.cons_ne_nil b rest') hnd' hch'
            refine ⟨SimpleGraph.Walk.cons hab p', ?_, ?_⟩
            · exact SimpleGraph.Walk.IsPath.cons hp' (by change a ∉ p'.support; rw [hsupp']; exact hnot)
            · change a :: p'.support = a :: b :: rest'; rw [hsupp']
      have hno_back_edge : ∀ {u v : V} (q : T.Walk u v), q.IsPath → 2 ≤ q.length → s(v, u) ∉ q.edges := by
        intro u v q hq hq2 hmem
        cases q with
        | nil => simp at hq2
        | @cons a1 a2 a3 ha q' =>
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
          rcases hmem with hfirst | hrest
          · rw [Sym2.eq_iff] at hfirst
            rcases hfirst with ⟨_, h12⟩ | ⟨h32, _⟩
            · exact ha.ne h12
            · cases q' with
              | nil => simp at hq2
              | @cons b1 b2 b3 hb q'' =>
                have hnd := hq.support_nodup
                simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
                exact hnd.2.1 (h32 ▸ SimpleGraph.Walk.end_mem_support q'')
          · have hnd := hq.support_nodup
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1 (SimpleGraph.Walk.snd_mem_support_of_mem_edges _ hrest)
      have hclose_cycle : ∀ {x : V} (q : T.Walk y x), q.IsPath → 2 ≤ q.length → x = L.getLast hLne → False := by
        rintro _ q hq hqlen rfl
        exact hT.isAcyclic _ (isCycle_cons_of_isPath hcy hq (hno_back_edge q hq hqlen))
      -- Split L at y: L = L1 ++ y :: L2
      obtain ⟨L1, L2, rfl⟩ := List.append_of_mem hyL
      have hsub_nd : (y :: L2).Nodup := (List.nodup_append.mp hLnd).2.1
      have hsub_ch : (y :: L2).IsChain (fun u v => T.Adj u v ∧ dir u v) :=
        (List.isChain_append.mp hLch).2.1
      obtain ⟨p, hp, hsupp⟩ := hwalk_of_chain (y :: L2) (List.cons_ne_nil _ _) hsub_nd hsub_ch
      have hlast_eq : (y :: L2).getLast (List.cons_ne_nil _ _) = (L1 ++ y :: L2).getLast hLne :=
        (List.getLast_append_of_ne_nil hLne (List.cons_ne_nil y L2)).symm
      cases L2 with
      | nil =>
        have : y = (L1 ++ [y]).getLast hLne := by rw [← hlast_eq]; rfl
        exact hcy.ne this.symm
      | cons b L2' =>
        cases L2' with
        | nil =>
          have hbc : b = (L1 ++ [y, b]).getLast hLne := by rw [← hlast_eq]; rfl
          rw [List.isChain_cons_cons] at hsub_ch
          exact (hdir ((L1 ++ [y, b]).getLast hLne) y hcy).2 ⟨hdir_cy, hbc ▸ hsub_ch.1.2⟩
        | cons d L2'' =>
          have hlen_p : 2 ≤ p.length := by
            have := congrArg List.length hsupp
            rw [SimpleGraph.Walk.length_support] at this
            simp only [List.length_cons] at this
            omega
          exact hclose_cycle p hp hlen_p hlast_eq
    · -- Extend L by y
      have hisChain_snoc : ∀ {R : V → V → Prop} (M : List V) (hM : M ≠ []),
          M.IsChain R → R (M.getLast hM) y → (M ++ [y]).IsChain R := by
        intro R M
        induction M with
        | nil => intro h; exact absurd rfl h
        | cons a rest ih =>
          intro _ hch hlast
          cases rest with
          | nil => simpa using hlast
          | cons b rest' =>
            rw [List.cons_append, List.cons_append, List.isChain_cons_cons]
            rw [List.isChain_cons_cons] at hch
            exact ⟨hch.1, ih (List.cons_ne_nil b rest') hch.2 (by simpa using hlast)⟩
      have hL'_ne : L ++ [y] ≠ [] := List.append_ne_nil_of_right_ne_nil L (List.cons_ne_nil _ _)
      have hL'_nd : (L ++ [y]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hLnd, List.nodup_singleton y, fun a ha b hb => by
          rw [List.mem_singleton.mp hb]; exact fun heq => hyL (heq ▸ ha)⟩
      have hL'_ch : (L ++ [y]).IsChain (fun u v => T.Adj u v ∧ dir u v) :=
        hisChain_snoc L hLne hLch ⟨hcy, hdir_cy⟩
      have hlen_le : (L ++ [y]).length ≤ Fintype.card V := hle _ ⟨hL'_ne, hL'_nd, hL'_ch⟩
      have hm'_mem : (L ++ [y]).length ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), L ++ [y], ⟨hL'_ne, hL'_nd, hL'_ch⟩, rfl⟩
      have hmax := Finset.le_max' S _ hm'_mem
      simp only [List.length_append, List.length_singleton] at hmax
      omega
  · exact hdir_yc

/- Finite combinatorial partition lemmas and prism-minor wrappers. -/
private lemma fin4_pair_partition (P Q : Fin 4 → Prop) [DecidablePred P] [DecidablePred Q]
    (hP : 2 ≤ (Finset.univ.filter P).card) (hQ : 2 ≤ (Finset.univ.filter Q).card)
    (hPQ : ∀ i, P i ∨ Q i) :
    ∃ a b c d : Fin 4, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      P a ∧ P b ∧ Q c ∧ Q d := by
  set SP := Finset.univ.filter P
  set SQ := Finset.univ.filter Q
  set SN := Finset.univ.filter (fun i : Fin 4 => ¬ P i)
  have hsum : SP.card + SN.card = 4 := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 4))) P
    simpa [SP, SN] using this
  by_cases h2 : 2 ≤ SN.card
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < SP.card)
    obtain ⟨c, hc, d, hd, hcd⟩ := Finset.one_lt_card.mp (by omega : 1 < SN.card)
    have haP : P a := (Finset.mem_filter.mp ha).2
    have hbP : P b := (Finset.mem_filter.mp hb).2
    have hcN : ¬ P c := (Finset.mem_filter.mp hc).2
    have hdN : ¬ P d := (Finset.mem_filter.mp hd).2
    exact ⟨a, b, c, d, hab,
      fun h => hcN (h ▸ haP), fun h => hdN (h ▸ haP),
      fun h => hcN (h ▸ hbP), fun h => hdN (h ▸ hbP), hcd,
      haP, hbP, (hPQ c).resolve_left hcN, (hPQ d).resolve_left hdN⟩
  · by_cases h1 : SN.card = 1
    · obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < SN.card)
      have hcN : ¬ P c := (Finset.mem_filter.mp hc).2
      have hcQ : Q c := (hPQ c).resolve_left hcN
      have hQe : 1 ≤ (SQ.erase c).card := by
        have hcSQ : c ∈ SQ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcQ⟩
        rw [Finset.card_erase_of_mem hcSQ]; omega
      obtain ⟨d, hd⟩ := Finset.card_pos.mp (by omega : 0 < (SQ.erase c).card)
      have hdc : d ≠ c := (Finset.mem_erase.mp hd).1
      have hdQ : Q d := (Finset.mem_filter.mp (Finset.mem_erase.mp hd).2).2
      have hPe : 2 ≤ (SP.erase d).card := by
        by_cases hdp : d ∈ SP
        · rw [Finset.card_erase_of_mem hdp]; omega
        · rw [Finset.erase_eq_of_notMem hdp]; omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (SP.erase d).card)
      have had : a ≠ d := (Finset.mem_erase.mp ha).1
      have hbd : b ≠ d := (Finset.mem_erase.mp hb).1
      have haP : P a := (Finset.mem_filter.mp (Finset.mem_erase.mp ha).2).2
      have hbP : P b := (Finset.mem_filter.mp (Finset.mem_erase.mp hb).2).2
      exact ⟨a, b, c, d, hab, fun h => hcN (h ▸ haP), had, fun h => hcN (h ▸ hbP), hbd, hdc.symm,
        haP, hbP, hcQ, hdQ⟩
    · have h0 : SN.card = 0 := by omega
      have hallP : ∀ x : Fin 4, P x := fun x => by
        by_contra hx
        have : 0 < SN.card := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
        omega
      obtain ⟨c, hc, d, hd, hcd⟩ := Finset.one_lt_card.mp (by omega : 1 < SQ.card)
      have hrem : 2 ≤ (Finset.univ \ ({c, d} : Finset (Fin 4))).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
            Finset.card_pair hcd]
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ {c, d}).card)
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and, not_or] at ha hb
      exact ⟨a, b, c, d, hab, ha.1, ha.2, hb.1, hb.2, hcd,
        hallP a, hallP b, (Finset.mem_filter.mp hc).2, (Finset.mem_filter.mp hd).2⟩

private lemma fin5_triple_partition (P : Fin 5 → Prop) [DecidablePred P]
    (hP : 3 ≤ (Finset.univ.filter P).card) :
    ∃ a b c d e : Fin 5,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧
      b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
      P a ∧ P b ∧ P c := by
  set S := Finset.univ.filter P
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hsub2 : ({a, b} : Finset (Fin 5)) ⊆ S := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hc_pos : 0 < (S \ {a, b}).card := by
    rw [Finset.card_sdiff_of_subset hsub2, Finset.card_pair hab]; omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hc_pos
  have hc' := Finset.mem_sdiff.mp hc
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc'
  have hac : a ≠ c := fun h => hc'.2.1 h.symm
  have hbc : b ≠ c := fun h => hc'.2.2 h.symm
  have h3card : ({a, b, c} : Finset (Fin 5)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
    simp [hab, hac]
  have hrem : 2 ≤ (Finset.univ \ ({a, b, c} : Finset (Fin 5))).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, h3card]
  obtain ⟨d, hd, e, he, hde⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ {a, b, c}).card)
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and, not_or] at hd he
  exact ⟨a, b, c, d, e, hab, hac, fun h => hd.1 h.symm, fun h => he.1 h.symm,
    hbc, fun h => hd.2.1 h.symm, fun h => he.2.1 h.symm,
    fun h => hd.2.2 h.symm, fun h => he.2.2 h.symm, hde,
    (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2, (Finset.mem_filter.mp hc'.1).2⟩

private lemma fin3_third (i j : Fin 3) (hij : i ≠ j) :
    ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
  fin_cases i <;> fin_cases j <;> simp_all <;> decide

private lemma fin3_others (r : Fin 3) :
    ∃ s t : Fin 3, r ≠ s ∧ r ≠ t ∧ s ≠ t := by
  fin_cases r <;> decide

private lemma fin3_overlap_partition (P Q : Fin 3 → Prop) [DecidablePred P] [DecidablePred Q]
    (hP : 2 ≤ (Finset.univ.filter P).card) (hQ : 2 ≤ (Finset.univ.filter Q).card)
    (hPQ : ∀ i, P i ∨ Q i) :
    ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ P i ∧ P j ∧ Q j ∧ Q k := by
  set SP := Finset.univ.filter P
  set SQ := Finset.univ.filter Q
  have hunion : SP ∪ SQ = Finset.univ := by
    ext x; simp only [SP, SQ, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hPQ x
  have hcard_u : (SP ∪ SQ).card = 3 := by rw [hunion]; simp
  by_cases hP3 : SP.card = 3
  · have hSPu : SP = Finset.univ := Finset.eq_univ_of_card SP (by simpa using hP3)
    obtain ⟨j, hj, k, hk, hjk⟩ := Finset.one_lt_card.mp (by omega : 1 < SQ.card)
    obtain ⟨i, hij, hik⟩ := fin3_third j k hjk
    have hiP : P i := (Finset.mem_filter.mp (hSPu.symm ▸ Finset.mem_univ i)).2
    have hjP : P j := (Finset.mem_filter.mp (hSPu.symm ▸ Finset.mem_univ j)).2
    exact ⟨i, j, k, hij.symm, hik.symm, hjk, hiP, hjP, (Finset.mem_filter.mp hj).2, (Finset.mem_filter.mp hk).2⟩
  · have hP2 : SP.card = 2 := by
      have := Finset.card_le_univ SP; simp at this; omega
    have hk_pos : 0 < (Finset.univ \ SP).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]; simp; omega
    obtain ⟨k, hk⟩ := Finset.card_pos.mp hk_pos
    have hkNotP : ¬ P k := by
      have := (Finset.mem_sdiff.mp hk).2
      simpa [SP] using this
    have hkQ : Q k := (hPQ k).resolve_left hkNotP
    have hinter : 0 < (SP ∩ SQ).card := by
      have := Finset.card_union_add_card_inter SP SQ
      omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hinter
    have hjP : P j := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2
    have hjQ : Q j := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).2).2
    have hi_pos : 0 < (SP.erase j).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_inter.mp hj).1]; omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hi_pos
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    have hiP : P i := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
    exact ⟨i, j, k, hij, fun h => hkNotP (h ▸ hiP), fun h => hkNotP (h ▸ hjP), hiP, hjP, hjQ, hkQ⟩

private lemma prism_of_K5_split {n : ℕ} {G : SimpleGraph (Fin n)}
    (f : Fin 4 → Set (Fin n)) (A B : Set (Fin n))
    (hf_conn : ∀ i, ConnSet G (f i)) (hA : ConnSet G A) (hB : ConnSet G B)
    (hf_disj : ∀ i j, i ≠ j → Disjoint (f i) (f j))
    (hAf : ∀ i, Disjoint A (f i)) (hBf : ∀ i, Disjoint B (f i)) (hAB_disj : Disjoint A B)
    (hf_adj : ∀ i j, i ≠ j → SetAdj G (f i) (f j)) (hAB_adj : SetAdj G A B)
    (hA_deg : ∃ i1 i2, i1 ≠ i2 ∧ SetAdj G A (f i1) ∧ SetAdj G A (f i2))
    (hB_deg : ∃ j1 j2, j1 ≠ j2 ∧ SetAdj G B (f j1) ∧ SetAdj G B (f j2))
    (hcov : ∀ i, SetAdj G A (f i) ∨ SetAdj G B (f i)) :
    HasMinor G Prism := by
  classical
  have hA2 : 2 ≤ (Finset.univ.filter (fun i => SetAdj G A (f i))).card := by
    obtain ⟨i1, i2, hne, h1, h2⟩ := hA_deg
    have hsub : ({i1, i2} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun i => SetAdj G A (f i)) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
    simpa [Finset.card_pair hne] using Finset.card_le_card hsub
  have hB2 : 2 ≤ (Finset.univ.filter (fun i => SetAdj G B (f i))).card := by
    obtain ⟨j1, j2, hne, h1, h2⟩ := hB_deg
    have hsub : ({j1, j2} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun i => SetAdj G B (f i)) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
    simpa [Finset.card_pair hne] using Finset.card_le_card hsub
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hAa, hAb, hBc, hBd⟩ :=
    fin4_pair_partition (fun i => SetAdj G A (f i)) (fun i => SetAdj G B (f i)) hA2 hB2 hcov
  exact hasMinor_prism_of_six hA (hf_conn a) (hf_conn b) hB (hf_conn c) (hf_conn d)
    (hAf a) (hAf b) (hf_disj a b hab)
    (hBf c) (hBf d) (hf_disj c d hcd)
    hAB_disj (hAf c) (hAf d)
    (hBf a).symm (hf_disj a c hac) (hf_disj a d had)
    (hBf b).symm (hf_disj b c hbc) (hf_disj b d hbd)
    hAa hAb (hf_adj a b hab)
    hBc hBd (hf_adj c d hcd)
    hAB_adj (hf_adj a c hac) (hf_adj b d hbd)

private lemma prism_of_K5_subgraph_ext {n : ℕ} {G : SimpleGraph (Fin n)}
    (u : Fin 5 → Fin n) (hu_inj : Function.Injective u)
    (hu_adj : ∀ i j, i ≠ j → G.Adj (u i) (u j))
    (C : Set (Fin n)) (hC : ConnSet G C) (hC_disj : ∀ i, u i ∉ C)
    (hC_deg : ∃ i1 i2 i3 : Fin 5, i1 ≠ i2 ∧ i1 ≠ i3 ∧ i2 ≠ i3 ∧
      SetAdj G C {u i1} ∧ SetAdj G C {u i2} ∧ SetAdj G C {u i3}) :
    HasMinor G Prism := by
  classical
  have hC3 : 3 ≤ (Finset.univ.filter (fun i => SetAdj G C {u i})).card := by
    obtain ⟨i1, i2, i3, h12, h13, h23, ha1, ha2, ha3⟩ := hC_deg
    have hsub : ({i1, i2, i3} : Finset (Fin 5)) ⊆ Finset.univ.filter (fun i => SetAdj G C {u i}) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;>
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
    have hcard : ({i1, i2, i3} : Finset (Fin 5)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
      simp [h12, h13]
    simpa [hcard] using Finset.card_le_card hsub
  obtain ⟨a, b, c, d, e, hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde, hCa, hCb, hCc⟩ :=
    fin5_triple_partition (fun i => SetAdj G C {u i}) hC3
  have ds : ∀ i j : Fin 5, i ≠ j → Disjoint ({u i} : Set (Fin n)) {u j} := fun i j hij =>
    Set.disjoint_singleton.mpr (fun h => hij (hu_inj h))
  have dC : ∀ i : Fin 5, Disjoint C {u i} := fun i => Set.disjoint_singleton_right.mpr (hC_disj i)
  have ea : ∀ i j : Fin 5, i ≠ j → SetAdj G {u i} {u j} := fun i j hij =>
    ⟨u i, Set.mem_singleton _, u j, Set.mem_singleton _, hu_adj i j hij⟩
  exact hasMinor_prism_of_six hC (connSet_singleton G (u a)) (connSet_singleton G (u b))
    (connSet_singleton G (u c)) (connSet_singleton G (u d)) (connSet_singleton G (u e))
    (dC a) (dC b) (ds a b hab)
    (ds c d hcd) (ds c e hce) (ds d e hde)
    (dC c) (dC d) (dC e)
    (ds a c hac) (ds a d had) (ds a e hae)
    (ds b c hbc) (ds b d hbd) (ds b e hbe)
    hCa hCb (ea a b hab)
    (ea c d hcd) (ea c e hce) (ea d e hde)
    hCc (ea a d had) (ea b e hbe)

private lemma prism_of_K33_balanced_split {n : ℕ} {G : SimpleGraph (Fin n)}
    (L1 L2 : Set (Fin n)) (R : Fin 3 → Set (Fin n)) (A B : Set (Fin n))
    (hL1 : ConnSet G L1) (hL2 : ConnSet G L2) (hR : ∀ i, ConnSet G (R i))
    (hA : ConnSet G A) (hB : ConnSet G B)
    (dL12 : Disjoint L1 L2) (dL1R : ∀ i, Disjoint L1 (R i)) (dL2R : ∀ i, Disjoint L2 (R i))
    (dRR : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (dAL1 : Disjoint A L1) (dAL2 : Disjoint A L2) (dAR : ∀ i, Disjoint A (R i))
    (dBL1 : Disjoint B L1) (dBL2 : Disjoint B L2) (dBR : ∀ i, Disjoint B (R i))
    (dAB : Disjoint A B)
    (eL1R : ∀ i, SetAdj G L1 (R i)) (eL2R : ∀ i, SetAdj G L2 (R i))
    (eAB : SetAdj G A B)
    (hA_deg : ∃ i1 i2, i1 ≠ i2 ∧ SetAdj G A (R i1) ∧ SetAdj G A (R i2))
    (hB_deg : ∃ j1 j2, j1 ≠ j2 ∧ SetAdj G B (R j1) ∧ SetAdj G B (R j2))
    (hcov : ∀ i, SetAdj G A (R i) ∨ SetAdj G B (R i)) :
    HasMinor G Prism := by
  classical
  have hA2 : 2 ≤ (Finset.univ.filter (fun i => SetAdj G A (R i))).card := by
    obtain ⟨i1, i2, hne, h1, h2⟩ := hA_deg
    have hsub : ({i1, i2} : Finset (Fin 3)) ⊆ Finset.univ.filter (fun i => SetAdj G A (R i)) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
    simpa [Finset.card_pair hne] using Finset.card_le_card hsub
  have hB2 : 2 ≤ (Finset.univ.filter (fun i => SetAdj G B (R i))).card := by
    obtain ⟨j1, j2, hne, h1, h2⟩ := hB_deg
    have hsub : ({j1, j2} : Finset (Fin 3)) ⊆ Finset.univ.filter (fun i => SetAdj G B (R i)) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
    simpa [Finset.card_pair hne] using Finset.card_le_card hsub
  obtain ⟨i, j, k, hij, hik, hjk, hAi, hAj, hBj, hBk⟩ :=
    fin3_overlap_partition (fun t => SetAdj G A (R t)) (fun t => SetAdj G B (R t)) hA2 hB2 hcov
  exact hasMinor_prism_of_six
    hA hB (hR j)
    (connSet_union_of_setAdj hL2 (hR i) (eL2R i)) (hR k) hL1
    dAB (dAR j) (dBR j)
    ((dL2R k).union_left (dRR i k hik)) (dL12.symm.union_left (dL1R i).symm) (dL1R k).symm
    (dAL2.union_right (dAR i)) (dAR k) dAL1
    (dBL2.union_right (dBR i)) (dBR k) dBL1
    ((dL2R j).symm.union_right (dRR j i hij.symm)) (dRR j k hjk) (dL1R j).symm
    eAB hAj hBj
    (setAdj_mono Set.subset_union_left Set.Subset.rfl (eL2R k))
    (setAdj_mono Set.subset_union_right Set.Subset.rfl (setAdj_symm (eL1R i)))
    (setAdj_symm (eL1R k))
    (setAdj_mono Set.Subset.rfl Set.subset_union_right hAi)
    hBk (setAdj_symm (eL1R j))

private lemma prism_of_K33_cross_split {n : ℕ} {G : SimpleGraph (Fin n)}
    (L1 L2 : Set (Fin n)) (R : Fin 3 → Set (Fin n)) (A B : Set (Fin n))
    (hL1 : ConnSet G L1) (hL2 : ConnSet G L2) (hR : ∀ i, ConnSet G (R i))
    (hA : ConnSet G A) (hB : ConnSet G B)
    (dL12 : Disjoint L1 L2) (dL1R : ∀ i, Disjoint L1 (R i)) (dL2R : ∀ i, Disjoint L2 (R i))
    (dRR : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (dAL1 : Disjoint A L1) (dAL2 : Disjoint A L2) (dAR : ∀ i, Disjoint A (R i))
    (dBL1 : Disjoint B L1) (dBL2 : Disjoint B L2) (dBR : ∀ i, Disjoint B (R i))
    (dAB : Disjoint A B)
    (eL1R : ∀ i, SetAdj G L1 (R i)) (eL2R : ∀ i, SetAdj G L2 (R i))
    (eAB : SetAdj G A B)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hAL1 : SetAdj G A L1) (hARi : SetAdj G A (R i))
    (hBRj : SetAdj G B (R j)) (hBRk : SetAdj G B (R k)) :
    HasMinor G Prism :=
  hasMinor_prism_of_six
    hA hL1 (hR i)
    hB (hR k) (connSet_union_of_setAdj (hR j) hL2 (setAdj_symm (eL2R j)))
    dAL1 (dAR i) (dL1R i)
    (dBR k) ((dBR j).union_right dBL2) ((dRR k j hjk.symm).union_right (dL2R k).symm)
    dAB (dAR k) ((dAR j).union_right dAL2)
    dBL1.symm (dL1R k) ((dL1R j).union_right dL12)
    (dBR i).symm (dRR i k hik) ((dRR i j hij).union_right (dL2R i).symm)
    hAL1 hARi (eL1R i)
    hBRk (setAdj_mono Set.Subset.rfl Set.subset_union_left hBRj)
    (setAdj_mono Set.Subset.rfl Set.subset_union_right (setAdj_symm (eL2R k)))
    eAB (eL1R k) (setAdj_mono Set.Subset.rfl Set.subset_union_right (setAdj_symm (eL2R i)))

private lemma prism_of_K33_K3_attach {n : ℕ} {G : SimpleGraph (Fin n)}
    (L1 L2 : Set (Fin n)) (R : Fin 3 → Set (Fin n)) (X0 X1 X2 : Set (Fin n))
    (hL1 : ConnSet G L1) (hL2 : ConnSet G L2) (hR : ∀ i, ConnSet G (R i))
    (hX0 : ConnSet G X0) (hX1 : ConnSet G X1) (hX2 : ConnSet G X2)
    (dL12 : Disjoint L1 L2) (dL1R : ∀ i, Disjoint L1 (R i)) (dL2R : ∀ i, Disjoint L2 (R i))
    (dRR : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (dX0L1 : Disjoint X0 L1) (dX0L2 : Disjoint X0 L2) (dX0R : ∀ i, Disjoint X0 (R i))
    (dX1L1 : Disjoint X1 L1) (dX1L2 : Disjoint X1 L2) (dX1R : ∀ i, Disjoint X1 (R i))
    (dX2L1 : Disjoint X2 L1) (dX2L2 : Disjoint X2 L2) (dX2R : ∀ i, Disjoint X2 (R i))
    (d01 : Disjoint X0 X1) (d02 : Disjoint X0 X2) (d12 : Disjoint X1 X2)
    (eL1R : ∀ i, SetAdj G L1 (R i)) (eL2R : ∀ i, SetAdj G L2 (R i))
    (e01 : SetAdj G X0 X1) (e02 : SetAdj G X0 X2) (e12 : SetAdj G X1 X2)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (eX0 : SetAdj G X0 (R i)) (eX1 : SetAdj G X1 (R j)) (eX2 : SetAdj G X2 (R k)) :
    HasMinor G Prism :=
  hasMinor_prism_of_six
    hX0 hX1 hX2
    (connSet_union_of_setAdj (hR i) hL1 (setAdj_symm (eL1R i)))
    (connSet_union_of_setAdj (hR j) hL2 (setAdj_symm (eL2R j)))
    (hR k)
    d01 d02 d12
    (((dRR i j hij).union_right (dL2R i).symm).union_left ((dL1R j).union_right dL12))
    ((dRR i k hik).union_left (dL1R k))
    ((dRR j k hjk).union_left (dL2R k))
    ((dX0R i).union_right dX0L1) ((dX0R j).union_right dX0L2) (dX0R k)
    ((dX1R i).union_right dX1L1) ((dX1R j).union_right dX1L2) (dX1R k)
    ((dX2R i).union_right dX2L1) ((dX2R j).union_right dX2L2) (dX2R k)
    e01 e02 e12
    (setAdj_mono Set.subset_union_right Set.subset_union_left (eL1R j))
    (setAdj_mono Set.subset_union_right Set.Subset.rfl (eL1R k))
    (setAdj_mono Set.subset_union_right Set.Subset.rfl (eL2R k))
    (setAdj_mono Set.Subset.rfl Set.subset_union_left eX0)
    (setAdj_mono Set.Subset.rfl Set.subset_union_left eX1)
    eX2

private lemma prism_of_K33_ext_both_sides {n : ℕ} {G : SimpleGraph (Fin n)}
    (a b : Fin 3 → Fin n) (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hab_disj : ∀ i j, a i ≠ b j) (hab_adj : ∀ i j, G.Adj (a i) (b j))
    (C : Set (Fin n)) (hC : ConnSet G C) (hCa_disj : ∀ i, a i ∉ C) (hCb_disj : ∀ j, b j ∉ C)
    {i j r : Fin 3} (hij : i ≠ j)
    (hCi : SetAdj G C {a i}) (hCj : SetAdj G C {a j}) (hCr : SetAdj G C {b r}) :
    HasMinor G Prism := by
  obtain ⟨k, hik, hjk⟩ := fin3_third i j hij
  obtain ⟨s, t, hrs, hrt, hst⟩ := fin3_others r
  have dsa : ∀ p q, p ≠ q → Disjoint ({a p} : Set (Fin n)) {a q} := fun p q h =>
    Set.disjoint_singleton.mpr (fun he => h (ha_inj he))
  have dsb : ∀ p q, p ≠ q → Disjoint ({b p} : Set (Fin n)) {b q} := fun p q h =>
    Set.disjoint_singleton.mpr (fun he => h (hb_inj he))
  have dsab : ∀ p q, Disjoint ({a p} : Set (Fin n)) {b q} := fun p q =>
    Set.disjoint_singleton.mpr (hab_disj p q)
  have dCa : ∀ p, Disjoint C {a p} := fun p => Set.disjoint_singleton_right.mpr (hCa_disj p)
  have dCb : ∀ q, Disjoint C {b q} := fun q => Set.disjoint_singleton_right.mpr (hCb_disj q)
  have eab : ∀ p q, SetAdj G {a p} {b q} := fun p q =>
    ⟨a p, Set.mem_singleton _, b q, Set.mem_singleton _, hab_adj p q⟩
  exact hasMinor_prism_of_six
    hC (connSet_singleton G (a i)) (connSet_singleton G (b r))
    (connSet_union_of_setAdj (connSet_singleton G (a j)) (connSet_singleton G (b s)) (eab j s))
    (connSet_singleton G (b t)) (connSet_singleton G (a k))
    (dCa i) (dCb r) (dsab i r)
    ((dsab j t).union_left (dsb s t hst)) ((dsa j k hjk).union_left (dsab k s).symm) (dsab k t).symm
    ((dCa j).union_right (dCb s)) (dCb t) (dCa k)
    ((dsa i j hij).union_right (dsab i s)) (dsab i t) (dsa i k hik)
    ((dsab j r).symm.union_right (dsb r s hrs)) (dsb r t hrt) (dsab k r).symm
    hCi hCr (eab i r)
    (setAdj_mono Set.subset_union_left Set.Subset.rfl (eab j t))
    (setAdj_mono Set.subset_union_right Set.Subset.rfl (setAdj_symm (eab k s)))
    (setAdj_symm (eab k t))
    (setAdj_mono Set.Subset.rfl Set.subset_union_left hCj)
    (eab i t) (setAdj_symm (eab k r))

private lemma prism_of_K33_two_opp_singletons {n : ℕ} {G : SimpleGraph (Fin n)}
    (a b : Fin 3 → Fin n) (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hab_disj : ∀ i j, a i ≠ b j) (hab_adj : ∀ i j, G.Adj (a i) (b j))
    (x y : Fin n) (hxy : x ≠ y)
    (hxa : ∀ i, x ≠ a i) (hxb : ∀ j, x ≠ b j) (hya : ∀ i, y ≠ a i) (hyb : ∀ j, y ≠ b j)
    (hx0 : G.Adj x (a 0)) (hx1 : G.Adj x (a 1)) (hy0 : G.Adj y (b 0)) (hy2 : G.Adj y (b 2)) :
    HasMinor G Prism := by
  have dsa : ∀ p q : Fin 3, p ≠ q → Disjoint ({a p} : Set (Fin n)) {a q} := fun p q h =>
    Set.disjoint_singleton.mpr (fun he => h (ha_inj he))
  have dsb : ∀ p q : Fin 3, p ≠ q → Disjoint ({b p} : Set (Fin n)) {b q} := fun p q h =>
    Set.disjoint_singleton.mpr (fun he => h (hb_inj he))
  have dsab : ∀ p q : Fin 3, Disjoint ({a p} : Set (Fin n)) {b q} := fun p q =>
    Set.disjoint_singleton.mpr (hab_disj p q)
  have eab : ∀ p q : Fin 3, SetAdj G {a p} {b q} := fun p q =>
    ⟨a p, Set.mem_singleton _, b q, Set.mem_singleton _, hab_adj p q⟩
  have d01 : (0 : Fin 3) ≠ 1 := by decide
  have d02 : (0 : Fin 3) ≠ 2 := by decide
  have d12 : (1 : Fin 3) ≠ 2 := by decide
  exact hasMinor_prism_of_six
    (connSet_union_of_setAdj (connSet_singleton G x) (connSet_singleton G (a 0))
      ⟨x, Set.mem_singleton _, a 0, Set.mem_singleton _, hx0⟩)
    (connSet_singleton G (a 1)) (connSet_singleton G (b 1))
    (connSet_union_of_setAdj (connSet_singleton G y) (connSet_singleton G (b 0))
      ⟨y, Set.mem_singleton _, b 0, Set.mem_singleton _, hy0⟩)
    (connSet_singleton G (b 2)) (connSet_singleton G (a 2))
    ((Set.disjoint_singleton.mpr (hxa 1)).union_left (dsa 0 1 d01))
    ((Set.disjoint_singleton.mpr (hxb 1)).union_left (dsab 0 1))
    (dsab 1 1)
    ((Set.disjoint_singleton.mpr (hyb 2)).union_left (dsb 0 2 d02))
    ((Set.disjoint_singleton.mpr (hya 2)).union_left (dsab 2 0).symm)
    (dsab 2 2).symm
    (((Set.disjoint_singleton.mpr hxy).union_right (Set.disjoint_singleton.mpr (hxb 0))).union_left
      ((Set.disjoint_singleton.mpr (hya 0).symm).union_right (dsab 0 0)))
    ((Set.disjoint_singleton.mpr (hxb 2)).union_left (dsab 0 2))
    ((Set.disjoint_singleton.mpr (hxa 2)).union_left (dsa 0 2 d02))
    ((Set.disjoint_singleton.mpr (hya 1).symm).union_right (dsab 1 0))
    (dsab 1 2) (dsa 1 2 d12)
    ((Set.disjoint_singleton.mpr (hyb 1).symm).union_right (dsb 1 0 d01.symm))
    (dsb 1 2 d12) (dsab 2 1).symm
    (setAdj_mono Set.subset_union_left Set.Subset.rfl ⟨x, Set.mem_singleton _, a 1, Set.mem_singleton _, hx1⟩)
    (setAdj_mono Set.subset_union_right Set.Subset.rfl (eab 0 1))
    (eab 1 1)
    (setAdj_mono Set.subset_union_left Set.Subset.rfl ⟨y, Set.mem_singleton _, b 2, Set.mem_singleton _, hy2⟩)
    (setAdj_mono Set.subset_union_right Set.Subset.rfl (setAdj_symm (eab 2 0)))
    (setAdj_symm (eab 2 2))
    (setAdj_mono Set.subset_union_right Set.subset_union_right (eab 0 0))
    (eab 1 2) (setAdj_symm (eab 2 1))

/- Spanning trees of finite connected graphs, exterior components, and small orders n <= 5. -/
private lemma exists_spanningTree_of_connSet {n : ℕ} {G : SimpleGraph (Fin n)} {S : Set (Fin n)}
    (hS : ConnSet G S) :
    ∃ T : SimpleGraph S, T ≤ G.induce S ∧ T.IsTree := by
  classical
  have hex : ∃ k : ℕ, ∃ T : SimpleGraph S, T ≤ G.induce S ∧ T.Connected ∧ T.edgeFinset.card = k :=
    ⟨(G.induce S).edgeFinset.card, G.induce S, le_rfl, hS.2, rfl⟩
  let m := Nat.find hex
  obtain ⟨T, hTle, hTconn, hTcard⟩ := Nat.find_spec hex
  refine ⟨T, hTle, hTconn, ?_⟩
  intro u p hp
  cases p with
  | nil => exact absurd rfl hp.ne_nil
  | @cons _ v _ huv p' =>
    have hno_uv : s(u, v) ∉ p'.edges := (List.nodup_cons.mp hp.edges_nodup).1
    let T' := T.deleteEdges {s(u, v)}
    have hlift_no : ∀ {a b : S} (q : T.Walk a b), s(u, v) ∉ q.edges → T'.Reachable a b := by
      intro a b q
      induction q with
      | nil => intro _; exact SimpleGraph.Reachable.refl _
      | @cons a1 a2 a3 ha q' ih =>
        intro hnot
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hnot
        have hadj : T'.Adj a1 a2 :=
          SimpleGraph.deleteEdges_adj.mpr ⟨ha, fun h => hnot.1 (Set.mem_singleton_iff.mp h).symm⟩
        exact (SimpleGraph.Adj.reachable hadj).trans (ih hnot.2)
    have hvu : T'.Reachable v u := hlift_no p' hno_uv
    have hT'conn : T'.Connected := by
      refine @SimpleGraph.Connected.mk _ _ ?_ hTconn.nonempty
      intro a b
      obtain ⟨w⟩ := hTconn a b
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a1 a2 a3 ha _ ih =>
        by_cases he : s(a1, a2) = s(u, v)
        · rw [Sym2.eq_iff] at he
          rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hvu.symm.trans ih
          · exact hvu.trans ih
        · have hadj : T'.Adj a1 a2 :=
            SimpleGraph.deleteEdges_adj.mpr ⟨ha, fun h => he (Set.mem_singleton_iff.mp h)⟩
          exact (SimpleGraph.Adj.reachable hadj).trans ih
    have hss : T'.edgeFinset ⊂ T.edgeFinset := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr huv, ?_⟩
        intro hm
        rw [SimpleGraph.mem_edgeFinset] at hm
        exact (SimpleGraph.deleteEdges_adj.mp hm).2 (Set.mem_singleton _)
      · intro e he
        rw [SimpleGraph.mem_edgeFinset] at he ⊢
        exact SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le _) he
    have hlt : T'.edgeFinset.card < Nat.find hex := hTcard ▸ Finset.card_lt_card hss
    exact Nat.find_min hex hlt ⟨T', (SimpleGraph.deleteEdges_le _).trans hTle, hT'conn, by convert rfl⟩

private lemma comp_three_neighbors {n : ℕ} {G : SimpleGraph (Fin n)} (h3 : IsThreeConnected G)
    (U : Finset (Fin n)) (hU3 : 3 ≤ U.card) {x0 : Fin n} (hx0 : x0 ∉ U) :
    let C : Set (Fin n) := {v : Fin n | ∃ hv : v ∉ (U : Set (Fin n)),
      (G.induce (U : Set (Fin n))ᶜ).Reachable ⟨x0, hx0⟩ ⟨v, hv⟩}
    x0 ∈ C ∧ Disjoint C (U : Set (Fin n)) ∧ ConnSet G C ∧
    (∃ u1 u2 u3 : Fin n, u1 ∈ U ∧ u2 ∈ U ∧ u3 ∈ U ∧
      u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3 ∧
      SetAdj G C {u1} ∧ SetAdj G C {u2} ∧ SetAdj G C {u3}) := by
  classical
  intro C
  have hx0C : x0 ∈ C := ⟨hx0, SimpleGraph.Reachable.refl _⟩
  have hCU : Disjoint C (U : Set (Fin n)) := by
    rw [Set.disjoint_left]; rintro v ⟨hv, _⟩ hvu; exact hv hvu
  have hCconn : ConnSet G C := by
    refine ⟨⟨x0, hx0C⟩, @SimpleGraph.Connected.mk _ _ ?_ ⟨⟨x0, hx0C⟩⟩⟩
    have hreach_x0 : ∀ a : C, (G.induce C).Reachable ⟨x0, hx0C⟩ a := by
      rintro ⟨v, hv, hr⟩
      obtain ⟨w⟩ := hr
      have hstep : ∀ {a b : ((U : Set (Fin n))ᶜ : Set (Fin n))} (p : (G.induce (U : Set (Fin n))ᶜ).Walk a b)
          (ha : (G.induce (U : Set (Fin n))ᶜ).Reachable ⟨x0, hx0⟩ a),
          (G.induce C).Reachable ⟨a.val, a.property, ha⟩ ⟨b.val, b.property, ha.trans ⟨p⟩⟩ := by
        intro a b p
        induction p with
        | nil => intro ha; exact SimpleGraph.Reachable.refl _
        | @cons p1 p2 p3 hp _ ih =>
          intro ha
          have ha2 := ha.trans (SimpleGraph.Adj.reachable hp)
          exact (SimpleGraph.Adj.reachable (G := G.induce C)
            (u := ⟨p1.val, p1.property, ha⟩) (v := ⟨p2.val, p2.property, ha2⟩) hp).trans (ih ha2)
      exact hstep w (SimpleGraph.Reachable.refl _)
    intro a b
    exact (hreach_x0 a).symm.trans (hreach_x0 b)
  let N : Finset (Fin n) := U.filter (fun u => SetAdj G C {u})
  have hN3 : 3 ≤ N.card := by
    by_contra hlt
    have hN2 : N.card ≤ 2 := by omega
    have hNsub : N ⊆ U := Finset.filter_subset _ U
    have hrem : 0 < (U \ N).card := by
      rw [Finset.card_sdiff_of_subset hNsub]; omega
    obtain ⟨y0, hy0⟩ := Finset.card_pos.mp hrem
    have hCN : Disjoint C (N : Set (Fin n)) := hCU.mono_right (Finset.coe_subset.mpr hNsub)
    have hYN : Disjoint ((U \ N : Finset (Fin n)) : Set (Fin n)) (N : Set (Fin n)) := by
      rw [Set.disjoint_left]; intro v hv1 hv2
      exact (Finset.mem_sdiff.mp (Finset.mem_coe.mp hv1)).2 (Finset.mem_coe.mp hv2)
    have hCY : Disjoint C ((U \ N : Finset (Fin n)) : Set (Fin n)) :=
      hCU.mono_right (Finset.coe_subset.mpr Finset.sdiff_subset)
    obtain ⟨Q, a, y, haC, haQ, hyY, hQconn, hQadj, hQY, hQN, _⟩ :=
      exists_escape_of_threeConn h3 hN2 hCN hYN hCY ⟨x0, hx0C⟩ ⟨y0, Finset.mem_coe.mpr hy0⟩
    have hQU : Disjoint Q (U : Set (Fin n)) := by
      rw [Set.disjoint_left]; intro v hvQ hvU
      by_cases hvN : v ∈ N
      · exact Set.disjoint_left.mp hQN hvQ (Finset.mem_coe.mpr hvN)
      · exact Set.disjoint_left.mp hQY hvQ (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp hvU, hvN⟩))
    have hQC : Q ⊆ C := by
      intro v hvQ
      have hvU : v ∉ (U : Set (Fin n)) := Set.disjoint_left.mp hQU hvQ
      obtain ⟨haU, haR⟩ := haC
      have hsub : Q ⊆ (U : Set (Fin n))ᶜ := fun v hv => Set.disjoint_left.mp hQU hv
      have hr : (G.induce (U : Set (Fin n))ᶜ).Reachable ⟨a, haU⟩ ⟨v, hvU⟩ :=
        walk_induce_mono hsub (hQconn.2 ⟨a, haQ⟩ ⟨v, hvQ⟩).some
      exact ⟨hvU, haR.trans hr⟩
    have hCy : SetAdj G C {y} := setAdj_mono hQC Set.Subset.rfl hQadj
    have hyUN := Finset.mem_sdiff.mp (Finset.mem_coe.mp hyY)
    exact hyUN.2 (Finset.mem_filter.mpr ⟨hyUN.1, hCy⟩)
  obtain ⟨u1, hu1, u2, hu2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < N.card)
  have hrem2 : 0 < (N \ {u1, u2}).card := by
    have hsub : ({u1, u2} : Finset (Fin n)) ⊆ N := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair h12]; omega
  obtain ⟨u3, hu3⟩ := Finset.card_pos.mp hrem2
  have hu3' := Finset.mem_sdiff.mp hu3
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu3'
  refine ⟨hx0C, hCU, hCconn, u1, u2, u3,
    (Finset.mem_filter.mp hu1).1, (Finset.mem_filter.mp hu2).1, (Finset.mem_filter.mp hu3'.1).1,
    h12, fun h => hu3'.2.1 h.symm, fun h => hu3'.2.2 h.symm,
    (Finset.mem_filter.mp hu1).2, (Finset.mem_filter.mp hu2).2, (Finset.mem_filter.mp hu3'.1).2⟩

private lemma card_le_of_hasMinor {n k : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin k)}
    (h : HasMinor G H) : k ≤ n := by
  obtain ⟨f, hconn, hdisj, _⟩ := h
  let u : Fin k → Fin n := fun w => (hconn w).1.some
  have hu_inj : Function.Injective u := by
    intro w1 w2 heq
    by_contra hne
    have h1 : u w1 ∈ f w1 := (hconn w1).1.some_mem
    have h2 : u w1 ∈ f w2 := heq ▸ (hconn w2).1.some_mem
    exact Set.disjoint_left.mp (hdisj w1 w2 hne) h1 h2
  simpa using Fintype.card_le_of_injective u hu_inj

private lemma h1_of_le_five {n : ℕ} (G : SimpleGraph (Fin n)) (hn : n ≤ 5)
    (h3 : IsThreeConnected G) (hmin : ∀ H : SimpleGraph (Fin n), H < G → ¬ IsThreeConnected H)
    (hnp : ¬ IsPlanar G) : False := by
  have hminor : HasMinor G (⊤ : SimpleGraph (Fin 5)) ∨ HasMinor G K33 := by
    by_cases h1 : HasMinor G (⊤ : SimpleGraph (Fin 5))
    · exact Or.inl h1
    · by_cases h2 : HasMinor G K33
      · exact Or.inr h2
      · exact absurd ⟨h1, h2⟩ hnp
  rcases hminor with hK5 | hK33
  · have h5n : 5 ≤ n := card_le_of_hasMinor hK5
    have hn5 : n = 5 := by omega
    subst hn5
    obtain ⟨f, hconn, hdisj, hadj⟩ := hK5
    let u : Fin 5 → Fin 5 := fun w => (hconn w).1.some
    have hu_inj : Function.Injective u := by
      intro w1 w2 heq
      by_contra hne
      have h1 : u w1 ∈ f w1 := (hconn w1).1.some_mem
      have h2 : u w1 ∈ f w2 := heq ▸ (hconn w2).1.some_mem
      exact Set.disjoint_left.mp (hdisj w1 w2 hne) h1 h2
    have hu_surj : Function.Surjective u := (Finite.injective_iff_surjective).mp hu_inj
    have hf_eq : ∀ w, f w = {u w} := by
      intro w; ext x; simp only [Set.mem_singleton_iff]
      constructor
      · intro hx
        obtain ⟨w', rfl⟩ := hu_surj x
        by_contra hne
        have hwne : w ≠ w' := fun h => hne (by subst h; rfl)
        exact Set.disjoint_left.mp (hdisj w w' hwne) hx (hconn w').1.some_mem
      · rintro rfl; exact (hconn w).1.some_mem
    have hGtop : G = ⊤ := by
      ext x y
      simp only [SimpleGraph.top_adj]
      constructor
      · exact G.ne_of_adj
      · intro hxy
        obtain ⟨w1, rfl⟩ := hu_surj x
        obtain ⟨w2, rfl⟩ := hu_surj y
        have hne : w1 ≠ w2 := fun h => hxy (by subst h; rfl)
        obtain ⟨a, ha, b, hb, hab⟩ := hadj w1 w2 hne
        rw [hf_eq w1, Set.mem_singleton_iff] at ha
        rw [hf_eq w2, Set.mem_singleton_iff] at hb
        exact ha ▸ hb ▸ hab
    let H : SimpleGraph (Fin 5) := (⊤ : SimpleGraph (Fin 5)).deleteEdges {s((0 : Fin 5), (1 : Fin 5))}
    have hHlt : H < G := by
      rw [hGtop]
      refine lt_of_le_of_ne (SimpleGraph.deleteEdges_le _) ?_
      intro heq
      have h01 : H.Adj (0 : Fin 5) (1 : Fin 5) := by rw [heq]; decide
      exact (SimpleGraph.deleteEdges_adj.mp h01).2 (Set.mem_singleton _)
    have hH3 : IsThreeConnected H := by
      refine ⟨by omega, fun S hS => ?_⟩
      have hne_c : ∃ x0 : Fin 5, x0 ∉ S := by
        have hlt : S.card < (Finset.univ : Finset (Fin 5)).card := by simp; omega
        obtain ⟨x0, _, hx0⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        exact ⟨x0, hx0⟩
      obtain ⟨x0, hx0⟩ := hne_c
      refine @SimpleGraph.Connected.mk _ _ ?_ ⟨⟨x0, hx0⟩⟩
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      by_cases hab : a = b
      · subst hab; exact SimpleGraph.Reachable.refl _
      · by_cases he : s(a, b) = s((0 : Fin 5), (1 : Fin 5))
        · have hlt : (S ∪ {0, 1} : Finset (Fin 5)).card < (Finset.univ : Finset (Fin 5)).card := by
            have := Finset.card_union_le S ({0, 1} : Finset (Fin 5))
            have h2 : ({0, 1} : Finset (Fin 5)).card = 2 := by decide
            simp only [Finset.card_univ, Fintype.card_fin]
            omega
          obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
          have hac : H.Adj a c := by
            refine SimpleGraph.deleteEdges_adj.mpr ⟨fun h => ?_, fun h => ?_⟩
            · rw [Sym2.eq_iff] at he
              rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hc.2.1 h.symm
              · exact hc.2.2 h.symm
            · rw [Set.mem_singleton_iff, Sym2.eq_iff] at h
              rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
              · exact hc.2.2 h2
              · exact hc.2.1 h2
          have hcb : H.Adj c b := by
            refine SimpleGraph.deleteEdges_adj.mpr ⟨fun h => ?_, fun h => ?_⟩
            · rw [Sym2.eq_iff] at he
              rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hc.2.2 h
              · exact hc.2.1 h
            · rw [Set.mem_singleton_iff, Sym2.eq_iff] at h
              rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hc.2.1 h1
              · exact hc.2.2 h1
          exact (SimpleGraph.Adj.reachable (G := H.induce (S : Set (Fin 5))ᶜ)
            (u := ⟨a, ha⟩) (v := ⟨c, hc.1⟩) hac).trans
            (SimpleGraph.Adj.reachable (G := H.induce (S : Set (Fin 5))ᶜ)
              (u := ⟨c, hc.1⟩) (v := ⟨b, hb⟩) hcb)
        · have hadj : H.Adj a b :=
            SimpleGraph.deleteEdges_adj.mpr ⟨hab, fun h => he (Set.mem_singleton_iff.mp h)⟩
          exact SimpleGraph.Adj.reachable hadj
    exact hmin H hHlt hH3
  · have h6n : 6 ≤ n := card_le_of_hasMinor hK33
    omega

/- Shared extremal branch-set helpers and Part 2B: no K5 minor for n >= 6. -/
private lemma sum_sq_le_sq_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (g : ι → ℕ) :
    ∑ i ∈ s, g i ^ 2 ≤ (∑ i ∈ s, g i) ^ 2 := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    have h0 : 0 ≤ 2 * g a * ∑ i ∈ s, g i := Nat.zero_le _
    omega

private lemma sum_card_le_n {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → Finset (Fin n)) (hdisj : ∀ i j, i ≠ j → Disjoint (f i) (f j)) :
    ∑ i : ι, (f i).card ≤ n := by
  have h1 : (Finset.univ.biUnion f).card = ∑ i : ι, (f i).card :=
    Finset.card_biUnion (fun i _ j _ hij => hdisj i j hij)
  have h2 : (Finset.univ.biUnion f).card ≤ (Finset.univ : Finset (Fin n)).card :=
    Finset.card_le_card (Finset.subset_univ _)
  simp only [Finset.card_univ, Fintype.card_fin] at h2
  omega

private lemma minorPot_lt_of_sum_lt {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f f' : ι → Finset (Fin n))
    (_hf : ∀ i j, i ≠ j → Disjoint (f i) (f j))
    (_hf' : ∀ i j, i ≠ j → Disjoint (f' i) (f' j))
    (hlt : ∑ i, (f' i).card < ∑ i, (f i).card) :
    (∑ i, (f' i).card) * (n ^ 2 + 1) + (n ^ 2 - ∑ i, (f' i).card ^ 2) <
    (∑ i, (f i).card) * (n ^ 2 + 1) + (n ^ 2 - ∑ i, (f i).card ^ 2) := by
  have h0 : ∑ i, (f' i).card + 1 ≤ ∑ i, (f i).card := hlt
  calc (∑ i, (f' i).card) * (n ^ 2 + 1) + (n ^ 2 - ∑ i, (f' i).card ^ 2)
      ≤ (∑ i, (f' i).card) * (n ^ 2 + 1) + n ^ 2 := Nat.add_le_add_left (Nat.sub_le _ _) _
    _ < (∑ i, (f' i).card + 1) * (n ^ 2 + 1) := by rw [add_mul, one_mul]; omega
    _ ≤ (∑ i, (f i).card) * (n ^ 2 + 1) := Nat.mul_le_mul_right _ h0
    _ ≤ (∑ i, (f i).card) * (n ^ 2 + 1) + (n ^ 2 - ∑ i, (f i).card ^ 2) := Nat.le_add_right _ _

private lemma minorPot_lt_of_sq_gt {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f f' : ι → Finset (Fin n))
    (hf : ∀ i j, i ≠ j → Disjoint (f i) (f j))
    (hf' : ∀ i j, i ≠ j → Disjoint (f' i) (f' j))
    (heq : ∑ i, (f' i).card = ∑ i, (f i).card)
    (hgt : ∑ i, (f i).card ^ 2 < ∑ i, (f' i).card ^ 2) :
    (∑ i, (f' i).card) * (n ^ 2 + 1) + (n ^ 2 - ∑ i, (f' i).card ^ 2) <
    (∑ i, (f i).card) * (n ^ 2 + 1) + (n ^ 2 - ∑ i, (f i).card ^ 2) := by
  have h1 : ∑ i, (f' i).card ^ 2 ≤ n ^ 2 :=
    (sum_sq_le_sq_sum Finset.univ _).trans (Nat.pow_le_pow_left (sum_card_le_n f' hf') 2)
  have h2 : ∑ i, (f i).card ^ 2 ≤ n ^ 2 :=
    (sum_sq_le_sq_sum Finset.univ _).trans (Nat.pow_le_pow_left (sum_card_le_n f hf) 2)
  rw [heq]
  omega

private lemma img_connSet_of_tree {n : ℕ} {G : SimpleGraph (Fin n)} {S : Set (Fin n)}
    {T : SimpleGraph S} (hTle : T ≤ G.induce S) {X : Set S} (hX : ConnSet T X) :
    ConnSet G (Subtype.val '' X) := by
  obtain ⟨x0, hx0⟩ := hX.1
  refine ⟨⟨x0.val, x0, hx0, rfl⟩,
    @SimpleGraph.Connected.mk _ _ ?_ ⟨⟨x0.val, x0, hx0, rfl⟩⟩⟩
  have hreach : ∀ {p q : X} (w : (T.induce X).Walk p q),
      (G.induce (Subtype.val '' X)).Reachable
        ⟨p.val.val, p.val, p.property, rfl⟩ ⟨q.val.val, q.val, q.property, rfl⟩ := by
    intro p q w
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons u1 u2 u3 hu _ ih =>
      have hadj : (G.induce (Subtype.val '' X)).Adj
          ⟨u1.val.val, u1.val, u1.property, rfl⟩ ⟨u2.val.val, u2.val, u2.property, rfl⟩ :=
        hTle hu
      exact (SimpleGraph.Adj.reachable hadj).trans ih
  rintro ⟨a, sa, hsa, rfl⟩ ⟨b, sb, hsb, rfl⟩
  exact hreach (hX.2 ⟨sa, hsa⟩ ⟨sb, hsb⟩).some

private lemma img_compl_eq_sdiff {n : ℕ} {S : Set (Fin n)} (X : Set S) :
    Subtype.val '' Xᶜ = S \ (Subtype.val '' X) := by
  ext v
  simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_sdiff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x.property, ?_⟩
    rintro ⟨y, hy, hyx⟩
    exact hx (Subtype.ext hyx ▸ hy)
  · rintro ⟨hv, hnot⟩
    refine ⟨⟨v, hv⟩, fun h => hnot ⟨⟨v, hv⟩, h, rfl⟩, rfl⟩

private lemma img_union_eq {n : ℕ} {S : Set (Fin n)} (X Y : Set S) :
    Subtype.val '' (X ∪ Y) = (Subtype.val '' X) ∪ (Subtype.val '' Y) :=
  Set.image_union Subtype.val X Y

private lemma sq_increase_transfer {a b d : ℕ} (hd1 : 1 ≤ d) (hda : d < a) (hab : a ≤ b) :
    (a - d) + (b + d) = a + b ∧ a ^ 2 + b ^ 2 < (a - d) ^ 2 + (b + d) ^ 2 := by
  refine ⟨by omega, ?_⟩
  zify [show d ≤ a by omega]
  nlinarith

private lemma sum_update_one {α : Type*} [Fintype α] [DecidableEq α] (g : α → ℕ) (a : α) (va : ℕ) :
    (∑ w, if w = a then va else g w) + g a = (∑ w, g w) + va := by
  have h1 := Finset.add_sum_erase Finset.univ (fun w => if w = a then va else g w) (Finset.mem_univ a)
  have h2 := Finset.add_sum_erase Finset.univ g (Finset.mem_univ a)
  have heq : ∑ w ∈ Finset.univ.erase a, (if w = a then va else g w) = ∑ w ∈ Finset.univ.erase a, g w := by
    refine Finset.sum_congr rfl fun w hw => ?_
    simp [(Finset.mem_erase.mp hw).1]
  simp only [↓reduceIte] at h1
  omega

private lemma sum_update_two {α : Type*} [Fintype α] [DecidableEq α] (g : α → ℕ)
    {a b : α} (hab : a ≠ b) (va vb : ℕ) :
    (∑ w, if w = a then va else if w = b then vb else g w) + g a + g b =
    (∑ w, g w) + va + vb := by
  let g1 : α → ℕ := fun w => if w = b then vb else g w
  have h1 := sum_update_one g1 a va
  have h2 := sum_update_one g b vb
  have hga : g1 a = g a := by simp [g1, hab]
  have h2' : (∑ w, g1 w) + g b = (∑ w, g w) + vb := h2
  change (∑ w, if w = a then va else g1 w) + g a + g b = (∑ w, g w) + va + vb
  omega

private lemma fin4_two_ne_one (i0 : Fin 4) :
    ∃ k1 k2 : Fin 4, k1 ≠ k2 ∧ k1 ≠ i0 ∧ k2 ≠ i0 := by
  have hcard : 1 < (Finset.univ.erase i0).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨k1, hk1, k2, hk2, h12⟩ := Finset.one_lt_card.mp hcard
  exact ⟨k1, k2, h12, (Finset.mem_erase.mp hk1).1, (Finset.mem_erase.mp hk2).1⟩

private lemma fin4_two_ne_two {i0 j : Fin 4} (h : i0 ≠ j) :
    ∃ k1 k2 : Fin 4, k1 ≠ k2 ∧ k1 ≠ i0 ∧ k1 ≠ j ∧ k2 ≠ i0 ∧ k2 ≠ j := by
  have hcard : 1 < (Finset.univ \ ({i0, j} : Finset (Fin 4))).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_pair h]
    omega
  obtain ⟨k1, hk1, k2, hk2, h12⟩ := Finset.one_lt_card.mp hcard
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and, not_or] at hk1 hk2
  exact ⟨k1, k2, h12, hk1.1, hk1.2, hk2.1, hk2.2⟩

private def IsK5Minor {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin 5 → Finset (Fin n)) : Prop :=
  (∀ w, ConnSet G (f w : Set (Fin n))) ∧
  (∀ w w', w ≠ w' → Disjoint (f w) (f w')) ∧
  (∀ w w', w ≠ w' → SetAdj G (f w : Set (Fin n)) (f w' : Set (Fin n)))

private def k5Pot {n : ℕ} (f : Fin 5 → Finset (Fin n)) : ℕ :=
  (∑ w : Fin 5, (f w).card) * (n ^ 2 + 1) + (n ^ 2 - ∑ w : Fin 5, (f w).card ^ 2)

private lemma not_hasMinor_K5 {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 6 ≤ n)
    (h3 : IsThreeConnected G) (hnp : ¬ HasMinor G Prism) :
    ¬ HasMinor G (⊤ : SimpleGraph (Fin 5)) := by
  classical
  intro hK5
  have hex : ∃ k : ℕ, ∃ f : Fin 5 → Finset (Fin n), IsK5Minor G f ∧ k5Pot f = k := by
    obtain ⟨f, hconn, hdisj, hadj⟩ := hK5
    refine ⟨k5Pot (fun w => (f w).toFinset), fun w => (f w).toFinset, ⟨?_, ?_, ?_⟩, rfl⟩
    · intro w; rw [Set.coe_toFinset]; exact hconn w
    · intro w w' hne
      rw [Finset.disjoint_iff_ne]
      intro a ha b hb hab
      rw [Set.mem_toFinset] at ha hb
      exact Set.disjoint_left.mp (hdisj w w' hne) ha (hab ▸ hb)
    · intro w w' hne
      simpa [SetAdj] using hadj w w' hne
  obtain ⟨f_init, hf_init, hf_pot⟩ := Nat.find_spec hex
  have hmin_pot : ∀ f' : Fin 5 → Finset (Fin n), IsK5Minor G f' → k5Pot f_init ≤ k5Pot f' := by
    intro f' hf'
    by_contra hlt
    exact Nat.find_min hex (hf_pot ▸ Nat.lt_of_not_ge hlt) ⟨f', hf', rfl⟩
  by_cases hall1 : ∀ w : Fin 5, (f_init w).card = 1
  · choose u hu using fun w => Finset.card_eq_one.mp (hall1 w)
    have hu_inj : Function.Injective u := by
      intro w1 w2 heq
      by_contra hne
      exact Finset.disjoint_left.mp (hf_init.2.1 w1 w2 hne)
        (hu w1 ▸ Finset.mem_singleton_self _) (hu w2 ▸ heq ▸ Finset.mem_singleton_self _)
    have hu_adj : ∀ i j : Fin 5, i ≠ j → G.Adj (u i) (u j) := by
      intro i j hij
      obtain ⟨a, ha, b, hb, hab⟩ := hf_init.2.2 i j hij
      rw [hu i, Finset.coe_singleton, Set.mem_singleton_iff] at ha
      rw [hu j, Finset.coe_singleton, Set.mem_singleton_iff] at hb
      exact ha ▸ hb ▸ hab
    let U : Finset (Fin n) := Finset.univ.image u
    have hUcard : U.card = 5 := by
      rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin]
    have hltU : U.card < (Finset.univ : Finset (Fin n)).card := by simp [hUcard]; omega
    obtain ⟨x0, _, hx0⟩ := Finset.exists_mem_notMem_of_card_lt_card hltU
    obtain ⟨_, hCU, hCconn, u1, u2, u3, hu1U, hu2U, hu3U, h12, h13, h23, hCu1, hCu2, hCu3⟩ :=
      comp_three_neighbors h3 U (by omega) hx0
    obtain ⟨i1, _, rfl⟩ := Finset.mem_image.mp hu1U
    obtain ⟨i2, _, rfl⟩ := Finset.mem_image.mp hu2U
    obtain ⟨i3, _, rfl⟩ := Finset.mem_image.mp hu3U
    exact hnp (prism_of_K5_subgraph_ext u hu_inj hu_adj _ hCconn
      (fun i hi => Set.disjoint_left.mp hCU hi (Finset.mem_coe.mpr (Finset.mem_image_of_mem u (Finset.mem_univ i))))
      ⟨i1, i2, i3, fun h => h12 (congrArg u h), fun h => h13 (congrArg u h), fun h => h23 (congrArg u h),
        hCu1, hCu2, hCu3⟩)
  · have hex2 : ∃ w : Fin 5, 2 ≤ (f_init w).card := by
      by_contra h
      apply hall1
      intro w
      have hne : 0 < (f_init w).card := Finset.card_pos.mpr (by simpa using (hf_init.1 w).1)
      have hle : ¬ (2 ≤ (f_init w).card) := fun h2 => h ⟨w, h2⟩
      omega
    let W2 := Finset.univ.filter (fun w : Fin 5 => 2 ≤ (f_init w).card)
    have hW2ne : W2.Nonempty := by
      obtain ⟨w, hw⟩ := hex2; exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
    obtain ⟨w0, hw0W, hw0_min⟩ := Finset.exists_min_image W2 (fun w => (f_init w).card) hW2ne
    let e : Equiv.Perm (Fin 5) := Equiv.swap (0 : Fin 5) w0
    let f : Fin 5 → Finset (Fin n) := fun w => f_init (e w)
    have hf : IsK5Minor G f :=
      ⟨fun w => hf_init.1 (e w), fun w w' h => hf_init.2.1 _ _ (e.injective.ne h),
       fun w w' h => hf_init.2.2 _ _ (e.injective.ne h)⟩
    have hf_min : ∀ f' : Fin 5 → Finset (Fin n), IsK5Minor G f' → k5Pot f ≤ k5Pot f' := by
      intro f' hf'
      have heq : k5Pot f = k5Pot f_init := by
        simp only [k5Pot, f]
        rw [Equiv.sum_comp e (fun w => (f_init w).card), Equiv.sum_comp e (fun w => (f_init w).card ^ 2)]
      exact heq ▸ hmin_pot f' hf'
    have hf0_ge2 : 2 ≤ (f 0).card := by
      have := (Finset.mem_filter.mp hw0W).2
      simpa [f, e] using this
    have hf0_le : ∀ w : Fin 5, 2 ≤ (f w).card → (f 0).card ≤ (f w).card := by
      intro w hw
      have hmem : e w ∈ W2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
      simpa [f, e] using hw0_min (e w) hmem
    let S : Set (Fin n) := (f 0 : Set (Fin n))
    obtain ⟨T, hTle, hT⟩ := exists_spanningTree_of_connSet (hf.1 0)
    let hits : Set S → Finset (Fin 4) := fun X =>
      Finset.univ.filter (fun i : Fin 4 => SetAdj G (Subtype.val '' X) (f i.succ : Set (Fin n)))
    have hdisj_coe : ∀ w w' : Fin 5, w ≠ w' → Disjoint (f w : Set (Fin n)) (f w' : Set (Fin n)) :=
      fun w w' h => Finset.disjoint_coe.mpr (hf.2.1 w w' h)
    have hhits_nonempty : ∀ {x y : S} (hxy : T.Adj x y),
        let A := {v : S | (T.deleteEdges {s(x, y)}).Reachable x v}
        1 ≤ (hits A).card := by
      intro x y hxy A
      by_contra h0
      have hA0 : hits A = ∅ := Finset.card_eq_zero.mp (by omega)
      obtain ⟨hxA, hyB, hAB_disj, hAB_u, _, hBconn⟩ := tree_edge_split hT hxy
      let B := {v : S | (T.deleteEdges {s(x, y)}).Reachable y v}
      let Bfin : Finset (Fin n) := (Subtype.val '' B).toFinset
      have hBcoe : (Bfin : Set (Fin n)) = Subtype.val '' B := Set.coe_toFinset _
      have hBsub : Bfin ⊆ f 0 := by
        intro v hv; rw [Set.mem_toFinset] at hv; obtain ⟨s, _, rfl⟩ := hv; exact s.property
      have hx_not : x.val ∉ Bfin := by
        intro hx; rw [Set.mem_toFinset] at hx; obtain ⟨s, hsB, hse⟩ := hx
        have hsx : s = x := Subtype.ext hse
        subst hsx
        exact Set.disjoint_left.mp hAB_disj hxA hsB
      have hBlt : Bfin.card < (f 0).card :=
        Finset.card_lt_card (Finset.ssubset_iff_of_subset hBsub |>.mpr ⟨x.val, x.property, hx_not⟩)
      let f' : Fin 5 → Finset (Fin n) := fun w => if w = 0 then Bfin else f w
      have hf' : IsK5Minor G f' := by
        refine ⟨?_, ?_, ?_⟩
        · intro w; by_cases hw : w = 0
          · subst hw; simp only [f', ↓reduceIte, hBcoe]; exact img_connSet_of_tree hTle hBconn
          · simp only [f', hw, ↓reduceIte]; exact hf.1 w
        · intro w w' hne
          by_cases hw : w = 0
          · subst hw; simp only [f', ↓reduceIte, hne.symm]
            exact (hf.2.1 0 w' hne).mono_left hBsub
          · by_cases hw' : w' = 0
            · subst hw'; simp only [f', hw, ↓reduceIte]
              exact (hf.2.1 w 0 hne).mono_right hBsub
            · simp only [f', hw, hw', ↓reduceIte]; exact hf.2.1 w w' hne
        · intro w w' hne
          have hBhit : ∀ i : Fin 4, SetAdj G (Bfin : Set (Fin n)) (f i.succ : Set (Fin n)) := by
            intro i
            obtain ⟨a, ha, b, hb, hab⟩ := hf.2.2 0 i.succ (Fin.succ_ne_zero i).symm
            have hmem : (⟨a, ha⟩ : S) ∈ A ∪ B := hAB_u.symm ▸ Set.mem_univ _
            rcases hmem with haA | haB
            · exfalso
              have hi : i ∈ hits A := Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, a, ⟨⟨a, ha⟩, haA, rfl⟩, b, hb, hab⟩
              rw [hA0] at hi; exact Finset.notMem_empty i hi
            · exact ⟨a, hBcoe ▸ ⟨⟨a, ha⟩, haB, rfl⟩, b, hb, hab⟩
          by_cases hw : w = 0
          · subst hw
            obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hne.symm
            simpa [f', Fin.succ_ne_zero] using hBhit i
          · by_cases hw' : w' = 0
            · subst hw'
              obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hne
              simpa [f', Fin.succ_ne_zero] using setAdj_symm (hBhit i)
            · simp only [f', hw, hw', ↓reduceIte]; exact hf.2.2 w w' hne
      have hsum_lt : ∑ w : Fin 5, (f' w).card < ∑ w : Fin 5, (f w).card := by
        have := sum_update_one (fun w => (f w).card) 0 Bfin.card
        have heq : (∑ w : Fin 5, (f' w).card) = ∑ w : Fin 5, if w = 0 then Bfin.card else (f w).card := by
          refine Finset.sum_congr rfl fun w _ => ?_; dsimp [f']; split_ifs <;> rfl
        omega
      have hpot_lt := minorPot_lt_of_sum_lt f f' hf.2.1 hf'.2.1 hsum_lt
      exact absurd (hf_min f' hf') (not_le.mpr hpot_lt)
    have hedge_dich : ∀ {x y : S} (hxy : T.Adj x y),
        let A := {v : S | (T.deleteEdges {s(x, y)}).Reachable x v}
        let B := {v : S | (T.deleteEdges {s(x, y)}).Reachable y v}
        ((hits A).card = 1 ∨ (hits B).card = 1) ∧ ¬ ((hits A).card = 1 ∧ (hits B).card = 1) := by
      intro x y hxy A B
      obtain ⟨hxA, hyB, hAB_disj, hAB_u, hAconn, hBconn⟩ := tree_edge_split hT hxy
      have hcov : ∀ i : Fin 4, SetAdj G (Subtype.val '' A) (f i.succ : Set (Fin n)) ∨
          SetAdj G (Subtype.val '' B) (f i.succ : Set (Fin n)) := by
        intro i
        obtain ⟨a, ha, b, hb, hab⟩ := hf.2.2 0 i.succ (Fin.succ_ne_zero i).symm
        rcases (hAB_u.symm ▸ Set.mem_univ (⟨a, ha⟩ : S)) with haA | haB
        · exact Or.inl ⟨a, ⟨⟨a, ha⟩, haA, rfl⟩, b, hb, hab⟩
        · exact Or.inr ⟨a, ⟨⟨a, ha⟩, haB, rfl⟩, b, hb, hab⟩
      have hsum_ge : 4 ≤ (hits A).card + (hits B).card := by
        have hu : hits A ∪ hits B = Finset.univ := by
          ext i; simp only [hits, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact hcov i
        have := Finset.card_union_le (hits A) (hits B)
        rw [hu, Finset.card_univ, Fintype.card_fin] at this
        exact this
      have hA1 : 1 ≤ (hits A).card := hhits_nonempty hxy
      have hB1 : 1 ≤ (hits B).card := by
        have hB' : B = {v : S | (T.deleteEdges {s(y, x)}).Reachable y v} := by
          ext v; simp [B, Sym2.eq_swap]
        rw [hB']; exact hhits_nonempty hxy.symm
      have hnot22 : ¬ (2 ≤ (hits A).card ∧ 2 ≤ (hits B).card) := by
        rintro ⟨hA2, hB2⟩
        obtain ⟨i1, hi1, i2, hi2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < (hits A).card)
        obtain ⟨j1, hj1, j2, hj2, hj12⟩ := Finset.one_lt_card.mp (by omega : 1 < (hits B).card)
        have hAsub : Subtype.val '' A ⊆ (f 0 : Set (Fin n)) := fun v ⟨s, _, hs⟩ => hs ▸ s.property
        have hBsub : Subtype.val '' B ⊆ (f 0 : Set (Fin n)) := fun v ⟨s, _, hs⟩ => hs ▸ s.property
        exact hnp (prism_of_K5_split (fun i : Fin 4 => (f i.succ : Set (Fin n)))
          (Subtype.val '' A) (Subtype.val '' B)
          (fun i => hf.1 i.succ) (img_connSet_of_tree hTle hAconn) (img_connSet_of_tree hTle hBconn)
          (fun i j hij => hdisj_coe i.succ j.succ (Fin.succ_injective _ |>.ne hij))
          (fun i => (hdisj_coe 0 i.succ (Fin.succ_ne_zero i).symm).mono_left hAsub)
          (fun i => (hdisj_coe 0 i.succ (Fin.succ_ne_zero i).symm).mono_left hBsub)
          (Set.disjoint_image_of_injective Subtype.val_injective hAB_disj)
          (fun i j hij => hf.2.2 i.succ j.succ (Fin.succ_injective _ |>.ne hij))
          ⟨x.val, ⟨x, hxA, rfl⟩, y.val, ⟨y, hyB, rfl⟩, hTle hxy⟩
          ⟨i1, i2, h12, (Finset.mem_filter.mp hi1).2, (Finset.mem_filter.mp hi2).2⟩
          ⟨j1, j2, hj12, (Finset.mem_filter.mp hj1).2, (Finset.mem_filter.mp hj2).2⟩
          hcov)
      exact ⟨by omega, by omega⟩
    let dir : S → S → Prop := fun x y => (hits {v : S | (T.deleteEdges {s(x, y)}).Reachable x v}).card = 1
    have hdir : ∀ u v, T.Adj u v → (dir u v ∨ dir v u) ∧ ¬ (dir u v ∧ dir v u) := by
      intro u v huv
      have hd := hedge_dich huv
      have hswap : {v_1 : S | (T.deleteEdges {s(v, u)}).Reachable v v_1} =
          {v_1 : S | (T.deleteEdges {s(u, v)}).Reachable v v_1} := by
        ext z; show (T.deleteEdges {s(v, u)}).Reachable v z ↔ _; rw [Sym2.eq_swap]; rfl
      dsimp only [dir]
      rw [hswap]
      exact hd
    obtain ⟨c, hc_sink⟩ := tree_sink_of_orient hT dir hdir
    -- Since (f 0).card >= 2, pick some neighbor y0 of c in T
    have hex_ne : ∃ v0 : S, v0 ≠ c := by
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (f 0).card)
      by_cases hac : (⟨a, ha⟩ : S) = c
      · exact ⟨⟨b, hb⟩, fun h => hab (by have := congrArg Subtype.val (hac.trans h.symm); exact this)⟩
      · exact ⟨⟨a, ha⟩, hac⟩
    obtain ⟨v0, hv0c⟩ := hex_ne
    obtain ⟨y0, hcy0, _⟩ := tree_mem_some_comp hT hv0c
    let comp : S → Set S := fun y => {v : S | (T.deleteEdges {s(c, y)}).Reachable y v}
    have hcomp_card1 : ∀ y : S, T.Adj c y → (hits (comp y)).card = 1 := by
      intro y hcy
      have h := hc_sink y hcy
      have hswap : comp y = {v : S | (T.deleteEdges {s(y, c)}).Reachable y v} := by
        ext z; show (T.deleteEdges {s(c, y)}).Reachable y z ↔ _; rw [Sym2.eq_swap]; rfl
      rw [hswap]
      exact h
    obtain ⟨i0, hi0_eq⟩ := Finset.card_eq_one.mp (hcomp_card1 y0 hcy0)
    by_cases hi0_ge2 : 2 ≤ (f i0.succ).card
    · -- Subcase 2a: Transfer comp y0 from f 0 into f i0.succ, strictly increasing sum of squares!
      obtain ⟨hcA, hy0D, hAD_disj, hAD_u, hAconn, hDconn⟩ := tree_edge_split hT hcy0
      let D0 : Finset (Fin n) := (Subtype.val '' comp y0).toFinset
      have hD0coe : (D0 : Set (Fin n)) = Subtype.val '' comp y0 := Set.coe_toFinset _
      have hD0sub : D0 ⊆ f 0 := by
        intro v hv; rw [Set.mem_toFinset] at hv; obtain ⟨s, _, rfl⟩ := hv; exact s.property
      have hD0_ge1 : 1 ≤ D0.card := Finset.card_pos.mpr ⟨y0.val, by rw [Set.mem_toFinset]; exact ⟨y0, hy0D, rfl⟩⟩
      have hc_notD0 : c.val ∉ D0 := by
        intro hc; rw [Set.mem_toFinset] at hc; obtain ⟨s, hsD, hse⟩ := hc
        have hsc : s = c := Subtype.ext hse
        subst hsc
        exact Set.disjoint_left.mp hAD_disj hcA hsD
      have hD0_lt : D0.card < (f 0).card :=
        Finset.card_lt_card (Finset.ssubset_iff_of_subset hD0sub |>.mpr ⟨c.val, c.property, hc_notD0⟩)
      have hA_eq : Subtype.val '' {v : S | (T.deleteEdges {s(c, y0)}).Reachable c v} = ((f 0 \ D0 : Finset (Fin n)) : Set (Fin n)) := by
        rw [Finset.coe_sdiff, hD0coe]
        ext v; simp only [Set.mem_image, Set.mem_sdiff, Finset.mem_coe]
        constructor
        · rintro ⟨s, hsA, rfl⟩
          refine ⟨s.property, ?_⟩
          rintro ⟨t, htD, hte⟩
          have hts : t = s := Subtype.ext hte
          exact Set.disjoint_left.mp hAD_disj hsA (hts ▸ htD)
        · rintro ⟨hv, hnot⟩
          have hmem : (⟨v, hv⟩ : S) ∈ {v : S | (T.deleteEdges {s(c, y0)}).Reachable c v} ∪ comp y0 :=
            hAD_u.symm ▸ Set.mem_univ _
          rcases hmem with hA | hD
          · exact ⟨⟨v, hv⟩, hA, rfl⟩
          · exact absurd ⟨⟨v, hv⟩, hD, rfl⟩ hnot
      have hD0_hit : SetAdj G (Subtype.val '' comp y0) (f i0.succ : Set (Fin n)) := by
        have hm : i0 ∈ hits (comp y0) := hi0_eq ▸ Finset.mem_singleton_self i0
        exact (Finset.mem_filter.mp hm).2
      have hdisj_i0 : Disjoint (f i0.succ) D0 := (hf.2.1 i0.succ 0 (Fin.succ_ne_zero i0)).mono_right hD0sub
      let f' : Fin 5 → Finset (Fin n) := fun w =>
        if w = 0 then f 0 \ D0 else if w = i0.succ then f i0.succ ∪ D0 else f w
      have hf' : IsK5Minor G f' := by
        refine ⟨?_, ?_, ?_⟩
        · intro w
          by_cases hw0 : w = 0
          · subst hw0; simp only [f', ↓reduceIte, ← hA_eq]; exact img_connSet_of_tree hTle hAconn
          · by_cases hwi : w = i0.succ
            · subst hwi; simp only [f', Fin.succ_ne_zero, ↓reduceIte, Finset.coe_union, hD0coe]
              exact connSet_union_of_setAdj (hf.1 i0.succ) (img_connSet_of_tree hTle hDconn) (setAdj_symm hD0_hit)
            · simp only [f', hw0, hwi, ↓reduceIte]; exact hf.1 w
        · intro w w' hne
          by_cases hw0 : w = 0
          · subst hw0; simp only [f', ↓reduceIte, hne.symm]
            by_cases hwi : w' = i0.succ
            · subst hwi; simp only [↓reduceIte]
              exact Finset.disjoint_union_right.mpr
                ⟨(hf.2.1 0 i0.succ hne).mono_left Finset.sdiff_subset, Finset.sdiff_disjoint⟩
            · simp only [hwi, ↓reduceIte]; exact (hf.2.1 0 w' hne).mono_left Finset.sdiff_subset
          · by_cases hw'0 : w' = 0
            · subst hw'0; simp only [f', hw0, ↓reduceIte]
              by_cases hwi : w = i0.succ
              · subst hwi; simp only [↓reduceIte]
                exact Finset.disjoint_union_left.mpr
                  ⟨(hf.2.1 i0.succ 0 hne).mono_right Finset.sdiff_subset, Finset.disjoint_sdiff⟩
              · simp only [hwi, ↓reduceIte]; exact (hf.2.1 w 0 hne).mono_right Finset.sdiff_subset
            · by_cases hwi : w = i0.succ
              · subst hwi; simp only [f', hw0, hw'0, hne.symm, ↓reduceIte]
                exact Finset.disjoint_union_left.mpr
                  ⟨hf.2.1 i0.succ w' hne, (hf.2.1 0 w' (Ne.symm hw'0)).mono_left hD0sub⟩
              · by_cases hw'i : w' = i0.succ
                · subst hw'i; simp only [f', hw0, hw'0, hwi, ↓reduceIte]
                  exact Finset.disjoint_union_right.mpr
                    ⟨hf.2.1 w i0.succ hne, (hf.2.1 w 0 hw0).mono_right hD0sub⟩
                · simp only [f', hw0, hw'0, hwi, hw'i, ↓reduceIte]; exact hf.2.1 w w' hne
        · intro w w' hne
          have h0_hit : ∀ j : Fin 4, j ≠ i0 → SetAdj G ((f 0 \ D0 : Finset (Fin n)) : Set (Fin n)) (f j.succ : Set (Fin n)) := by
            intro j hji
            obtain ⟨a, ha, b, hb, hab⟩ := hf.2.2 0 j.succ (Fin.succ_ne_zero j).symm
            refine ⟨a, ?_, b, hb, hab⟩
            rw [Finset.coe_sdiff, Set.mem_sdiff]
            refine ⟨ha, fun haD => ?_⟩
            rw [hD0coe] at haD
            have hj : j ∈ hits (comp y0) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, haD, b, hb, hab⟩
            rw [hi0_eq, Finset.mem_singleton] at hj
            exact hji hj
          have h0_i0 : SetAdj G ((f 0 \ D0 : Finset (Fin n)) : Set (Fin n)) ((f i0.succ ∪ D0 : Finset (Fin n)) : Set (Fin n)) :=
            ⟨c.val, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨c.property, hc_notD0⟩),
             y0.val, Finset.mem_coe.mpr (Finset.mem_union_right _ (by rw [Set.mem_toFinset]; exact ⟨y0, hy0D, rfl⟩)),
             hTle hcy0⟩
          by_cases hw0 : w = 0
          · subst hw0; simp only [f', ↓reduceIte, hne.symm]
            by_cases hwi : w' = i0.succ
            · subst hwi; simpa using h0_i0
            · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hne.symm
              simp only [hwi, ↓reduceIte]
              exact h0_hit j (fun h => hwi (congrArg Fin.succ h))
          · by_cases hw'0 : w' = 0
            · subst hw'0; simp only [f', hw0, ↓reduceIte]
              by_cases hwi : w = i0.succ
              · subst hwi; simpa using setAdj_symm h0_i0
              · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hne
                simp only [hwi, ↓reduceIte]
                exact setAdj_symm (h0_hit j (fun h => hwi (congrArg Fin.succ h)))
            · by_cases hwi : w = i0.succ
              · subst hwi; simp only [f', hw0, hw'0, hne.symm, ↓reduceIte, Finset.coe_union]
                exact setAdj_mono Set.subset_union_left Set.Subset.rfl (hf.2.2 i0.succ w' hne)
              · by_cases hw'i : w' = i0.succ
                · subst hw'i; simp only [f', hw0, hw'0, hwi, ↓reduceIte, Finset.coe_union]
                  exact setAdj_mono Set.Subset.rfl Set.subset_union_left (hf.2.2 w i0.succ hne)
                · simp only [f', hw0, hw'0, hwi, hw'i, ↓reduceIte]; exact hf.2.2 w w' hne
      have hcard_sdiff : (f 0 \ D0).card = (f 0).card - D0.card := Finset.card_sdiff_of_subset hD0sub
      have hcard_union : (f i0.succ ∪ D0).card = (f i0.succ).card + D0.card := Finset.card_union_of_disjoint hdisj_i0
      obtain ⟨hsum_tr, hsq_tr⟩ := sq_increase_transfer hD0_ge1 hD0_lt (hf0_le i0.succ hi0_ge2)
      have hsum_eq : ∑ w : Fin 5, (f' w).card = ∑ w : Fin 5, (f w).card := by
        have h := sum_update_two (fun w => (f w).card) (Fin.succ_ne_zero i0).symm (f 0 \ D0).card (f i0.succ ∪ D0).card
        have heq : ∑ w : Fin 5, (f' w).card =
            ∑ w : Fin 5, if w = 0 then (f 0 \ D0).card else if w = i0.succ then (f i0.succ ∪ D0).card else (f w).card := by
          refine Finset.sum_congr rfl fun w _ => ?_; dsimp [f']; split_ifs <;> rfl
        omega
      have hsq_gt : ∑ w : Fin 5, (f w).card ^ 2 < ∑ w : Fin 5, (f' w).card ^ 2 := by
        have h := sum_update_two (fun w => (f w).card ^ 2) (Fin.succ_ne_zero i0).symm
          ((f 0 \ D0).card ^ 2) ((f i0.succ ∪ D0).card ^ 2)
        have heq : ∑ w : Fin 5, (f' w).card ^ 2 =
            ∑ w : Fin 5, if w = 0 then (f 0 \ D0).card ^ 2 else if w = i0.succ then (f i0.succ ∪ D0).card ^ 2 else (f w).card ^ 2 := by
          refine Finset.sum_congr rfl fun w _ => ?_; dsimp [f']; split_ifs <;> rfl
        rw [← hcard_sdiff, ← hcard_union] at hsq_tr
        omega
      have hpot_lt := minorPot_lt_of_sq_gt f f' hf.2.1 hf'.2.1 hsum_eq hsq_gt
      exact absurd (hf_min f' hf') (not_le.mpr hpot_lt)
    · -- Subcase 2b: (f i0.succ).card = 1, escape from {c, u}
      have hi0_card1 : (f i0.succ).card = 1 := by
        have hpos : 0 < (f i0.succ).card := Finset.card_pos.mpr (by simpa using (hf.1 i0.succ).1)
        omega
      obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hi0_card1
      let Dset : Set (Fin n) := {v : Fin n | ∃ y : S, T.Adj c y ∧ hits (comp y) = {i0} ∧ v ∈ Subtype.val '' comp y}
      let RS : Set (Fin n) := S \ ({c.val} ∪ Dset)
      let Y : Set (Fin n) := RS ∪ ⋃ (j : Fin 4) (_ : j ≠ i0), (f j.succ : Set (Fin n))
      let Scut : Finset (Fin n) := {c.val, u}
      have hScut_le : Scut.card ≤ 2 := Finset.card_le_two
      have hDsubS : Dset ⊆ S := by rintro v ⟨y, _, _, s, _, rfl⟩; exact s.property
      have hc_not_comp : ∀ y : S, T.Adj c y → c ∉ comp y := fun y hcy hc =>
        tree_not_reachable_deleteEdge hT hcy hc.symm
      have hc_not_Dset : c.val ∉ Dset := by
        rintro ⟨y, hcy, _, s, hs, hse⟩
        have hsc : s = c := Subtype.ext hse
        subst hsc
        exact hc_not_comp y hcy hs
      have hD_Scut : Disjoint Dset (Scut : Set (Fin n)) := by
        rw [Set.disjoint_left]; intro v hvD hvS
        simp only [Scut, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hvS
        rcases hvS with rfl | rfl
        · exact hc_not_Dset hvD
        · exact Set.disjoint_left.mp (hdisj_coe 0 i0.succ (Fin.succ_ne_zero i0).symm)
            (hDsubS hvD) (by rw [hu_eq, Finset.coe_singleton]; exact Set.mem_singleton _)
      have hY_Scut : Disjoint Y (Scut : Set (Fin n)) := by
        rw [Set.disjoint_left]; intro v hvY hvS
        simp only [Scut, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hvS
        rcases hvY with ⟨hvS0, hvnot⟩ | hvU
        · rcases hvS with rfl | rfl
          · exact hvnot (Or.inl rfl)
          · exact Set.disjoint_left.mp (hdisj_coe 0 i0.succ (Fin.succ_ne_zero i0).symm)
              hvS0 (by rw [hu_eq, Finset.coe_singleton]; exact Set.mem_singleton _)
        · simp only [Set.mem_iUnion] at hvU
          obtain ⟨j, hji, hvj⟩ := hvU
          rcases hvS with rfl | rfl
          · exact Set.disjoint_left.mp (hdisj_coe 0 j.succ (Fin.succ_ne_zero j).symm) c.property hvj
          · exact Set.disjoint_left.mp (hdisj_coe j.succ i0.succ (Fin.succ_injective _ |>.ne hji))
              hvj (by rw [hu_eq, Finset.coe_singleton]; exact Set.mem_singleton _)
      have hD_Y : Disjoint Dset Y := by
        rw [Set.disjoint_left]; intro v hvD hvY
        rcases hvY with ⟨_, hvnot⟩ | hvU
        · exact hvnot (Or.inr hvD)
        · simp only [Set.mem_iUnion] at hvU
          obtain ⟨j, _, hvj⟩ := hvU
          exact Set.disjoint_left.mp (hdisj_coe 0 j.succ (Fin.succ_ne_zero j).symm) (hDsubS hvD) hvj
      have hDne : Dset.Nonempty := ⟨y0.val, y0, hcy0, hi0_eq, y0, SimpleGraph.Reachable.refl _, rfl⟩
      obtain ⟨j1, _, _, hj1i, _⟩ := fin4_two_ne_one i0
      have hYne : Y.Nonempty := by
        obtain ⟨v1, hv1⟩ := (hf.1 j1.succ).1
        exact ⟨v1, Or.inr (Set.mem_iUnion.mpr ⟨j1, Set.mem_iUnion.mpr ⟨hj1i, hv1⟩⟩)⟩
      obtain ⟨Q, a, z, haD, haQ, hzY, hQconn, hQadj, hQY, hQScut, hQuniq⟩ :=
        exists_escape_of_threeConn h3 hScut_le hD_Scut hY_Scut hD_Y hDne hYne
      obtain ⟨y1, hcy1, hy1_hits, s1, hs1, hsa⟩ := haD
      have ha_in_D1 : a ∈ Subtype.val '' comp y1 := ⟨s1, hs1, hsa⟩
      have hQf : ∀ i : Fin 4, Disjoint Q (f i.succ : Set (Fin n)) := by
        intro i; by_cases hi : i = i0
        · subst hi
          rw [hu_eq, Finset.coe_singleton]
          exact hQScut.mono_right (by intro v hv; simp [Scut, Set.mem_singleton_iff.mp hv])
        · exact hQY.mono_right (fun v hv => Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, hv⟩⟩))
      have hQ_sdiff_D1 : Disjoint Q (S \ Subtype.val '' comp y1) := by
        rw [Set.disjoint_left]; rintro v hvQ ⟨hvS, hvNotD1⟩
        by_cases hvc : v = c.val
        · exact Set.disjoint_left.mp hQScut hvQ (by simp [Scut, hvc])
        · by_cases hvD : v ∈ Dset
          · have hva : v = a := hQuniq v hvQ hvD
            exact hvNotD1 (hva ▸ ha_in_D1)
          · exact Set.disjoint_left.mp hQY hvQ (Or.inl ⟨hvS, fun h => h.elim hvc hvD⟩)
      obtain ⟨hcA1, hy1D1, hA1D1_disj, hA1D1_u, hA1conn, hD1conn⟩ := tree_edge_split hT hcy1
      have hD1_hit_i0 : SetAdj G (Subtype.val '' comp y1) (f i0.succ : Set (Fin n)) := by
        have hm : i0 ∈ hits (comp y1) := by rw [hy1_hits]; exact Finset.mem_singleton_self i0
        exact (Finset.mem_filter.mp hm).2
      have hD1_not_hit : ∀ k : Fin 4, k ≠ i0 → ¬ SetAdj G (Subtype.val '' comp y1) (f k.succ : Set (Fin n)) := by
        intro k hki hadj
        have hk : k ∈ hits (comp y1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
        rw [hy1_hits, Finset.mem_singleton] at hk; exact hki hk
      rcases hzY with hzRS | hzU
      · -- Case (ii): z ∈ RS, so z ∈ comp y2 for some y2 ≠ y1 with hits (comp y2) = {j} (j ≠ i0)
        have hzc : (⟨z, hzRS.1⟩ : S) ≠ c := fun h => hzRS.2 (Or.inl (congrArg Subtype.val h))
        obtain ⟨y2, hcy2, hy2z⟩ := tree_mem_some_comp hT hzc
        obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp (hcomp_card1 y2 hcy2)
        have hji0 : j ≠ i0 := by
          intro h; subst h
          exact hzRS.2 (Or.inr ⟨y2, hcy2, hj_eq, ⟨z, hzRS.1⟩, hy2z, rfl⟩)
        have hy12 : y1 ≠ y2 := fun h => hji0 (by
          have : ({i0} : Finset (Fin 4)) = {j} := hy1_hits.symm.trans (h ▸ hj_eq)
          exact (Finset.singleton_injective this).symm)
        have hD12_disj : Disjoint (comp y1) (comp y2) := tree_comp_disjoint hT hcy1 hcy2 hy12
        obtain ⟨_, hy2D2, _, _, _, hD2conn⟩ := tree_edge_split hT hcy2
        have hD2_hit_j : SetAdj G (Subtype.val '' comp y2) (f j.succ : Set (Fin n)) := by
          have hm : j ∈ hits (comp y2) := by rw [hj_eq]; exact Finset.mem_singleton_self j
          exact (Finset.mem_filter.mp hm).2
        have hD2_not_hit : ∀ k : Fin 4, k ≠ j → ¬ SetAdj G (Subtype.val '' comp y2) (f k.succ : Set (Fin n)) := by
          intro k hkj hadj
          have hk : k ∈ hits (comp y2) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
          rw [hj_eq, Finset.mem_singleton] at hk; exact hkj hk
        let A' : Set (Fin n) := (Subtype.val '' comp y1 ∪ Q) ∪ Subtype.val '' comp y2
        let B' : Set (Fin n) := S \ (Subtype.val '' comp y1 ∪ Subtype.val '' comp y2)
        have hA'conn : ConnSet G A' :=
          connSet_union_of_setAdj
            (connSet_union_of_inter (img_connSet_of_tree hTle hD1conn) hQconn ⟨a, ha_in_D1, haQ⟩)
            (img_connSet_of_tree hTle hD2conn)
            (setAdj_mono Set.subset_union_right (Set.singleton_subset_iff.mpr ⟨⟨z, hzRS.1⟩, hy2z, rfl⟩) hQadj)
        have hB'eq : Subtype.val '' (comp y1 ∪ comp y2)ᶜ = B' := by
          rw [img_compl_eq_sdiff, img_union_eq]
        have hB'conn : ConnSet G B' :=
          hB'eq ▸ img_connSet_of_tree hTle (tree_compl_two_comps_conn hT hcy1 hcy2)
        have hA'B'_disj : Disjoint A' B' := by
          refine Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_
          · exact Set.disjoint_left.mpr fun v hv1 hvB => hvB.2 (Or.inl hv1)
          · exact Set.disjoint_left.mpr fun v hvQ hvB =>
              Set.disjoint_left.mp hQ_sdiff_D1 hvQ ⟨hvB.1, fun h => hvB.2 (Or.inl h)⟩
          · exact Set.disjoint_left.mpr fun v hv2 hvB => hvB.2 (Or.inr hv2)
        have hA'f : ∀ i : Fin 4, Disjoint A' (f i.succ : Set (Fin n)) := fun i =>
          Disjoint.union_left (Disjoint.union_left
            ((hdisj_coe 0 i.succ (Fin.succ_ne_zero i).symm).mono_left (fun v ⟨s, _, hs⟩ => hs ▸ s.property))
            (hQf i))
            ((hdisj_coe 0 i.succ (Fin.succ_ne_zero i).symm).mono_left (fun v ⟨s, _, hs⟩ => hs ▸ s.property))
        have hB'f : ∀ i : Fin 4, Disjoint B' (f i.succ : Set (Fin n)) := fun i =>
          (hdisj_coe 0 i.succ (Fin.succ_ne_zero i).symm).mono_left Set.sdiff_subset
        have hA'B'_adj : SetAdj G A' B' :=
          ⟨y1.val, Or.inl (Or.inl ⟨y1, hy1D1, rfl⟩),
           c.val, ⟨c.property, by
             rintro (⟨s, hs, hse⟩ | ⟨s, hs, hse⟩)
             · have hsc : s = c := Subtype.ext hse; subst hsc; exact hc_not_comp y1 hcy1 hs
             · have hsc : s = c := Subtype.ext hse; subst hsc; exact hc_not_comp y2 hcy2 hs⟩,
           hTle hcy1.symm⟩
        obtain ⟨k1, k2, hk12, hk1i, hk1j, hk2i, hk2j⟩ := fin4_two_ne_two hji0.symm
        have hB'hit : ∀ k : Fin 4, k ≠ i0 → k ≠ j → SetAdj G B' (f k.succ : Set (Fin n)) := by
          intro k hki hkj
          obtain ⟨v, hv, b, hb, hvb⟩ := hf.2.2 0 k.succ (Fin.succ_ne_zero k).symm
          refine ⟨v, ⟨hv, ?_⟩, b, hb, hvb⟩
          rintro (hv1 | hv2)
          · exact hD1_not_hit k hki ⟨v, hv1, b, hb, hvb⟩
          · exact hD2_not_hit k hkj ⟨v, hv2, b, hb, hvb⟩
        exact hnp (prism_of_K5_split (fun i : Fin 4 => (f i.succ : Set (Fin n))) A' B'
          (fun i => hf.1 i.succ) hA'conn hB'conn
          (fun i1 i2 h => hdisj_coe i1.succ i2.succ (Fin.succ_injective _ |>.ne h))
          hA'f hB'f hA'B'_disj
          (fun i1 i2 h => hf.2.2 i1.succ i2.succ (Fin.succ_injective _ |>.ne h))
          hA'B'_adj
          ⟨i0, j, hji0.symm,
            setAdj_mono (Set.subset_union_left.trans Set.subset_union_left) Set.Subset.rfl hD1_hit_i0,
            setAdj_mono Set.subset_union_right Set.Subset.rfl hD2_hit_j⟩
          ⟨k1, k2, hk12, hB'hit k1 hk1i hk1j, hB'hit k2 hk2i hk2j⟩
          (fun k => by
            by_cases h1 : k = i0
            · exact Or.inl (h1 ▸ setAdj_mono (Set.subset_union_left.trans Set.subset_union_left) Set.Subset.rfl hD1_hit_i0)
            · by_cases h2 : k = j
              · exact Or.inl (h2 ▸ setAdj_mono Set.subset_union_right Set.Subset.rfl hD2_hit_j)
              · exact Or.inr (hB'hit k h1 h2)))
      · -- Case (i): z ∈ f j.succ for some j ≠ i0
        simp only [Set.mem_iUnion] at hzU
        obtain ⟨j, hji0, hzj⟩ := hzU
        let A' : Set (Fin n) := Subtype.val '' comp y1 ∪ Q
        let B' : Set (Fin n) := S \ Subtype.val '' comp y1
        have hA'conn : ConnSet G A' :=
          connSet_union_of_inter (img_connSet_of_tree hTle hD1conn) hQconn ⟨a, ha_in_D1, haQ⟩
        have hB'eq : Subtype.val '' {v : S | (T.deleteEdges {s(c, y1)}).Reachable c v} = B' := by
          ext v; simp only [Set.mem_image, B', Set.mem_sdiff]
          constructor
          · rintro ⟨s, hs, rfl⟩
            exact ⟨s.property, fun ⟨t, ht, hte⟩ => by
              have hts : t = s := Subtype.ext hte; subst hts
              exact Set.disjoint_left.mp hA1D1_disj hs ht⟩
          · rintro ⟨hv, hnot⟩
            rcases (hA1D1_u.symm ▸ Set.mem_univ (⟨v, hv⟩ : S)) with hA | hD
            · exact ⟨⟨v, hv⟩, hA, rfl⟩
            · exact absurd ⟨⟨v, hv⟩, hD, rfl⟩ hnot
        have hB'conn : ConnSet G B' := hB'eq ▸ img_connSet_of_tree hTle hA1conn
        have hA'B'_disj : Disjoint A' B' :=
          Disjoint.union_left (Set.disjoint_left.mpr fun v hv1 hvB => hvB.2 hv1) hQ_sdiff_D1
        have hA'f : ∀ i : Fin 4, Disjoint A' (f i.succ : Set (Fin n)) := fun i =>
          Disjoint.union_left
            ((hdisj_coe 0 i.succ (Fin.succ_ne_zero i).symm).mono_left (fun v ⟨s, _, hs⟩ => hs ▸ s.property))
            (hQf i)
        have hB'f : ∀ i : Fin 4, Disjoint B' (f i.succ : Set (Fin n)) := fun i =>
          (hdisj_coe 0 i.succ (Fin.succ_ne_zero i).symm).mono_left Set.sdiff_subset
        have hA'B'_adj : SetAdj G A' B' :=
          ⟨y1.val, Or.inl ⟨y1, hy1D1, rfl⟩,
           c.val, ⟨c.property, fun ⟨s, hs, hse⟩ => by
             have hsc : s = c := Subtype.ext hse; subst hsc; exact hc_not_comp y1 hcy1 hs⟩,
           hTle hcy1.symm⟩
        obtain ⟨k1, k2, hk12, hk1i, hk2i⟩ := fin4_two_ne_one i0
        have hB'hit : ∀ k : Fin 4, k ≠ i0 → SetAdj G B' (f k.succ : Set (Fin n)) := by
          intro k hki
          obtain ⟨v, hv, b, hb, hvb⟩ := hf.2.2 0 k.succ (Fin.succ_ne_zero k).symm
          exact ⟨v, ⟨hv, fun hv1 => hD1_not_hit k hki ⟨v, hv1, b, hb, hvb⟩⟩, b, hb, hvb⟩
        exact hnp (prism_of_K5_split (fun i : Fin 4 => (f i.succ : Set (Fin n))) A' B'
          (fun i => hf.1 i.succ) hA'conn hB'conn
          (fun i1 i2 h => hdisj_coe i1.succ i2.succ (Fin.succ_injective _ |>.ne h))
          hA'f hB'f hA'B'_disj
          (fun i1 i2 h => hf.2.2 i1.succ i2.succ (Fin.succ_injective _ |>.ne h))
          hA'B'_adj
          ⟨i0, j, hji0.symm,
            setAdj_mono Set.subset_union_left Set.Subset.rfl hD1_hit_i0,
            setAdj_mono Set.subset_union_right (Set.singleton_subset_iff.mpr hzj) hQadj⟩
          ⟨k1, k2, hk12, hB'hit k1 hk1i, hB'hit k2 hk2i⟩
          (fun k => by
            by_cases h1 : k = i0
            · exact Or.inl (h1 ▸ setAdj_mono Set.subset_union_left Set.Subset.rfl hD1_hit_i0)
            · exact Or.inr (hB'hit k h1)))

/- Part 2C: K3,3 minor collapses to an actual K3,3 subgraph. -/
private def IsK33Minor {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin 2 × Fin 3 → Finset (Fin n)) : Prop :=
  (∀ p, ConnSet G (f p : Set (Fin n))) ∧
  (∀ p q, p ≠ q → Disjoint (f p) (f q)) ∧
  (∀ i j : Fin 3, SetAdj G (f (0, i) : Set (Fin n)) (f (1, j) : Set (Fin n)))

private def k33Pot {n : ℕ} (f : Fin 2 × Fin 3 → Finset (Fin n)) : ℕ :=
  (∑ p : Fin 2 × Fin 3, (f p).card) * (n ^ 2 + 1) + (n ^ 2 - ∑ p : Fin 2 × Fin 3, (f p).card ^ 2)

private lemma k33_minor_escape_prism {n : ℕ} {G : SimpleGraph (Fin n)}
    (h3 : IsThreeConnected G)
    (f : Fin 2 × Fin 3 → Finset (Fin n)) (hf : IsK33Minor G f)
    {T : SimpleGraph (f (0, 0) : Set (Fin n))} (hTle : T ≤ G.induce (f (0, 0) : Set (Fin n)))
    (hT : T.IsTree) (c y0 : (f (0, 0) : Set (Fin n))) (hcy0 : T.Adj c y0)
    (hcomp_card1 : ∀ y : (f (0, 0) : Set (Fin n)), T.Adj c y →
      ∃ j : Fin 3,
        SetAdj G (Subtype.val '' {v | (T.deleteEdges {s(c, y)}).Reachable y v}) (f (1, j) : Set (Fin n)) ∧
        ∀ k : Fin 3, k ≠ j →
          ¬ SetAdj G (Subtype.val '' {v | (T.deleteEdges {s(c, y)}).Reachable y v}) (f (1, k) : Set (Fin n)))
    (j0 : Fin 3)
    (hj0_hit : SetAdj G (Subtype.val '' {v | (T.deleteEdges {s(c, y0)}).Reachable y0 v}) (f (1, j0) : Set (Fin n)))
    (hj0_only : ∀ k : Fin 3, k ≠ j0 →
      ¬ SetAdj G (Subtype.val '' {v | (T.deleteEdges {s(c, y0)}).Reachable y0 v}) (f (1, k) : Set (Fin n)))
    (u : Fin n) (hu_eq : f (1, j0) = {u}) :
    HasMinor G Prism := by
  classical
  let S : Set (Fin n) := (f (0, 0) : Set (Fin n))
  let comp : S → Set S := fun y => {v : S | (T.deleteEdges {s(c, y)}).Reachable y v}
  let hits : Set S → Finset (Fin 3) := fun X =>
    Finset.univ.filter (fun j : Fin 3 => SetAdj G (Subtype.val '' X) (f (1, j) : Set (Fin n)))
  have hj0_eq : hits (comp y0) = {j0} := by
    ext k; simp only [hits, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hk => by by_contra hne; exact hj0_only k hne hk, fun h => h ▸ hj0_hit⟩
  have hcomp_eq1 : ∀ y : S, T.Adj c y → ∃ j : Fin 3, hits (comp y) = {j} := by
    intro y hcy
    obtain ⟨j, hj, honly⟩ := hcomp_card1 y hcy
    refine ⟨j, ?_⟩
    ext k; simp only [hits, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hk => by by_contra hne; exact honly k hne hk, fun h => h ▸ hj⟩
  have hdisj_coe : ∀ p q : Fin 2 × Fin 3, p ≠ q → Disjoint (f p : Set (Fin n)) (f q : Set (Fin n)) :=
    fun p q h => Finset.disjoint_coe.mpr (hf.2.1 p q h)
  have hne01 : ((0 : Fin 2), (0 : Fin 3)) ≠ (0, 1) := by decide
  have hne02 : ((0 : Fin 2), (0 : Fin 3)) ≠ (0, 2) := by decide
  have hne12 : ((0 : Fin 2), (1 : Fin 3)) ≠ (0, 2) := by decide
  have hneLR : ∀ i j : Fin 3, ((0 : Fin 2), i) ≠ (1, j) := fun i j h => by
    have := congrArg Prod.fst h; dsimp at this; exact absurd this (by decide)
  let Dset : Set (Fin n) := {v : Fin n | ∃ y : S, T.Adj c y ∧ hits (comp y) = {j0} ∧ v ∈ Subtype.val '' comp y}
  let RS : Set (Fin n) := S \ ({c.val} ∪ Dset)
  let Y : Set (Fin n) := RS ∪ (f (0, 1) : Set (Fin n)) ∪ (f (0, 2) : Set (Fin n)) ∪
    ⋃ (j : Fin 3) (_ : j ≠ j0), (f (1, j) : Set (Fin n))
  let Scut : Finset (Fin n) := {c.val, u}
  have hScut_le : Scut.card ≤ 2 := Finset.card_le_two
  have hDsubS : Dset ⊆ S := by rintro v ⟨y, _, _, s, _, rfl⟩; exact s.property
  have hc_not_comp : ∀ y : S, T.Adj c y → c ∉ comp y := fun y hcy hc =>
    tree_not_reachable_deleteEdge hT hcy hc.symm
  have hc_not_Dset : c.val ∉ Dset := by
    rintro ⟨y, hcy, _, s, hs, hse⟩
    have hsc : s = c := Subtype.ext hse; subst hsc
    exact hc_not_comp y hcy hs
  have hu_mem : u ∈ (f (1, j0) : Set (Fin n)) := by rw [hu_eq, Finset.coe_singleton]; exact Set.mem_singleton u
  have hD_Scut : Disjoint Dset (Scut : Set (Fin n)) := by
    rw [Set.disjoint_left]; intro v hvD hvS
    simp only [Scut, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hvS
    rcases hvS with rfl | rfl
    · exact hc_not_Dset hvD
    · exact Set.disjoint_left.mp (hdisj_coe (0, 0) (1, j0) (hneLR 0 j0)) (hDsubS hvD) hu_mem
  have hY_Scut : Disjoint Y (Scut : Set (Fin n)) := by
    rw [Set.disjoint_left]; intro v hvY hvS
    simp only [Scut, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hvS
    rcases hvY with ((⟨hvS0, hvnot⟩ | hv01) | hv02) | hvU
    · rcases hvS with rfl | rfl
      · exact hvnot (Or.inl rfl)
      · exact Set.disjoint_left.mp (hdisj_coe (0, 0) (1, j0) (hneLR 0 j0)) hvS0 hu_mem
    · rcases hvS with rfl | rfl
      · exact Set.disjoint_left.mp (hdisj_coe (0, 0) (0, 1) hne01) c.property hv01
      · exact Set.disjoint_left.mp (hdisj_coe (0, 1) (1, j0) (hneLR 1 j0)) hv01 hu_mem
    · rcases hvS with rfl | rfl
      · exact Set.disjoint_left.mp (hdisj_coe (0, 0) (0, 2) hne02) c.property hv02
      · exact Set.disjoint_left.mp (hdisj_coe (0, 2) (1, j0) (hneLR 2 j0)) hv02 hu_mem
    · simp only [Set.mem_iUnion] at hvU; obtain ⟨j, hjj0, hvj⟩ := hvU
      rcases hvS with rfl | rfl
      · exact Set.disjoint_left.mp (hdisj_coe (0, 0) (1, j) (hneLR 0 j)) c.property hvj
      · exact Set.disjoint_left.mp (hdisj_coe (1, j) (1, j0) (fun h => hjj0 (congrArg Prod.snd h))) hvj hu_mem
  have hD_Y : Disjoint Dset Y := by
    rw [Set.disjoint_left]; intro v hvD hvY
    rcases hvY with ((⟨_, hvnot⟩ | hv01) | hv02) | hvU
    · exact hvnot (Or.inr hvD)
    · exact Set.disjoint_left.mp (hdisj_coe (0, 0) (0, 1) hne01) (hDsubS hvD) hv01
    · exact Set.disjoint_left.mp (hdisj_coe (0, 0) (0, 2) hne02) (hDsubS hvD) hv02
    · simp only [Set.mem_iUnion] at hvU; obtain ⟨j, _, hvj⟩ := hvU
      exact Set.disjoint_left.mp (hdisj_coe (0, 0) (1, j) (hneLR 0 j)) (hDsubS hvD) hvj
  have hDne : Dset.Nonempty := ⟨y0.val, y0, hcy0, hj0_eq, y0, SimpleGraph.Reachable.refl _, rfl⟩
  have hYne : Y.Nonempty := by
    obtain ⟨v1, hv1⟩ := (hf.1 (0, 1)).1
    exact ⟨v1, Or.inl (Or.inl (Or.inr hv1))⟩
  obtain ⟨Q, a, z, haD, haQ, hzY, hQconn, hQadj, hQY, hQScut, hQuniq⟩ :=
    exists_escape_of_threeConn h3 hScut_le hD_Scut hY_Scut hD_Y hDne hYne
  obtain ⟨y1, hcy1, hy1_hits, s1, hs1, hsa⟩ := haD
  have ha_in_D1 : a ∈ Subtype.val '' comp y1 := ⟨s1, hs1, hsa⟩
  have hQ01 : Disjoint Q (f (0, 1) : Set (Fin n)) :=
    hQY.mono_right (fun v hv => Or.inl (Or.inl (Or.inr hv)))
  have hQ02 : Disjoint Q (f (0, 2) : Set (Fin n)) :=
    hQY.mono_right (fun v hv => Or.inl (Or.inr hv))
  have hQR : ∀ j : Fin 3, Disjoint Q (f (1, j) : Set (Fin n)) := by
    intro j; by_cases hj : j = j0
    · subst hj; rw [hu_eq, Finset.coe_singleton]
      exact hQScut.mono_right (fun v hv => by simp [Scut, Set.mem_singleton_iff.mp hv])
    · exact hQY.mono_right (fun v hv => Or.inr (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, hv⟩⟩))
  have hQ_sdiff_D1 : Disjoint Q (S \ Subtype.val '' comp y1) := by
    rw [Set.disjoint_left]; rintro v hvQ ⟨hvS, hvNotD1⟩
    by_cases hvc : v = c.val
    · exact Set.disjoint_left.mp hQScut hvQ (by simp [Scut, hvc])
    · by_cases hvD : v ∈ Dset
      · exact hvNotD1 ((hQuniq v hvQ hvD) ▸ ha_in_D1)
      · exact Set.disjoint_left.mp hQY hvQ (Or.inl (Or.inl (Or.inl ⟨hvS, fun h => h.elim hvc hvD⟩)))
  obtain ⟨hcA1, hy1D1, hA1D1_disj, hA1D1_u, hA1conn, hD1conn⟩ := tree_edge_split hT hcy1
  have hD1_hit_j0 : SetAdj G (Subtype.val '' comp y1) (f (1, j0) : Set (Fin n)) := by
    have hm : j0 ∈ hits (comp y1) := by rw [hy1_hits]; exact Finset.mem_singleton_self j0
    exact (Finset.mem_filter.mp hm).2
  have hD1_not_hit : ∀ k : Fin 3, k ≠ j0 → ¬ SetAdj G (Subtype.val '' comp y1) (f (1, k) : Set (Fin n)) := by
    intro k hkj hadj
    have hk : k ∈ hits (comp y1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
    rw [hy1_hits, Finset.mem_singleton] at hk; exact hkj hk
  let A' : Set (Fin n) := Subtype.val '' comp y1 ∪ Q
  let B' : Set (Fin n) := S \ Subtype.val '' comp y1
  have hA'conn : ConnSet G A' :=
    connSet_union_of_inter (img_connSet_of_tree hTle hD1conn) hQconn ⟨a, ha_in_D1, haQ⟩
  have hB'eq : Subtype.val '' {v : S | (T.deleteEdges {s(c, y1)}).Reachable c v} = B' := by
    ext v; simp only [Set.mem_image, B', Set.mem_sdiff]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s.property, fun ⟨t, ht, hte⟩ => by
        have hts : t = s := Subtype.ext hte; subst hts
        exact Set.disjoint_left.mp hA1D1_disj hs ht⟩
    · rintro ⟨hv, hnot⟩
      rcases (hA1D1_u.symm ▸ Set.mem_univ (⟨v, hv⟩ : S)) with hA | hD
      · exact ⟨⟨v, hv⟩, hA, rfl⟩
      · exact absurd ⟨⟨v, hv⟩, hD, rfl⟩ hnot
  have hB'conn : ConnSet G B' := hB'eq ▸ img_connSet_of_tree hTle hA1conn
  have hA'B'_disj : Disjoint A' B' :=
    Disjoint.union_left (Set.disjoint_left.mpr fun v hv1 hvB => hvB.2 hv1) hQ_sdiff_D1
  have hA'B'_adj : SetAdj G A' B' :=
    ⟨y1.val, Or.inl ⟨y1, hy1D1, rfl⟩,
     c.val, ⟨c.property, fun ⟨s, hs, hse⟩ => by
       have hsc : s = c := Subtype.ext hse; subst hsc; exact hc_not_comp y1 hcy1 hs⟩,
     hTle hcy1.symm⟩
  have hD1subS : Subtype.val '' comp y1 ⊆ S := fun v ⟨s, _, hs⟩ => hs ▸ s.property
  have hB'hit : ∀ k : Fin 3, k ≠ j0 → SetAdj G B' (f (1, k) : Set (Fin n)) := by
    intro k hkj
    obtain ⟨v, hv, b, hb, hvb⟩ := hf.2.2 0 k
    exact ⟨v, ⟨hv, fun hv1 => hD1_not_hit k hkj ⟨v, hv1, b, hb, hvb⟩⟩, b, hb, hvb⟩
  obtain ⟨s, t, hj0s, hj0t, hst⟩ := fin3_others j0
  rcases hzY with ((hzRS | hz01) | hz02) | hzU
  · -- Case z ∈ RS: K3 attachment
    have hzc : (⟨z, hzRS.1⟩ : S) ≠ c := fun h => hzRS.2 (Or.inl (congrArg Subtype.val h))
    obtain ⟨y2, hcy2, hy2z⟩ := tree_mem_some_comp hT hzc
    obtain ⟨j1, hj1_eq⟩ := hcomp_eq1 y2 hcy2
    have hj1j0 : j1 ≠ j0 := fun h => hzRS.2 (Or.inr ⟨y2, hcy2, h ▸ hj1_eq, ⟨z, hzRS.1⟩, hy2z, rfl⟩)
    have hy12 : y1 ≠ y2 := fun h => hj1j0 (by
      have : ({j0} : Finset (Fin 3)) = {j1} := hy1_hits.symm.trans (h ▸ hj1_eq)
      exact (Finset.singleton_injective this).symm)
    have hD12_disj : Disjoint (comp y1) (comp y2) := tree_comp_disjoint hT hcy1 hcy2 hy12
    obtain ⟨_, hy2D2, _, _, _, hD2conn⟩ := tree_edge_split hT hcy2
    have hD2_hit_j1 : SetAdj G (Subtype.val '' comp y2) (f (1, j1) : Set (Fin n)) := by
      have hm : j1 ∈ hits (comp y2) := by rw [hj1_eq]; exact Finset.mem_singleton_self j1
      exact (Finset.mem_filter.mp hm).2
    have hD2_not_hit : ∀ k : Fin 3, k ≠ j1 → ¬ SetAdj G (Subtype.val '' comp y2) (f (1, k) : Set (Fin n)) := by
      intro k hkj hadj
      have hk : k ∈ hits (comp y2) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
      rw [hj1_eq, Finset.mem_singleton] at hk; exact hkj hk
    obtain ⟨k, hj0k, hj1k⟩ := fin3_third j0 j1 hj1j0.symm
    let X2 : Set (Fin n) := S \ (Subtype.val '' comp y1 ∪ Subtype.val '' comp y2)
    have hX2eq : Subtype.val '' (comp y1 ∪ comp y2)ᶜ = X2 := by rw [img_compl_eq_sdiff, img_union_eq]
    have hX2conn : ConnSet G X2 := hX2eq ▸ img_connSet_of_tree hTle (tree_compl_two_comps_conn hT hcy1 hcy2)
    have hD2subS : Subtype.val '' comp y2 ⊆ S := fun v ⟨s, _, hs⟩ => hs ▸ s.property
    have hc_in_X2 : c.val ∈ X2 := ⟨c.property, by
      rintro (⟨s, hs, hse⟩ | ⟨s, hs, hse⟩)
      · have hsc : s = c := Subtype.ext hse; subst hsc; exact hc_not_comp y1 hcy1 hs
      · have hsc : s = c := Subtype.ext hse; subst hsc; exact hc_not_comp y2 hcy2 hs⟩
    have hX2_hit_k : SetAdj G X2 (f (1, k) : Set (Fin n)) := by
      obtain ⟨v, hv, b, hb, hvb⟩ := hf.2.2 0 k
      refine ⟨v, ⟨hv, ?_⟩, b, hb, hvb⟩
      rintro (hv1 | hv2)
      · exact hD1_not_hit k hj0k.symm ⟨v, hv1, b, hb, hvb⟩
      · exact hD2_not_hit k hj1k.symm ⟨v, hv2, b, hb, hvb⟩
    exact prism_of_K33_K3_attach (f (0, 1) : Set (Fin n)) (f (0, 2) : Set (Fin n))
      (fun j => (f (1, j) : Set (Fin n))) A' (Subtype.val '' comp y2) X2
      (hf.1 (0, 1)) (hf.1 (0, 2)) (fun j => hf.1 (1, j))
      hA'conn (img_connSet_of_tree hTle hD2conn) hX2conn
      (hdisj_coe (0, 1) (0, 2) hne12) (fun j => hdisj_coe (0, 1) (1, j) (hneLR 1 j))
      (fun j => hdisj_coe (0, 2) (1, j) (hneLR 2 j))
      (fun i j hij => hdisj_coe (1, i) (1, j) (fun h => hij (congrArg Prod.snd h)))
      (Disjoint.union_left ((hdisj_coe (0, 0) (0, 1) hne01).mono_left hD1subS) hQ01)
      (Disjoint.union_left ((hdisj_coe (0, 0) (0, 2) hne02).mono_left hD1subS) hQ02)
      (fun j => Disjoint.union_left ((hdisj_coe (0, 0) (1, j) (hneLR 0 j)).mono_left hD1subS) (hQR j))
      ((hdisj_coe (0, 0) (0, 1) hne01).mono_left hD2subS)
      ((hdisj_coe (0, 0) (0, 2) hne02).mono_left hD2subS)
      (fun j => (hdisj_coe (0, 0) (1, j) (hneLR 0 j)).mono_left hD2subS)
      ((hdisj_coe (0, 0) (0, 1) hne01).mono_left Set.sdiff_subset)
      ((hdisj_coe (0, 0) (0, 2) hne02).mono_left Set.sdiff_subset)
      (fun j => (hdisj_coe (0, 0) (1, j) (hneLR 0 j)).mono_left Set.sdiff_subset)
      (Disjoint.union_left (Set.disjoint_image_of_injective Subtype.val_injective hD12_disj)
        (Set.disjoint_left.mpr fun v hvQ hv2 => Set.disjoint_left.mp hQ_sdiff_D1 hvQ ⟨hD2subS hv2, fun hv1 =>
          Set.disjoint_left.mp (Set.disjoint_image_of_injective Subtype.val_injective hD12_disj) hv1 hv2⟩))
      (Set.disjoint_left.mpr fun v hvA hvX2 =>
        Set.disjoint_left.mp hA'B'_disj hvA ⟨hvX2.1, fun h => hvX2.2 (Or.inl h)⟩)
      (Set.disjoint_left.mpr fun v hv2 hvX2 => hvX2.2 (Or.inr hv2))
      (fun j => hf.2.2 1 j) (fun j => hf.2.2 2 j)
      (setAdj_mono Set.subset_union_right (Set.singleton_subset_iff.mpr ⟨⟨z, hzRS.1⟩, hy2z, rfl⟩) hQadj)
      ⟨y1.val, Or.inl ⟨y1, hy1D1, rfl⟩, c.val, hc_in_X2, hTle hcy1.symm⟩
      ⟨y2.val, ⟨y2, hy2D2, rfl⟩, c.val, hc_in_X2, hTle hcy2.symm⟩
      hj1j0.symm hj0k hj1k
      (setAdj_mono Set.subset_union_left Set.Subset.rfl hD1_hit_j0) hD2_hit_j1 hX2_hit_k
  · -- Case z ∈ f (0, 1): cross split
    exact prism_of_K33_cross_split (f (0, 1) : Set (Fin n)) (f (0, 2) : Set (Fin n))
      (fun j => (f (1, j) : Set (Fin n))) A' B'
      (hf.1 (0, 1)) (hf.1 (0, 2)) (fun j => hf.1 (1, j)) hA'conn hB'conn
      (hdisj_coe (0, 1) (0, 2) hne12) (fun j => hdisj_coe (0, 1) (1, j) (hneLR 1 j))
      (fun j => hdisj_coe (0, 2) (1, j) (hneLR 2 j))
      (fun i j hij => hdisj_coe (1, i) (1, j) (fun h => hij (congrArg Prod.snd h)))
      (Disjoint.union_left ((hdisj_coe (0, 0) (0, 1) hne01).mono_left hD1subS) hQ01)
      (Disjoint.union_left ((hdisj_coe (0, 0) (0, 2) hne02).mono_left hD1subS) hQ02)
      (fun j => Disjoint.union_left ((hdisj_coe (0, 0) (1, j) (hneLR 0 j)).mono_left hD1subS) (hQR j))
      ((hdisj_coe (0, 0) (0, 1) hne01).mono_left Set.sdiff_subset)
      ((hdisj_coe (0, 0) (0, 2) hne02).mono_left Set.sdiff_subset)
      (fun j => (hdisj_coe (0, 0) (1, j) (hneLR 0 j)).mono_left Set.sdiff_subset)
      hA'B'_disj
      (fun j => hf.2.2 1 j) (fun j => hf.2.2 2 j) hA'B'_adj
      hj0s hj0t hst
      (setAdj_mono Set.subset_union_right (Set.singleton_subset_iff.mpr hz01) hQadj)
      (setAdj_mono Set.subset_union_left Set.Subset.rfl hD1_hit_j0)
      (hB'hit s hj0s.symm) (hB'hit t hj0t.symm)
  · -- Case z ∈ f (0, 2): cross split with L1, L2 swapped
    exact prism_of_K33_cross_split (f (0, 2) : Set (Fin n)) (f (0, 1) : Set (Fin n))
      (fun j => (f (1, j) : Set (Fin n))) A' B'
      (hf.1 (0, 2)) (hf.1 (0, 1)) (fun j => hf.1 (1, j)) hA'conn hB'conn
      (hdisj_coe (0, 1) (0, 2) hne12).symm (fun j => hdisj_coe (0, 2) (1, j) (hneLR 2 j))
      (fun j => hdisj_coe (0, 1) (1, j) (hneLR 1 j))
      (fun i j hij => hdisj_coe (1, i) (1, j) (fun h => hij (congrArg Prod.snd h)))
      (Disjoint.union_left ((hdisj_coe (0, 0) (0, 2) hne02).mono_left hD1subS) hQ02)
      (Disjoint.union_left ((hdisj_coe (0, 0) (0, 1) hne01).mono_left hD1subS) hQ01)
      (fun j => Disjoint.union_left ((hdisj_coe (0, 0) (1, j) (hneLR 0 j)).mono_left hD1subS) (hQR j))
      ((hdisj_coe (0, 0) (0, 2) hne02).mono_left Set.sdiff_subset)
      ((hdisj_coe (0, 0) (0, 1) hne01).mono_left Set.sdiff_subset)
      (fun j => (hdisj_coe (0, 0) (1, j) (hneLR 0 j)).mono_left Set.sdiff_subset)
      hA'B'_disj
      (fun j => hf.2.2 2 j) (fun j => hf.2.2 1 j) hA'B'_adj
      hj0s hj0t hst
      (setAdj_mono Set.subset_union_right (Set.singleton_subset_iff.mpr hz02) hQadj)
      (setAdj_mono Set.subset_union_left Set.Subset.rfl hD1_hit_j0)
      (hB'hit s hj0s.symm) (hB'hit t hj0t.symm)
  · -- Case z ∈ f (1, j) for some j ≠ j0: balanced split
    simp only [Set.mem_iUnion] at hzU; obtain ⟨j, hjj0, hzj⟩ := hzU
    exact prism_of_K33_balanced_split (f (0, 1) : Set (Fin n)) (f (0, 2) : Set (Fin n))
      (fun r => (f (1, r) : Set (Fin n))) A' B'
      (hf.1 (0, 1)) (hf.1 (0, 2)) (fun r => hf.1 (1, r)) hA'conn hB'conn
      (hdisj_coe (0, 1) (0, 2) hne12) (fun r => hdisj_coe (0, 1) (1, r) (hneLR 1 r))
      (fun r => hdisj_coe (0, 2) (1, r) (hneLR 2 r))
      (fun i1 i2 hij => hdisj_coe (1, i1) (1, i2) (fun h => hij (congrArg Prod.snd h)))
      (Disjoint.union_left ((hdisj_coe (0, 0) (0, 1) hne01).mono_left hD1subS) hQ01)
      (Disjoint.union_left ((hdisj_coe (0, 0) (0, 2) hne02).mono_left hD1subS) hQ02)
      (fun r => Disjoint.union_left ((hdisj_coe (0, 0) (1, r) (hneLR 0 r)).mono_left hD1subS) (hQR r))
      ((hdisj_coe (0, 0) (0, 1) hne01).mono_left Set.sdiff_subset)
      ((hdisj_coe (0, 0) (0, 2) hne02).mono_left Set.sdiff_subset)
      (fun r => (hdisj_coe (0, 0) (1, r) (hneLR 0 r)).mono_left Set.sdiff_subset)
      hA'B'_disj
      (fun r => hf.2.2 1 r) (fun r => hf.2.2 2 r) hA'B'_adj
      ⟨j0, j, hjj0.symm,
        setAdj_mono Set.subset_union_left Set.Subset.rfl hD1_hit_j0,
        setAdj_mono Set.subset_union_right (Set.singleton_subset_iff.mpr hzj) hQadj⟩
      ⟨s, t, hst, hB'hit s hj0s.symm, hB'hit t hj0t.symm⟩
      (fun r => by
        by_cases hr : r = j0
        · exact Or.inl (hr ▸ setAdj_mono Set.subset_union_left Set.Subset.rfl hD1_hit_j0)
        · exact Or.inr (hB'hit r hr))

private lemma exists_K33_subgraph {n : ℕ} (G : SimpleGraph (Fin n))
    (h3 : IsThreeConnected G) (hnp : ¬ HasMinor G Prism) (hK33 : HasMinor G K33) :
    ∃ (a b : Fin 3 → Fin n), Function.Injective a ∧ Function.Injective b ∧
      (∀ i j, a i ≠ b j) ∧ (∀ i j, G.Adj (a i) (b j)) := by
  classical
  have hex : ∃ k : ℕ, ∃ f : Fin 2 × Fin 3 → Finset (Fin n), IsK33Minor G f ∧ k33Pot f = k := by
    obtain ⟨g, hconn, hdisj, hadj⟩ := hK33
    let idx : Fin 2 × Fin 3 → Fin 6 := fun p => ⟨p.1.val * 3 + p.2.val, by omega⟩
    have hidx_inj : Function.Injective idx := by
      rintro ⟨s1, i1⟩ ⟨s2, i2⟩ heq
      have hval : s1.val * 3 + i1.val = s2.val * 3 + i2.val := congrArg Fin.val heq
      exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
    let f : Fin 2 × Fin 3 → Finset (Fin n) := fun p => (g (idx p)).toFinset
    refine ⟨k33Pot f, f, ⟨?_, ?_, ?_⟩, rfl⟩
    · intro p; dsimp only [f]; rw [Set.coe_toFinset]; exact hconn (idx p)
    · intro p q hpq
      rw [Finset.disjoint_iff_ne]
      intro a ha b hb hab
      dsimp only [f] at ha hb
      rw [Set.mem_toFinset] at ha hb
      exact Set.disjoint_left.mp (hdisj _ _ (hidx_inj.ne hpq)) ha (hab ▸ hb)
    · intro i j
      have hk : K33.Adj (idx (0, i)) (idx (1, j)) := by
        simp only [K33, SimpleGraph.fromRel_adj, idx]
        refine ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Or.inl ⟨by omega, by omega⟩⟩
      simpa [f, SetAdj] using hadj _ _ hk
  obtain ⟨f_init, hf_init, hf_pot⟩ := Nat.find_spec hex
  have hmin_pot : ∀ f' : Fin 2 × Fin 3 → Finset (Fin n), IsK33Minor G f' → k33Pot f_init ≤ k33Pot f' := by
    intro f' hf'
    by_contra hlt
    exact Nat.find_min hex (hf_pot ▸ Nat.lt_of_not_ge hlt) ⟨f', hf', rfl⟩
  by_cases hall1 : ∀ p : Fin 2 × Fin 3, (f_init p).card = 1
  · choose u hu using fun p => Finset.card_eq_one.mp (hall1 p)
    have hu_inj : Function.Injective u := by
      intro p q heq
      by_contra hne
      exact Finset.disjoint_left.mp (hf_init.2.1 p q hne)
        (hu p ▸ Finset.mem_singleton_self _) (hu q ▸ heq ▸ Finset.mem_singleton_self _)
    refine ⟨fun i => u (0, i), fun j => u (1, j),
      fun i1 i2 h => congrArg Prod.snd (hu_inj h),
      fun j1 j2 h => congrArg Prod.snd (hu_inj h),
      fun i j h => by have := congrArg Prod.fst (hu_inj h); dsimp at this; exact absurd this (by decide),
      fun i j => ?_⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hf_init.2.2 i j
    rw [hu (0, i), Finset.coe_singleton, Set.mem_singleton_iff] at hx
    rw [hu (1, j), Finset.coe_singleton, Set.mem_singleton_iff] at hy
    dsimp only; rw [← hx, ← hy]; exact hxy
  · exfalso
    have hex2 : ∃ p : Fin 2 × Fin 3, 2 ≤ (f_init p).card := by
      by_contra h; apply hall1; intro p
      have hpos : 0 < (f_init p).card := Finset.card_pos.mpr (by simpa using (hf_init.1 p).1)
      have hle : ¬ (2 ≤ (f_init p).card) := fun h2 => h ⟨p, h2⟩
      omega
    let W2 := Finset.univ.filter (fun p : Fin 2 × Fin 3 => 2 ≤ (f_init p).card)
    have hW2ne : W2.Nonempty := by
      obtain ⟨p, hp⟩ := hex2; exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
    obtain ⟨p0, hp0W, hp0_min⟩ := Finset.exists_min_image W2 (fun p => (f_init p).card) hW2ne
    let e2 : Equiv.Perm (Fin 2) := Equiv.swap (0 : Fin 2) p0.1
    let e3 : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) p0.2
    let e : Equiv.Perm (Fin 2 × Fin 3) := Equiv.prodCongr e2 e3
    let f : Fin 2 × Fin 3 → Finset (Fin n) := fun p => f_init (e p)
    have hf : IsK33Minor G f := by
      refine ⟨fun p => hf_init.1 (e p), fun p q h => hf_init.2.1 _ _ (e.injective.ne h), fun i j => ?_⟩
      change SetAdj G (f_init (e2 0, e3 i) : Set (Fin n)) (f_init (e2 1, e3 j) : Set (Fin n))
      have hp1_cases : p0.1 = 0 ∨ p0.1 = 1 := by
        have := p0.1.isLt
        rcases Nat.lt_succ_iff_lt_or_eq.mp this with h | h
        · exact Or.inl (Fin.ext (by omega))
        · exact Or.inr (Fin.ext (by omega))
      rcases hp1_cases with hp1 | hp1
      · simp only [e2, hp1, Equiv.swap_self, Equiv.refl_apply]
        exact hf_init.2.2 (e3 i) (e3 j)
      · have h0 : e2 0 = 1 := by simp [e2, hp1]
        have h1 : e2 1 = 0 := by simp [e2, hp1]
        rw [h0, h1]
        exact setAdj_symm (hf_init.2.2 (e3 j) (e3 i))
    have hf_min : ∀ f' : Fin 2 × Fin 3 → Finset (Fin n), IsK33Minor G f' → k33Pot f ≤ k33Pot f' := by
      intro f' hf'
      have heq : k33Pot f = k33Pot f_init := by
        simp only [k33Pot, f]
        rw [Equiv.sum_comp e (fun p => (f_init p).card), Equiv.sum_comp e (fun p => (f_init p).card ^ 2)]
      exact heq ▸ hmin_pot f' hf'
    have hf0_ge2 : 2 ≤ (f (0, 0)).card := by
      have := (Finset.mem_filter.mp hp0W).2
      simpa [f, e, e2, e3] using this
    have hf0_le : ∀ p : Fin 2 × Fin 3, 2 ≤ (f p).card → (f (0, 0)).card ≤ (f p).card := by
      intro p hp
      have hmem : e p ∈ W2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
      simpa [f, e, e2, e3] using hp0_min (e p) hmem
    let S : Set (Fin n) := (f (0, 0) : Set (Fin n))
    obtain ⟨T, hTle, hT⟩ := exists_spanningTree_of_connSet (hf.1 (0, 0))
    let hits : Set S → Finset (Fin 3) := fun X =>
      Finset.univ.filter (fun j : Fin 3 => SetAdj G (Subtype.val '' X) (f (1, j) : Set (Fin n)))
    have hdisj_coe : ∀ p q : Fin 2 × Fin 3, p ≠ q → Disjoint (f p : Set (Fin n)) (f q : Set (Fin n)) :=
      fun p q h => Finset.disjoint_coe.mpr (hf.2.1 p q h)
    have hne01 : ((0 : Fin 2), (0 : Fin 3)) ≠ (0, 1) := by decide
    have hne02 : ((0 : Fin 2), (0 : Fin 3)) ≠ (0, 2) := by decide
    have hne12 : ((0 : Fin 2), (1 : Fin 3)) ≠ (0, 2) := by decide
    have hneLR : ∀ i j : Fin 3, ((0 : Fin 2), i) ≠ (1, j) := fun i j h => by
      have := congrArg Prod.fst h; dsimp at this; exact absurd this (by decide)
    have hhits_nonempty : ∀ {x y : S} (hxy : T.Adj x y),
        let A := {v : S | (T.deleteEdges {s(x, y)}).Reachable x v}
        1 ≤ (hits A).card := by
      intro x y hxy A
      by_contra h0
      have hA0 : hits A = ∅ := Finset.card_eq_zero.mp (by omega)
      obtain ⟨hxA, hyB, hAB_disj, hAB_u, _, hBconn⟩ := tree_edge_split hT hxy
      let B := {v : S | (T.deleteEdges {s(x, y)}).Reachable y v}
      let Bfin : Finset (Fin n) := (Subtype.val '' B).toFinset
      have hBcoe : (Bfin : Set (Fin n)) = Subtype.val '' B := Set.coe_toFinset _
      have hBsub : Bfin ⊆ f (0, 0) := by
        intro v hv; rw [Set.mem_toFinset] at hv; obtain ⟨s, _, rfl⟩ := hv; exact s.property
      have hx_not : x.val ∉ Bfin := by
        intro hx; rw [Set.mem_toFinset] at hx; obtain ⟨s, hsB, hse⟩ := hx
        have hsx : s = x := Subtype.ext hse; subst hsx
        exact Set.disjoint_left.mp hAB_disj hxA hsB
      have hBlt : Bfin.card < (f (0, 0)).card :=
        Finset.card_lt_card (Finset.ssubset_iff_of_subset hBsub |>.mpr ⟨x.val, x.property, hx_not⟩)
      let f' : Fin 2 × Fin 3 → Finset (Fin n) := fun p => if p = (0, 0) then Bfin else f p
      have hf' : IsK33Minor G f' := by
        refine ⟨?_, ?_, ?_⟩
        · intro p; by_cases hp : p = (0, 0)
          · subst hp; simp only [f', ↓reduceIte, hBcoe]; exact img_connSet_of_tree hTle hBconn
          · simp only [f', hp, ↓reduceIte]; exact hf.1 p
        · intro p q hne
          by_cases hp : p = (0, 0)
          · subst hp; simp only [f', ↓reduceIte, hne.symm]; exact (hf.2.1 (0, 0) q hne).mono_left hBsub
          · by_cases hq : q = (0, 0)
            · subst hq; simp only [f', hp, ↓reduceIte]; exact (hf.2.1 p (0, 0) hne).mono_right hBsub
            · simp only [f', hp, hq, ↓reduceIte]; exact hf.2.1 p q hne
        · intro i j
          have hqne : ((1 : Fin 2), j) ≠ (0, 0) := (hneLR 0 j).symm
          by_cases hi : i = 0
          · subst hi; simp only [f', ↓reduceIte, hqne]
            obtain ⟨a, ha, b, hb, hab⟩ := hf.2.2 0 j
            rcases (hAB_u.symm ▸ Set.mem_univ (⟨a, ha⟩ : S)) with haA | haB
            · exfalso
              have hj : j ∈ hits A := Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, a, ⟨⟨a, ha⟩, haA, rfl⟩, b, hb, hab⟩
              rw [hA0] at hj; exact Finset.notMem_empty j hj
            · exact ⟨a, hBcoe ▸ ⟨⟨a, ha⟩, haB, rfl⟩, b, hb, hab⟩
          · have hpne : ((0 : Fin 2), i) ≠ (0, 0) := fun h => hi (congrArg Prod.snd h)
            simp only [f', hpne, hqne, ↓reduceIte]; exact hf.2.2 i j
      have hsum_lt : ∑ p : Fin 2 × Fin 3, (f' p).card < ∑ p : Fin 2 × Fin 3, (f p).card := by
        have := sum_update_one (fun p => (f p).card) (0, 0) Bfin.card
        have heq : (∑ p, (f' p).card) = ∑ p, if p = (0, 0) then Bfin.card else (f p).card := by
          refine Finset.sum_congr rfl fun p _ => ?_; dsimp [f']; split_ifs <;> rfl
        omega
      exact absurd (hf_min f' hf') (not_le.mpr (minorPot_lt_of_sum_lt f f' hf.2.1 hf'.2.1 hsum_lt))
    have hedge_dich : ∀ {x y : S} (hxy : T.Adj x y),
        let A := {v : S | (T.deleteEdges {s(x, y)}).Reachable x v}
        let B := {v : S | (T.deleteEdges {s(x, y)}).Reachable y v}
        ((hits A).card = 1 ∨ (hits B).card = 1) ∧ ¬ ((hits A).card = 1 ∧ (hits B).card = 1) := by
      intro x y hxy A B
      obtain ⟨hxA, hyB, hAB_disj, hAB_u, hAconn, hBconn⟩ := tree_edge_split hT hxy
      have hcov : ∀ j : Fin 3, SetAdj G (Subtype.val '' A) (f (1, j) : Set (Fin n)) ∨
          SetAdj G (Subtype.val '' B) (f (1, j) : Set (Fin n)) := by
        intro j
        obtain ⟨a, ha, b, hb, hab⟩ := hf.2.2 0 j
        rcases (hAB_u.symm ▸ Set.mem_univ (⟨a, ha⟩ : S)) with haA | haB
        · exact Or.inl ⟨a, ⟨⟨a, ha⟩, haA, rfl⟩, b, hb, hab⟩
        · exact Or.inr ⟨a, ⟨⟨a, ha⟩, haB, rfl⟩, b, hb, hab⟩
      have hsum_ge : 3 ≤ (hits A).card + (hits B).card := by
        have hu : hits A ∪ hits B = Finset.univ := by
          ext j; simp only [hits, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact hcov j
        have := Finset.card_union_le (hits A) (hits B)
        rw [hu, Finset.card_univ, Fintype.card_fin] at this
        exact this
      have hA1 : 1 ≤ (hits A).card := hhits_nonempty hxy
      have hB1 : 1 ≤ (hits B).card := by
        have hB' : B = {v : S | (T.deleteEdges {s(y, x)}).Reachable y v} := by
          ext z; show (T.deleteEdges {s(x, y)}).Reachable y z ↔ _; rw [Sym2.eq_swap]; rfl
        rw [hB']; exact hhits_nonempty hxy.symm
      have hnot22 : ¬ (2 ≤ (hits A).card ∧ 2 ≤ (hits B).card) := by
        rintro ⟨hA2, hB2⟩
        obtain ⟨i1, hi1, i2, hi2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < (hits A).card)
        obtain ⟨j1, hj1, j2, hj2, hj12⟩ := Finset.one_lt_card.mp (by omega : 1 < (hits B).card)
        have hAsub : Subtype.val '' A ⊆ S := fun v ⟨s, _, hs⟩ => hs ▸ s.property
        have hBsub : Subtype.val '' B ⊆ S := fun v ⟨s, _, hs⟩ => hs ▸ s.property
        exact hnp (prism_of_K33_balanced_split (f (0, 1) : Set (Fin n)) (f (0, 2) : Set (Fin n))
          (fun j => (f (1, j) : Set (Fin n))) (Subtype.val '' A) (Subtype.val '' B)
          (hf.1 (0, 1)) (hf.1 (0, 2)) (fun j => hf.1 (1, j))
          (img_connSet_of_tree hTle hAconn) (img_connSet_of_tree hTle hBconn)
          (hdisj_coe (0, 1) (0, 2) hne12)
          (fun j => hdisj_coe (0, 1) (1, j) (hneLR 1 j))
          (fun j => hdisj_coe (0, 2) (1, j) (hneLR 2 j))
          (fun i j hij => hdisj_coe (1, i) (1, j) (fun h => hij (congrArg Prod.snd h)))
          ((hdisj_coe (0, 0) (0, 1) hne01).mono_left hAsub)
          ((hdisj_coe (0, 0) (0, 2) hne02).mono_left hAsub)
          (fun j => (hdisj_coe (0, 0) (1, j) (hneLR 0 j)).mono_left hAsub)
          ((hdisj_coe (0, 0) (0, 1) hne01).mono_left hBsub)
          ((hdisj_coe (0, 0) (0, 2) hne02).mono_left hBsub)
          (fun j => (hdisj_coe (0, 0) (1, j) (hneLR 0 j)).mono_left hBsub)
          (Set.disjoint_image_of_injective Subtype.val_injective hAB_disj)
          (fun j => hf.2.2 1 j) (fun j => hf.2.2 2 j)
          ⟨x.val, ⟨x, hxA, rfl⟩, y.val, ⟨y, hyB, rfl⟩, hTle hxy⟩
          ⟨i1, i2, h12, (Finset.mem_filter.mp hi1).2, (Finset.mem_filter.mp hi2).2⟩
          ⟨j1, j2, hj12, (Finset.mem_filter.mp hj1).2, (Finset.mem_filter.mp hj2).2⟩
          hcov)
      exact ⟨by omega, by omega⟩
    let dir : S → S → Prop := fun x y => (hits {v : S | (T.deleteEdges {s(x, y)}).Reachable x v}).card = 1
    have hdir : ∀ u v, T.Adj u v → (dir u v ∨ dir v u) ∧ ¬ (dir u v ∧ dir v u) := by
      intro u v huv
      have hd := hedge_dich huv
      have hswap : {v_1 : S | (T.deleteEdges {s(v, u)}).Reachable v v_1} =
          {v_1 : S | (T.deleteEdges {s(u, v)}).Reachable v v_1} := by
        ext z; show (T.deleteEdges {s(v, u)}).Reachable v z ↔ _; rw [Sym2.eq_swap]; rfl
      dsimp only [dir]; rw [hswap]; exact hd
    obtain ⟨c, hc_sink⟩ := tree_sink_of_orient hT dir hdir
    have hex_ne : ∃ v0 : S, v0 ≠ c := by
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (f (0, 0)).card)
      by_cases hac : (⟨a, ha⟩ : S) = c
      · exact ⟨⟨b, hb⟩, fun h => hab (by have := congrArg Subtype.val (hac.trans h.symm); exact this)⟩
      · exact ⟨⟨a, ha⟩, hac⟩
    obtain ⟨v0, hv0c⟩ := hex_ne
    obtain ⟨y0, hcy0, _⟩ := tree_mem_some_comp hT hv0c
    let comp : S → Set S := fun y => {v : S | (T.deleteEdges {s(c, y)}).Reachable y v}
    have hcomp_card1 : ∀ y : S, T.Adj c y → (hits (comp y)).card = 1 := by
      intro y hcy
      have h := hc_sink y hcy
      have hswap : comp y = {v : S | (T.deleteEdges {s(y, c)}).Reachable y v} := by
        ext z; show (T.deleteEdges {s(c, y)}).Reachable y z ↔ _; rw [Sym2.eq_swap]; rfl
      rw [hswap]; exact h
    obtain ⟨j0, hj0_eq⟩ := Finset.card_eq_one.mp (hcomp_card1 y0 hcy0)
    by_cases hj0_ge2 : 2 ≤ (f (1, j0)).card
    · -- Subcase 2a: Transfer comp y0 from f (0, 0) into f (1, j0)
      obtain ⟨hcA, hy0D, hAD_disj, hAD_u, hAconn, hDconn⟩ := tree_edge_split hT hcy0
      let D0 : Finset (Fin n) := (Subtype.val '' comp y0).toFinset
      have hD0coe : (D0 : Set (Fin n)) = Subtype.val '' comp y0 := Set.coe_toFinset _
      have hD0sub : D0 ⊆ f (0, 0) := by
        intro v hv; rw [Set.mem_toFinset] at hv; obtain ⟨s, _, rfl⟩ := hv; exact s.property
      have hD0_ge1 : 1 ≤ D0.card := Finset.card_pos.mpr ⟨y0.val, by rw [Set.mem_toFinset]; exact ⟨y0, hy0D, rfl⟩⟩
      have hc_notD0 : c.val ∉ D0 := by
        intro hc; rw [Set.mem_toFinset] at hc; obtain ⟨s, hsD, hse⟩ := hc
        have hsc : s = c := Subtype.ext hse; subst hsc
        exact Set.disjoint_left.mp hAD_disj hcA hsD
      have hD0_lt : D0.card < (f (0, 0)).card :=
        Finset.card_lt_card (Finset.ssubset_iff_of_subset hD0sub |>.mpr ⟨c.val, c.property, hc_notD0⟩)
      have hA_eq : Subtype.val '' {v : S | (T.deleteEdges {s(c, y0)}).Reachable c v} =
          ((f (0, 0) \ D0 : Finset (Fin n)) : Set (Fin n)) := by
        rw [Finset.coe_sdiff, hD0coe]
        ext v; simp only [Set.mem_image, Set.mem_sdiff, Finset.mem_coe]
        constructor
        · rintro ⟨s, hsA, rfl⟩
          refine ⟨s.property, ?_⟩
          rintro ⟨t, htD, hte⟩
          have hts : t = s := Subtype.ext hte; subst hts
          exact Set.disjoint_left.mp hAD_disj hsA htD
        · rintro ⟨hv, hnot⟩
          rcases (hAD_u.symm ▸ Set.mem_univ (⟨v, hv⟩ : S)) with hA | hD
          · exact ⟨⟨v, hv⟩, hA, rfl⟩
          · exact absurd ⟨⟨v, hv⟩, hD, rfl⟩ hnot
      have hD0_hit : SetAdj G (Subtype.val '' comp y0) (f (1, j0) : Set (Fin n)) := by
        have hm : j0 ∈ hits (comp y0) := by rw [hj0_eq]; exact Finset.mem_singleton_self j0
        exact (Finset.mem_filter.mp hm).2
      have hdisj_j0 : Disjoint (f (1, j0)) D0 := (hf.2.1 (1, j0) (0, 0) (hneLR 0 j0).symm).mono_right hD0sub
      let f' : Fin 2 × Fin 3 → Finset (Fin n) := fun p =>
        if p = (0, 0) then f (0, 0) \ D0 else if p = (1, j0) then f (1, j0) ∪ D0 else f p
      have hf' : IsK33Minor G f' := by
        refine ⟨?_, ?_, ?_⟩
        · intro p
          by_cases hp0 : p = (0, 0)
          · subst hp0; simp only [f', ↓reduceIte, ← hA_eq]; exact img_connSet_of_tree hTle hAconn
          · by_cases hp1 : p = (1, j0)
            · subst hp1; simp only [f', (hneLR 0 j0).symm, ↓reduceIte, Finset.coe_union, hD0coe]
              exact connSet_union_of_setAdj (hf.1 (1, j0)) (img_connSet_of_tree hTle hDconn) (setAdj_symm hD0_hit)
            · simp only [f', hp0, hp1, ↓reduceIte]; exact hf.1 p
        · intro p q hne
          by_cases hp0 : p = (0, 0)
          · subst hp0; simp only [f', ↓reduceIte, hne.symm]
            by_cases hq1 : q = (1, j0)
            · subst hq1; simp only [↓reduceIte]
              exact Finset.disjoint_union_right.mpr
                ⟨(hf.2.1 (0, 0) (1, j0) hne).mono_left Finset.sdiff_subset, Finset.sdiff_disjoint⟩
            · simp only [hq1, ↓reduceIte]; exact (hf.2.1 (0, 0) q hne).mono_left Finset.sdiff_subset
          · by_cases hq0 : q = (0, 0)
            · subst hq0; simp only [f', hp0, ↓reduceIte]
              by_cases hp1 : p = (1, j0)
              · subst hp1; simp only [↓reduceIte]
                exact Finset.disjoint_union_left.mpr
                  ⟨(hf.2.1 (1, j0) (0, 0) hne).mono_right Finset.sdiff_subset, Finset.disjoint_sdiff⟩
              · simp only [hp1, ↓reduceIte]; exact (hf.2.1 p (0, 0) hne).mono_right Finset.sdiff_subset
            · by_cases hp1 : p = (1, j0)
              · subst hp1; simp only [f', hp0, hq0, hne.symm, ↓reduceIte]
                exact Finset.disjoint_union_left.mpr
                  ⟨hf.2.1 (1, j0) q hne, (hf.2.1 (0, 0) q (Ne.symm hq0)).mono_left hD0sub⟩
              · by_cases hq1 : q = (1, j0)
                · subst hq1; simp only [f', hp0, hq0, hp1, ↓reduceIte]
                  exact Finset.disjoint_union_right.mpr
                    ⟨hf.2.1 p (1, j0) hne, (hf.2.1 p (0, 0) hp0).mono_right hD0sub⟩
                · simp only [f', hp0, hq0, hp1, hq1, ↓reduceIte]; exact hf.2.1 p q hne
        · intro i j
          by_cases hi : i = 0
          · subst hi
            by_cases hj : j = j0
            · subst hj; simp only [f', (hneLR 0 j).symm, ↓reduceIte]
              exact ⟨c.val, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨c.property, hc_notD0⟩),
                y0.val, Finset.mem_coe.mpr (Finset.mem_union_right _ (by rw [Set.mem_toFinset]; exact ⟨y0, hy0D, rfl⟩)),
                hTle hcy0⟩
            · have hqne : ((1 : Fin 2), j) ≠ (1, j0) := fun h => hj (congrArg Prod.snd h)
              simp only [f', (hneLR 0 j).symm, hqne, ↓reduceIte]
              obtain ⟨a, ha, b, hb, hab⟩ := hf.2.2 0 j
              refine ⟨a, ?_, b, hb, hab⟩
              rw [Finset.coe_sdiff, Set.mem_sdiff]
              refine ⟨ha, fun haD => ?_⟩
              rw [hD0coe] at haD
              have hjm : j ∈ hits (comp y0) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, haD, b, hb, hab⟩
              rw [hj0_eq, Finset.mem_singleton] at hjm; exact hj hjm
          · have hpne0 : ((0 : Fin 2), i) ≠ (0, 0) := fun h => hi (congrArg Prod.snd h)
            by_cases hj : j = j0
            · subst hj; simp only [f', hpne0, hneLR i j, (hneLR 0 j).symm, ↓reduceIte, Finset.coe_union]
              exact setAdj_mono Set.Subset.rfl Set.subset_union_left (hf.2.2 i j)
            · have hqne : ((1 : Fin 2), j) ≠ (1, j0) := fun h => hj (congrArg Prod.snd h)
              simp only [f', hpne0, hneLR i j0, (hneLR 0 j).symm, hqne, ↓reduceIte]
              exact hf.2.2 i j
      have hcard_sdiff : (f (0, 0) \ D0).card = (f (0, 0)).card - D0.card := Finset.card_sdiff_of_subset hD0sub
      have hcard_union : (f (1, j0) ∪ D0).card = (f (1, j0)).card + D0.card := Finset.card_union_of_disjoint hdisj_j0
      obtain ⟨hsum_tr, hsq_tr⟩ := sq_increase_transfer hD0_ge1 hD0_lt (hf0_le (1, j0) hj0_ge2)
      have hsum_eq : ∑ p, (f' p).card = ∑ p, (f p).card := by
        have h := sum_update_two (fun p => (f p).card) (hneLR 0 j0) (f (0, 0) \ D0).card (f (1, j0) ∪ D0).card
        have heq : ∑ p, (f' p).card =
            ∑ p, if p = (0, 0) then (f (0, 0) \ D0).card else if p = (1, j0) then (f (1, j0) ∪ D0).card else (f p).card := by
          refine Finset.sum_congr rfl fun p _ => ?_; dsimp [f']; split_ifs <;> rfl
        omega
      have hsq_gt : ∑ p, (f p).card ^ 2 < ∑ p, (f' p).card ^ 2 := by
        have h := sum_update_two (fun p => (f p).card ^ 2) (hneLR 0 j0)
          ((f (0, 0) \ D0).card ^ 2) ((f (1, j0) ∪ D0).card ^ 2)
        have heq : ∑ p, (f' p).card ^ 2 =
            ∑ p, if p = (0, 0) then (f (0, 0) \ D0).card ^ 2 else if p = (1, j0) then (f (1, j0) ∪ D0).card ^ 2 else (f p).card ^ 2 := by
          refine Finset.sum_congr rfl fun p _ => ?_; dsimp [f']; split_ifs <;> rfl
        rw [← hcard_sdiff, ← hcard_union] at hsq_tr
        omega
      exact absurd (hf_min f' hf') (not_le.mpr (minorPot_lt_of_sq_gt f f' hf.2.1 hf'.2.1 hsum_eq hsq_gt))
    · -- Subcase 2b: (f (1, j0)).card = 1
      have hj0_card1 : (f (1, j0)).card = 1 := by
        have hpos : 0 < (f (1, j0)).card := Finset.card_pos.mpr (by simpa using (hf.1 (1, j0)).1)
        omega
      obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hj0_card1
      have hcc1 : ∀ y : (f (0, 0) : Set (Fin n)), T.Adj c y →
          ∃ j : Fin 3,
            SetAdj G (Subtype.val '' {v | (T.deleteEdges {s(c, y)}).Reachable y v}) (f (1, j) : Set (Fin n)) ∧
            ∀ k : Fin 3, k ≠ j →
              ¬ SetAdj G (Subtype.val '' {v | (T.deleteEdges {s(c, y)}).Reachable y v}) (f (1, k) : Set (Fin n)) := by
        intro y hcy
        obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (hcomp_card1 y hcy)
        refine ⟨j, ?_, ?_⟩
        · have hm : j ∈ hits (comp y) := by rw [hj]; exact Finset.mem_singleton_self j
          exact (Finset.mem_filter.mp hm).2
        · intro k hkj hadj
          have hk : k ∈ hits (comp y) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
          rw [hj, Finset.mem_singleton] at hk; exact hkj hk
      have hj0_hit : SetAdj G (Subtype.val '' {v | (T.deleteEdges {s(c, y0)}).Reachable y0 v}) (f (1, j0) : Set (Fin n)) := by
        have hm : j0 ∈ hits (comp y0) := by rw [hj0_eq]; exact Finset.mem_singleton_self j0
        exact (Finset.mem_filter.mp hm).2
      have hj0_only : ∀ k : Fin 3, k ≠ j0 →
          ¬ SetAdj G (Subtype.val '' {v | (T.deleteEdges {s(c, y0)}).Reachable y0 v}) (f (1, k) : Set (Fin n)) := by
        intro k hkj hadj
        have hk : k ∈ hits (comp y0) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
        rw [hj0_eq, Finset.mem_singleton] at hk; exact hkj hk
      exact hnp (k33_minor_escape_prism h3 f hf hTle hT c y0 hcy0 hcc1 j0 hj0_hit hj0_only u hu_eq)

/- Part 3: Actual K3,3 subgraph extends to a spanning K_{3, n-3} subgraph. -/
private lemma k33_ext_comp_adj_all_left {n : ℕ} {G : SimpleGraph (Fin n)}
    (h3 : IsThreeConnected G) (hnp : ¬ HasMinor G Prism)
    (a b : Fin 3 → Fin n) (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hab_disj : ∀ i j, a i ≠ b j) (hab_adj : ∀ i j, G.Adj (a i) (b j))
    {x0 : Fin n} (hx0 : x0 ∉ Finset.univ.image a ∪ Finset.univ.image b)
    (hC_left : ∀ i : Fin 3, SetAdj G
      {v : Fin n | ∃ hv : v ∉ ((Finset.univ.image a ∪ Finset.univ.image b : Finset (Fin n)) : Set (Fin n)),
        (G.induce ((Finset.univ.image a ∪ Finset.univ.image b : Finset (Fin n)) : Set (Fin n))ᶜ).Reachable ⟨x0, hx0⟩ ⟨v, hv⟩}
      {a i})
    (hC_noRight : ∀ j : Fin 3, ¬ SetAdj G
      {v : Fin n | ∃ hv : v ∉ ((Finset.univ.image a ∪ Finset.univ.image b : Finset (Fin n)) : Set (Fin n)),
        (G.induce ((Finset.univ.image a ∪ Finset.univ.image b : Finset (Fin n)) : Set (Fin n))ᶜ).Reachable ⟨x0, hx0⟩ ⟨v, hv⟩}
      {b j}) :
    ∀ i : Fin 3, G.Adj x0 (a i) := by
  classical
  let U : Finset (Fin n) := Finset.univ.image a ∪ Finset.univ.image b
  have hUcard : 3 ≤ U.card := by
    have hsub : Finset.univ.image a ⊆ U := Finset.subset_union_left
    have hca : (Finset.univ.image a).card = 3 := by rw [Finset.card_image_of_injective _ ha_inj]; simp
    have := Finset.card_le_card hsub; omega
  obtain ⟨hx0C, hCU, hCconn, _⟩ := comp_three_neighbors h3 U hUcard hx0
  let C : Set (Fin n) := {v : Fin n | ∃ hv : v ∉ (U : Set (Fin n)),
    (G.induce (U : Set (Fin n))ᶜ).Reachable ⟨x0, hx0⟩ ⟨v, hv⟩}
  have hexS : ∃ k : ℕ, ∃ S : Finset (Fin n),
      (S : Set (Fin n)) ⊆ C ∧ ConnSet G (S : Set (Fin n)) ∧
      (∀ i : Fin 3, SetAdj G (S : Set (Fin n)) {a i}) ∧ S.card = k := by
    refine ⟨C.toFinset.card, C.toFinset, by rw [Set.coe_toFinset], by rw [Set.coe_toFinset]; exact hCconn,
      fun i => by rw [Set.coe_toFinset]; exact hC_left i, rfl⟩
  obtain ⟨S, hSC, hSconn, hShit, hScard⟩ := Nat.find_spec hexS
  have hS_not_ge2 : ¬ (2 ≤ S.card) := by
    intro hS2
    let f : Fin 2 × Fin 3 → Finset (Fin n) := fun p =>
      if p.1 = 0 then
        if p.2 = 0 then S else if p.2 = 1 then {b 0} else {b 1}
      else {a p.2}
    have hSdisjU : Disjoint (S : Set (Fin n)) (U : Set (Fin n)) := hCU.mono_left hSC
    have hSdisj_a : ∀ j : Fin 3, Disjoint S {a j} := fun j =>
      Finset.disjoint_singleton_right.mpr fun hm =>
        Set.disjoint_left.mp hSdisjU (Finset.mem_coe.mpr hm)
          (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ j))))
    have hSdisj_b : ∀ j : Fin 3, Disjoint S {b j} := fun j =>
      Finset.disjoint_singleton_right.mpr fun hm =>
        Set.disjoint_left.mp hSdisjU (Finset.mem_coe.mpr hm)
          (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_univ j))))
    have hf : IsK33Minor G f := by
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨s, i⟩
        fin_cases s <;> fin_cases i
        · simpa [f] using hSconn
        · simpa [f] using connSet_singleton G (b 0)
        · simpa [f] using connSet_singleton G (b 1)
        · simpa [f] using connSet_singleton G (a 0)
        · simpa [f] using connSet_singleton G (a 1)
        · simpa [f] using connSet_singleton G (a 2)
      · rintro ⟨s1, i1⟩ ⟨s2, i2⟩ hne
        fin_cases s1 <;> fin_cases s2 <;> fin_cases i1 <;> fin_cases i2
        all_goals first
          | exact absurd rfl hne
          | (simp only [f, Fin.isValue]; first
              | exact hSdisj_b _ | exact (hSdisj_b _).symm
              | exact hSdisj_a _ | exact (hSdisj_a _).symm
              | exact Finset.disjoint_singleton.mpr (hb_inj.ne (by decide))
              | exact Finset.disjoint_singleton.mpr (ha_inj.ne (by decide))
              | exact Finset.disjoint_singleton.mpr (hab_disj _ _)
              | exact Finset.disjoint_singleton.mpr (hab_disj _ _).symm)
      · intro i j
        fin_cases i
        · simpa [f] using hShit j
        · exact ⟨b 0, by simp [f], a j, by simp [f], (hab_adj j 0).symm⟩
        · exact ⟨b 1, by simp [f], a j, by simp [f], (hab_adj j 1).symm⟩
    have hf00 : f (0, 0) = S := by simp [f]
    have hf1 : ∀ j : Fin 3, f (1, j) = {a j} := fun j => by simp [f]
    obtain ⟨T, hTle, hT⟩ := exists_spanningTree_of_connSet (hf.1 (0, 0))
    let S0 : Set (Fin n) := (f (0, 0) : Set (Fin n))
    let hits : Set S0 → Finset (Fin 3) := fun X =>
      Finset.univ.filter (fun j : Fin 3 => SetAdj G (Subtype.val '' X) (f (1, j) : Set (Fin n)))
    have hhits_ne : ∀ {x y : S0} (hxy : T.Adj x y),
        1 ≤ (hits {v : S0 | (T.deleteEdges {s(x, y)}).Reachable x v}).card := by
      intro x y hxy
      by_contra h0
      have hA0 : hits {v : S0 | (T.deleteEdges {s(x, y)}).Reachable x v} = ∅ :=
        Finset.card_eq_zero.mp (by omega)
      obtain ⟨hxA, _, hAB_disj, hAB_u, _, hBconn⟩ := tree_edge_split hT hxy
      let B := {v : S0 | (T.deleteEdges {s(x, y)}).Reachable y v}
      let Bfin : Finset (Fin n) := (Subtype.val '' B).toFinset
      have hBcoe : (Bfin : Set (Fin n)) = Subtype.val '' B := Set.coe_toFinset _
      have hBsub : Bfin ⊆ S := by
        intro v hv; rw [Set.mem_toFinset] at hv; obtain ⟨s, _, rfl⟩ := hv; exact hf00 ▸ s.property
      have hx_not : x.val ∉ Bfin := by
        intro hx; rw [Set.mem_toFinset] at hx; obtain ⟨s, hsB, hse⟩ := hx
        have hsx : s = x := Subtype.ext hse; subst hsx
        exact Set.disjoint_left.mp hAB_disj hxA hsB
      have hBlt : Bfin.card < Nat.find hexS :=
        hScard ▸ Finset.card_lt_card (Finset.ssubset_iff_of_subset hBsub |>.mpr ⟨x.val, hf00 ▸ x.property, hx_not⟩)
      have hBhit : ∀ j : Fin 3, SetAdj G (Bfin : Set (Fin n)) {a j} := by
        intro j
        obtain ⟨v, hv, w, hw, hvw⟩ := hf.2.2 0 j
        rcases (hAB_u.symm ▸ Set.mem_univ (⟨v, hv⟩ : S0)) with hvA | hvB
        · exfalso
          have hj : j ∈ hits {v : S0 | (T.deleteEdges {s(x, y)}).Reachable x v} :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, ⟨⟨v, hv⟩, hvA, rfl⟩, w, hw, hvw⟩
          rw [hA0] at hj; exact Finset.notMem_empty j hj
        · exact ⟨v, hBcoe ▸ ⟨⟨v, hv⟩, hvB, rfl⟩, w, by simpa [hf1] using hw, hvw⟩
      exact Nat.find_min hexS hBlt
        ⟨Bfin, (Finset.coe_subset.mpr hBsub).trans hSC, hBcoe ▸ img_connSet_of_tree hTle hBconn, hBhit, rfl⟩
    have hedge_dich : ∀ {x y : S0} (hxy : T.Adj x y),
        let A := {v : S0 | (T.deleteEdges {s(x, y)}).Reachable x v}
        let B := {v : S0 | (T.deleteEdges {s(x, y)}).Reachable y v}
        ((hits A).card = 1 ∨ (hits B).card = 1) ∧ ¬ ((hits A).card = 1 ∧ (hits B).card = 1) := by
      intro x y hxy A B
      obtain ⟨hxA, hyB, hAB_disj, hAB_u, hAconn, hBconn⟩ := tree_edge_split hT hxy
      have hcov : ∀ j : Fin 3, SetAdj G (Subtype.val '' A) (f (1, j) : Set (Fin n)) ∨
          SetAdj G (Subtype.val '' B) (f (1, j) : Set (Fin n)) := by
        intro j
        obtain ⟨v, hv, w, hw, hvw⟩ := hf.2.2 0 j
        rcases (hAB_u.symm ▸ Set.mem_univ (⟨v, hv⟩ : S0)) with hvA | hvB
        · exact Or.inl ⟨v, ⟨⟨v, hv⟩, hvA, rfl⟩, w, hw, hvw⟩
        · exact Or.inr ⟨v, ⟨⟨v, hv⟩, hvB, rfl⟩, w, hw, hvw⟩
      have hsum_ge : 3 ≤ (hits A).card + (hits B).card := by
        have hu : hits A ∪ hits B = Finset.univ := by
          ext j; simp only [hits, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact hcov j
        have := Finset.card_union_le (hits A) (hits B)
        rw [hu, Finset.card_univ, Fintype.card_fin] at this; exact this
      have hA1 : 1 ≤ (hits A).card := hhits_ne hxy
      have hB1 : 1 ≤ (hits B).card := by
        have hB' : B = {v : S0 | (T.deleteEdges {s(y, x)}).Reachable y v} := by
          ext z; show (T.deleteEdges {s(x, y)}).Reachable y z ↔ _; rw [Sym2.eq_swap]; rfl
        rw [hB']; exact hhits_ne hxy.symm
      have hnot22 : ¬ (2 ≤ (hits A).card ∧ 2 ≤ (hits B).card) := by
        rintro ⟨hA2, hB2⟩
        obtain ⟨i1, hi1, i2, hi2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < (hits A).card)
        obtain ⟨j1, hj1, j2, hj2, hj12⟩ := Finset.one_lt_card.mp (by omega : 1 < (hits B).card)
        have hdisj_coe : ∀ p q : Fin 2 × Fin 3, p ≠ q → Disjoint (f p : Set (Fin n)) (f q : Set (Fin n)) :=
          fun p q h => Finset.disjoint_coe.mpr (hf.2.1 p q h)
        have hAsub : Subtype.val '' A ⊆ S0 := fun v ⟨s, _, hs⟩ => hs ▸ s.property
        have hBsub : Subtype.val '' B ⊆ S0 := fun v ⟨s, _, hs⟩ => hs ▸ s.property
        have hne01 : ((0 : Fin 2), (0 : Fin 3)) ≠ (0, 1) := by decide
        have hne02 : ((0 : Fin 2), (0 : Fin 3)) ≠ (0, 2) := by decide
        have hne12 : ((0 : Fin 2), (1 : Fin 3)) ≠ (0, 2) := by decide
        have hneLR : ∀ i j : Fin 3, ((0 : Fin 2), i) ≠ (1, j) := fun i j h => by
          have := congrArg Prod.fst h; dsimp at this; exact absurd this (by decide)
        exact hnp (prism_of_K33_balanced_split (f (0, 1) : Set (Fin n)) (f (0, 2) : Set (Fin n))
          (fun j => (f (1, j) : Set (Fin n))) (Subtype.val '' A) (Subtype.val '' B)
          (hf.1 (0, 1)) (hf.1 (0, 2)) (fun j => hf.1 (1, j))
          (img_connSet_of_tree hTle hAconn) (img_connSet_of_tree hTle hBconn)
          (hdisj_coe (0, 1) (0, 2) hne12)
          (fun j => hdisj_coe (0, 1) (1, j) (hneLR 1 j))
          (fun j => hdisj_coe (0, 2) (1, j) (hneLR 2 j))
          (fun i j hij => hdisj_coe (1, i) (1, j) (fun h => hij (congrArg Prod.snd h)))
          ((hdisj_coe (0, 0) (0, 1) hne01).mono_left hAsub)
          ((hdisj_coe (0, 0) (0, 2) hne02).mono_left hAsub)
          (fun j => (hdisj_coe (0, 0) (1, j) (hneLR 0 j)).mono_left hAsub)
          ((hdisj_coe (0, 0) (0, 1) hne01).mono_left hBsub)
          ((hdisj_coe (0, 0) (0, 2) hne02).mono_left hBsub)
          (fun j => (hdisj_coe (0, 0) (1, j) (hneLR 0 j)).mono_left hBsub)
          (Set.disjoint_image_of_injective Subtype.val_injective hAB_disj)
          (fun j => hf.2.2 1 j) (fun j => hf.2.2 2 j)
          ⟨x.val, ⟨x, hxA, rfl⟩, y.val, ⟨y, hyB, rfl⟩, hTle hxy⟩
          ⟨i1, i2, h12, (Finset.mem_filter.mp hi1).2, (Finset.mem_filter.mp hi2).2⟩
          ⟨j1, j2, hj12, (Finset.mem_filter.mp hj1).2, (Finset.mem_filter.mp hj2).2⟩
          hcov)
      exact ⟨by omega, by omega⟩
    let dir : S0 → S0 → Prop := fun x y => (hits {v : S0 | (T.deleteEdges {s(x, y)}).Reachable x v}).card = 1
    have hdir : ∀ u v, T.Adj u v → (dir u v ∨ dir v u) ∧ ¬ (dir u v ∧ dir v u) := by
      intro u v huv
      have hd := hedge_dich huv
      have hswap : {v_1 : S0 | (T.deleteEdges {s(v, u)}).Reachable v v_1} =
          {v_1 : S0 | (T.deleteEdges {s(u, v)}).Reachable v v_1} := by
        ext z; show (T.deleteEdges {s(v, u)}).Reachable v z ↔ _; rw [Sym2.eq_swap]; rfl
      dsimp only [dir]; rw [hswap]; exact hd
    obtain ⟨c, hc_sink⟩ := tree_sink_of_orient hT dir hdir
    have hex_ne : ∃ v0 : S0, v0 ≠ c := by
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by rw [hf00]; omega : 1 < (f (0, 0)).card)
      by_cases hpc : (⟨p, hp⟩ : S0) = c
      · exact ⟨⟨q, hq⟩, fun h => hpq (congrArg Subtype.val (hpc.trans h.symm))⟩
      · exact ⟨⟨p, hp⟩, hpc⟩
    obtain ⟨v0, hv0c⟩ := hex_ne
    obtain ⟨y0, hcy0, _⟩ := tree_mem_some_comp hT hv0c
    have hcomp_card1 : ∀ y : S0, T.Adj c y →
        (hits {v : S0 | (T.deleteEdges {s(c, y)}).Reachable y v}).card = 1 := by
      intro y hcy
      have h := hc_sink y hcy
      have hswap : {v : S0 | (T.deleteEdges {s(c, y)}).Reachable y v} =
          {v : S0 | (T.deleteEdges {s(y, c)}).Reachable y v} := by
        ext z; show (T.deleteEdges {s(c, y)}).Reachable y z ↔ _; rw [Sym2.eq_swap]; rfl
      rw [hswap]; exact h
    obtain ⟨j0, hj0_eq⟩ := Finset.card_eq_one.mp (hcomp_card1 y0 hcy0)
    have hcc1 : ∀ y : (f (0, 0) : Set (Fin n)), T.Adj c y →
        ∃ j : Fin 3,
          SetAdj G (Subtype.val '' {v | (T.deleteEdges {s(c, y)}).Reachable y v}) (f (1, j) : Set (Fin n)) ∧
          ∀ k : Fin 3, k ≠ j →
            ¬ SetAdj G (Subtype.val '' {v | (T.deleteEdges {s(c, y)}).Reachable y v}) (f (1, k) : Set (Fin n)) := by
      intro y hcy
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (hcomp_card1 y hcy)
      refine ⟨j, ?_, ?_⟩
      · have hm : j ∈ hits {v | (T.deleteEdges {s(c, y)}).Reachable y v} := by
          rw [hj]; exact Finset.mem_singleton_self j
        exact (Finset.mem_filter.mp hm).2
      · intro k hkj hadj
        have hk : k ∈ hits {v | (T.deleteEdges {s(c, y)}).Reachable y v} :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
        rw [hj, Finset.mem_singleton] at hk; exact hkj hk
    have hj0_hit : SetAdj G (Subtype.val '' {v | (T.deleteEdges {s(c, y0)}).Reachable y0 v}) (f (1, j0) : Set (Fin n)) := by
      have hm : j0 ∈ hits {v | (T.deleteEdges {s(c, y0)}).Reachable y0 v} := by
        rw [hj0_eq]; exact Finset.mem_singleton_self j0
      exact (Finset.mem_filter.mp hm).2
    have hj0_only : ∀ k : Fin 3, k ≠ j0 →
        ¬ SetAdj G (Subtype.val '' {v | (T.deleteEdges {s(c, y0)}).Reachable y0 v}) (f (1, k) : Set (Fin n)) := by
      intro k hkj hadj
      have hk : k ∈ hits {v | (T.deleteEdges {s(c, y0)}).Reachable y0 v} :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
      rw [hj0_eq, Finset.mem_singleton] at hk; exact hkj hk
    exact hnp (k33_minor_escape_prism h3 f hf hTle hT c y0 hcy0 hcc1 j0 hj0_hit hj0_only (a j0) (hf1 j0))
  have hS1 : S.card = 1 := by
    have hpos : 0 < S.card := Finset.card_pos.mpr (by simpa using hSconn.1)
    omega
  obtain ⟨x, hxS⟩ := Finset.card_eq_one.mp hS1
  have hxC : x ∈ C := hSC (by rw [hxS, Finset.coe_singleton]; exact Set.mem_singleton x)
  have hxAdj : ∀ i : Fin 3, G.Adj x (a i) := by
    intro i
    obtain ⟨p, hp, q, hq, hpq⟩ := hShit i
    rw [hxS, Finset.coe_singleton, Set.mem_singleton_iff] at hp
    rw [Set.mem_singleton_iff] at hq
    exact hp ▸ hq ▸ hpq
  have hx0_eq : x0 = x := by
    by_contra hx0ne
    let U' : Finset (Fin n) := insert x (Finset.univ.image a)
    have hx_not_imga : x ∉ Finset.univ.image a := fun hm =>
      Set.disjoint_left.mp hCU hxC (Finset.mem_coe.mpr (Finset.mem_union_left _ hm))
    have hU'card : 3 ≤ U'.card := by
      rw [Finset.card_insert_of_notMem hx_not_imga, Finset.card_image_of_injective _ ha_inj]; simp
    have hx0_notU' : x0 ∉ U' := by
      simp only [U', Finset.mem_insert, not_or]
      exact ⟨hx0ne, fun hm => hx0 (Finset.mem_union_left _ hm)⟩
    obtain ⟨hx0D, hDU', hDconn, u1, u2, u3, hu1, hu2, hu3, h12, h13, h23, hDu1, hDu2, hDu3⟩ :=
      comp_three_neighbors h3 U' hU'card hx0_notU'
    let D : Set (Fin n) := {v : Fin n | ∃ hv : v ∉ (U' : Set (Fin n)),
      (G.induce (U' : Set (Fin n))ᶜ).Reachable ⟨x0, hx0_notU'⟩ ⟨v, hv⟩}
    have hDC : D ⊆ C := by
      rintro v ⟨hvU', ⟨w⟩⟩
      have hstep : ∀ {p q : ((U' : Set (Fin n))ᶜ : Set (Fin n))} (r : (G.induce (U' : Set (Fin n))ᶜ).Walk p q),
          p.val ∈ C → q.val ∈ C := by
        intro p q r
        induction r with
        | nil => intro hp; exact hp
        | @cons p1 p2 p3 hp _ ih =>
          intro hp1C
          apply ih
          have hp2U : p2.val ∉ (U : Set (Fin n)) := by
            intro hm
            rcases Finset.mem_union.mp (Finset.mem_coe.mp hm) with hma | hmb
            · exact p2.property (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hma))
            · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmb
              exact hC_noRight j ⟨p1.val, hp1C, b j, Set.mem_singleton _, hj ▸ hp⟩
          obtain ⟨hp1U, hp1R⟩ := hp1C
          exact ⟨hp2U, hp1R.trans (SimpleGraph.Adj.reachable (G := G.induce (U : Set (Fin n))ᶜ)
            (u := ⟨p1.val, hp1U⟩) (v := ⟨p2.val, hp2U⟩) hp)⟩
      exact hstep w hx0C
    have hDx : SetAdj G D {x} := by
      obtain ⟨w⟩ := hCconn.2 ⟨x0, hx0C⟩ ⟨x, hxC⟩
      have hfind : ∀ {p q : C} (r : (G.induce C).Walk p q), p.val ∈ D → q.val = x → SetAdj G D {x} := by
        intro p q r
        induction r with
        | nil =>
          intro hpD hqx
          exact absurd (hqx ▸ hpD) (Set.disjoint_right.mp hDU' (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)))
        | @cons p1 p2 p3 hp _ ih =>
          intro hp1D hq
          by_cases hp2D : p2.val ∈ D
          · exact ih hp2D hq
          · by_cases hp2x : p2.val = x
            · exact ⟨p1.val, hp1D, x, Set.mem_singleton _, hp2x ▸ hp⟩
            · exfalso
              have hp2U' : p2.val ∉ (U' : Set (Fin n)) := by
                intro hm
                rcases Finset.mem_insert.mp (Finset.mem_coe.mp hm) with rfl | hma
                · exact hp2x rfl
                · exact Set.disjoint_left.mp hCU p2.property (Finset.mem_coe.mpr (Finset.mem_union_left _ hma))
              obtain ⟨hp1U', hp1R⟩ := hp1D
              exact hp2D ⟨hp2U', hp1R.trans (SimpleGraph.Adj.reachable (G := G.induce (U' : Set (Fin n))ᶜ)
                (u := ⟨p1.val, hp1U'⟩) (v := ⟨p2.val, hp2U'⟩) hp)⟩
      exact hfind w hx0D rfl
    have htwo_a : ∃ i1 i2 : Fin 3, i1 ≠ i2 ∧ SetAdj G D {a i1} ∧ SetAdj G D {a i2} := by
      let T3 : Finset (Fin n) := {u1, u2, u3}
      have hT3card : T3.card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair h23]; simp [h12, h13]
      have hTe_card : 2 ≤ (T3.erase x).card := by
        by_cases hxT : x ∈ T3
        · rw [Finset.card_erase_of_mem hxT]; omega
        · rw [Finset.erase_eq_of_notMem hxT]; omega
      obtain ⟨v1, hv1, v2, hv2, hv12⟩ := Finset.one_lt_card.mp (by omega : 1 < (T3.erase x).card)
      have hmem_a : ∀ v ∈ T3.erase x, ∃ i : Fin 3, a i = v ∧ SetAdj G D {v} := by
        intro v hv
        have hvx : v ≠ x := (Finset.mem_erase.mp hv).1
        have hvT : v ∈ T3 := (Finset.mem_erase.mp hv).2
        have hvU' : v ∈ U' := by
          simp only [T3, Finset.mem_insert, Finset.mem_singleton] at hvT
          rcases hvT with rfl | rfl | rfl <;> assumption
        have hvA : v ∈ Finset.univ.image a := (Finset.mem_insert.mp hvU').resolve_left hvx
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hvA
        have hvD : SetAdj G D {v} := by
          simp only [T3, Finset.mem_insert, Finset.mem_singleton] at hvT
          rcases hvT with rfl | rfl | rfl <;> assumption
        exact ⟨i, hi, hvD⟩
      obtain ⟨i1, hi1, hDv1⟩ := hmem_a v1 hv1
      obtain ⟨i2, hi2, hDv2⟩ := hmem_a v2 hv2
      exact ⟨i1, i2, fun h => hv12 (hi1.symm.trans (h ▸ hi2)), hi1.symm ▸ hDv1, hi2.symm ▸ hDv2⟩
    obtain ⟨i1, i2, hi12, hDi1, hDi2⟩ := htwo_a
    have hDU : Disjoint D (U : Set (Fin n)) := hCU.mono_left hDC
    have hxU : Disjoint ({x} : Set (Fin n)) (U : Set (Fin n)) :=
      Set.disjoint_singleton_left.mpr (Set.disjoint_left.mp hCU hxC)
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    exact hnp (prism_of_K33_balanced_split {b 0} {b 1} (fun j => {a j}) {x} D
      (connSet_singleton G (b 0)) (connSet_singleton G (b 1)) (fun j => connSet_singleton G (a j))
      (connSet_singleton G x) hDconn
      (Set.disjoint_singleton.mpr (hb_inj.ne h01))
      (fun j => Set.disjoint_singleton.mpr (hab_disj j 0).symm)
      (fun j => Set.disjoint_singleton.mpr (hab_disj j 1).symm)
      (fun i j hij => Set.disjoint_singleton.mpr (ha_inj.ne hij))
      (hxU.mono_right (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_univ 0))))))
      (hxU.mono_right (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_univ 1))))))
      (fun j => hxU.mono_right (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ j))))))
      (hDU.mono_right (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_univ 0))))))
      (hDU.mono_right (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_univ 1))))))
      (fun j => hDU.mono_right (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ j))))))
      (Set.disjoint_singleton_left.mpr (Set.disjoint_right.mp hDU' (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))))
      (fun j => ⟨b 0, Set.mem_singleton _, a j, Set.mem_singleton _, (hab_adj j 0).symm⟩)
      (fun j => ⟨b 1, Set.mem_singleton _, a j, Set.mem_singleton _, (hab_adj j 1).symm⟩)
      (setAdj_symm hDx)
      ⟨0, 1, h01, ⟨x, Set.mem_singleton _, a 0, Set.mem_singleton _, hxAdj 0⟩,
        ⟨x, Set.mem_singleton _, a 1, Set.mem_singleton _, hxAdj 1⟩⟩
      ⟨i1, i2, hi12, hDi1, hDi2⟩
      (fun j => Or.inl ⟨x, Set.mem_singleton _, a j, Set.mem_singleton _, hxAdj j⟩))
  exact hx0_eq ▸ hxAdj

private lemma exists_spanning_K3m {n : ℕ} (G : SimpleGraph (Fin n))
    (h3 : IsThreeConnected G) (hnp : ¬ HasMinor G Prism)
    (a b : Fin 3 → Fin n) (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hab_disj : ∀ i j, a i ≠ b j) (hab_adj : ∀ i j, G.Adj (a i) (b j)) :
    ∃ L : Fin 3 → Fin n, Function.Injective L ∧
      ∀ v : Fin n, (∀ i, v ≠ L i) → ∀ i, G.Adj v (L i) := by
  classical
  set U : Finset (Fin n) := Finset.univ.image a ∪ Finset.univ.image b
  have hUcard : 3 ≤ U.card := by
    have hca : (Finset.univ.image a).card = 3 := by rw [Finset.card_image_of_injective _ ha_inj]; simp
    have hsub : Finset.univ.image a ⊆ U := Finset.subset_union_left
    have := Finset.card_le_card hsub
    omega
  have hext_side : ∀ x0 : Fin n, x0 ∉ U → (∀ i, G.Adj x0 (a i)) ∨ (∀ j, G.Adj x0 (b j)) := by
    intro x0 hx0
    obtain ⟨_, hCU, hCconn, u1, u2, u3, hu1, hu2, hu3, h12, h13, h23, hCu1, hCu2, hCu3⟩ :=
      comp_three_neighbors h3 U hUcard hx0
    let C : Set (Fin n) := {v : Fin n | ∃ hv : v ∉ (U : Set (Fin n)),
      (G.induce (U : Set (Fin n))ᶜ).Reachable ⟨x0, hx0⟩ ⟨v, hv⟩}
    let NA := Finset.univ.filter (fun i : Fin 3 => SetAdj G C {a i})
    let NB := Finset.univ.filter (fun j : Fin 3 => SetAdj G C {b j})
    have h3le : 3 ≤ NA.card + NB.card := by
      let T3 : Finset (Fin n) := {u1, u2, u3}
      have hT3card : T3.card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair h23]; simp [h12, h13]
      have hT3sub : T3 ⊆ NA.image a ∪ NB.image b := by
        intro v hv
        have hvU : v ∈ U := by
          simp only [T3, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;> assumption
        have hvC : SetAdj G C {v} := by
          simp only [T3, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;> assumption
        rcases Finset.mem_union.mp hvU with hma | hmb
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hma
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvC⟩))
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hmb
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvC⟩))
      have hle1 := Finset.card_le_card hT3sub
      have hle2 := Finset.card_union_le (NA.image a) (NB.image b)
      have hleA := Finset.card_image_le (s := NA) (f := a)
      have hleB := Finset.card_image_le (s := NB) (f := b)
      omega
    have hCa_disj : ∀ i, a i ∉ C := fun i hm =>
      Set.disjoint_left.mp hCU hm (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ i))))
    have hCb_disj : ∀ j, b j ∉ C := fun j hm =>
      Set.disjoint_left.mp hCU hm (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_univ j))))
    by_cases hNB0 : NB.card = 0
    · left
      have hNA3 : NA.card = 3 := by
        have := Finset.card_le_univ NA; simp at this; omega
      have hNAu : NA = Finset.univ := Finset.eq_univ_of_card NA (by simpa using hNA3)
      have hNBe : NB = ∅ := Finset.card_eq_zero.mp hNB0
      exact k33_ext_comp_adj_all_left h3 hnp a b ha_inj hb_inj hab_disj hab_adj hx0
        (fun i => by
          have hi : i ∈ NA := by rw [hNAu]; exact Finset.mem_univ i
          exact (Finset.mem_filter.mp hi).2)
        (fun j hj => Finset.notMem_empty j (hNBe ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩))
    · by_cases hNA0 : NA.card = 0
      · right
        have hNB3 : NB.card = 3 := by
          have := Finset.card_le_univ NB; simp at this; omega
        have hNBu : NB = Finset.univ := Finset.eq_univ_of_card NB (by simpa using hNB3)
        have hNAe : NA = ∅ := Finset.card_eq_zero.mp hNA0
        have hUcomm : Finset.univ.image b ∪ Finset.univ.image a = U := Finset.union_comm _ _
        have hx0' : x0 ∉ Finset.univ.image b ∪ Finset.univ.image a := hUcomm.symm ▸ hx0
        have hCeq : {v : Fin n | ∃ hv : v ∉ ((Finset.univ.image b ∪ Finset.univ.image a : Finset (Fin n)) : Set (Fin n)),
            (G.induce ((Finset.univ.image b ∪ Finset.univ.image a : Finset (Fin n)) : Set (Fin n))ᶜ).Reachable ⟨x0, hx0'⟩ ⟨v, hv⟩} = C := by
          have hsub1 : ((Finset.univ.image b ∪ Finset.univ.image a : Finset (Fin n)) : Set (Fin n))ᶜ ⊆ (U : Set (Fin n))ᶜ := by
            rw [hUcomm]
          have hsub2 : (U : Set (Fin n))ᶜ ⊆ ((Finset.univ.image b ∪ Finset.univ.image a : Finset (Fin n)) : Set (Fin n))ᶜ := by
            rw [hUcomm]
          ext v
          constructor
          · rintro ⟨hv, hr⟩
            exact ⟨hsub1 hv, walk_induce_mono hsub1 hr.some⟩
          · rintro ⟨hv, hr⟩
            exact ⟨hsub2 hv, walk_induce_mono hsub2 hr.some⟩
        exact k33_ext_comp_adj_all_left h3 hnp b a hb_inj ha_inj (fun i j => (hab_disj j i).symm)
          (fun i j => (hab_adj j i).symm) hx0'
          (fun j => by
            have hj : j ∈ NB := by rw [hNBu]; exact Finset.mem_univ j
            exact hCeq.symm ▸ (Finset.mem_filter.mp hj).2)
          (fun i hi => Finset.notMem_empty i (hNAe ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hCeq ▸ hi⟩))
      · exfalso
        by_cases hNA2 : 2 ≤ NA.card
        · obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < NA.card)
          obtain ⟨r, hr⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hNB0)
          exact hnp (prism_of_K33_ext_both_sides a b ha_inj hb_inj hab_disj hab_adj C hCconn
            hCa_disj hCb_disj hij (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
            (Finset.mem_filter.mp hr).2)
        · have hNB2 : 2 ≤ NB.card := by omega
          obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < NB.card)
          obtain ⟨r, hr⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hNA0)
          exact hnp (prism_of_K33_ext_both_sides b a hb_inj ha_inj (fun p q => (hab_disj q p).symm)
            (fun p q => (hab_adj q p).symm) C hCconn hCb_disj hCa_disj hij
            (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hr).2)
  by_cases hallA : ∀ x : Fin n, x ∉ U → ∀ i, G.Adj x (a i)
  · refine ⟨a, ha_inj, fun v hv i => ?_⟩
    by_cases hvU : v ∈ U
    · rcases Finset.mem_union.mp hvU with hma | hmb
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hma
        exact absurd rfl (hv k)
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hmb
        exact (hab_adj i j).symm
    · exact hallA v hvU i
  · have hexY : ∃ y : Fin n, y ∉ U ∧ ¬ ∀ i, G.Adj y (a i) := by
      by_contra h; apply hallA; intro x hx; by_contra hna; exact h ⟨x, hx, hna⟩
    obtain ⟨y, hyU, hyNotA⟩ := hexY
    have hyB : ∀ j, G.Adj y (b j) := (hext_side y hyU).resolve_left hyNotA
    have hallB : ∀ x : Fin n, x ∉ U → ∀ j, G.Adj x (b j) := by
      intro x hxU
      by_contra hxNotB
      have hxA : ∀ i, G.Adj x (a i) := (hext_side x hxU).resolve_right hxNotB
      have hxy : x ≠ y := fun h => hyNotA (h ▸ hxA)
      have hxa : ∀ i, x ≠ a i := fun i h => hxU (Finset.mem_union_left _ (h ▸ Finset.mem_image_of_mem a (Finset.mem_univ i)))
      have hxb : ∀ j, x ≠ b j := fun j h => hxU (Finset.mem_union_right _ (h ▸ Finset.mem_image_of_mem b (Finset.mem_univ j)))
      have hya : ∀ i, y ≠ a i := fun i h => hyU (Finset.mem_union_left _ (h ▸ Finset.mem_image_of_mem a (Finset.mem_univ i)))
      have hyb : ∀ j, y ≠ b j := fun j h => hyU (Finset.mem_union_right _ (h ▸ Finset.mem_image_of_mem b (Finset.mem_univ j)))
      exact hnp (prism_of_K33_two_opp_singletons a b ha_inj hb_inj hab_disj hab_adj
        x y hxy hxa hxb hya hyb (hxA 0) (hxA 1) (hyB 0) (hyB 2))
    refine ⟨b, hb_inj, fun v hv j => ?_⟩
    by_cases hvU : v ∈ U
    · rcases Finset.mem_union.mp hvU with hma | hmb
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hma
        exact hab_adj i j
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hmb
        exact absurd rfl (hv k)
    · exact hallB v hvU j

/- Part 4A: Spanning-tree lower bound m^2 * 3^(m-1) for graphs containing spanning K_{3, m}. -/
private lemma card_le_spanTreeCount {n : ℕ} {G : SimpleGraph (Fin n)} {α : Type*} [Fintype α]
    (φ : α → SimpleGraph (Fin n)) (hinj : Function.Injective φ)
    (hmem : ∀ x, φ x ≤ G ∧ (φ x).IsTree) :
    Fintype.card α ≤ spanTreeCount G := by
  classical
  unfold spanTreeCount
  have hsub : Set.range φ ⊆ {H : SimpleGraph (Fin n) | H ≤ G ∧ H.IsTree} := by
    rintro H ⟨x, rfl⟩; exact hmem x
  calc Fintype.card α = (Set.range φ).ncard := by
        rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]
    _ ≤ ({H : SimpleGraph (Fin n) | H ≤ G ∧ H.IsTree}).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)

private lemma spanTreeCount_le_card {n : ℕ} {G : SimpleGraph (Fin n)} {α : Type*} [Fintype α]
    {S : Finset α}
    (ψ : {H : SimpleGraph (Fin n) // H ≤ G ∧ H.IsTree} → α)
    (hinj : Function.Injective ψ) (hmem : ∀ x, ψ x ∈ S) :
    spanTreeCount G ≤ S.card := by
  classical
  unfold spanTreeCount
  rw [Set.ncard_eq_toFinset_card']
  let ψ' : {H : SimpleGraph (Fin n) // H ≤ G ∧ H.IsTree} → {a : α // a ∈ S} := fun x => ⟨ψ x, hmem x⟩
  have hψ'_inj : Function.Injective ψ' := fun x y h => hinj (congrArg Subtype.val h)
  have hle := Fintype.card_le_of_injective ψ' hψ'_inj
  rw [Fintype.card_coe] at hle
  calc ({H : SimpleGraph (Fin n) | H ≤ G ∧ H.IsTree}).toFinset.card
      = Fintype.card {H : SimpleGraph (Fin n) // H ≤ G ∧ H.IsTree} := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr ⟨fun x => ⟨x.val, by have hx := x.property; rw [Set.mem_toFinset] at hx; exact hx⟩,
          fun x => ⟨x.val, by rw [Set.mem_toFinset]; exact x.property⟩, fun _ => rfl, fun _ => rfl⟩
    _ ≤ S.card := hle

private lemma walk_last_edge {V : Type*} {H : SimpleGraph V} {x y : V}
    (w : H.Walk x y) (hpos : 0 < w.length) :
    ∃ b : V, b ∈ w.support ∧ H.Adj b y ∧ s(b, y) ∈ w.edges := by
  induction w with
  | nil => simp at hpos
  | @cons a1 a2 a3 ha w' ih =>
    cases w' with
    | nil =>
      exact ⟨a1, by simp, ha, by simp⟩
    | cons hb w'' =>
      obtain ⟨b, hb_supp, hbadj, hbedge⟩ := ih (by simp)
      exact ⟨b, List.mem_cons_of_mem _ hb_supp, hbadj, List.mem_cons_of_mem _ hbedge⟩

private lemma cycle_avoids_leaf_in_set {V : Type*} {H : SimpleGraph V}
    {u : V} (p : H.Walk u u) (hp : p.IsCycle) {W : Set V} (hpW : ∀ x ∈ p.support, x ∈ W)
    {v : V} (hleaf : ∀ x y, x ∈ W → y ∈ W → H.Adj v x → H.Adj v y → x = y) :
    v ∉ p.support := by
  classical
  intro hv
  by_cases hvu : v = u
  · subst hvu
    cases hpeq : p with
    | nil => exact hp.ne_nil hpeq
    | @cons _ a _ hva p' =>
      rw [hpeq] at hp hpW
      have hp'pos : 0 < p'.length := by
        cases p' with
        | nil => exact absurd rfl hva.ne
        | cons _ _ => simp
      obtain ⟨b, hb_supp, hbv, hbedge⟩ := walk_last_edge p' hp'pos
      have haW : a ∈ W := hpW a (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support p'))
      have hbW : b ∈ W := hpW b (List.mem_cons_of_mem _ hb_supp)
      have hab : a = b := hleaf a b haW hbW hva hbv.symm
      have hnd := hp.edges_nodup
      rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
      have heq : s(v, a) = s(b, v) := by rw [hab, Sym2.eq_swap]
      exact hnd.1 (heq ▸ hbedge)
  · let p1 := p.takeUntil v hv
    let p2 := p.dropUntil v hv
    have hspec : p1.append p2 = p := p.take_spec hv
    have hp1pos : 0 < p1.length := by
      cases p1 with
      | nil => exact absurd rfl hvu
      | cons _ _ => simp
    obtain ⟨a, ha_supp, hav, haedge⟩ := walk_last_edge p1 hp1pos
    cases hp2eq : p2 with
    | nil => exact hvu rfl
    | @cons _ b _ hvb p2' =>
      have ha_p : a ∈ p.support := by
        rw [← hspec, SimpleGraph.Walk.support_append]
        exact List.mem_append_left _ ha_supp
      have hb_p : b ∈ p.support := by
        rw [← hspec, hp2eq, SimpleGraph.Walk.support_append]
        have hbt : b ∈ (SimpleGraph.Walk.cons hvb p2').support.tail := by
          simp [SimpleGraph.Walk.start_mem_support]
        exact List.mem_append_right _ hbt
      have hab : a = b := hleaf a b (hpW a ha_p) (hpW b hb_p) hav.symm hvb
      have hnd : (p1.edges ++ p2.edges).Nodup := by
        rw [← SimpleGraph.Walk.edges_append, hspec]; exact hp.edges_nodup
      have hdisj := (List.nodup_append.mp hnd).2.2
      have hbedge : s(v, b) ∈ p2.edges := by rw [hp2eq]; simp
      exact hdisj s(a, v) haedge s(v, b) hbedge (by rw [hab, Sym2.eq_swap])

private lemma fin3_add_one_ne (a : Fin 3) : a + 1 ≠ a := by fin_cases a <;> decide
private lemma fin3_add_two_ne (a : Fin 3) : a + 2 ≠ a := by fin_cases a <;> decide
private lemma fin3_add_one_ne_two (a : Fin 3) : a + 1 ≠ a + 2 := by fin_cases a <;> decide
private lemma fin3_trichotomy (a x : Fin 3) : x = a ∨ x = a + 1 ∨ x = a + 2 := by
  fin_cases a <;> fin_cases x <;> decide

private lemma spanTreeCount_ge_of_K3m {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 6 ≤ n)
    (L : Fin 3 → Fin n) (hL_inj : Function.Injective L)
    (hG_adj : ∀ v : Fin n, (∀ i, v ≠ L i) → ∀ i, G.Adj v (L i)) :
    (n - 3) ^ 2 * 3 ^ (n - 4) ≤ spanTreeCount G := by
  classical
  let m := n - 3
  have hm3 : 3 ≤ m := by omega
  let Rfin : Finset (Fin n) := Finset.univ \ Finset.univ.image L
  have hRcard : Rfin.card = m := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_image_of_injective _ hL_inj, Finset.card_univ, Fintype.card_fin]
  let eR : Fin m ≃ Rfin := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hRcard])).symm
  let R : Fin m → Fin n := fun j => (eR j).val
  have hR_inj : Function.Injective R := Subtype.val_injective.comp eR.injective
  have hLR_disj : ∀ i j, L i ≠ R j := by
    intro i j heq
    have hmem : R j ∈ Rfin := (eR j).property
    rw [← heq] at hmem
    exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_image_of_mem L (Finset.mem_univ i))
  have hcov : ∀ v : Fin n, (∃ i : Fin 3, v = L i) ∨ (∃ j : Fin m, v = R j) := by
    intro v
    by_cases hv : v ∈ Finset.univ.image L
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv; exact Or.inl ⟨i, hi.symm⟩
    · have hvR : v ∈ Rfin := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
      exact Or.inr ⟨eR.symm ⟨v, hvR⟩, by simp [R]⟩
  have hLR_adj : ∀ i j, G.Adj (L i) (R j) := fun i j =>
    (hG_adj (R j) (fun k hk => hLR_disj k j hk.symm) i).symm
  -- Type 1 trees: (b0 : Fin m, g : {j : Fin m // j ≠ b0} → Fin 3)
  let T1 := (b0 : Fin m) × ({j : Fin m // j ≠ b0} → Fin 3)
  -- Type 2 trees: (a0 : Fin 3, b1 : Fin m, b2 : {j // j ≠ b1}, g : {j // j ≠ b1 ∧ j ≠ b2.val} → Fin 3)
  let T2 := Fin 3 × ((b1 : Fin m) × ((b2 : {j : Fin m // j ≠ b1}) ×
    ({j : Fin m // j ≠ b1 ∧ j ≠ b2.val} → Fin 3)))
  let mk1 : T1 → SimpleGraph (Fin n) := fun ⟨b0, g⟩ =>
    { Adj := fun x y =>
        (∃ i : Fin 3, (x = R b0 ∧ y = L i) ∨ (y = R b0 ∧ x = L i)) ∨
        (∃ (j : Fin m) (hj : j ≠ b0), (x = R j ∧ y = L (g ⟨j, hj⟩)) ∨ (y = R j ∧ x = L (g ⟨j, hj⟩)))
      symm := ⟨by
        rintro x y (⟨i, h | h⟩ | ⟨j, hj, h | h⟩)
        · exact Or.inl ⟨i, Or.inr h⟩
        · exact Or.inl ⟨i, Or.inl h⟩
        · exact Or.inr ⟨j, hj, Or.inr h⟩
        · exact Or.inr ⟨j, hj, Or.inl h⟩⟩
      loopless := ⟨by
        rintro x (⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨j, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
        · exact hLR_disj i b0 (h2.symm.trans h1)
        · exact hLR_disj i b0 (h2.symm.trans h1)
        · exact hLR_disj _ j (h2.symm.trans h1)
        · exact hLR_disj _ j (h2.symm.trans h1)⟩ }
  let mk2 : T2 → SimpleGraph (Fin n) := fun ⟨a0, b1, b2, g⟩ =>
    { Adj := fun x y =>
        ((x = R b1 ∧ (y = L a0 ∨ y = L (a0 + 1))) ∨ (y = R b1 ∧ (x = L a0 ∨ x = L (a0 + 1)))) ∨
        ((x = R b2.val ∧ (y = L a0 ∨ y = L (a0 + 2))) ∨ (y = R b2.val ∧ (x = L a0 ∨ x = L (a0 + 2)))) ∨
        (∃ (j : Fin m) (hj : j ≠ b1 ∧ j ≠ b2.val), (x = R j ∧ y = L (g ⟨j, hj⟩)) ∨ (y = R j ∧ x = L (g ⟨j, hj⟩)))
      symm := ⟨by
        rintro x y ((h | h) | (h | h) | ⟨j, hj, h | h⟩)
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl (Or.inr h))
        · exact Or.inr (Or.inl (Or.inl h))
        · exact Or.inr (Or.inr ⟨j, hj, Or.inr h⟩)
        · exact Or.inr (Or.inr ⟨j, hj, Or.inl h⟩)⟩
      loopless := ⟨by
        rintro x ((⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩) | (⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩) | ⟨j, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
        all_goals exact hLR_disj _ _ (h2.symm.trans h1)⟩ }
  have hmk1_tree : ∀ t : T1, mk1 t ≤ G ∧ (mk1 t).IsTree := by
    rintro ⟨b0, g⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro x y (⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨j, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · exact (hLR_adj i b0).symm
      · exact hLR_adj i b0
      · exact (hLR_adj _ j).symm
      · exact hLR_adj _ j
    · refine @SimpleGraph.Connected.mk _ _ ?_ ⟨R b0⟩
      have hr : ∀ v : Fin n, (mk1 ⟨b0, g⟩).Reachable (R b0) v := by
        intro v
        rcases hcov v with ⟨i, rfl⟩ | ⟨j, rfl⟩
        · exact SimpleGraph.Adj.reachable (Or.inl ⟨i, Or.inl ⟨rfl, rfl⟩⟩)
        · by_cases hj : j = b0
          · subst hj; exact SimpleGraph.Reachable.refl _
          · exact (SimpleGraph.Adj.reachable (Or.inl ⟨g ⟨j, hj⟩, Or.inl ⟨rfl, rfl⟩⟩)).trans
              (SimpleGraph.Adj.reachable (Or.inr ⟨j, hj, Or.inr ⟨rfl, rfl⟩⟩))
      intro u v; exact (hr u).symm.trans (hr v)
    · intro u p hp
      have hnoRj : ∀ (j : Fin m), j ≠ b0 → R j ∉ p.support := fun j hj =>
        cycle_avoids_leaf_in_set p hp (W := Set.univ) (fun _ _ => trivial) (by
          intro x y _ _ hx hy
          have huniq : ∀ z, (mk1 ⟨b0, g⟩).Adj (R j) z → z = L (g ⟨j, hj⟩) := by
            rintro z (⟨i, ⟨h1, _⟩ | ⟨_, h2⟩⟩ | ⟨j', hj', ⟨h1, h2⟩ | ⟨_, h2⟩⟩)
            · exact absurd (hR_inj h1) hj
            · exact absurd h2.symm (hLR_disj i j)
            · have hjj : j = j' := hR_inj h1; subst hjj; exact h2
            · exact absurd h2.symm (hLR_disj _ j)
          exact (huniq x hx).trans (huniq y hy).symm)
      let W1 : Set (Fin n) := {v | v = R b0 ∨ ∃ i : Fin 3, v = L i}
      have hpW1 : ∀ v ∈ p.support, v ∈ W1 := by
        intro v hv
        rcases hcov v with ⟨i, rfl⟩ | ⟨j, rfl⟩
        · exact Or.inr ⟨i, rfl⟩
        · by_cases hj : j = b0
          · exact Or.inl (hj ▸ rfl)
          · exact absurd hv (hnoRj j hj)
      have hnoLi : ∀ i : Fin 3, L i ∉ p.support := fun i =>
        cycle_avoids_leaf_in_set p hp hpW1 (by
          intro x y hxW hyW hx hy
          have huniq : ∀ z, z ∈ W1 → (mk1 ⟨b0, g⟩).Adj (L i) z → z = R b0 := by
            rintro z hzW (⟨k, ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨j, hj, ⟨h1, _⟩ | ⟨h1, _⟩⟩)
            · exact absurd h1 (hLR_disj i b0)
            · exact h1
            · exact absurd h1 (hLR_disj i j)
            · rcases hzW with hzb | ⟨k, hzk⟩
              · exact hzb
              · exact absurd (hzk.symm.trans h1) (hLR_disj k j)
          exact (huniq x hxW hx).trans (huniq y hyW hy).symm)
      cases hpeq : p with
      | nil => exact hp.ne_nil hpeq
      | @cons _ w _ huw p' =>
        have hu1 : u ∈ W1 := hpW1 u (hpeq ▸ SimpleGraph.Walk.start_mem_support _)
        have hw1 : w ∈ W1 := hpW1 w (hpeq ▸ List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support p'))
        have hu_eq : u = R b0 := hu1.resolve_right (fun ⟨i, hi⟩ => hnoLi i (hi ▸ hpeq ▸ SimpleGraph.Walk.start_mem_support _))
        have hw_eq : w = R b0 := hw1.resolve_right (fun ⟨i, hi⟩ => hnoLi i (hi ▸ hpeq ▸ List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support p')))
        exact huw.ne (hu_eq.trans hw_eq.symm)
  have hmk2_tree : ∀ t : T2, mk2 t ≤ G ∧ (mk2 t).IsTree := by
    rintro ⟨a0, b1, b2, g⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro x y ((⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩) | (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩) | ⟨j, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · exact (hLR_adj _ _).symm
      · exact (hLR_adj _ _).symm
      · exact hLR_adj _ _
      · exact hLR_adj _ _
      · exact (hLR_adj _ _).symm
      · exact (hLR_adj _ _).symm
      · exact hLR_adj _ _
      · exact hLR_adj _ _
      · exact (hLR_adj _ _).symm
      · exact hLR_adj _ _
    · refine @SimpleGraph.Connected.mk _ _ ?_ ⟨L a0⟩
      have hLa : ∀ i : Fin 3, (mk2 ⟨a0, b1, b2, g⟩).Reachable (L a0) (L i) := by
        intro i
        rcases fin3_trichotomy a0 i with rfl | rfl | rfl
        · exact SimpleGraph.Reachable.refl _
        · exact (SimpleGraph.Adj.reachable (Or.inl (Or.inr ⟨rfl, Or.inl rfl⟩))).trans
            (SimpleGraph.Adj.reachable (Or.inl (Or.inl ⟨rfl, Or.inr rfl⟩)))
        · exact (SimpleGraph.Adj.reachable (Or.inr (Or.inl (Or.inr ⟨rfl, Or.inl rfl⟩)))).trans
            (SimpleGraph.Adj.reachable (Or.inr (Or.inl (Or.inl ⟨rfl, Or.inr rfl⟩))))
      have hr : ∀ v : Fin n, (mk2 ⟨a0, b1, b2, g⟩).Reachable (L a0) v := by
        intro v
        rcases hcov v with ⟨i, rfl⟩ | ⟨j, rfl⟩
        · exact hLa i
        · by_cases h1 : j = b1
          · subst h1; exact SimpleGraph.Adj.reachable (Or.inl (Or.inr ⟨rfl, Or.inl rfl⟩))
          · by_cases h2 : j = b2.val
            · subst h2; exact SimpleGraph.Adj.reachable (Or.inr (Or.inl (Or.inr ⟨rfl, Or.inl rfl⟩)))
            · exact (hLa (g ⟨j, h1, h2⟩)).trans
                (SimpleGraph.Adj.reachable (Or.inr (Or.inr ⟨j, ⟨h1, h2⟩, Or.inr ⟨rfl, rfl⟩⟩)))
      intro u v; exact (hr u).symm.trans (hr v)
    · intro u p hp
      have hnoRj : ∀ (j : Fin m), j ≠ b1 → j ≠ b2.val → R j ∉ p.support := fun j h1 h2 =>
        cycle_avoids_leaf_in_set p hp (W := Set.univ) (fun _ _ => trivial) (by
          intro x y _ _ hx hy
          have huniq : ∀ z, (mk2 ⟨a0, b1, b2, g⟩).Adj (R j) z → z = L (g ⟨j, h1, h2⟩) := by
            rintro z ((⟨he, _⟩ | ⟨_, he | he⟩) | (⟨he, _⟩ | ⟨_, he | he⟩) | ⟨j', hj', ⟨he1, he2⟩ | ⟨_, he2⟩⟩)
            · exact absurd (hR_inj he) h1
            · exact absurd he.symm (hLR_disj _ j)
            · exact absurd he.symm (hLR_disj _ j)
            · exact absurd (hR_inj he) h2
            · exact absurd he.symm (hLR_disj _ j)
            · exact absurd he.symm (hLR_disj _ j)
            · have hjj : j = j' := hR_inj he1; subst hjj; exact he2
            · exact absurd he2.symm (hLR_disj _ j)
          exact (huniq x hx).trans (huniq y hy).symm)
      let W1 : Set (Fin n) := {v | v = R b1 ∨ v = R b2.val ∨ ∃ i : Fin 3, v = L i}
      have hpW1 : ∀ v ∈ p.support, v ∈ W1 := by
        intro v hv
        rcases hcov v with ⟨i, rfl⟩ | ⟨j, rfl⟩
        · exact Or.inr (Or.inr ⟨i, rfl⟩)
        · by_cases h1 : j = b1
          · exact Or.inl (h1 ▸ rfl)
          · by_cases h2 : j = b2.val
            · exact Or.inr (Or.inl (h2 ▸ rfl))
            · exact absurd hv (hnoRj j h1 h2)
      have hnoLa1 : L (a0 + 1) ∉ p.support :=
        cycle_avoids_leaf_in_set p hp hpW1 (by
          intro x y hxW hyW hx hy
          have huniq : ∀ z, z ∈ W1 → (mk2 ⟨a0, b1, b2, g⟩).Adj (L (a0 + 1)) z → z = R b1 := by
            rintro z hzW ((⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨_, h2 | h2⟩) | ⟨j, hj, ⟨h1, _⟩ | ⟨h1, _⟩⟩)
            · exact absurd h1 (hLR_disj _ _)
            · exact h1
            · exact absurd h1 (hLR_disj _ _)
            · exact absurd (hL_inj h2) (fin3_add_one_ne a0)
            · exact absurd (hL_inj h2) (fin3_add_one_ne_two a0)
            · exact absurd h1 (hLR_disj _ _)
            · rcases hzW with hzb1 | hzb2 | ⟨k, hzk⟩
              · exact absurd (hR_inj (hzb1.symm.trans h1)).symm hj.1
              · exact absurd (hR_inj (hzb2.symm.trans h1)).symm hj.2
              · exact absurd (hzk.symm.trans h1) (hLR_disj k j)
          exact (huniq x hxW hx).trans (huniq y hyW hy).symm)
      have hnoLa2 : L (a0 + 2) ∉ p.support :=
        cycle_avoids_leaf_in_set p hp hpW1 (by
          intro x y hxW hyW hx hy
          have huniq : ∀ z, z ∈ W1 → (mk2 ⟨a0, b1, b2, g⟩).Adj (L (a0 + 2)) z → z = R b2.val := by
            rintro z hzW ((⟨h1, _⟩ | ⟨_, h2 | h2⟩) | (⟨h1, _⟩ | ⟨h1, _⟩) | ⟨j, hj, ⟨h1, _⟩ | ⟨h1, _⟩⟩)
            · exact absurd h1 (hLR_disj _ _)
            · exact absurd (hL_inj h2) (fin3_add_two_ne a0)
            · exact absurd (hL_inj h2) (fin3_add_one_ne_two a0).symm
            · exact absurd h1 (hLR_disj _ _)
            · exact h1
            · exact absurd h1 (hLR_disj _ _)
            · rcases hzW with hzb1 | hzb2 | ⟨k, hzk⟩
              · exact absurd (hR_inj (hzb1.symm.trans h1)).symm hj.1
              · exact absurd (hR_inj (hzb2.symm.trans h1)).symm hj.2
              · exact absurd (hzk.symm.trans h1) (hLR_disj k j)
          exact (huniq x hxW hx).trans (huniq y hyW hy).symm)
      let W2 : Set (Fin n) := {v | v = R b1 ∨ v = R b2.val ∨ v = L a0}
      have hpW2 : ∀ v ∈ p.support, v ∈ W2 := by
        intro v hv
        rcases hpW1 v hv with h | h | ⟨i, rfl⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · rcases fin3_trichotomy a0 i with rfl | rfl | rfl
          · exact Or.inr (Or.inr rfl)
          · exact absurd hv hnoLa1
          · exact absurd hv hnoLa2
      have hnoRb1 : R b1 ∉ p.support :=
        cycle_avoids_leaf_in_set p hp hpW2 (by
          intro x y hxW hyW hx hy
          have huniq : ∀ z, z ∈ W2 → (mk2 ⟨a0, b1, b2, g⟩).Adj (R b1) z → z = L a0 := by
            rintro z hzW ((⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩) | (⟨h1, _⟩ | ⟨_, h2 | h2⟩) | ⟨j, hj, ⟨h1, _⟩ | ⟨_, h2⟩⟩)
            · exact h2
            · rcases hzW with hzb1 | hzb2 | hza0
              · exact absurd (h2.symm.trans hzb1) (hLR_disj _ _)
              · exact absurd (h2.symm.trans hzb2) (hLR_disj _ _)
              · exact hza0
            · exact absurd h2.symm (hLR_disj _ _)
            · exact absurd h2.symm (hLR_disj _ _)
            · exact absurd (hR_inj h1).symm b2.property
            · exact absurd h2.symm (hLR_disj _ _)
            · exact absurd h2.symm (hLR_disj _ _)
            · exact absurd (hR_inj h1).symm hj.1
            · exact absurd h2.symm (hLR_disj _ _)
          exact (huniq x hxW hx).trans (huniq y hyW hy).symm)
      have hnoRb2 : R b2.val ∉ p.support :=
        cycle_avoids_leaf_in_set p hp hpW2 (by
          intro x y hxW hyW hx hy
          have huniq : ∀ z, z ∈ W2 → (mk2 ⟨a0, b1, b2, g⟩).Adj (R b2.val) z → z = L a0 := by
            rintro z hzW ((⟨h1, _⟩ | ⟨_, h2 | h2⟩) | (⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩) | ⟨j, hj, ⟨h1, _⟩ | ⟨_, h2⟩⟩)
            · exact absurd (hR_inj h1) b2.property
            · exact absurd h2.symm (hLR_disj _ _)
            · exact absurd h2.symm (hLR_disj _ _)
            · exact h2
            · rcases hzW with hzb1 | hzb2 | hza0
              · exact absurd (h2.symm.trans hzb1) (hLR_disj _ _)
              · exact absurd (h2.symm.trans hzb2) (hLR_disj _ _)
              · exact hza0
            · exact absurd h2.symm (hLR_disj _ _)
            · exact absurd h2.symm (hLR_disj _ _)
            · exact absurd (hR_inj h1).symm hj.2
            · exact absurd h2.symm (hLR_disj _ _)
          exact (huniq x hxW hx).trans (huniq y hyW hy).symm)
      cases hpeq : p with
      | nil => exact hp.ne_nil hpeq
      | @cons _ w _ huw p' =>
        have hu2 := hpW2 u (hpeq ▸ SimpleGraph.Walk.start_mem_support _)
        have hw2 := hpW2 w (hpeq ▸ List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support p'))
        have hu_eq : u = L a0 := (hu2.resolve_left (fun h => hnoRb1 (h ▸ hpeq ▸ SimpleGraph.Walk.start_mem_support _))).resolve_left
          (fun h => hnoRb2 (h ▸ hpeq ▸ SimpleGraph.Walk.start_mem_support _))
        have hw_eq : w = L a0 := (hw2.resolve_left (fun h => hnoRb1 (h ▸ hpeq ▸ List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support p')))).resolve_left
          (fun h => hnoRb2 (h ▸ hpeq ▸ List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support p')))
        exact huw.ne (hu_eq.trans hw_eq.symm)
  -- Injectivity of Sum.elim mk1 mk2
  have hmk1_adj_all : ∀ (b0 : Fin m) g (j : Fin m), (∀ i : Fin 3, (mk1 ⟨b0, g⟩).Adj (R j) (L i)) ↔ j = b0 := by
    intro b0 g j
    constructor
    · intro hall
      by_contra hjb
      have hget : ∀ i : Fin 3, i = g ⟨j, hjb⟩ := by
        intro i
        rcases hall i with ⟨k, ⟨h1, _⟩ | ⟨_, h2⟩⟩ | ⟨j', hj', ⟨h1, h2⟩ | ⟨_, h2⟩⟩
        · exact absurd (hR_inj h1) hjb
        · exact absurd h2.symm (hLR_disj k j)
        · have hjj : j = j' := hR_inj h1; subst hjj; exact hL_inj h2
        · exact absurd h2.symm (hLR_disj _ j)
      exact absurd ((hget 0).trans (hget 1).symm) (by decide)
    · rintro rfl i; exact Or.inl ⟨i, Or.inl ⟨rfl, rfl⟩⟩
  have hmk2_not_all : ∀ (t : T2) (j : Fin m), ¬ ∀ i : Fin 3, (mk2 t).Adj (R j) (L i) := by
    rintro ⟨a0, b1, b2, g⟩ j hall
    by_cases h1 : j = b1
    · subst h1
      rcases hall (a0 + 2) with (⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩) | (⟨h1, _⟩ | ⟨_, h2 | h2⟩) | ⟨j', hj', ⟨h1, _⟩ | ⟨_, h2⟩⟩
      · exact fin3_add_two_ne a0 (hL_inj h2)
      · exact (fin3_add_one_ne_two a0).symm (hL_inj h2)
      · exact hLR_disj _ _ h2.symm
      · exact hLR_disj _ _ h2.symm
      · exact b2.property (hR_inj h1).symm
      · exact hLR_disj _ _ h2.symm
      · exact hLR_disj _ _ h2.symm
      · exact hj'.1 (hR_inj h1).symm
      · exact hLR_disj _ _ h2.symm
    · by_cases h2 : j = b2.val
      · subst h2
        rcases hall (a0 + 1) with (⟨h1', _⟩ | ⟨_, h2' | h2'⟩) | (⟨_, h2' | h2'⟩ | ⟨_, h2' | h2'⟩) | ⟨j', hj', ⟨h1', _⟩ | ⟨_, h2'⟩⟩
        · exact b2.property (hR_inj h1')
        · exact hLR_disj _ _ h2'.symm
        · exact hLR_disj _ _ h2'.symm
        · exact fin3_add_one_ne a0 (hL_inj h2')
        · exact fin3_add_one_ne_two a0 (hL_inj h2')
        · exact hLR_disj _ _ h2'.symm
        · exact hLR_disj _ _ h2'.symm
        · exact hj'.2 (hR_inj h1').symm
        · exact hLR_disj _ _ h2'.symm
      · have hget : ∀ i : Fin 3, i = g ⟨j, h1, h2⟩ := by
          intro i
          rcases hall i with (⟨he, _⟩ | ⟨_, he | he⟩) | (⟨he, _⟩ | ⟨_, he | he⟩) | ⟨j', hj', ⟨he1, he2⟩ | ⟨_, he2⟩⟩
          · exact absurd (hR_inj he) h1
          · exact absurd he.symm (hLR_disj _ _)
          · exact absurd he.symm (hLR_disj _ _)
          · exact absurd (hR_inj he) h2
          · exact absurd he.symm (hLR_disj _ _)
          · exact absurd he.symm (hLR_disj _ _)
          · have hjj : j = j' := hR_inj he1; subst hjj; exact hL_inj he2
          · exact absurd he2.symm (hLR_disj _ _)
        exact absurd ((hget 0).trans (hget 1).symm) (by decide)
  have hmk2_two_nbrs : ∀ (a0 : Fin 3) (b1 : Fin m) (b2 : {j : Fin m // j ≠ b1}) g (j : Fin m),
      (∃ i1 i2 : Fin 3, i1 ≠ i2 ∧ (mk2 ⟨a0, b1, b2, g⟩).Adj (R j) (L i1) ∧ (mk2 ⟨a0, b1, b2, g⟩).Adj (R j) (L i2)) ↔
      j = b1 ∨ j = b2.val := by
    intro a0 b1 b2 g j
    constructor
    · rintro ⟨i1, i2, h12, ha1, ha2⟩
      by_contra hnot
      push Not at hnot
      have hget : ∀ i : Fin 3, (mk2 ⟨a0, b1, b2, g⟩).Adj (R j) (L i) → i = g ⟨j, hnot.1, hnot.2⟩ := by
        rintro i ((⟨he, _⟩ | ⟨_, he | he⟩) | (⟨he, _⟩ | ⟨_, he | he⟩) | ⟨j', hj', ⟨he1, he2⟩ | ⟨_, he2⟩⟩)
        · exact absurd (hR_inj he) hnot.1
        · exact absurd he.symm (hLR_disj _ _)
        · exact absurd he.symm (hLR_disj _ _)
        · exact absurd (hR_inj he) hnot.2
        · exact absurd he.symm (hLR_disj _ _)
        · exact absurd he.symm (hLR_disj _ _)
        · have hjj : j = j' := hR_inj he1; subst hjj; exact hL_inj he2
        · exact absurd he2.symm (hLR_disj _ _)
      exact h12 ((hget i1 ha1).trans (hget i2 ha2).symm)
    · rintro (rfl | rfl)
      · exact ⟨a0, a0 + 1, (fin3_add_one_ne a0).symm, Or.inl (Or.inl ⟨rfl, Or.inl rfl⟩), Or.inl (Or.inl ⟨rfl, Or.inr rfl⟩)⟩
      · exact ⟨a0, a0 + 2, (fin3_add_two_ne a0).symm, Or.inr (Or.inl (Or.inl ⟨rfl, Or.inl rfl⟩)), Or.inr (Or.inl (Or.inl ⟨rfl, Or.inr rfl⟩))⟩
  have hφ_inj : Function.Injective (Sum.elim mk1 mk2) := by
    rintro (⟨b0, g⟩ | ⟨a0, b1, b2, g⟩) (⟨b0', g'⟩ | ⟨a0', b1', b2', g'⟩) heq
    · dsimp only [Sum.elim] at heq
      have hb : b0 = b0' := (hmk1_adj_all b0' g' b0).mp (heq ▸ (hmk1_adj_all b0 g b0).mpr rfl)
      subst hb
      have hg : g = g' := by
        funext ⟨j, hj⟩
        have hadj : (mk1 ⟨b0, g'⟩).Adj (R j) (L (g ⟨j, hj⟩)) := heq ▸ Or.inr ⟨j, hj, Or.inl ⟨rfl, rfl⟩⟩
        rcases hadj with ⟨k, ⟨h1, _⟩ | ⟨_, h2⟩⟩ | ⟨j', hj', ⟨h1, h2⟩ | ⟨_, h2⟩⟩
        · exact absurd (hR_inj h1) hj
        · exact absurd h2.symm (hLR_disj k j)
        · have hjj : j = j' := hR_inj h1; subst hjj; exact hL_inj h2
        · exact absurd h2.symm (hLR_disj _ j)
      subst hg; rfl
    · dsimp only [Sum.elim] at heq
      exact absurd (heq ▸ (hmk1_adj_all b0 g b0).mpr rfl) (hmk2_not_all ⟨a0', b1', b2', g'⟩ b0)
    · dsimp only [Sum.elim] at heq
      exact absurd (heq.symm ▸ (hmk1_adj_all b0' g' b0').mpr rfl) (hmk2_not_all ⟨a0, b1, b2, g⟩ b0')
    · dsimp only [Sum.elim] at heq
      have hpair : ∀ j, j = b1 ∨ j = b2.val ↔ j = b1' ∨ j = b2'.val := fun j => by
        rw [← hmk2_two_nbrs a0 b1 b2 g j, heq, hmk2_two_nbrs a0' b1' b2' g' j]
      have ha0_both : (mk2 ⟨a0', b1', b2', g'⟩).Adj (R b1') (L a0) ∧ (mk2 ⟨a0', b1', b2', g'⟩).Adj (R b2'.val) (L a0) := by
        have hb1' : b1' = b1 ∨ b1' = b2.val := (hpair b1').mpr (Or.inl rfl)
        have hb2' : b2'.val = b1 ∨ b2'.val = b2.val := (hpair b2'.val).mpr (Or.inr rfl)
        rw [← heq]
        constructor
        · rcases hb1' with h | h <;> rw [h]
          · exact Or.inl (Or.inl ⟨rfl, Or.inl rfl⟩)
          · exact Or.inr (Or.inl (Or.inl ⟨rfl, Or.inl rfl⟩))
        · rcases hb2' with h | h <;> rw [h]
          · exact Or.inl (Or.inl ⟨rfl, Or.inl rfl⟩)
          · exact Or.inr (Or.inl (Or.inl ⟨rfl, Or.inl rfl⟩))
      have ha0_eq : a0 = a0' := by
        rcases fin3_trichotomy a0' a0 with h | h | h
        · exact h
        · exfalso
          rcases ha0_both.2 with (⟨h1, _⟩ | ⟨_, h2 | h2⟩) | (⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩) | ⟨j', hj', ⟨h1, _⟩ | ⟨_, h2⟩⟩
          · exact b2'.property (hR_inj h1)
          · exact hLR_disj _ _ h2.symm
          · exact hLR_disj _ _ h2.symm
          · exact fin3_add_one_ne a0' (h ▸ hL_inj h2)
          · exact fin3_add_one_ne_two a0' (h ▸ hL_inj h2)
          · exact hLR_disj _ _ h2.symm
          · exact hLR_disj _ _ h2.symm
          · exact hj'.2 (hR_inj h1).symm
          · exact hLR_disj _ _ h2.symm
        · exfalso
          rcases ha0_both.1 with (⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩) | (⟨h1, _⟩ | ⟨_, h2 | h2⟩) | ⟨j', hj', ⟨h1, _⟩ | ⟨_, h2⟩⟩
          · exact fin3_add_two_ne a0' (h ▸ hL_inj h2)
          · exact (fin3_add_one_ne_two a0').symm (h ▸ hL_inj h2)
          · exact hLR_disj _ _ h2.symm
          · exact hLR_disj _ _ h2.symm
          · exact b2'.property (hR_inj h1).symm
          · exact hLR_disj _ _ h2.symm
          · exact hLR_disj _ _ h2.symm
          · exact hj'.1 (hR_inj h1).symm
          · exact hLR_disj _ _ h2.symm
      subst ha0_eq
      have hb1_eq : b1 = b1' := by
        have h1 : b1 = b1' ∨ b1 = b2'.val := (hpair b1).mp (Or.inl rfl)
        refine h1.resolve_right fun hb1b2 => ?_
        have hadj : (mk2 ⟨a0, b1', b2', g'⟩).Adj (R b2'.val) (L (a0 + 1)) :=
          hb1b2 ▸ heq ▸ Or.inl (Or.inl ⟨rfl, Or.inr rfl⟩)
        rcases hadj with (⟨h1, _⟩ | ⟨_, h2 | h2⟩) | (⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩) | ⟨j', hj', ⟨h1, _⟩ | ⟨_, h2⟩⟩
        · exact b2'.property (hR_inj h1)
        · exact hLR_disj _ _ h2.symm
        · exact hLR_disj _ _ h2.symm
        · exact fin3_add_one_ne a0 (hL_inj h2)
        · exact fin3_add_one_ne_two a0 (hL_inj h2)
        · exact hLR_disj _ _ h2.symm
        · exact hLR_disj _ _ h2.symm
        · exact hj'.2 (hR_inj h1).symm
        · exact hLR_disj _ _ h2.symm
      subst hb1_eq
      have hb2_eq : b2 = b2' := by
        apply Subtype.ext
        exact ((hpair b2.val).mp (Or.inr rfl)).resolve_left b2.property
      subst hb2_eq
      have hg : g = g' := by
        funext ⟨j, h1, h2⟩
        have hadj : (mk2 ⟨a0, b1, b2, g'⟩).Adj (R j) (L (g ⟨j, h1, h2⟩)) :=
          heq ▸ Or.inr (Or.inr ⟨j, ⟨h1, h2⟩, Or.inl ⟨rfl, rfl⟩⟩)
        rcases hadj with (⟨he, _⟩ | ⟨_, he | he⟩) | (⟨he, _⟩ | ⟨_, he | he⟩) | ⟨j', hj', ⟨he1, he2⟩ | ⟨_, he2⟩⟩
        · exact absurd (hR_inj he) h1
        · exact absurd he.symm (hLR_disj _ _)
        · exact absurd he.symm (hLR_disj _ _)
        · exact absurd (hR_inj he) h2
        · exact absurd he.symm (hLR_disj _ _)
        · exact absurd he.symm (hLR_disj _ _)
        · have hjj : j = j' := hR_inj he1; subst hjj; exact hL_inj he2
        · exact absurd he2.symm (hLR_disj _ _)
      subst hg; rfl
  have hle := card_le_spanTreeCount (Sum.elim mk1 mk2) hφ_inj (fun x => by cases x with | inl t => exact hmk1_tree t | inr t => exact hmk2_tree t)
  have hcard1 : Fintype.card T1 = m * 3 ^ (m - 1) := by
    simp only [T1, Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin]
    have hc : ∀ b0 : Fin m, Fintype.card {j : Fin m // j ≠ b0} = m - 1 := fun b0 => by
      have hsub : Finset.univ.filter (fun j : Fin m => j ≠ b0) = Finset.univ.erase b0 := by
        ext j; simp
      rw [Fintype.card_subtype, hsub, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
    simp [hc]
  have hcard2 : Fintype.card T2 = 3 * (m * ((m - 1) * 3 ^ (m - 2))) := by
    simp only [T2, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin]
    have hc1 : ∀ b1 : Fin m, Fintype.card {j : Fin m // j ≠ b1} = m - 1 := fun b1 => by
      have hsub : Finset.univ.filter (fun j : Fin m => j ≠ b1) = Finset.univ.erase b1 := by
        ext j; simp
      rw [Fintype.card_subtype, hsub, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
    have hc2 : ∀ (b1 : Fin m) (b2 : {j : Fin m // j ≠ b1}),
        Fintype.card {j : Fin m // j ≠ b1 ∧ j ≠ b2.val} = m - 2 := fun b1 b2 => by
      have hsub : (Finset.univ.filter (fun j : Fin m => j ≠ b1 ∧ j ≠ b2.val)) = Finset.univ \ {b1, b2.val} := by
        ext j; simp [not_or]
      rw [Fintype.card_subtype, hsub, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin, Finset.card_pair b2.property.symm]
    simp [hc1, hc2]
  have hpow : 3 ^ (m - 1) = 3 * 3 ^ (m - 2) := by
    have : m - 1 = (m - 2) + 1 := by omega
    rw [this, pow_succ, mul_comm]
  have htotal : m ^ 2 * 3 ^ (m - 1) = Fintype.card (T1 ⊕ T2) := by
    rw [Fintype.card_sum, hcard1, hcard2]
    have hmul : m ^ 2 = m + m * (m - 1) := by
      zify [show 1 ≤ m by omega]; ring
    rw [hmul, add_mul, hpow]
    ring
  have hnm : n - 4 = m - 1 := by omega
  rw [hnm, htotal]
  exact hle

/- Part 4B-1: Rooted tree parent map and Prism6 (n = 6) 3-connectivity and tree bound <= 75. -/
private lemma tree_parent_map {n : ℕ} (hn : 0 < n) {H : SimpleGraph (Fin n)} (hH : H.IsTree) :
    let r0 : Fin n := ⟨0, hn⟩
    ∃ (par : Fin n → Fin n) (dep : Fin n → ℕ),
      par r0 = r0 ∧ dep r0 = 0 ∧
      (∀ v, v ≠ r0 → H.Adj v (par v) ∧ dep (par v) + 1 = dep v) ∧
      (∀ v, dep v < n) ∧
      (∀ x y, H.Adj x y ↔ (x ≠ r0 ∧ par x = y) ∨ (y ≠ r0 ∧ par y = x)) ∧
      (∀ v, par^[n - 1] v = r0) := by
  classical
  intro r0
  let p : ∀ v : Fin n, H.Walk v r0 := fun v => (hH.existsUnique_path v r0).choose
  have hp_path : ∀ v, (p v).IsPath := fun v => (hH.existsUnique_path v r0).choose_spec.1
  have hp_uniq : ∀ v (q : H.Walk v r0), q.IsPath → q = p v :=
    fun v q hq => (hH.existsUnique_path v r0).choose_spec.2 q hq
  let dep : Fin n → ℕ := fun v => (p v).length
  let par : Fin n → Fin n := fun v =>
    match p v with
    | .nil => r0
    | @SimpleGraph.Walk.cons _ _ _ w _ _ _ => w
  have hp0 : p r0 = SimpleGraph.Walk.nil := (hp_uniq r0 SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil).symm
  have hpar0 : par r0 = r0 := by dsimp only [par]; rw [hp0]
  have hdep0 : dep r0 = 0 := by dsimp only [dep]; rw [hp0]; rfl
  have hstep : ∀ v, v ≠ r0 → H.Adj v (par v) ∧ dep (par v) + 1 = dep v := by
    intro v hv
    cases hpv : p v with
    | nil => exact absurd rfl hv
    | @cons _ w _ hvw p' =>
      have hpar_eq : par v = w := by dsimp only [par]; rw [hpv]
      have hp' : p'.IsPath := by
        have h := hp_path v; rw [hpv] at h; exact h.of_cons
      have hpw : p' = p w := hp_uniq w p' hp'
      refine ⟨hpar_eq ▸ hvw, ?_⟩
      dsimp only [dep]
      rw [hpar_eq, ← hpw, hpv]
      simp
  have hdeplt : ∀ v, dep v < n := by
    intro v
    have h1 := (hp_path v).support_nodup.length_le_card
    rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at h1
    dsimp only [dep]; omega
  have hadj_iff : ∀ x y, H.Adj x y ↔ (x ≠ r0 ∧ par x = y) ∨ (y ≠ r0 ∧ par y = x) := by
    intro x y
    constructor
    · intro hxy
      by_cases hy : y ∈ (p x).support
      · left
        have hx0 : x ≠ r0 := by
          rintro rfl
          rw [hp0, SimpleGraph.Walk.support_nil, List.mem_singleton] at hy
          exact hxy.ne hy.symm
        refine ⟨hx0, ?_⟩
        have hq1 : ((p x).takeUntil y hy).IsPath := (hp_path x).takeUntil hy
        have hq2 : (SimpleGraph.Walk.cons hxy SimpleGraph.Walk.nil).IsPath :=
          SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hxy.ne])
        have hqeq : (p x).takeUntil y hy = SimpleGraph.Walk.cons hxy SimpleGraph.Walk.nil :=
          (hH.existsUnique_path x y).unique hq1 hq2
        have hpx : p x = SimpleGraph.Walk.cons hxy ((p x).dropUntil y hy) := by
          have hs := (p x).take_spec hy
          rw [hqeq] at hs
          simpa using hs.symm
        dsimp only [par]; rw [hpx]
      · right
        have hpy : p y = SimpleGraph.Walk.cons hxy.symm (p x) :=
          (hp_uniq y (SimpleGraph.Walk.cons hxy.symm (p x))
            (SimpleGraph.Walk.IsPath.cons (hp_path x) hy)).symm
        have hy0 : y ≠ r0 := by
          rintro rfl; rw [hp0] at hpy; cases hpy
        refine ⟨hy0, ?_⟩
        dsimp only [par]; rw [hpy]
    · rintro (⟨hx0, rfl⟩ | ⟨hy0, rfl⟩)
      · exact (hstep x hx0).1
      · exact (hstep y hy0).1.symm
  have hiter : ∀ k v, dep v ≤ k → par^[k] v = r0 := by
    intro k
    induction k with
    | zero =>
      intro v hv
      have : (p v).length = 0 := by dsimp [dep] at hv; omega
      exact SimpleGraph.Walk.eq_of_length_eq_zero this
    | succ k ih =>
      intro v hv
      rw [Function.iterate_succ_apply]
      by_cases hv0 : v = r0
      · subst hv0; rw [hpar0]; exact ih r0 (by rw [hdep0]; omega)
      · exact ih (par v) (by have := (hstep v hv0).2; omega)
  exact ⟨par, dep, hpar0, hdep0, hstep, hdeplt, hadj_iff, fun v => hiter (n - 1) v (by have := hdeplt v; omega)⟩

private def prism6Nbrs (x : Fin 6) (i : Fin 3) : Fin 6 :=
  match x.val, i.val with
  | 0, 0 => 1 | 0, 1 => 2 | 0, _ => 3
  | 1, 0 => 0 | 1, 1 => 2 | 1, _ => 4
  | 2, 0 => 0 | 2, 1 => 1 | 2, _ => 5
  | 3, 0 => 4 | 3, 1 => 5 | 3, _ => 0
  | 4, 0 => 3 | 4, 1 => 5 | 4, _ => 1
  | _, 0 => 3 | _, 1 => 4 | _, _ => 2

private def Prism6 : SimpleGraph (Fin 6) where
  Adj u v :=
    (u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨
    (3 ≤ u.val ∧ 3 ≤ v.val ∧ u ≠ v) ∨
    u.val + 3 = v.val ∨ v.val + 3 = u.val
  symm := ⟨by
    rintro u v (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | h | h)
    · exact Or.inl ⟨h2, h1, h3.symm⟩
    · exact Or.inr (Or.inl ⟨h2, h1, h3.symm⟩)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))⟩
  loopless := ⟨by
    rintro u (⟨_, _, h⟩ | ⟨_, _, h⟩ | h | h)
    · exact h rfl
    · exact h rfl
    · omega
    · omega⟩

private instance : DecidableRel Prism6.Adj := fun u v => by
  unfold Prism6; dsimp only; infer_instance

private lemma prism6Nbrs_iff : ∀ x y : Fin 6, Prism6.Adj x y ↔ ∃ i : Fin 3, prism6Nbrs x i = y := by
  decide

private lemma prism6_three_step :
    ∀ s1 s2 u v : Fin 6, u ≠ s1 → u ≠ s2 → v ≠ s1 → v ≠ s2 →
      u = v ∨ Prism6.Adj u v ∨
      (∃ i : Fin 3, let a := prism6Nbrs u i; a ≠ s1 ∧ a ≠ s2 ∧ Prism6.Adj a v) ∨
      (∃ i j : Fin 3, let a := prism6Nbrs u i; let b := prism6Nbrs v j;
        a ≠ s1 ∧ a ≠ s2 ∧ b ≠ s1 ∧ b ≠ s2 ∧ Prism6.Adj a b) := by
  decide

private lemma prism6_threeConn : IsThreeConnected Prism6 := by
  refine ⟨by omega, fun S hS => ?_⟩
  have hS_pair : (S = ∅) ∨ (∃ s1 s2 : Fin 6, s1 ∈ S ∧ s2 ∈ S ∧ ∀ x ∈ S, x = s1 ∨ x = s2) := by
    by_cases h0 : S.card = 0
    · exact Or.inl (Finset.card_eq_zero.mp h0)
    · right
      obtain ⟨s1, hs1⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      by_cases h1 : (S.erase s1).card = 0
      · refine ⟨s1, s1, hs1, hs1, fun x hx => Or.inl ?_⟩
        by_contra hne
        exact Finset.notMem_empty x (Finset.card_eq_zero.mp h1 ▸ Finset.mem_erase.mpr ⟨hne, hx⟩)
      · obtain ⟨s2, hs2⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h1)
        refine ⟨s1, s2, hs1, Finset.mem_of_mem_erase hs2, fun x hx => ?_⟩
        by_cases hx1 : x = s1
        · exact Or.inl hx1
        · right
          have hcard1 : (S.erase s1).card = 1 := by
            have hcer := Finset.card_erase_of_mem hs1
            omega
          obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hcard1
          have hx' : x ∈ S.erase s1 := Finset.mem_erase.mpr ⟨hx1, hx⟩
          rw [ht, Finset.mem_singleton] at hx' hs2
          exact hx'.trans hs2.symm
  have hne_c : ∃ x0 : Fin 6, x0 ∉ S := by
    have hlt : S.card < (Finset.univ : Finset (Fin 6)).card := by simp; omega
    obtain ⟨x0, _, hx0⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨x0, hx0⟩
  obtain ⟨x0, hx0⟩ := hne_c
  refine @SimpleGraph.Connected.mk _ _ ?_ ⟨⟨x0, hx0⟩⟩
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  have hget : ∃ s1 s2 : Fin 6, u ≠ s1 ∧ u ≠ s2 ∧ v ≠ s1 ∧ v ≠ s2 ∧
      (∀ w : Fin 6, w ≠ s1 → w ≠ s2 → w ∉ (S : Set (Fin 6))) := by
    rcases hS_pair with rfl | ⟨s1, s2, hs1, hs2, hsub⟩
    · have hlt : ({u, v} : Finset (Fin 6)).card < (Finset.univ : Finset (Fin 6)).card := by
        have := Finset.card_le_two (a := u) (b := v); simp; omega
      obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      exact ⟨w, w, fun h => hw.1 h.symm, fun h => hw.1 h.symm, fun h => hw.2 h.symm, fun h => hw.2 h.symm,
        fun _ _ _ hm => by simp at hm⟩
    · exact ⟨s1, s2, fun h => hu (h ▸ hs1), fun h => hu (h ▸ hs2),
        fun h => hv (h ▸ hs1), fun h => hv (h ▸ hs2),
        fun w h1 h2 hm => (hsub w (Finset.mem_coe.mp hm)).elim h1 h2⟩
  obtain ⟨s1, s2, hu1, hu2, hv1, hv2, hnotS⟩ := hget
  rcases prism6_three_step s1 s2 u v hu1 hu2 hv1 hv2 with rfl | huv | ⟨i, ha1, ha2, hav⟩ | ⟨i, j, ha1, ha2, hb1, hb2, hab⟩
  · exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable huv
  · have haS : prism6Nbrs u i ∉ (S : Set (Fin 6)) := hnotS _ ha1 ha2
    have hua : Prism6.Adj u (prism6Nbrs u i) := (prism6Nbrs_iff u _).mpr ⟨i, rfl⟩
    exact (SimpleGraph.Adj.reachable (G := Prism6.induce (S : Set (Fin 6))ᶜ)
      (u := ⟨u, hu⟩) (v := ⟨prism6Nbrs u i, haS⟩) hua).trans
      (SimpleGraph.Adj.reachable (G := Prism6.induce (S : Set (Fin 6))ᶜ)
        (u := ⟨prism6Nbrs u i, haS⟩) (v := ⟨v, hv⟩) hav)
  · have haS : prism6Nbrs u i ∉ (S : Set (Fin 6)) := hnotS _ ha1 ha2
    have hbS : prism6Nbrs v j ∉ (S : Set (Fin 6)) := hnotS _ hb1 hb2
    have hua : Prism6.Adj u (prism6Nbrs u i) := (prism6Nbrs_iff u _).mpr ⟨i, rfl⟩
    have hbv : Prism6.Adj (prism6Nbrs v j) v := ((prism6Nbrs_iff v _).mpr ⟨j, rfl⟩).symm
    exact ((SimpleGraph.Adj.reachable (G := Prism6.induce (S : Set (Fin 6))ᶜ)
      (u := ⟨u, hu⟩) (v := ⟨prism6Nbrs u i, haS⟩) hua).trans
      (SimpleGraph.Adj.reachable (G := Prism6.induce (S : Set (Fin 6))ᶜ)
        (u := ⟨prism6Nbrs u i, haS⟩) (v := ⟨prism6Nbrs v j, hbS⟩) hab)).trans
      (SimpleGraph.Adj.reachable (G := Prism6.induce (S : Set (Fin 6))ᶜ)
        (u := ⟨prism6Nbrs v j, hbS⟩) (v := ⟨v, hv⟩) hbv)

private def prism6Step (k : Fin 243) (v : Fin 6) : Fin 6 :=
  if v.val = 0 then 0
  else prism6Nbrs v ⟨(k.val / 3 ^ (v.val - 1)) % 3, Nat.mod_lt _ (by omega)⟩

private def prism6Good : Finset (Fin 243) :=
  Finset.univ.filter (fun k : Fin 243 => ∀ v : Fin 6, (prism6Step k)^[5] v = 0)

private lemma prism6Good_card : prism6Good.card ≤ 75 := by decide

private lemma prism6_spanTreeCount_le : spanTreeCount Prism6 ≤ 75 := by
  classical
  have hcode : ∀ H : {H : SimpleGraph (Fin 6) // H ≤ Prism6 ∧ H.IsTree},
      ∃ k : Fin 243, k ∈ prism6Good ∧
        (∀ x y : Fin 6, H.val.Adj x y ↔ (x ≠ 0 ∧ prism6Step k x = y) ∨ (y ≠ 0 ∧ prism6Step k y = x)) := by
    rintro ⟨H, hHle, hHtree⟩
    obtain ⟨par, _, hpar0, _, hstep, _, hadj_iff, hiter⟩ := tree_parent_map (n := 6) (by omega) hHtree
    have hex_c : ∀ j : Fin 5, ∃ i : Fin 3, prism6Nbrs j.succ i = par j.succ := fun j =>
      (prism6Nbrs_iff j.succ (par j.succ)).mp (hHle (hstep j.succ (Fin.succ_ne_zero j)).1)
    choose c hc using hex_c
    let k : Fin 243 := ⟨(c 0).val + 3 * ((c 1).val + 3 * ((c 2).val + 3 * ((c 3).val + 3 * (c 4).val))),
      by have := (c 0).isLt; have := (c 1).isLt; have := (c 2).isLt; have := (c 3).isLt; have := (c 4).isLt; omega⟩
    have hstep_eq : prism6Step k = par := by
      funext v
      have hc0 := (c 0).isLt; have hc1 := (c 1).isLt; have hc2 := (c 2).isLt
      have hc3 := (c 3).isLt; have hc4 := (c 4).isLt
      fin_cases v
      · simpa [prism6Step] using hpar0.symm
      · change prism6Nbrs (Fin.succ 0) _ = par (Fin.succ 0); rw [← hc 0]; congr 1; apply Fin.ext; dsimp [k]; omega
      · change prism6Nbrs (Fin.succ 1) _ = par (Fin.succ 1); rw [← hc 1]; congr 1; apply Fin.ext; dsimp [k]; omega
      · change prism6Nbrs (Fin.succ 2) _ = par (Fin.succ 2); rw [← hc 2]; congr 1; apply Fin.ext; dsimp [k]; omega
      · change prism6Nbrs (Fin.succ 3) _ = par (Fin.succ 3); rw [← hc 3]; congr 1; apply Fin.ext; dsimp [k]; omega
      · change prism6Nbrs (Fin.succ 4) _ = par (Fin.succ 4); rw [← hc 4]; congr 1; apply Fin.ext; dsimp [k]; omega
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v => by rw [hstep_eq]; exact hiter v⟩, ?_⟩
    intro x y
    rw [hstep_eq]
    exact hadj_iff x y
  choose ψ hψ_mem hψ_adj using hcode
  have hψ_inj : Function.Injective ψ := by
    intro H1 H2 heq
    apply Subtype.ext
    ext x y
    rw [hψ_adj H1 x y, heq, ← hψ_adj H2 x y]
  exact (spanTreeCount_le_card ψ hψ_inj hψ_mem).trans prism6Good_card

/- Part 4B-2: Wheel (6 + t) 3-connectivity, (2, 1)-free word bound <= 377 * 3^t, and final assembly. -/
private def rim {r : ℕ} (i : Fin r) : Fin (r + 1) := ⟨i.val + 1, by omega⟩

private def rimNext {r : ℕ} (hr : 3 ≤ r) (i : Fin r) : Fin r :=
  ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩

private def rimPrev {r : ℕ} (hr : 3 ≤ r) (i : Fin r) : Fin r :=
  ⟨(i.val + r - 1) % r, Nat.mod_lt _ (by omega)⟩

private lemma rim_injective {r : ℕ} : Function.Injective (@rim r) := by
  intro i j h
  have := congrArg Fin.val h; dsimp [rim] at this
  exact Fin.ext (by omega)

private lemma rim_ne_zero {r : ℕ} (i : Fin r) : rim i ≠ (0 : Fin (r + 1)) := by
  intro h; have := congrArg Fin.val h; dsimp [rim] at this; omega

private lemma rimPrev_next_val {r : ℕ} (hr : 3 ≤ r) (i : Fin r) :
    ((rimPrev hr i).val + 1) % r = i.val := by
  dsimp [rimPrev]
  by_cases h0 : i.val = 0
  · have h1 : (0 + r - 1) % r = r - 1 := by rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [h0, h1, show r - 1 + 1 = r by omega, Nat.mod_self]
  · have h1 : (i.val + r - 1) % r = i.val - 1 := by
      have : i.val + r - 1 = (i.val - 1) + r := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : i.val - 1 + 1 = i.val := by omega
    rw [h2, Nat.mod_eq_of_lt i.isLt]

private lemma rimPrev_ne_next {r : ℕ} (hr : 3 ≤ r) (i : Fin r) :
    rimPrev hr i ≠ rimNext hr i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [rimPrev, rimNext] at hv
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · rw [h0] at hv
    have h1 : (0 + r - 1) % r = r - 1 := by rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
    have h2 : (0 + 1) % r = 1 := Nat.mod_eq_of_lt (by omega)
    omega
  · by_cases hlast : i.val + 1 = r
    · have h1 : (i.val + r - 1) % r = i.val - 1 := by
        have : i.val + r - 1 = (i.val - 1) + r := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (i.val + 1) % r = 0 := by rw [hlast, Nat.mod_self]
      omega
    · have h1 : (i.val + r - 1) % r = i.val - 1 := by
        have : i.val + r - 1 = (i.val - 1) + r := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (i.val + 1) % r = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      omega

private def Wheel (r : ℕ) (hr : 3 ≤ r) : SimpleGraph (Fin (r + 1)) where
  Adj u v :=
    (u.val = 0 ∧ v.val ≠ 0) ∨ (v.val = 0 ∧ u.val ≠ 0) ∨
    ∃ i j : Fin r, u = rim i ∧ v = rim j ∧ ((i.val + 1) % r = j.val ∨ (j.val + 1) % r = i.val)
  symm := ⟨by
    rintro u v (h | h | ⟨i, j, hu, hv, h1 | h1⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨j, i, hv, hu, Or.inr h1⟩)
    · exact Or.inr (Or.inr ⟨j, i, hv, hu, Or.inl h1⟩)⟩
  loopless := ⟨by
    rintro u (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨i, j, hu, hv, h1 | h1⟩)
    · exact h2 h1
    · exact h2 h1
    · have hij : i = j := rim_injective (hu.symm.trans hv)
      subst hij
      by_cases hl : i.val + 1 = r
      · rw [hl, Nat.mod_self] at h1; omega
      · rw [Nat.mod_eq_of_lt (by have := i.isLt; omega)] at h1; omega
    · have hij : i = j := rim_injective (hu.symm.trans hv)
      subst hij
      by_cases hl : i.val + 1 = r
      · rw [hl, Nat.mod_self] at h1; omega
      · rw [Nat.mod_eq_of_lt (by have := i.isLt; omega)] at h1; omega⟩

private lemma wheel_adj_rim_iff {r : ℕ} (hr : 3 ≤ r) (i : Fin r) (v : Fin (r + 1)) :
    (Wheel r hr).Adj (rim i) v ↔ v = 0 ∨ v = rim (rimPrev hr i) ∨ v = rim (rimNext hr i) := by
  constructor
  · rintro (⟨h0, _⟩ | ⟨h0, _⟩ | ⟨i', j', hi', rfl, h1 | h1⟩)
    · dsimp [rim] at h0; omega
    · exact Or.inl (Fin.ext h0)
    · have heq : i = i' := rim_injective hi'; subst heq
      exact Or.inr (Or.inr (congrArg rim (Fin.ext h1.symm)))
    · have heq : i = i' := rim_injective hi'; subst heq
      right; left; apply congrArg rim; apply Fin.ext
      dsimp [rimPrev]
      have hj := j'.isLt
      by_cases h0 : j'.val + 1 = r
      · rw [h0, Nat.mod_self] at h1
        rw [← h1, show 0 + r - 1 = r - 1 by omega, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h1
        have : i.val + r - 1 = j'.val + r := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  · rintro (rfl | rfl | rfl)
    · exact Or.inr (Or.inl ⟨rfl, by dsimp [rim]; omega⟩)
    · exact Or.inr (Or.inr ⟨i, rimPrev hr i, rfl, rfl, Or.inr (rimPrev_next_val hr i)⟩)
    · exact Or.inr (Or.inr ⟨i, rimNext hr i, rfl, rfl, Or.inl rfl⟩)

private lemma wheel_threeConn {r : ℕ} (hr : 3 ≤ r) : IsThreeConnected (Wheel r hr) := by
  refine ⟨by omega, fun S hS => ?_⟩
  by_cases h0S : (0 : Fin (r + 1)) ∈ S
  · have hEr : (S.erase 0).card ≤ 1 := by
      rw [Finset.card_erase_of_mem h0S]; omega
    have hex_s0 : ∃ s0 : Fin r, ∀ i : Fin r, i ≠ s0 → rim i ∉ S := by
      by_cases he : (S.erase 0).card = 0
      · refine ⟨⟨0, by omega⟩, fun i _ hm => ?_⟩
        exact Finset.notMem_empty (rim i) (Finset.card_eq_zero.mp he ▸ Finset.mem_erase.mpr ⟨rim_ne_zero i, hm⟩)
      · obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero he)
        have hxne0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
        have hxval : 0 < x.val := Nat.pos_of_ne_zero (fun h => hxne0 (Fin.ext h))
        refine ⟨⟨x.val - 1, by omega⟩, fun i hi hm => ?_⟩
        have hcard1 : (S.erase 0).card = 1 := by omega
        obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hcard1
        have h1 : rim i ∈ S.erase 0 := Finset.mem_erase.mpr ⟨rim_ne_zero i, hm⟩
        rw [ht, Finset.mem_singleton] at h1 hx
        have heq : rim i = x := h1.trans hx.symm
        apply hi; apply Fin.ext; dsimp only; have := congrArg Fin.val heq; dsimp [rim] at this; omega
    obtain ⟨s0, hs0⟩ := hex_s0
    let step : ℕ → Fin r := fun k => ⟨(s0.val + 1 + k) % r, Nat.mod_lt _ (by omega)⟩
    have hstep_ne : ∀ k, k < r - 1 → step k ≠ s0 := by
      intro k hk heq
      have hv := congrArg Fin.val heq; dsimp [step] at hv
      have hs0lt := s0.isLt
      by_cases hlt : s0.val + 1 + k < r
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have hsub : s0.val + 1 + k = (s0.val + 1 + k - r) + r := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hstep0_not : rim (step 0) ∉ (S : Set (Fin (r + 1))) := fun h =>
      hs0 (step 0) (hstep_ne 0 (by omega)) (Finset.mem_coe.mp h)
    refine @SimpleGraph.Connected.mk _ _ ?_ ⟨⟨rim (step 0), hstep0_not⟩⟩
    have hreach_step : ∀ k (hk : k < r - 1),
        ((Wheel r hr).induce (S : Set (Fin (r + 1)))ᶜ).Reachable
          ⟨rim (step 0), hstep0_not⟩
          ⟨rim (step k), fun h => hs0 (step k) (hstep_ne k hk) (Finset.mem_coe.mp h)⟩ := by
      intro k
      induction k with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hadj : (Wheel r hr).Adj (rim (step k)) (rim (step (k + 1))) := by
          refine Or.inr (Or.inr ⟨step k, step (k + 1), rfl, rfl, Or.inl ?_⟩)
          dsimp [step]
          rw [Nat.mod_add_mod, add_assoc]
        exact hprev.trans (SimpleGraph.Adj.reachable (G := (Wheel r hr).induce (S : Set (Fin (r + 1)))ᶜ)
          (u := ⟨rim (step k), fun h => hs0 (step k) (hstep_ne k (by omega)) (Finset.mem_coe.mp h)⟩)
          (v := ⟨rim (step (k + 1)), fun h => hs0 (step (k + 1)) (hstep_ne (k + 1) hk) (Finset.mem_coe.mp h)⟩) hadj)
    have hreach_any : ∀ x : ((S : Set (Fin (r + 1)))ᶜ : Set (Fin (r + 1))),
        ((Wheel r hr).induce (S : Set (Fin (r + 1)))ᶜ).Reachable ⟨rim (step 0), hstep0_not⟩ x := by
      rintro ⟨v, hv⟩
      have hvne0 : v ≠ 0 := fun h => hv (Finset.mem_coe.mpr (h ▸ h0S))
      have hvpos : 0 < v.val := Nat.pos_of_ne_zero (fun h => hvne0 (Fin.ext h))
      let i : Fin r := ⟨v.val - 1, by omega⟩
      have hvi : v = rim i := Fin.ext (by dsimp [rim, i]; omega)
      by_cases his0 : i = s0
      · have hv_eq : v = rim s0 := hvi.trans (congrArg rim his0)
        have hadj : (Wheel r hr).Adj (rim (step 0)) v := by
          rw [hv_eq]
          exact Or.inr (Or.inr ⟨step 0, s0, rfl, rfl, Or.inr (by dsimp [step])⟩)
        exact SimpleGraph.Adj.reachable hadj
      · let k : ℕ := if s0.val < i.val then i.val - s0.val - 1 else i.val + r - s0.val - 1
        have hk : k < r - 1 := by
          have hi := i.isLt; have hs := s0.isLt
          have hne : i.val ≠ s0.val := fun h => his0 (Fin.ext h)
          dsimp [k]; split_ifs <;> omega
        have hstepk : step k = i := by
          apply Fin.ext; dsimp [step, k]
          have hi := i.isLt; have hs := s0.isLt
          have hne : i.val ≠ s0.val := fun h => his0 (Fin.ext h)
          split_ifs with hlt
          · have : s0.val + 1 + (i.val - s0.val - 1) = i.val := by omega
            rw [this, Nat.mod_eq_of_lt hi]
          · have : s0.val + 1 + (i.val + r - s0.val - 1) = i.val + r := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        have hreach := hreach_step k hk
        have hveq : (⟨rim (step k), fun h => hs0 (step k) (hstep_ne k hk) (Finset.mem_coe.mp h)⟩ :
            ((S : Set (Fin (r + 1)))ᶜ : Set (Fin (r + 1)))) = ⟨v, hv⟩ :=
          Subtype.ext (by dsimp only; rw [hstepk, ← hvi])
        exact hveq ▸ hreach
    intro a b; exact (hreach_any a).symm.trans (hreach_any b)
  · refine @SimpleGraph.Connected.mk _ _ ?_ ⟨⟨0, h0S⟩⟩
    have hreach0 : ∀ x : ((S : Set (Fin (r + 1)))ᶜ : Set (Fin (r + 1))),
        ((Wheel r hr).induce (S : Set (Fin (r + 1)))ᶜ).Reachable ⟨0, h0S⟩ x := by
      rintro ⟨v, hv⟩
      by_cases hv0 : v = 0
      · subst hv0; exact SimpleGraph.Reachable.refl _
      · have hadj : (Wheel r hr).Adj 0 v := Or.inl ⟨rfl, fun h => hv0 (Fin.ext h)⟩
        exact SimpleGraph.Adj.reachable hadj
    intro a b; exact (hreach0 a).symm.trans (hreach0 b)

private def No21 (k : ℕ) : Finset (Fin k → Fin 3) :=
  Finset.univ.filter (fun w => ∀ i : Fin k, (hi : i.val + 1 < k) → ¬ (w i = 2 ∧ w ⟨i.val + 1, hi⟩ = 1))

private def uv : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | k + 1 => let p := uv k; (2 * p.1 + p.2, p.1 + p.2)

private lemma no21_uv_le : ∀ k : ℕ,
    ((No21 (k + 1)).filter (fun w => w (Fin.last k) ≠ 2)).card ≤ (uv (k + 1)).1 ∧
    ((No21 (k + 1)).filter (fun w => w (Fin.last k) = 2)).card ≤ (uv (k + 1)).2 := by
  intro k
  induction k with
  | zero =>
    constructor <;> decide
  | succ k ih =>
    let F := No21 (k + 2)
    have hinit_mem : ∀ w ∈ F, Fin.init w ∈ No21 (k + 1) := by
      intro w hw
      have hno := (Finset.mem_filter.mp hw).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
      simpa [Fin.init] using hno i.castSucc (by simp; omega)
    have hinit_inj_val : ∀ (a : Fin 3),
        (F.filter (fun w => w (Fin.last (k + 1)) = a)).card ≤ (No21 (k + 1)).card := by
      intro a
      refine Finset.card_le_card_of_injOn Fin.init (fun w hw => hinit_mem w (Finset.mem_filter.mp hw).1) ?_
      intro w1 hw1 w2 hw2 hinit
      funext i
      by_cases hi : i = Fin.last (k + 1)
      · rw [hi, (Finset.mem_filter.mp hw1).2, (Finset.mem_filter.mp hw2).2]
      · have hilt : i.val < k + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun h => hi (Fin.ext h))
        have := congrFun hinit ⟨i.val, hilt⟩
        simpa [Fin.init] using this
    have hinit_inj_1 :
        (F.filter (fun w => w (Fin.last (k + 1)) = 1)).card ≤
        ((No21 (k + 1)).filter (fun w => w (Fin.last k) ≠ 2)).card := by
      refine Finset.card_le_card_of_injOn Fin.init ?_ ?_
      · intro w hw
        have hwF := (Finset.mem_filter.mp hw).1
        have hw1 := (Finset.mem_filter.mp hw).2
        refine Finset.mem_filter.mpr ⟨hinit_mem w hwF, fun h2 => ?_⟩
        have hno := (Finset.mem_filter.mp hwF).2 ⟨k, by omega⟩ (by dsimp; omega)
        exact hno ⟨by simpa [Fin.init, Fin.last] using h2, by simpa [Fin.last] using hw1⟩
      · intro w1 hw1 w2 hw2 hinit
        funext i
        by_cases hi : i = Fin.last (k + 1)
        · rw [hi, (Finset.mem_filter.mp hw1).2, (Finset.mem_filter.mp hw2).2]
        · have hilt : i.val < k + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun h => hi (Fin.ext h))
          have := congrFun hinit ⟨i.val, hilt⟩
          simpa [Fin.init] using this
    have htot_prev : (No21 (k + 1)).card ≤ (uv (k + 1)).1 + (uv (k + 1)).2 := by
      have hsplit := Finset.card_filter_add_card_filter_not (s := No21 (k + 1)) (fun w => w (Fin.last k) = 2)
      have hne : (No21 (k + 1)).filter (fun w => ¬ w (Fin.last k) = 2) =
          (No21 (k + 1)).filter (fun w => w (Fin.last k) ≠ 2) := rfl
      rw [hne] at hsplit
      omega
    have hne2_sub : F.filter (fun w => w (Fin.last (k + 1)) ≠ 2) ⊆
        F.filter (fun w => w (Fin.last (k + 1)) = 0) ∪ F.filter (fun w => w (Fin.last (k + 1)) = 1) := by
      intro w hw
      have hwF := (Finset.mem_filter.mp hw).1
      have hwne := (Finset.mem_filter.mp hw).2
      have h01 : w (Fin.last (k + 1)) = 0 ∨ w (Fin.last (k + 1)) = 1 := by
        have := (w (Fin.last (k + 1))).isLt
        rcases fin3_trichotomy 0 (w (Fin.last (k + 1))) with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h hwne
      rcases h01 with h0 | h1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwF, h0⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwF, h1⟩)
    have hne2_le : (F.filter (fun w => w (Fin.last (k + 1)) ≠ 2)).card ≤
        (F.filter (fun w => w (Fin.last (k + 1)) = 0)).card +
        (F.filter (fun w => w (Fin.last (k + 1)) = 1)).card :=
      (Finset.card_le_card hne2_sub).trans (Finset.card_union_le _ _)
    have h0le := hinit_inj_val 0
    have h2le := hinit_inj_val 2
    refine ⟨?_, ?_⟩
    · show (F.filter (fun w => w (Fin.last (k + 1)) ≠ 2)).card ≤ 2 * (uv (k + 1)).1 + (uv (k + 1)).2
      omega
    · show (F.filter (fun w => w (Fin.last (k + 1)) = 2)).card ≤ (uv (k + 1)).1 + (uv (k + 1)).2
      omega

private lemma no21_card_le (t : ℕ) : (No21 (6 + t)).card ≤ 377 * 3 ^ t := by
  have h6 : (No21 6).card ≤ 377 := by
    have h5 : ((No21 6).filter (fun w => w (Fin.last 5) ≠ 2)).card ≤ (uv 6).1 ∧
        ((No21 6).filter (fun w => w (Fin.last 5) = 2)).card ≤ (uv 6).2 := no21_uv_le 5
    have hsplit := Finset.card_filter_add_card_filter_not (s := No21 6) (fun w => w (Fin.last 5) = 2)
    have hne : (No21 6).filter (fun w => ¬ w (Fin.last 5) = 2) =
        (No21 6).filter (fun w => w (Fin.last 5) ≠ 2) := rfl
    rw [hne] at hsplit
    have huv6 : (uv 6).1 + (uv 6).2 = 377 := by decide
    omega
  let split : (Fin (6 + t) → Fin 3) → (Fin 6 → Fin 3) × (Fin t → Fin 3) := fun w =>
    (fun i => w ⟨i.val, by omega⟩, fun j => w ⟨6 + j.val, by omega⟩)
  have hle : (No21 (6 + t)).card ≤ (No21 6 ×ˢ (Finset.univ : Finset (Fin t → Fin 3))).card := by
    refine Finset.card_le_card_of_injOn split ?_ ?_
    · intro w hw
      refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
      exact (Finset.mem_filter.mp hw).2 ⟨i.val, by omega⟩ (by dsimp; omega)
    · intro w1 _ w2 _ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      funext k
      by_cases hk : k.val < 6
      · simpa [split] using congrFun h1 ⟨k.val, hk⟩
      · have hkt : k.val - 6 < t := by omega
        have hkeq : (⟨6 + (k.val - 6), by omega⟩ : Fin (6 + t)) = k := Fin.ext (by dsimp; omega)
        simpa [split, hkeq] using congrFun h2 ⟨k.val - 6, hkt⟩
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hle
  exact hle.trans (Nat.mul_le_mul_right _ h6)

private def wheelStep {r : ℕ} (hr : 3 ≤ r) (w : Fin r → Fin 3) (v : Fin (r + 1)) : Fin (r + 1) :=
  if h0 : v.val = 0 then 0
  else
    let i : Fin r := ⟨v.val - 1, by omega⟩
    if w i = 0 then 0 else if w i = 1 then rim (rimPrev hr i) else rim (rimNext hr i)

private lemma wheel_spanTreeCount_le (t : ℕ) :
    spanTreeCount (Wheel (6 + t) (by omega)) ≤ 377 * 3 ^ t := by
  classical
  let r := 6 + t
  have hr : 3 ≤ r := by omega
  have hcode : ∀ H : {H : SimpleGraph (Fin (r + 1)) // H ≤ Wheel r hr ∧ H.IsTree},
      ∃ w : Fin r → Fin 3, w ∈ No21 r ∧
        (∀ x y : Fin (r + 1), H.val.Adj x y ↔
          (x ≠ 0 ∧ wheelStep hr w x = y) ∨ (y ≠ 0 ∧ wheelStep hr w y = x)) := by
    rintro ⟨H, hHle, hHtree⟩
    obtain ⟨par, dep, hpar0, _, hstep, _, hadj_iff, _⟩ := tree_parent_map (n := r + 1) (by omega) hHtree
    let w : Fin r → Fin 3 := fun i =>
      if par (rim i) = 0 then 0 else if par (rim i) = rim (rimPrev hr i) then 1 else 2
    have hstep_eq : wheelStep hr w = par := by
      funext v
      by_cases hv0 : v.val = 0
      · have hveq : v = 0 := Fin.ext hv0
        subst hveq; simpa [wheelStep] using hpar0.symm
      · let i : Fin r := ⟨v.val - 1, by omega⟩
        have hvi : v = rim i := Fin.ext (by dsimp [rim, i]; omega)
        have hWadj : (Wheel r hr).Adj (rim i) (par (rim i)) :=
          hHle (hstep (rim i) (rim_ne_zero i)).1
        have hcases := (wheel_adj_rim_iff hr i (par (rim i))).mp hWadj
        have hstep_v : wheelStep hr w v =
            if w i = 0 then 0 else if w i = 1 then rim (rimPrev hr i) else rim (rimNext hr i) := by
          simp [wheelStep, hv0, i]
        rw [hstep_v, hvi]
        by_cases h0 : par (rim i) = 0
        · have hval : w i = 0 := by simp only [w, h0, ↓reduceIte]
          simp only [hval, h0]; rfl
        · by_cases h1 : par (rim i) = rim (rimPrev hr i)
          · have hval : w i = 1 := by simp only [w, h1, rim_ne_zero, ↓reduceIte]
            simp only [hval]; exact h1.symm
          · have h2 : par (rim i) = rim (rimNext hr i) := (hcases.resolve_left h0).resolve_left h1
            have hval : w i = 2 := by simp only [w, h0, h1, ↓reduceIte]
            simp only [hval]; exact h2.symm
    have hw_no21 : w ∈ No21 r := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ⟨hw2, hw1⟩ => ?_⟩
      let i' : Fin r := ⟨i.val + 1, hi⟩
      have hnext : rimNext hr i = i' := Fin.ext (by dsimp [rimNext, i']; exact Nat.mod_eq_of_lt hi)
      have hprev : rimPrev hr i' = i := Fin.ext (by
        dsimp [rimPrev, i']
        have : i.val + 1 + r - 1 = i.val + r := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])
      have hpar_i : par (rim i) = rim i' := by
        have h := congrFun hstep_eq (rim i)
        have hne : (rim i).val ≠ 0 := by dsimp [rim]; omega
        have hi_eq : (⟨(rim i).val - 1, by omega⟩ : Fin r) = i := Fin.ext (by dsimp [rim])
        simp only [wheelStep, hne, ↓reduceDIte, hi_eq, hw2] at h
        rw [← h, hnext]; rfl
      have hpar_i' : par (rim i') = rim i := by
        have h := congrFun hstep_eq (rim i')
        have hne : (rim i').val ≠ 0 := by dsimp [rim]; omega
        have hi'_eq : (⟨(rim i').val - 1, by omega⟩ : Fin r) = i' := Fin.ext (by dsimp [rim])
        have hw1' : w i' = 1 := hw1
        simp only [wheelStep, hne, ↓reduceDIte, hi'_eq, hw1'] at h
        rw [← h, hprev]; rfl
      have hd1 : dep (rim i') + 1 = dep (rim i) := by
        have := (hstep (rim i) (rim_ne_zero i)).2; rwa [hpar_i] at this
      have hd2 : dep (rim i) + 1 = dep (rim i') := by
        have := (hstep (rim i') (rim_ne_zero i')).2; rwa [hpar_i'] at this
      omega
    refine ⟨w, hw_no21, fun x y => ?_⟩
    rw [hstep_eq]; exact hadj_iff x y
  choose ψ hψ_mem hψ_adj using hcode
  have hψ_inj : Function.Injective ψ := by
    intro H1 H2 heq
    apply Subtype.ext
    ext x y
    rw [hψ_adj H1 x y, heq, ← hψ_adj H2 x y]
  exact (spanTreeCount_le_card ψ hψ_inj hψ_mem).trans (no21_card_le t)

private lemma main_H1 : OMA.R_mo_42187_R1.H1 := by
  intro n G h3 hmin hnp hnoPrism
  by_cases hn5 : n ≤ 5
  · exact False.elim (h1_of_le_five G hn5 h3 hmin hnp)
  · have hn6 : 6 ≤ n := by omega
    have hnoK5 : ¬ HasMinor G (⊤ : SimpleGraph (Fin 5)) := not_hasMinor_K5 G hn6 h3 hnoPrism
    have hK33 : HasMinor G K33 := by
      by_contra hnoK33
      exact hnp ⟨hnoK5, hnoK33⟩
    obtain ⟨a, b, ha_inj, hb_inj, hab_disj, hab_adj⟩ := exists_K33_subgraph G h3 hnoPrism hK33
    obtain ⟨L, hL_inj, hG_adj⟩ := exists_spanning_K3m G h3 hnoPrism a b ha_inj hb_inj hab_disj hab_adj
    have hlb : (n - 3) ^ 2 * 3 ^ (n - 4) ≤ spanTreeCount G :=
      spanTreeCount_ge_of_K3m G hn6 L hL_inj hG_adj
    by_cases hn6eq : n = 6
    · subst hn6eq
      refine ⟨Prism6, prism6_threeConn, ?_⟩
      have h75 := prism6_spanTreeCount_le
      have h81 : 81 ≤ spanTreeCount G := by simpa using hlb
      omega
    · have hn7 : 7 ≤ n := by omega
      obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 6 + t + 1 := ⟨n - 7, by omega⟩
      refine ⟨Wheel (6 + t) (by omega), wheel_threeConn (by omega), ?_⟩
      have hub := wheel_spanTreeCount_le t
      have hpow : 3 ^ (6 + t + 1 - 4) = 27 * 3 ^ t := by
        have : 6 + t + 1 - 4 = 3 + t := by omega
        rw [this, pow_add]; norm_num
      have hpos : 0 < 3 ^ t := pow_pos (by norm_num) t
      have h432 : 377 * 3 ^ t < (6 + t + 1 - 3) ^ 2 * 3 ^ (6 + t + 1 - 4) := by
        rw [hpow]
        have hsq : 16 ≤ (6 + t + 1 - 3) ^ 2 := by
          have : 4 ≤ 6 + t + 1 - 3 := by omega
          nlinarith
        nlinarith
      omega

end OMA.Mo42187H1

theorem OMA.solution : OMA.R_mo_42187_R1.H1 :=
  OMA.Mo42187H1.main_H1

