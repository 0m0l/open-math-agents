import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1_H1_R1

/-!
Split the bipartite remainder according to whether the larger side and the
smaller root neighborhood reach half the vertices. In both cases a
nonadjacent-pair bound limits the edges incident to each remainder side.
-/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : G.Coloring (Fin 3)) (u v : V) (S T : Set V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let R := Set.univ \ (N u ∪ N v)
    let a := fun i => (c.colorClass i).ncard
    G.CliqueFree 3 → 36 ≤ n → 3*n^2 < 25*e → 8*e ≤ n^2 →
    11240*(∑ x, d x^2)+931*n^3 < 14163*n*e →
    (∀ I : Set V, G.IsIndepSet I → 8*I.ncard < 3*n) →
    (∀ i, n < 4*a i) → a 0 ≤ a 1 → a 1 ≤ a 2 →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x+1=f y ∨ f y+1=f x) →
    (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    10*n*e < 6*(∑ x, d x^2)+n^3 →
    3*n*(∑ x, d x^2)+8*e^2 < 2*n^2*e+6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    G.Adj u v → d u ≤ d v → n < 2*(d u+d v) → 93*n < 500*d u →
    (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
    125*(d u+d v) < 89*n → 250*E R < 11*n^2 →
    n^2*d v < 25*E (N u ∪ N v)*(n-2*d u) →
    n^2*d u < 25*E (N u ∪ N v)*(n-2*d v) →
    G.IsIndepSet S → G.IsIndepSet T → Disjoint S T → S ∪ T = R →
    S.ncard ≤ T.ncard → n ≤ 2*(d v+T.ncard) →
    n/2 ≤ d u+T.ncard →
    (∀ x y, (x=u ∧ y=v ∨ x=v ∧ y=u) → ∀ A, A=S ∨ A=T →
      E (N y ∪ A)+E R ≤ A.ncard*((n-1)/2-d x)) →
    (∃ x y, G.Adj x y ∧ 2*(d x+d y) < n) →
    (∃ x y z, ¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z ∧ n ≤ 2*(N x ∪ N y ∪ N z).ncard) →
    (∃ x y z t, x ≠ z ∧ y ≠ t ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z t ∧ G.Adj t x) →
    (∀ S : Set V, n ≤ 2*S.ncard+1 → n^2/50 < E S) →
    (∀ S T : Set V, Disjoint S T → G.IsIndepSet T → S.ncard ≤ n/2 →
      n/2 ≤ S.ncard+T.ncard →
      (n^2/50+1)*T.ncard ≤ T.ncard*E S+(n/2-S.ncard)*(E (S ∪ T)-E S)) →
    False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : G.Coloring (Fin 3)) (u v : V) (S T : Set V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let R := Set.univ \ (N u ∪ N v)
    let a := fun i => (c.colorClass i).ncard
    G.CliqueFree 3 → 36 ≤ n → 3*n^2 < 25*e → 8*e ≤ n^2 →
    11240*(∑ x, d x^2)+931*n^3 < 14163*n*e →
    (∀ I : Set V, G.IsIndepSet I → 8*I.ncard < 3*n) →
    (∀ i, n < 4*a i) → a 0 ≤ a 1 → a 1 ≤ a 2 →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x+1=f y ∨ f y+1=f x) →
    (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    10*n*e < 6*(∑ x, d x^2)+n^3 →
    3*n*(∑ x, d x^2)+8*e^2 < 2*n^2*e+6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    G.Adj u v → d u ≤ d v → n < 2*(d u+d v) → 93*n < 500*d u →
    (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
    125*(d u+d v) < 89*n → 250*E R < 11*n^2 →
    n^2*d v < 25*E (N u ∪ N v)*(n-2*d u) →
    n^2*d u < 25*E (N u ∪ N v)*(n-2*d v) →
    G.IsIndepSet S → G.IsIndepSet T → Disjoint S T → S ∪ T = R →
    S.ncard ≤ T.ncard → n ≤ 2*(d v+T.ncard) →
    d u+T.ncard < n/2 → n/2 ≤ d v+S.ncard →
    (∀ x y, (x=u ∧ y=v ∨ x=v ∧ y=u) → ∀ A, A=S ∨ A=T →
      E (N y ∪ A)+E R ≤ A.ncard*((n-1)/2-d x)) →
    (∃ x y, G.Adj x y ∧ 2*(d x+d y) < n) →
    (∃ x y z, ¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z ∧ n ≤ 2*(N x ∪ N y ∪ N z).ncard) →
    (∃ x y z t, x ≠ z ∧ y ≠ t ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z t ∧ G.Adj t x) →
    (∀ S : Set V, n ≤ 2*S.ncard+1 → n^2/50 < E S) →
    (∀ S T : Set V, Disjoint S T → G.IsIndepSet T → S.ncard ≤ n/2 →
      n/2 ≤ S.ncard+T.ncard →
      (n^2/50+1)*T.ncard ≤ T.ncard*E S+(n/2-S.ncard)*(E (S ∪ T)-E S)) →
    False

section Helpers

private def crossEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : ℕ :=
  ∑ x ∈ A, #(B.filter (G.Adj x))

private lemma crossEdges_comm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    crossEdges G A B = crossEdges G B A := by
  simp only [crossEdges, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  simp [G.adj_comm]

private lemma crossEdges_union_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A₁ A₂ B : Finset V) (hd : Disjoint A₁ A₂) :
    crossEdges G (A₁ ∪ A₂) B = crossEdges G A₁ B + crossEdges G A₂ B := by
  simp only [crossEdges, Finset.sum_union hd]

private lemma crossEdges_union_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B₁ B₂ : Finset V) (hd : Disjoint B₁ B₂) :
    crossEdges G A (B₁ ∪ B₂) = crossEdges G A B₁ + crossEdges G A B₂ := by
  rw [crossEdges_comm, crossEdges_union_left G B₁ B₂ A hd, crossEdges_comm, crossEdges_comm G B₂ A]

private lemma crossEdges_indep_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hI : G.IsIndepSet ((A ∪ B : Finset V) : Set V)) : crossEdges G A B = 0 := by
  dsimp only [crossEdges]
  refine Finset.sum_eq_zero fun a ha => ?_
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro b hb hadj
  exact hI (by simp [ha]) (by simp [hb]) (G.ne_of_adj hadj) hadj

private lemma two_mul_induce_edgeSet_ncard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = crossEdges G S S := by
  classical
  have h1 : (G.induce (S : Set V)).edgeSet.ncard = #(G.induce (S : Set V)).edgeFinset := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  dsimp only [crossEdges]
  rw [← Finset.sum_coe_sort S (fun u => #(S.filter (G.Adj u)))]
  apply Finset.sum_congr rfl
  intro u _
  rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
  congr 1; ext v
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
    Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨w, hw, hadj, rfl⟩; exact ⟨hw, hadj⟩
  · rintro ⟨hv, hadj⟩; exact ⟨v, hv, hadj, rfl⟩

private lemma induce_union_indep_right_edge_ncard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S U : Finset V) (hdisj : Disjoint S U) (hU : G.IsIndepSet (U : Set V)) :
    (G.induce ((S ∪ U : Finset V) : Set V)).edgeSet.ncard =
      (G.induce (S : Set V)).edgeSet.ncard + crossEdges G S U := by
  have h1 := two_mul_induce_edgeSet_ncard G (S ∪ U)
  have h2 := two_mul_induce_edgeSet_ncard G S
  have hU0 : crossEdges G U U = 0 := crossEdges_indep_eq_zero G U U (by simpa using hU)
  rw [crossEdges_union_left G S U (S ∪ U) hdisj, crossEdges_union_right G S S U hdisj,
    crossEdges_union_right G U S U hdisj, hU0, crossEdges_comm G U S] at h1
  omega

private lemma induce_union_indep_edge_ncard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) (hdisj : Disjoint A B)
    (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V)) :
    (G.induce ((A ∪ B : Finset V) : Set V)).edgeSet.ncard = crossEdges G A B := by
  rw [induce_union_indep_right_edge_ncard G A B hdisj hB]
  have hA0 : crossEdges G A A = 0 := crossEdges_indep_eq_zero G A A (by simpa using hA)
  have h2 := two_mul_induce_edgeSet_ncard G A
  omega

private lemma colorSides {V : Type} (G : SimpleGraph V) (R : Set V)
    (h : (G.induce R).Colorable 2) :
    ∃ S T : Set V, G.IsIndepSet S ∧ G.IsIndepSet T ∧ Disjoint S T ∧ S ∪ T = R := by
  obtain ⟨c⟩ := h
  let S := Subtype.val '' c.colorClass 0
  let T := Subtype.val '' c.colorClass 1
  have hi (i : Fin 2) : G.IsIndepSet (Subtype.val '' c.colorClass i) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    exact c.isIndepSet_colorClass i hx hy (fun h => hxy (congrArg Subtype.val h))
  refine ⟨S, T, hi 0, hi 1, ?_, ?_⟩
  · refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have h : y = x := Subtype.ext hyx
    subst y
    change c x = 0 at hx
    change c x = 1 at hy
    exact (by decide : (0 : Fin 2) ≠ 1) (hx.symm.trans hy)
  · ext x
    constructor
    · rintro (⟨y, _, rfl⟩ | ⟨y, _, rfl⟩) <;> exact y.property
    · intro hx
      have hc : c ⟨x,hx⟩ = 0 ∨ c ⟨x,hx⟩ = 1 := by
        generalize c ⟨x,hx⟩ = i
        fin_cases i <;> simp
      exact hc.elim (fun h0 => Or.inl ⟨⟨x,hx⟩, h0, rfl⟩)
        (fun h1 => Or.inr ⟨⟨x,hx⟩, h1, rfl⟩)

private lemma residual_bound {V : Type} [Fintype V] (G : SimpleGraph V) (x y : V)
    (ht : G.CliqueFree 3) (hxy : G.Adj x y)
    (hp : ∀ v w, ¬ G.Adj v w →
      2 * (G.neighborSet v ∪ G.neighborSet w).ncard < Fintype.card V)
    (A B : Set V) (ha : G.IsIndepSet A) (hb : G.IsIndepSet B)
    (hab : Disjoint A B) (hR : A ∪ B = Set.univ \ (G.neighborSet x ∪ G.neighborSet y)) :
    (G.induce (G.neighborSet y ∪ A)).edgeSet.ncard +
      (G.induce (Set.univ \ (G.neighborSet x ∪ G.neighborSet y))).edgeSet.ncard ≤
      A.ncard * ((Fintype.card V-1)/2 - (G.neighborSet x).ncard) := by
  classical
  let N := G.neighborSet
  let E := fun S : Set V => (G.induce S).edgeSet.ncard
  have hsubA : A ⊆ Set.univ \ (N x ∪ N y) := hR ▸ Set.subset_union_left
  have hsubB : B ⊆ Set.univ \ (N x ∪ N y) := hR ▸ Set.subset_union_right
  have hNyB : Disjoint (N y) B := Set.disjoint_left.mpr fun _ hz hB =>
    (hsubB hB).2 (Or.inr hz)
  have hNyA : Disjoint (N y) A := Set.disjoint_left.mpr fun _ hz hA =>
    (hsubA hA).2 (Or.inr hz)
  have hNxNy : Disjoint (N x) (N y) := Set.disjoint_left.mpr fun z hx hy =>
    (G.isIndepSet_neighborSet_of_triangleFree ht z) (show G.Adj z x from SimpleGraph.Adj.symm hx)
      (show G.Adj z y from SimpleGraph.Adj.symm hy) (G.ne_of_adj hxy) hxy
  have hNxB : Disjoint (N x) B := Set.disjoint_left.mpr fun _ hz hB =>
    (hsubB hB).2 (Or.inl hz)
  have toDisj (S T : Set V) (h : Disjoint S T) : Disjoint S.toFinset T.toFinset := by
    rw [← Finset.disjoint_coe]
    simpa using h
  have hEdges (S T : Set V) (hs : G.IsIndepSet S) (ht' : G.IsIndepSet T)
      (hdisj : Disjoint S T) : E (S ∪ T) = crossEdges G S.toFinset T.toFinset := by
    have h := induce_union_indep_edge_ncard G S.toFinset T.toFinset (toDisj _ _ hdisj)
      (by simpa using hs) (by simpa using ht')
    have hcoe : ((S.toFinset ∪ T.toFinset : Finset V) : Set V) = S ∪ T := by
      ext z
      simp
    rw [hcoe] at h
    exact h
  have hya := hEdges (N y) A (G.isIndepSet_neighborSet_of_triangleFree ht y) ha hNyA
  have hr := hEdges A B ha hb hab
  rw [hR] at hr
  change E (N y ∪ A) + E (Set.univ \ (N x ∪ N y)) ≤ _
  rw [hya, hr]
  erw [crossEdges_comm G (N y).toFinset A.toFinset,
    ← crossEdges_union_right G A.toFinset (N y).toFinset B.toFinset (toDisj _ _ hNyB)]
  have hstep : ∀ a ∈ A.toFinset,
      #(((N y).toFinset ∪ B.toFinset).filter (G.Adj a)) ≤
        (Fintype.card V-1)/2 - (N x).ncard := by
    intro a hma
    have hAa : a ∈ A := by simpa using hma
    let D := ((N y).toFinset ∪ B.toFinset).filter (G.Adj a)
    have hdAdj : (D : Set V) ⊆ N a := by
      intro z hz
      exact (Finset.mem_filter.mp hz).2
    have hdDisj : Disjoint (N x) (D : Set V) := by
      refine Set.disjoint_left.mpr fun z hz hd => ?_
      have hmem := (Finset.mem_filter.mp hd).1
      rcases Finset.mem_union.mp hmem with h | h
      · exact Set.disjoint_left.mp hNxNy hz (by simpa using h)
      · exact Set.disjoint_left.mp hNxB hz (by simpa using h)
    have hle := Set.ncard_le_ncard (Set.union_subset_union_right (N x) hdAdj)
    rw [Set.ncard_union_eq hdDisj, Set.ncard_coe_finset] at hle
    have hlt := hp x a (fun h => (hsubA hAa).2 (Or.inl h))
    change 2 * (N x ∪ N a).ncard < _ at hlt
    change #D ≤ _
    omega
  calc
    _ ≤ ∑ _a ∈ A.toFinset, ((Fintype.card V-1)/2 - (N x).ncard) :=
      Finset.sum_le_sum hstep
    _ = _ := by simp [N, Set.ncard_eq_toFinset_card']

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1_H1_R1.H1 := by
  classical
  intro h1 h2 V _ G c u v
  dsimp only
  intro hTF hn hlo he hm hAlpha ha h01 h12 hC5 hp hquad hcub hcomp huv huvle
    hheavy hdu hbest hcap hR hcut1 hcut2 hcolor hlight htri hc4 hhalf hpart
  let n := Fintype.card V
  let N := G.neighborSet
  let d := fun x => (N x).ncard
  let E := fun S : Set V => (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v)
  have hswap : ∀ A B : Set V, G.IsIndepSet A → G.IsIndepSet B → Disjoint A B →
      A ∪ B = R → A.ncard ≤ B.ncard → False := by
    intro S T hS hT hST hUnion hsort
    have huvdisj : Disjoint (N u) (N v) := Set.disjoint_left.mpr fun z hz hz' =>
      (G.isIndepSet_neighborSet_of_triangleFree hTF z) (show G.Adj z u from SimpleGraph.Adj.symm hz)
        (show G.Adj z v from SimpleGraph.Adj.symm hz') (G.ne_of_adj huv) huv
    have hsum : S.ncard + T.ncard + (d u + d v) = n := by
      rw [← Set.ncard_union_eq hST, hUnion]
      have h := Set.ncard_union_eq (Set.disjoint_sdiff_right :
        Disjoint (N u ∪ N v) (Set.univ \ (N u ∪ N v)))
      rw [Set.union_sdiff_self, Set.union_univ, Set.ncard_univ, Nat.card_eq_fintype_card, Set.ncard_union_eq huvdisj] at h
      change n = d u + d v + R.ncard at h
      omega
    have hbal : n ≤ 2*(d v+T.ncard) := by
      change d u ≤ d v at huvle
      omega
    have hBound : ∀ x y, (x=u ∧ y=v ∨ x=v ∧ y=u) → ∀ A, A=S ∨ A=T →
        E (N y ∪ A)+E R ≤ A.ncard*((n-1)/2-d x) := by
      have hvu : G.Adj v u := huv.symm
      have hRvu : S ∪ T = Set.univ \ (N v ∪ N u) := by
        simpa [Set.union_comm (N v) (N u)] using hUnion
      have b1 := residual_bound G u v hTF huv hp S T hS hT hST hUnion
      have b2 := residual_bound G u v hTF huv hp T S hT hS hST.symm
        ((Set.union_comm T S).trans hUnion)
      have b3 := residual_bound G v u hTF hvu hp S T hS hT hST hRvu
      have b4 := residual_bound G v u hTF hvu hp T S hT hS hST.symm
        ((Set.union_comm T S).trans hRvu)
      change E (N u ∪ S) + E (Set.univ \ (N v ∪ N u)) ≤ _ at b3
      change E (N u ∪ T) + E (Set.univ \ (N v ∪ N u)) ≤ _ at b4
      rw [Set.union_comm (N v) (N u)] at b3 b4
      rintro x y (⟨hx, hy⟩ | ⟨hx, hy⟩) A (hA | hA) <;>
        subst x <;> subst y <;> subst A
      · exact b1
      · exact b2
      · exact b3
      · exact b4
    by_cases hs : n/2 ≤ d u+T.ncard
    · exact h1 V G c u v S T hTF hn hlo he hm hAlpha ha h01 h12 hC5 hp hquad hcub hcomp
        huv huvle hheavy hdu hbest hcap hR hcut1 hcut2 hS hT hST hUnion hsort hbal hs hBound
        hlight htri hc4 hhalf hpart
    · have hs' : n/2 ≤ d v + S.ncard := by omega
      exact h2 V G c u v S T hTF hn hlo he hm hAlpha ha h01 h12 hC5 hp hquad hcub hcomp
        huv huvle hheavy hdu hbest hcap hR hcut1 hcut2 hS hT hST hUnion hsort hbal
        (Nat.lt_of_not_ge hs) hs' hBound hlight htri hc4 hhalf hpart
  obtain ⟨S, T, hS, hT, hST, hUnion⟩ := colorSides G R hcolor
  by_cases h : S.ncard ≤ T.ncard
  · exact hswap S T hS hT hST hUnion h
  · exact hswap T S hT hS hST.symm ((Set.union_comm T S).trans hUnion) (by omega)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
