import OMAReductions.R_opg_decomposing_a_connected_graph_into_paths_R1
import Mathlib

-- Adapted from the Apache-2.0 open batch PR #187476 by claudevsmith-coder.

namespace OMA.P_opg_decomposing_a_connected_graph_into_paths_H1

open Classical
open OMA.S_opg_decomposing_a_connected_graph_into_paths
open OMA.R_opg_decomposing_a_connected_graph_into_paths_R1

/-! ## Module 1: Foundation, List-Based Paths, Path Surgery, and Lemma 1 -/

section BasicGraph

variable {V : Type*}

private lemma adj_symm {G : SimpleGraph V} {u v : V} (h : G.Adj u v) : G.Adj v u :=
  G.symm.symm u v h

private lemma adj_irrefl {G : SimpleGraph V} (v : V) : ¬ G.Adj v v :=
  G.loopless.irrefl v

private lemma adj_ne {G : SimpleGraph V} {u v : V} (h : G.Adj u v) : u ≠ v := by
  rintro rfl
  exact adj_irrefl u h

private noncomputable def nbhd [Fintype V] (G : SimpleGraph V) (v : V) : Finset V :=
  Finset.univ.filter (G.Adj v)

private noncomputable def deg [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  (nbhd G v).card

private noncomputable def noniso [Fintype V] (G : SimpleGraph V) : Finset V :=
  Finset.univ.filter (fun v => 0 < deg G v)

private lemma mem_nbhd [Fintype V] {G : SimpleGraph V} {u v : V} :
    v ∈ nbhd G u ↔ G.Adj u v := by
  simp [nbhd]

private lemma mem_noniso [Fintype V] {G : SimpleGraph V} {v : V} :
    v ∈ noniso G ↔ ∃ u, G.Adj v u := by
  simp [noniso, deg, Finset.card_pos, Finset.Nonempty, mem_nbhd]

private lemma deg_eq_zero_iff [Fintype V] {G : SimpleGraph V} {v : V} :
    deg G v = 0 ↔ ∀ u, ¬ G.Adj v u := by
  simp [deg, nbhd, Finset.filter_eq_empty_iff]

private lemma deg_eq_one_iff [Fintype V] {G : SimpleGraph V} {v : V} :
    deg G v = 1 ↔ ∃! u, G.Adj v u := by
  rw [deg, Finset.card_eq_one]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_, ?_⟩
    · have : u ∈ nbhd G v := by rw [hu]; simp
      exact mem_nbhd.mp this
    · intro w hw
      have : w ∈ nbhd G v := mem_nbhd.mpr hw
      rw [hu, Finset.mem_singleton] at this
      exact this
  · rintro ⟨u, hu, huniq⟩
    refine ⟨u, ?_⟩
    ext w
    simp only [mem_nbhd, Finset.mem_singleton]
    exact ⟨huniq w, fun h => h ▸ hu⟩

private lemma deg_mono [Fintype V] {H G : SimpleGraph V} (hle : H ≤ G) (v : V) :
    deg H v ≤ deg G v := by
  apply Finset.card_le_card
  intro u hu
  rw [mem_nbhd] at hu ⊢
  exact hle hu

private lemma deg_sup_add_inf [Fintype V] {H₁ H₂ : SimpleGraph V} (hd : H₁ ⊓ H₂ = ⊥) (v : V) :
    deg (H₁ ⊔ H₂) v = deg H₁ v + deg H₂ v := by
  have hunion : nbhd (H₁ ⊔ H₂) v = nbhd H₁ v ∪ nbhd H₂ v := by
    ext u
    simp [mem_nbhd, SimpleGraph.sup_adj]
  have hdisj : Disjoint (nbhd H₁ v) (nbhd H₂ v) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    rw [mem_nbhd] at h1 h2
    have hinf : (H₁ ⊓ H₂).Adj v u := ⟨h1, h2⟩
    rw [hd] at hinf
    exact hinf
  rw [deg, hunion, Finset.card_union_of_disjoint hdisj, deg, deg]

private lemma deg_sdiff [Fintype V] {H K : SimpleGraph V} (hle : K ≤ H) (v : V) :
    deg (H \ K) v + deg K v = deg H v := by
  have hsup : (H \ K) ⊔ K = H := sdiff_sup_cancel hle
  have hinf : (H \ K) ⊓ K = ⊥ := by
    ext u w
    simp
  have := deg_sup_add_inf hinf v
  rw [hsup] at this
  omega

private def Is2Deg [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, (S.filter (G.Adj v)).card ≤ 2

private lemma is2Deg_of_ncard [Fintype V] {G : SimpleGraph V}
    (h : ∀ S : Set V, S.Nonempty → ∃ v ∈ S, (S ∩ G.neighborSet v).ncard ≤ 2) :
    Is2Deg G := by
  intro S hS
  obtain ⟨v, hv, hcard⟩ := h (S : Set V) hS
  refine ⟨v, hv, ?_⟩
  have heq : (S : Set V) ∩ G.neighborSet v = ((S.filter (G.Adj v) : Finset V) : Set V) := by
    ext x
    simp [SimpleGraph.mem_neighborSet]
  rw [heq, Set.ncard_coe_finset] at hcard
  exact hcard

private lemma is2Deg_mono [Fintype V] {H G : SimpleGraph V} (hle : H ≤ G) (hG : Is2Deg G) :
    Is2Deg H := by
  intro S hS
  obtain ⟨v, hv, hcard⟩ := hG S hS
  refine ⟨v, hv, le_trans ?_ hcard⟩
  apply Finset.card_le_card
  intro u hu
  simp only [Finset.mem_filter] at hu ⊢
  exact ⟨hu.1, hle hu.2⟩

private lemma is2Deg_induce [Fintype V] {G : SimpleGraph V} (hG : Is2Deg G) (s : Set V) :
    Is2Deg (G.induce s) := by
  intro S hS
  let emb : s ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let S' : Finset V := S.map emb
  have hS' : S'.Nonempty := hS.map
  obtain ⟨v, hv, hcard⟩ := hG S' hS'
  rw [Finset.mem_map] at hv
  obtain ⟨⟨v', hv's⟩, hv'S, rfl⟩ := hv
  refine ⟨⟨v', hv's⟩, hv'S, le_trans ?_ hcard⟩
  rw [← Finset.card_map emb]
  apply Finset.card_le_card
  intro u hu
  rw [Finset.mem_map] at hu
  obtain ⟨⟨u', hu's⟩, hu'f, rfl⟩ := hu
  simp only [Finset.mem_filter] at hu'f ⊢
  exact ⟨Finset.mem_map.mpr ⟨⟨u', hu's⟩, hu'f.1, rfl⟩, hu'f.2⟩

/-- `a, b, c` form a triangle subgraph of `H`. -/
private def IsTriSub (H : SimpleGraph V) (a b c : V) : Prop :=
  a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ H.Adj a b ∧ H.Adj b c ∧ H.Adj c a

/-- `a, b, c` form a triangle connected component of `H`. -/
private def IsTriComp (H : SimpleGraph V) (a b c : V) : Prop :=
  IsTriSub H a b c ∧
    ∀ u ∈ ({a, b, c} : Finset V), ∀ v, H.Adj u v → v ∈ ({a, b, c} : Finset V)

private def HasTriComp (H : SimpleGraph V) : Prop :=
  ∃ a b c : V, IsTriComp H a b c

private noncomputable def triGraph (G : SimpleGraph V) (a b c : V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∈ ({a, b, c} : Finset V) ∧ v ∈ ({a, b, c} : Finset V)
  symm := ⟨fun _ _ h => ⟨adj_symm h.1, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun v h => adj_irrefl v h.1⟩

private lemma triGraph_le {G : SimpleGraph V} (a b c : V) : triGraph G a b c ≤ G :=
  fun _ _ h => h.1

private lemma deg_eq_two_of_isTriComp [Fintype V] {H : SimpleGraph V} {a b c : V}
    (hT : IsTriComp H a b c) {u : V} (hu : u ∈ ({a, b, c} : Finset V)) :
    deg H u = 2 := by
  rcases hT with ⟨⟨hab, hbc, hac, hadj1, hadj2, hadj3⟩, hcl⟩
  have hsub : ∀ x ∈ ({a, b, c} : Finset V), nbhd H x = ({a, b, c} : Finset V).erase x := by
    intro x hx
    ext y
    simp only [mem_nbhd, Finset.mem_erase]
    constructor
    · intro hxy
      exact ⟨(adj_ne hxy).symm, hcl x hx y hxy⟩
    · rintro ⟨hne, hy⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact hadj1
      · exact adj_symm hadj3
      · exact adj_symm hadj1
      · exact absurd rfl hne
      · exact hadj2
      · exact hadj3
      · exact adj_symm hadj2
      · exact absurd rfl hne
  rw [deg, hsub u hu, Finset.card_erase_of_mem hu]
  have h3 : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbc]
    · simp [hab, hac]
  omega

/-- Universal criterion: if `G` has unique vertex `v` of degree ≤ 2 and `G \ K` has a triangle
component `{a, b, c}`, then `{a, b, c}` is an independent set in `K` and every element `≠ v`
has an incident edge in `K`. -/
private lemma triComp_sdiff_criterion [Fintype V] {G K : SimpleGraph V} {v a b c : V}
    (huniq : ∀ u, u ≠ v → 3 ≤ deg G u)
    (hT : IsTriComp (G \ K) a b c) :
    (¬ K.Adj a b ∧ ¬ K.Adj b c ∧ ¬ K.Adj c a) ∧
    (∀ u ∈ ({a, b, c} : Finset V), u ≠ v → ∃ w, K.Adj u w) := by
  refine ⟨⟨hT.1.2.2.2.1.2, hT.1.2.2.2.2.1.2, hT.1.2.2.2.2.2.2⟩, ?_⟩
  intro u hu huv
  have hd2 : deg (G \ K) u = 2 := deg_eq_two_of_isTriComp hT hu
  have hd3 : 3 ≤ deg G u := huniq u huv
  by_contra hno
  push Not at hno
  have hsub : nbhd G u ⊆ nbhd (G \ K) u := by
    intro w hw
    rw [mem_nbhd] at hw ⊢
    exact ⟨hw, hno w⟩
  have hle : deg G u ≤ deg (G \ K) u := Finset.card_le_card hsub
  omega

/-- Two triangle components of `H` are either equal (as vertex sets) or vertex-disjoint. -/
private lemma isTriComp_eq_or_disjoint {H : SimpleGraph V} {a b c a' b' c' : V}
    (h1 : IsTriComp H a b c) (h2 : IsTriComp H a' b' c') :
    ({a, b, c} : Finset V) = ({a', b', c'} : Finset V) ∨
    Disjoint ({a, b, c} : Finset V) ({a', b', c'} : Finset V) := by
  by_cases hdisj : Disjoint ({a, b, c} : Finset V) ({a', b', c'} : Finset V)
  · exact Or.inr hdisj
  · left
    rw [Finset.not_disjoint_iff] at hdisj
    obtain ⟨u, hu1, hu2⟩ := hdisj
    have hsub1 : ({a, b, c} : Finset V) ⊆ ({a', b', c'} : Finset V) := by
      intro x hx
      by_cases hxu : x = u
      · exact hxu ▸ hu2
      · have hadj : H.Adj u x := by
          rcases h1.1 with ⟨hab, hbc, hac, h12, h23, h31⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hx
          rcases hu1 with rfl | rfl | rfl <;> rcases hx with rfl | rfl | rfl
          · exact absurd rfl hxu
          · exact h12
          · exact adj_symm h31
          · exact adj_symm h12
          · exact absurd rfl hxu
          · exact h23
          · exact h31
          · exact adj_symm h23
          · exact absurd rfl hxu
        exact h2.2 u hu2 x hadj
    have hsub2 : ({a', b', c'} : Finset V) ⊆ ({a, b, c} : Finset V) := by
      intro x hx
      by_cases hxu : x = u
      · exact hxu ▸ hu1
      · have hadj : H.Adj u x := by
          rcases h2.1 with ⟨hab, hbc, hac, h12, h23, h31⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu2 hx
          rcases hu2 with rfl | rfl | rfl <;> rcases hx with rfl | rfl | rfl
          · exact absurd rfl hxu
          · exact h12
          · exact adj_symm h31
          · exact adj_symm h12
          · exact absurd rfl hxu
          · exact h23
          · exact h31
          · exact adj_symm h23
          · exact absurd rfl hxu
        exact h1.2 u hu1 x hadj
    exact Finset.Subset.antisymm hsub1 hsub2

end BasicGraph

/-! ### List-Based Simple Paths & Edge Sequences -/

section ListPaths

variable {V : Type*}

private def AdjChain (G : SimpleGraph V) : List V → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => G.Adj a b ∧ AdjChain G (b :: t)

private def listEdges : List V → List (Sym2 V)
  | [] => []
  | [_] => []
  | a :: b :: t => s(a, b) :: listEdges (b :: t)

private def IsPathList (G : SimpleGraph V) (L : List V) : Prop :=
  L ≠ [] ∧ L.Nodup ∧ AdjChain G L

private noncomputable def listGraph (G : SimpleGraph V) (L : List V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ s(u, v) ∈ listEdges L
  symm := ⟨fun _ _ h => ⟨adj_symm h.1, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun v h => adj_irrefl v h.1⟩

private lemma listGraph_le {G : SimpleGraph V} (L : List V) : listGraph G L ≤ G :=
  fun _ _ h => h.1

private lemma adjChain_mono {H G : SimpleGraph V} (hle : H ≤ G) :
    ∀ {L : List V}, AdjChain H L → AdjChain G L
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, ⟨h1, h2⟩ => ⟨hle h1, adjChain_mono hle h2⟩

private lemma isPathList_mono {H G : SimpleGraph V} (hle : H ≤ G) {L : List V}
    (h : IsPathList H L) : IsPathList G L :=
  ⟨h.1, h.2.1, adjChain_mono hle h.2.2⟩

private lemma mem_of_mem_listEdges :
    ∀ {L : List V} {u v : V}, s(u, v) ∈ listEdges L → u ∈ L ∧ v ∈ L
  | [], _, _, h => by simp [listEdges] at h
  | [_], _, _, h => by simp [listEdges] at h
  | a :: b :: t, u, v, h => by
    simp only [listEdges, List.mem_cons] at h
    rcases h with heq | htail
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · obtain ⟨hu, hv⟩ := mem_of_mem_listEdges htail
      exact ⟨List.mem_cons_of_mem a hu, List.mem_cons_of_mem a hv⟩

private lemma adj_of_mem_listEdges {G : SimpleGraph V} :
    ∀ {L : List V} (_ : AdjChain G L) {u v : V}, s(u, v) ∈ listEdges L → G.Adj u v
  | [], _, _, _, h => by simp [listEdges] at h
  | [_], _, _, _, h => by simp [listEdges] at h
  | a :: b :: t, ⟨hab, hrest⟩, u, v, h => by
    simp only [listEdges, List.mem_cons] at h
    rcases h with heq | htail
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab
      · exact adj_symm hab
    · exact adj_of_mem_listEdges hrest htail

private lemma mem_edgeSet_of_mem_listEdges {G : SimpleGraph V} {L : List V}
    (h : AdjChain G L) {e : Sym2 V} (he : e ∈ listEdges L) : e ∈ G.edgeSet := by
  induction e using Sym2.ind with
  | _ u v => exact adj_of_mem_listEdges h he

private lemma listGraph_edgeSet {G : SimpleGraph V} {L : List V} (h : AdjChain G L) :
    ∀ e, e ∈ (listGraph G L).edgeSet ↔ e ∈ listEdges L := by
  intro e
  induction e using Sym2.ind with
  | _ u v =>
    change (listGraph G L).Adj u v ↔ s(u, v) ∈ listEdges L
    exact ⟨fun h1 => h1.2, fun h1 => ⟨adj_of_mem_listEdges h h1, h1⟩⟩

private lemma adjChain_append_cons {G : SimpleGraph V} :
    ∀ (A : List V) (x : V) (B : List V),
      AdjChain G (A ++ x :: B) ↔ AdjChain G (A ++ [x]) ∧ AdjChain G (x :: B)
  | [], x, B => by simp [AdjChain]
  | [a], x, B => by simp [AdjChain]
  | a :: b :: t, x, B => by
    simp only [List.cons_append, AdjChain]
    have h := adjChain_append_cons (G := G) (b :: t) x B
    simp only [List.cons_append] at h
    rw [h]
    tauto

private lemma listEdges_append_cons :
    ∀ (A : List V) (x : V) (B : List V),
      listEdges (A ++ x :: B) = listEdges (A ++ [x]) ++ listEdges (x :: B)
  | [], x, B => by simp [listEdges]
  | [a], x, B => by simp [listEdges]
  | a :: b :: t, x, B => by
    simp only [List.cons_append, listEdges]
    have h := listEdges_append_cons (b :: t) x B
    simp only [List.cons_append] at h
    rw [h]

private lemma adjChain_reverse {G : SimpleGraph V} :
    ∀ {L : List V}, AdjChain G L → AdjChain G L.reverse
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: t, ⟨hab, hrest⟩ => by
    have ih := adjChain_reverse hrest
    rw [List.reverse_cons]
    have hsplit : (b :: t).reverse = t.reverse ++ [b] := List.reverse_cons
    rw [hsplit]
    have hassoc : t.reverse ++ [b] ++ [a] = t.reverse ++ b :: [a] := by simp
    rw [hassoc, adjChain_append_cons t.reverse b [a]]
    refine ⟨?_, ⟨adj_symm hab, trivial⟩⟩
    rwa [← hsplit]

private lemma listEdges_reverse :
    ∀ (L : List V), listEdges L.reverse = (listEdges L).reverse
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    have ih := listEdges_reverse (b :: t)
    simp only [listEdges, List.reverse_cons]
    have hassoc : t.reverse ++ [b] ++ [a] = t.reverse ++ b :: [a] := by simp
    rw [hassoc, listEdges_append_cons t.reverse b [a]]
    simp only [listEdges, Sym2.eq_swap]
    rw [← List.reverse_cons, ih]

private lemma mem_listEdges_reverse {L : List V} {e : Sym2 V} :
    e ∈ listEdges L.reverse ↔ e ∈ listEdges L := by
  rw [listEdges_reverse, List.mem_reverse]

private lemma isPathList_reverse {G : SimpleGraph V} {L : List V} (h : IsPathList G L) :
    IsPathList G L.reverse :=
  ⟨by simpa using h.1, List.nodup_reverse.mpr h.2.1, adjChain_reverse h.2.2⟩

private lemma adjChain_of_append_left {G : SimpleGraph V} {A B : List V}
    (h : AdjChain G (A ++ B)) : AdjChain G A := by
  induction A with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil => trivial
    | cons b t' =>
      exact ⟨h.1, ih h.2⟩

private lemma adjChain_of_append_right {G : SimpleGraph V} {A B : List V}
    (h : AdjChain G (A ++ B)) : AdjChain G B := by
  induction A with
  | nil => exact h
  | cons a t ih =>
    cases t with
    | nil =>
      cases B with
      | nil => trivial
      | cons b t' => exact h.2
    | cons b t' => exact ih h.2

private lemma adjChain_take {G : SimpleGraph V} {L : List V} (h : AdjChain G L) (k : ℕ) :
    AdjChain G (L.take k) := by
  have h1 : L.take k ++ L.drop k = L := List.take_append_drop k L
  exact adjChain_of_append_left (h1 ▸ h)

private lemma adjChain_drop {G : SimpleGraph V} {L : List V} (h : AdjChain G L) (k : ℕ) :
    AdjChain G (L.drop k) := by
  have h1 : L.take k ++ L.drop k = L := List.take_append_drop k L
  exact adjChain_of_append_right (h1 ▸ h)

private lemma mem_listEdges_iff_exists_idx {L : List V} {e : Sym2 V} :
    e ∈ listEdges L ↔ ∃ (i : ℕ) (hi : i + 1 < L.length), e = s(L[i], L[i + 1]) := by
  induction L with
  | nil => simp [listEdges]
  | cons a t ih =>
    cases t with
    | nil => simp [listEdges]
    | cons b t' =>
      simp only [listEdges, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨0, by simp, rfl⟩
        · exact ⟨i + 1, by simpa using Nat.add_lt_add_right hi 1, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        cases i with
        | zero => left; rfl
        | succ j =>
          right
          exact ⟨j, by simpa using Nat.lt_of_succ_lt_succ hi, rfl⟩

private lemma nodup_listEdges :
    ∀ {L : List V}, L.Nodup → (listEdges L).Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_nil
  | a :: b :: t, hnd => by
    rw [List.nodup_cons] at hnd
    refine List.nodup_cons.mpr ⟨?_, nodup_listEdges hnd.2⟩
    intro hmem
    exact hnd.1 (mem_of_mem_listEdges hmem).1

private lemma exists_snoc {L : List V} (h : L ≠ []) : ∃ A z, L = A ++ [z] :=
  ⟨L.dropLast, L.getLast h, (List.dropLast_append_getLast h).symm⟩

private lemma reachable_of_adjChain {G : SimpleGraph V} :
    ∀ {L : List V}, AdjChain G L → ∀ {u v : V}, u ∈ L → v ∈ L → G.Reachable u v
  | [], _, _, _, hu, _ => by simp at hu
  | [a], _, u, v, hu, hv => by
    simp only [List.mem_singleton] at hu hv
    rw [hu, hv]
  | a :: b :: t, ⟨hab, hrest⟩, u, v, hu, hv => by
    have hreach_b : ∀ x ∈ a :: b :: t, G.Reachable b x := by
      intro x hx
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact SimpleGraph.Adj.reachable (adj_symm hab)
      · exact reachable_of_adjChain hrest (List.mem_cons_self ..) hx'
    exact (hreach_b u hu).symm.trans (hreach_b v hv)

/-- Walk constructed from a nonempty `AdjChain` `a :: t`, ending at `(a :: t).getLast`. -/
private def walkOfCons {G : SimpleGraph V} :
    ∀ (a : V) (t : List V), AdjChain G (a :: t) →
      G.Walk a ((a :: t).getLast (List.cons_ne_nil a t))
  | _, [], _ => SimpleGraph.Walk.nil
  | _, b :: t, ⟨hab, hrest⟩ =>
    SimpleGraph.Walk.cons hab (walkOfCons b t hrest)

private lemma walkOfCons_support {G : SimpleGraph V} :
    ∀ (a : V) (t : List V) (h : AdjChain G (a :: t)),
      (walkOfCons a t h).support = a :: t
  | _, [], _ => rfl
  | a, b :: t, ⟨hab, hrest⟩ => by
    show (SimpleGraph.Walk.cons hab (walkOfCons b t hrest)).support = a :: b :: t
    rw [SimpleGraph.Walk.support_cons, walkOfCons_support b t hrest]

private lemma walkOfCons_edges {G : SimpleGraph V} :
    ∀ (a : V) (t : List V) (h : AdjChain G (a :: t)),
      (walkOfCons a t h).edges = listEdges (a :: t)
  | _, [], _ => rfl
  | a, b :: t, ⟨hab, hrest⟩ => by
    show (SimpleGraph.Walk.cons hab (walkOfCons b t hrest)).edges = s(a, b) :: listEdges (b :: t)
    rw [SimpleGraph.Walk.edges_cons, walkOfCons_edges b t hrest]

private lemma walkOfCons_isPath {G : SimpleGraph V} (a : V) (t : List V)
    (hnd : (a :: t).Nodup) (hc : AdjChain G (a :: t)) :
    (walkOfCons a t hc).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, walkOfCons_support]
  exact hnd

private def walkOfPath {G : SimpleGraph V} :
    ∀ (L : List V), IsPathList G L → Σ u v : V, G.Walk u v
  | [], h => absurd rfl h.1
  | a :: t, h => ⟨a, (a :: t).getLast (List.cons_ne_nil a t), walkOfCons a t h.2.2⟩

private lemma walkOfPath_isPath {G : SimpleGraph V} :
    ∀ (L : List V) (h : IsPathList G L), (walkOfPath L h).2.2.IsPath
  | [], h => absurd rfl h.1
  | a :: t, h => walkOfCons_isPath a t h.2.1 h.2.2

private lemma walkOfPath_edges {G : SimpleGraph V} :
    ∀ (L : List V) (h : IsPathList G L), (walkOfPath L h).2.2.edges = listEdges L
  | [], h => absurd rfl h.1
  | a :: t, h => walkOfCons_edges a t h.2.2

private lemma mem_listEdges_internal_two_nb {L A B : List V} {x : V}
    (hnd : L.Nodup) (hL : L = A ++ x :: B) (hA : A ≠ []) (hB : B ≠ []) :
    ∃ a b : V, a ≠ b ∧ s(a, x) ∈ listEdges L ∧ s(x, b) ∈ listEdges L := by
  subst hL
  obtain ⟨A', a, rfl⟩ := exists_snoc hA
  cases B with
  | nil => exact absurd rfl hB
  | cons b B' =>
    have hsplit : (A' ++ [a]) ++ x :: b :: B' = A' ++ a :: x :: b :: B' := by simp
    rw [hsplit] at hnd ⊢
    have hnd_sub : (a :: x :: b :: B').Nodup := (List.nodup_append.mp hnd).2.1
    have hab : a ≠ b := by
      intro heq
      subst heq
      rw [List.nodup_cons] at hnd_sub
      exact hnd_sub.1 (by simp)
    refine ⟨a, b, hab, ?_, ?_⟩
    · rw [listEdges_append_cons A' a (x :: b :: B')]
      simp [listEdges]
    · rw [listEdges_append_cons A' a (x :: b :: B')]
      simp [listEdges]

private lemma endpoint_of_deg_eq_one [Fintype V] {H : SimpleGraph V} {L : List V} {x y : V}
    (hL : IsPathList H L) (hd : deg H x = 1) (he : s(x, y) ∈ listEdges L) :
    L.head? = some x ∨ L.getLast? = some x := by
  have hxL : x ∈ L := (mem_of_mem_listEdges he).1
  obtain ⟨A, B, hL_eq⟩ := List.append_of_mem hxL
  by_cases hA : A = []
  · left
    rw [hL_eq, hA]
    rfl
  · by_cases hB : B = []
    · right
      rw [hL_eq, hB]
      simp
    · exfalso
      obtain ⟨a, b, hab, hax, hxb⟩ := mem_listEdges_internal_two_nb hL.2.1 hL_eq hA hB
      have hadj1 : H.Adj x a := adj_symm (adj_of_mem_listEdges hL.2.2 hax)
      have hadj2 : H.Adj x b := adj_of_mem_listEdges hL.2.2 hxb
      obtain ⟨u, _, huniq⟩ := deg_eq_one_iff.mp hd
      exact hab ((huniq a hadj1).trans (huniq b hadj2).symm)

/-- Number of edges in `listEdges L` incident to `x` (when `L.Nodup`):
- `0` if `x ∉ L` or `L.length ≤ 1`
- `1` if `x` is head or last (and `L.length ≥ 2`)
- `2` if `x` is strictly internal. -/
private lemma deg_listGraph_not_mem [Fintype V] {G : SimpleGraph V} {L : List V} {x : V}
    (hx : x ∉ L) : deg (listGraph G L) x = 0 := by
  rw [deg_eq_zero_iff]
  intro u hu
  exact hx (mem_of_mem_listEdges hu.2).1

private lemma deg_listGraph_head [Fintype V] {G : SimpleGraph V} {a b : V} {t : List V}
    (hL : IsPathList G (a :: b :: t)) : deg (listGraph G (a :: b :: t)) a = 1 := by
  rw [deg_eq_one_iff]
  refine ⟨b, ⟨hL.2.2.1, by simp [listEdges]⟩, ?_⟩
  intro u ⟨_, hu⟩
  simp only [listEdges, List.mem_cons] at hu
  rcases hu with heq | htail
  · rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, rfl⟩ | ⟨heq1, _⟩
    · rfl
    · exact absurd (heq1 ▸ hL.2.2.1) (adj_irrefl b)
  · exfalso
    have ha := (mem_of_mem_listEdges htail).1
    exact (List.nodup_cons.mp hL.2.1).1 ha

private lemma deg_listGraph_last [Fintype V] {G : SimpleGraph V} {L : List V} {a b : V}
    (hL : IsPathList G (L ++ [a, b])) : deg (listGraph G (L ++ [a, b])) b = 1 := by
  have hrev := isPathList_reverse hL
  have heq : listGraph G (L ++ [a, b]) = listGraph G (L ++ [a, b]).reverse := by
    ext u v
    exact ⟨fun h => ⟨h.1, mem_listEdges_reverse.mpr h.2⟩,
           fun h => ⟨h.1, mem_listEdges_reverse.mp h.2⟩⟩
  rw [heq]
  have hrev_eq : (L ++ [a, b]).reverse = b :: a :: L.reverse := by simp
  rw [hrev_eq] at hrev ⊢
  exact deg_listGraph_head hrev

private lemma deg_listGraph_internal [Fintype V] {G : SimpleGraph V} {A B : List V}
    {a x b : V} (hL : IsPathList G (A ++ [a, x, b] ++ B)) :
    deg (listGraph G (A ++ [a, x, b] ++ B)) x = 2 := by
  have hL_eq : A ++ [a, x, b] ++ B = (A ++ [a]) ++ x :: b :: B := by simp
  rw [hL_eq] at hL ⊢
  have hnd := hL.2.1
  have hab : a ≠ b := by
    intro heq; subst heq
    exact (List.nodup_append.mp hnd).2.2 a (by simp) a (by simp) rfl
  have hnb : nbhd (listGraph G ((A ++ [a]) ++ x :: b :: B)) x = {a, b} := by
    ext u
    simp only [mem_nbhd, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ⟨_, hu⟩
      rw [listEdges_append_cons (A ++ [a]) x (b :: B), List.mem_append] at hu
      rcases hu with hleft | hright
      · have hrev : s(x, u) ∈ listEdges (x :: a :: A.reverse) := by
          have := mem_listEdges_reverse.mpr hleft
          simpa using this
        simp only [listEdges, List.mem_cons] at hrev
        rcases hrev with heq | htail
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, rfl⟩ | ⟨heq1, heq2⟩
          · left; rfl
          · exfalso
            have hxA : x ∈ A ++ [a] := by rw [heq1]; simp
            exact (List.nodup_append.mp hnd).2.2 x hxA x (by simp) rfl
        · exfalso
          have hxA : x ∈ a :: A.reverse := (mem_of_mem_listEdges htail).1
          have hxA' : x ∈ A ++ [a] := by simpa [or_comm] using hxA
          exact (List.nodup_append.mp hnd).2.2 x hxA' x (by simp) rfl
      · simp only [listEdges, List.mem_cons] at hright
        rcases hright with heq | htail
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
          · right; rfl
          · exfalso
            have hnd2 := (List.nodup_append.mp hnd).2.1
            exact (List.nodup_cons.mp hnd2).1 (by simp)
        · exfalso
          have hnd2 := (List.nodup_append.mp hnd).2.1
          exact (List.nodup_cons.mp hnd2).1 (mem_of_mem_listEdges htail).1
    · rintro (rfl | rfl)
      · have hmem : s(x, u) ∈ listEdges ((A ++ [u]) ++ x :: b :: B) := by
          rw [listEdges_append_cons, List.mem_append]; left
          rw [← mem_listEdges_reverse]
          simp [listEdges]
        exact ⟨adj_of_mem_listEdges hL.2.2 hmem, hmem⟩
      · have hmem : s(x, u) ∈ listEdges ((A ++ [a]) ++ x :: u :: B) := by
          rw [listEdges_append_cons, List.mem_append]; right
          simp [listEdges]
        exact ⟨adj_of_mem_listEdges hL.2.2 hmem, hmem⟩
  rw [deg, hnb, Finset.card_pair hab]

end ListPaths

/-! ### Path Decomposition Lists & Composition Primitives -/

section PathDecomp

variable {V : Type*}

private def IsPathDecomp (G : SimpleGraph V) (Ps : List (List V)) : Prop :=
  (∀ L ∈ Ps, IsPathList G L) ∧
  (∀ e ∈ G.edgeSet, ∃! i : Fin Ps.length, e ∈ listEdges Ps[i])

private def HasDecomp (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ Ps : List (List V), Ps.length ≤ k ∧ IsPathDecomp G Ps

private lemma hasDecomp_mono_k {G : SimpleGraph V} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : HasDecomp G k₁) : HasDecomp G k₂ := by
  obtain ⟨Ps, hlen, hP⟩ := h
  exact ⟨Ps, le_trans hlen hk, hP⟩

private lemma isPathDecomp_to_hasPathDecomposition {G : SimpleGraph V} {Ps : List (List V)}
    (h : IsPathDecomp G Ps) : HasPathDecomposition G Ps.length := by
  let P : Fin Ps.length → Σ u v : V, G.Walk u v := fun i =>
    walkOfPath Ps[i] (h.1 Ps[i] (List.getElem_mem _))
  refine ⟨P, fun i => walkOfPath_isPath Ps[i] (h.1 Ps[i] (List.getElem_mem _)), ?_⟩
  intro e he
  obtain ⟨i, hi, huniq⟩ := h.2 e he
  refine ⟨i, ?_, ?_⟩
  · dsimp only [P]
    rw [walkOfPath_edges]
    exact hi
  · intro j hj
    dsimp only [P] at hj
    rw [walkOfPath_edges] at hj
    exact huniq j hj

private lemma hasDecomp_to_hasPathDecomposition {G : SimpleGraph V} {k : ℕ}
    (h : HasDecomp G k) : ∃ m : ℕ, m ≤ k ∧ HasPathDecomposition G m := by
  obtain ⟨Ps, hlen, hP⟩ := h
  exact ⟨Ps.length, hlen, isPathDecomp_to_hasPathDecomposition hP⟩

private lemma isPathDecomp_bot : IsPathDecomp (⊥ : SimpleGraph V) [] := by
  refine ⟨by simp, ?_⟩
  intro e he
  induction e using Sym2.ind with
  | _ u v => exact absurd he id

private lemma hasDecomp_bot : HasDecomp (⊥ : SimpleGraph V) 0 :=
  ⟨[], le_rfl, isPathDecomp_bot⟩

private lemma isPathDecomp_listGraph {G : SimpleGraph V} {L : List V} (hL : IsPathList G L) :
    IsPathDecomp (listGraph G L) [L] := by
  have hL' : IsPathList (listGraph G L) L := by
    refine ⟨hL.1, hL.2.1, ?_⟩
    have haux : ∀ {M : List V}, AdjChain G M → (∀ e ∈ listEdges M, e ∈ listEdges L) →
        AdjChain (listGraph G L) M := by
      intro M hM hsub
      induction M with
      | nil => trivial
      | cons a t ih =>
        cases t with
        | nil => trivial
        | cons b t' =>
          refine ⟨⟨hM.1, hsub s(a, b) (by simp [listEdges])⟩,
                  ih hM.2 (fun e he => hsub e (by simp [listEdges, he]))⟩
    exact haux hL.2.2 (fun _ h => h)
  refine ⟨by simp [hL'], ?_⟩
  intro e he
  rw [listGraph_edgeSet hL.2.2] at he
  exact ⟨⟨0, by simp⟩, he, fun j _ => Fin.ext (Nat.lt_one_iff.mp j.isLt)⟩

private lemma hasDecomp_listGraph {G : SimpleGraph V} {L : List V} (hL : IsPathList G L) :
    HasDecomp (listGraph G L) 1 :=
  ⟨[L], le_rfl, isPathDecomp_listGraph hL⟩

private lemma isPathDecomp_append {H₁ H₂ : SimpleGraph V} {Ps₁ Ps₂ : List (List V)}
    (hd : H₁ ⊓ H₂ = ⊥) (h1 : IsPathDecomp H₁ Ps₁) (h2 : IsPathDecomp H₂ Ps₂) :
    IsPathDecomp (H₁ ⊔ H₂) (Ps₁ ++ Ps₂) := by
  have hdisj : ∀ e, e ∈ H₁.edgeSet → e ∉ H₂.edgeSet := by
    intro e he1 he2
    induction e using Sym2.ind with
    | _ u v =>
      have hinf : (H₁ ⊓ H₂).Adj u v := ⟨he1, he2⟩
      rw [hd] at hinf
      exact hinf
  refine ⟨?_, ?_⟩
  · intro L hL
    rw [List.mem_append] at hL
    rcases hL with hL1 | hL2
    · exact isPathList_mono le_sup_left (h1.1 L hL1)
    · exact isPathList_mono le_sup_right (h2.1 L hL2)
  · intro e he
    have he_or : e ∈ H₁.edgeSet ∨ e ∈ H₂.edgeSet := by
      induction e using Sym2.ind with
      | _ u v => exact he
    rcases he_or with he1 | he2
    · obtain ⟨i, hi, huniq⟩ := h1.2 e he1
      refine ⟨⟨i.val, by simp; omega⟩, ?_, ?_⟩
      · simpa [List.getElem_append_left i.isLt] using hi
      · intro j hj
        change e ∈ listEdges (Ps₁ ++ Ps₂)[j.val] at hj
        by_cases hjl : j.val < Ps₁.length
        · rw [List.getElem_append_left hjl] at hj
          have hval : j.val = i.val := congrArg Fin.val (huniq ⟨j.val, hjl⟩ hj)
          exact Fin.ext hval
        · exfalso
          have hge : Ps₁.length ≤ j.val := Nat.le_of_not_lt hjl
          rw [List.getElem_append_right hge] at hj
          have hmem2 := mem_edgeSet_of_mem_listEdges
            (h2.1 _ (List.getElem_mem _)).2.2 hj
          exact hdisj e he1 hmem2
    · obtain ⟨i, hi, huniq⟩ := h2.2 e he2
      refine ⟨⟨Ps₁.length + i.val, by simp⟩, ?_, ?_⟩
      · change e ∈ listEdges (Ps₁ ++ Ps₂)[Ps₁.length + i.val]
        rw [List.getElem_append_right (Nat.le_add_right Ps₁.length i.val)]
        have hsub : Ps₁.length + i.val - Ps₁.length = i.val := Nat.add_sub_cancel_left _ _
        simp only [hsub]
        exact hi
      · intro j hj
        change e ∈ listEdges (Ps₁ ++ Ps₂)[j.val] at hj
        by_cases hjl : j.val < Ps₁.length
        · exfalso
          rw [List.getElem_append_left hjl] at hj
          have hmem1 := mem_edgeSet_of_mem_listEdges
            (h1.1 _ (List.getElem_mem _)).2.2 hj
          exact hdisj e hmem1 he2
        · have hge : Ps₁.length ≤ j.val := Nat.le_of_not_lt hjl
          rw [List.getElem_append_right hge] at hj
          have hlt2 : j.val - Ps₁.length < Ps₂.length := by
            have := j.isLt; simp at this; omega
          have hval : j.val - Ps₁.length = i.val := congrArg Fin.val (huniq ⟨j.val - Ps₁.length, hlt2⟩ hj)
          have hjval : j.val = Ps₁.length + i.val := by omega
          exact Fin.ext hjval

private lemma hasDecomp_sup {H₁ H₂ : SimpleGraph V} {k₁ k₂ : ℕ}
    (hd : H₁ ⊓ H₂ = ⊥) (h1 : HasDecomp H₁ k₁) (h2 : HasDecomp H₂ k₂) :
    HasDecomp (H₁ ⊔ H₂) (k₁ + k₂) := by
  obtain ⟨Ps₁, hl1, hp1⟩ := h1
  obtain ⟨Ps₂, hl2, hp2⟩ := h2
  exact ⟨Ps₁ ++ Ps₂, by simp; omega, isPathDecomp_append hd hp1 hp2⟩

/-- **Universal Path-Extension Lemma (`extend_deg1_endpoint`)**:
If `H` has a path decomposition `Ps`, vertex `y` has `deg H y = 1`, `Q` is a simple path in `G`
starting at `y` whose edges are disjoint from `H`, and NO vertex of `Q.tail` is reachable from `y`
in `H` (in particular, isolated vertices or vertices in other connected components of `H`), then
`H ⊔ listGraph G Q` admits a path decomposition with the **exact same number of paths** `Ps.length`! -/
private lemma extend_deg1_endpoint [Fintype V] {G H : SimpleGraph V} {Ps : List (List V)}
    {y : V} {Q : List V}
    (hle : H ≤ G)
    (hPs : IsPathDecomp H Ps)
    (hdy : deg H y = 1)
    (hQ : IsPathList G Q)
    (hQhead : Q.head? = some y)
    (hdisj : H ⊓ listGraph G Q = ⊥)
    (hnoReach : ∀ u ∈ Q.tail, ¬ H.Reachable y u) :
    ∃ Ps' : List (List V), Ps'.length = Ps.length ∧ IsPathDecomp (H ⊔ listGraph G Q) Ps' := by
  obtain ⟨u₀, hu₀, huniq_u₀⟩ := deg_eq_one_iff.mp hdy
  have he₀ : s(y, u₀) ∈ H.edgeSet := hu₀
  obtain ⟨idx, hidx_mem, hidx_uniq⟩ := hPs.2 s(y, u₀) he₀
  have hPidx : IsPathList H Ps[idx] := hPs.1 Ps[idx] (List.getElem_mem _)
  -- Orient `Ps[idx]` so it ends at `y`
  have hend : Ps[idx].head? = some y ∨ Ps[idx].getLast? = some y :=
    endpoint_of_deg_eq_one hPidx hdy hidx_mem
  let P_orient : List V := if Ps[idx].getLast? = some y then Ps[idx] else Ps[idx].reverse
  have hPo_path : IsPathList H P_orient := by
    dsimp only [P_orient]
    split_ifs
    · exact hPidx
    · exact isPathList_reverse hPidx
  have hPo_edges : ∀ e, e ∈ listEdges P_orient ↔ e ∈ listEdges Ps[idx] := by
    intro e
    dsimp only [P_orient]
    split_ifs
    · rfl
    · exact mem_listEdges_reverse
  have hPo_last : P_orient.getLast? = some y := by
    dsimp only [P_orient]
    split_ifs with h
    · exact h
    · have hh : Ps[idx].head? = some y := hend.resolve_right h
      rw [List.getLast?_reverse]
      exact hh
  -- Split `P_orient = A ++ [y]` and `Q = y :: Qt`
  obtain ⟨A, hPo_eq⟩ : ∃ A, P_orient = A ++ [y] := by
    obtain ⟨A, z, hAz⟩ := exists_snoc hPo_path.1
    have hz : z = y := by
      rw [hAz, List.getLast?_concat] at hPo_last
      exact Option.some.inj hPo_last
    exact ⟨A, hz ▸ hAz⟩
  obtain ⟨Qt, hQ_eq⟩ : ∃ Qt, Q = y :: Qt := by
    cases Q with
    | nil => simp at hQhead
    | cons q qt =>
      simp at hQhead
      exact ⟨qt, hQhead ▸ rfl⟩
  let P_ext : List V := A ++ y :: Qt
  have hPext_path : IsPathList (H ⊔ listGraph G Q) P_ext := by
    refine ⟨by simp [P_ext], ?_, ?_⟩
    · -- Nodup: `A ++ [y]` is nodup, `y :: Qt` is nodup, and `A` is disjoint from `y :: Qt`
      have hnd1 : (A ++ [y]).Nodup := hPo_eq ▸ hPo_path.2.1
      have hnd2 : (y :: Qt).Nodup := hQ_eq ▸ hQ.2.1
      rw [List.nodup_append]
      refine ⟨(List.nodup_append.mp hnd1).1, hnd2, ?_⟩
      intro a ha b hb heq
      subst heq
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hbQt
      · exact (List.nodup_append.mp hnd1).2.2 a ha a (by simp) rfl
      · have hyP : y ∈ P_orient := by rw [hPo_eq]; simp
        have haP : a ∈ P_orient := by rw [hPo_eq]; simp [ha]
        have hreach : H.Reachable y a := reachable_of_adjChain hPo_path.2.2 hyP haP
        exact hnoReach a (by rw [hQ_eq]; exact hbQt) hreach
    · -- AdjChain
      rw [adjChain_append_cons A y Qt]
      refine ⟨?_, ?_⟩
      · exact adjChain_mono le_sup_left (hPo_eq ▸ hPo_path.2.2)
      · have hQ_sub : AdjChain (listGraph G Q) (y :: Qt) := by
          have : ∀ {M : List V}, AdjChain G M → (∀ e ∈ listEdges M, e ∈ listEdges Q) →
              AdjChain (listGraph G Q) M := by
            intro M hM hsub
            induction M with
            | nil => trivial
            | cons a t ih =>
              cases t with
              | nil => trivial
              | cons b t' =>
                refine ⟨⟨hM.1, hsub s(a, b) (by simp [listEdges])⟩,
                        ih hM.2 (fun e he => hsub e (by simp [listEdges, he]))⟩
          exact this (hQ_eq ▸ hQ.2.2) (fun e he => hQ_eq.symm ▸ he)
        exact adjChain_mono le_sup_right hQ_sub
  have hPext_edges : ∀ e, e ∈ listEdges P_ext ↔ e ∈ listEdges Ps[idx] ∨ e ∈ listEdges Q := by
    intro e
    dsimp only [P_ext]
    rw [listEdges_append_cons, List.mem_append, ← hPo_eq, ← hQ_eq, hPo_edges]
  -- Replace `Ps[idx]` by `P_ext`
  let Ps' : List (List V) := Ps.set idx.val P_ext
  have hlen : Ps'.length = Ps.length := List.length_set
  refine ⟨Ps', hlen, ?_, ?_⟩
  · intro L hL
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hL
    have hj' : j < Ps.length := hlen ▸ hj
    dsimp only [Ps']
    by_cases hje : j = idx.val
    · subst hje
      simp [hPext_path]
    · rw [List.getElem_set_ne (Ne.symm hje)]
      exact isPathList_mono le_sup_left (hPs.1 Ps[j] (List.getElem_mem hj'))
  · intro e he
    have hdisj_edge : ∀ e', e' ∈ H.edgeSet → e' ∉ listEdges Q := by
      intro e' heH heQ
      induction e' using Sym2.ind with
      | _ a b =>
        have hinf : (H ⊓ listGraph G Q).Adj a b := ⟨heH, ⟨hle heH, heQ⟩⟩
        rw [hdisj] at hinf
        exact hinf
    have hget : ∀ (j : Fin Ps'.length),
        Ps'[j] = if j.val = idx.val then P_ext else Ps[j.val]'(hlen ▸ j.isLt) := by
      intro j
      dsimp only [Ps']
      by_cases hje : j.val = idx.val
      · simp [hje]
      · simp [hje, List.getElem_set_ne (Ne.symm hje)]
    have he_or : e ∈ H.edgeSet ∨ e ∈ listEdges Q := by
      induction e using Sym2.ind with
      | _ a b =>
        rcases he with hH | hQ'
        · exact Or.inl hH
        · exact Or.inr hQ'.2
    rcases he_or with heH | heQ
    · obtain ⟨i, hi, huniq⟩ := hPs.2 e heH
      refine ⟨⟨i.val, hlen.symm ▸ i.isLt⟩, ?_, ?_⟩
      · dsimp only
        rw [hget]
        by_cases hie : i.val = idx.val
        · simp only [hie, ↓reduceIte, hPext_edges]
          left
          have : i = idx := Fin.ext hie
          rwa [← this]
        · simp only [hie, ↓reduceIte]
          exact hi
      · intro j hj
        rw [hget] at hj
        by_cases hje : j.val = idx.val
        · simp only [hje, ↓reduceIte, hPext_edges] at hj
          rcases hj with h1 | h2
          · have : idx = i := huniq idx h1
            exact Fin.ext (hje.trans (congrArg Fin.val this))
          · exact absurd h2 (hdisj_edge e heH)
        · simp only [hje, ↓reduceIte] at hj
          have hval : j.val = i.val := congrArg Fin.val (huniq ⟨j.val, hlen ▸ j.isLt⟩ hj)
          exact Fin.ext hval
    · refine ⟨⟨idx.val, hlen.symm ▸ idx.isLt⟩, ?_, ?_⟩
      · dsimp only
        rw [hget]
        simp [hPext_edges, heQ]
      · intro j hj
        rw [hget] at hj
        by_cases hje : j.val = idx.val
        · exact Fin.ext hje
        · exfalso
          simp only [hje, ↓reduceIte] at hj
          have heH := mem_edgeSet_of_mem_listEdges
            (hPs.1 _ (List.getElem_mem (hlen ▸ j.isLt))).2.2 hj
          exact hdisj_edge e heH heQ

end PathDecomp

/-! ### Lemma 1: Path Plus Disjoint Intersecting Triangles -/

section Lemma1

variable {V : Type*}

private noncomputable def triVerts (T : V × V × V) : Finset V :=
  {T.1, T.2.1, T.2.2}

private noncomputable def trisGraph (G : SimpleGraph V) : List (V × V × V) → SimpleGraph V
  | [] => ⊥
  | T :: Ts => triGraph G T.1 T.2.1 T.2.2 ⊔ trisGraph G Ts

private lemma trisGraph_le {G : SimpleGraph V} :
    ∀ Ts : List (V × V × V), trisGraph G Ts ≤ G
  | [] => bot_le
  | T :: Ts => sup_le (triGraph_le T.1 T.2.1 T.2.2) (trisGraph_le Ts)

private lemma mem_triGraph_iff {G : SimpleGraph V} {a b c u v : V}
    (hT : IsTriSub G a b c) :
    (triGraph G a b c).Adj u v ↔
      s(u, v) = s(a, b) ∨ s(u, v) = s(b, c) ∨ s(u, v) = s(c, a) := by
  rcases hT with ⟨hab, hbc, hac, h12, h23, h31⟩
  constructor
  · rintro ⟨huv, hu, hv⟩
    have hne : u ≠ v := adj_ne huv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact Or.inl rfl
    · exact Or.inr (Or.inr Sym2.eq_swap)
    · exact Or.inl Sym2.eq_swap
    · exact absurd rfl hne
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl Sym2.eq_swap)
    · exact absurd rfl hne
  · rintro (h | h | h) <;> rw [Sym2.eq_iff] at h
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨h12, by simp, by simp⟩
      · exact ⟨adj_symm h12, by simp, by simp⟩
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨h23, by simp, by simp⟩
      · exact ⟨adj_symm h23, by simp, by simp⟩
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨h31, by simp, by simp⟩
      · exact ⟨adj_symm h31, by simp, by simp⟩

/-- Helper for `lemma1_step`: triangle `(x, y₁, z₁)` where `x` is first hit on `P`,
`y₁ ∈ B`, and `z₁ ∉ B`. -/
private lemma lemma1_step_one_in {G : SimpleGraph V} {P A B : List V} {x y₁ z₁ : V}
    (hP : IsPathList G P) (hPeq : P = A ++ x :: B)
    (hT1 : IsTriSub G x y₁ z₁)
    (hy₁A : y₁ ∉ A) (hz₁A : z₁ ∉ A) (hy₁B : y₁ ∈ B) (hz₁B : z₁ ∉ B)
    (hnot1 : ∀ u v, s(u, v) = s(x, y₁) ∨ s(u, v) = s(y₁, z₁) ∨ s(u, v) = s(z₁, x) →
      s(u, v) ∉ listEdges P) :
    ∃ Q R : List V,
      IsPathList G Q ∧ IsPathList G R ∧
      (∀ e, e ∈ listEdges Q → e ∉ listEdges R) ∧
      (∀ e, e ∈ listEdges Q ∨ e ∈ listEdges R ↔
        e ∈ listEdges P ∨ e = s(x, y₁) ∨ e = s(y₁, z₁) ∨ e = s(z₁, x)) ∧
      (∀ w ∈ x :: B, w ∈ R) := by
  have hacP : AdjChain G (A ++ x :: B) := hPeq ▸ hP.2.2
  rcases hT1 with ⟨hxy1, hyz1, hxz1, h12, h23, h31⟩
  obtain ⟨B₁, B₂, hBeq⟩ := List.append_of_mem hy₁B
  have hB1_ne : B₁ ≠ [] := by
    intro hnil
    subst hnil
    have : s(x, y₁) ∈ listEdges P := by
      rw [hPeq, hBeq, List.nil_append, listEdges_append_cons A x (y₁ :: B₂)]
      simp [listEdges]
    exact hnot1 x y₁ (Or.inl rfl) this
  obtain ⟨C, w, rfl⟩ := exists_snoc hB1_ne
  have hPsplit : P = A ++ [x] ++ C ++ [w, y₁] ++ B₂ := by
    rw [hPeq, hBeq]; simp
  let mid : List V := x :: (C ++ [w])
  let Q : List V := A ++ [x, y₁, w]
  let R : List V := mid.reverse ++ z₁ :: y₁ :: B₂
  have hnd_all : (A ++ mid ++ y₁ :: B₂).Nodup := by
    have : A ++ mid ++ y₁ :: B₂ = P := by simp [mid, hPsplit]
    exact this ▸ hP.2.1
  have hmid_nd : mid.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).2.1
  have hA_nd : A.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).1
  have hB2_nd : (y₁ :: B₂).Nodup := (List.nodup_append.mp hnd_all).2.1
  have hz₁_not_P : z₁ ∉ P := by
    rw [hPeq]; simp [hz₁A, hz₁B, hxz1.symm]
  have hP_ac_split : AdjChain G (A ++ [x]) ∧ AdjChain G mid ∧ G.Adj w y₁ ∧ AdjChain G (y₁ :: B₂) := by
    have h1 : AdjChain G (A ++ x :: ((C ++ [w]) ++ y₁ :: B₂)) := by
      rw [← hBeq]; exact hacP
    rw [adjChain_append_cons A x] at h1
    have h2 : AdjChain G ((x :: C) ++ w :: y₁ :: B₂) := by simpa using h1.2
    rw [adjChain_append_cons (x :: C) w (y₁ :: B₂)] at h2
    exact ⟨h1.1, by simpa [mid] using h2.1, h2.2.1, h2.2.2⟩
  have hQ_path : IsPathList G Q := by
    refine ⟨by simp [Q], ?_, ?_⟩
    · rw [List.nodup_append]
      have hxw : x ≠ w := by
        intro heq; subst heq
        exact (List.nodup_cons.mp hmid_nd).1 (by simp)
      have hyw : y₁ ≠ w := by
        intro heq
        have hw_mid : w ∈ A ++ mid := by simp [mid]
        have hw_B2 : w ∈ y₁ :: B₂ := by rw [← heq]; simp
        exact (List.nodup_append.mp hnd_all).2.2 w hw_mid w hw_B2 rfl
      refine ⟨hA_nd, by simp [hxy1, hxw, hyw], ?_⟩
      intro a ha b hb heq; subst heq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · exact (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).2.2 a ha a (by simp [mid]) rfl
      · exact hy₁A ha
      · exact (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).2.2 a ha a (by simp [mid]) rfl
    · have : Q = A ++ x :: [y₁, w] := rfl
      rw [this, adjChain_append_cons]
      exact ⟨hP_ac_split.1, h12, adj_symm hP_ac_split.2.2.1, trivial⟩
  have hR_path : IsPathList G R := by
    refine ⟨by simp [R], ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨List.nodup_reverse.mpr hmid_nd, List.nodup_cons.mpr ⟨?_, hB2_nd⟩, ?_⟩
      · intro hz
        exact hz₁_not_P (by rw [hPsplit]; simp [hz])
      · intro a ha b hb heq; subst heq
        rw [List.mem_reverse] at ha
        rw [List.mem_cons] at hb
        rcases hb with rfl | hb'
        · have haP : a ∈ P := by
            rw [hPsplit]
            simp only [mid, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | haC | rfl
            · simp
            · simp [haC]
            · simp
          exact hz₁_not_P haP
        · exact (List.nodup_append.mp hnd_all).2.2 a (by simp [ha]) a hb' rfl
    · have hmr : mid.reverse = (C ++ [w]).reverse ++ [x] := by simp [mid]
      have hR_eq : R = (C ++ [w]).reverse ++ x :: z₁ :: y₁ :: B₂ := by simp [R, hmr]
      rw [hR_eq, adjChain_append_cons]
      refine ⟨?_, adj_symm h31, adj_symm h23, hP_ac_split.2.2.2⟩
      rw [← hmr]
      exact adjChain_reverse hP_ac_split.2.1
  have hP_edges : ∀ e, e ∈ listEdges P ↔
      e ∈ listEdges (A ++ [x]) ∨ e ∈ listEdges mid ∨ e = s(w, y₁) ∨ e ∈ listEdges (y₁ :: B₂) := by
    intro e
    have h1 : P = A ++ x :: ((C ++ [w]) ++ y₁ :: B₂) := by rw [hPeq, hBeq]
    rw [h1, listEdges_append_cons A x]
    have h2 : x :: ((C ++ [w]) ++ y₁ :: B₂) = (x :: C) ++ w :: y₁ :: B₂ := by simp
    rw [h2, listEdges_append_cons (x :: C) w (y₁ :: B₂)]
    change e ∈ listEdges (A ++ [x]) ++ (listEdges mid ++ listEdges (w :: y₁ :: B₂)) ↔ _
    simp only [listEdges, List.mem_append, List.mem_cons]
  have hQ_edges : ∀ e, e ∈ listEdges Q ↔
      e ∈ listEdges (A ++ [x]) ∨ e = s(x, y₁) ∨ e = s(w, y₁) := by
    intro e
    have : Q = A ++ x :: [y₁, w] := rfl
    rw [this, listEdges_append_cons A x [y₁, w]]
    simp [listEdges, Sym2.eq_swap]
  have hR_edges : ∀ e, e ∈ listEdges R ↔
      e ∈ listEdges mid ∨ e = s(z₁, x) ∨ e = s(y₁, z₁) ∨ e ∈ listEdges (y₁ :: B₂) := by
    intro e
    have hmr : mid.reverse = (C ++ [w]).reverse ++ [x] := by simp [mid]
    have hR_eq : R = (C ++ [w]).reverse ++ x :: z₁ :: y₁ :: B₂ := by simp [R, hmr]
    rw [hR_eq, listEdges_append_cons, ← hmr, List.mem_append, mem_listEdges_reverse]
    simp [listEdges, Sym2.eq_swap]
  have hPnd_edges : (listEdges P).Nodup := nodup_listEdges hP.2.1
  have hP_edge_disj : ∀ e, e ∈ listEdges (A ++ [x]) →
      e ∉ listEdges mid ∧ e ≠ s(w, y₁) ∧ e ∉ listEdges (y₁ :: B₂) := by
    intro e heA
    have h1 : P = A ++ x :: ((C ++ [w]) ++ y₁ :: B₂) := by rw [hPeq, hBeq]
    rw [h1, listEdges_append_cons] at hPnd_edges
    have hnotR := (List.nodup_append.mp hPnd_edges).2.2 e heA
    have h2 : x :: ((C ++ [w]) ++ y₁ :: B₂) = (x :: C) ++ w :: y₁ :: B₂ := by simp
    rw [h2, listEdges_append_cons] at hnotR
    have h3 : (x :: C) ++ [w] = mid := rfl
    rw [h3] at hnotR
    refine ⟨?_, ?_, ?_⟩
    · intro hm; exact hnotR e (List.mem_append_left _ hm) rfl
    · rintro rfl; exact hnotR s(w, y₁) (List.mem_append_right _ (by simp [listEdges])) rfl
    · intro hm; exact hnotR e (List.mem_append_right _ (by simp [listEdges, hm])) rfl
  have hwy_not : s(w, y₁) ∉ listEdges mid ∧ s(w, y₁) ∉ listEdges (y₁ :: B₂) := by
    have h1 : P = A ++ x :: ((C ++ [w]) ++ y₁ :: B₂) := by rw [hPeq, hBeq]
    rw [h1, listEdges_append_cons] at hPnd_edges
    have hnd2 := (List.nodup_append.mp hPnd_edges).2.1
    have h2 : x :: ((C ++ [w]) ++ y₁ :: B₂) = (x :: C) ++ w :: y₁ :: B₂ := by simp
    rw [h2, listEdges_append_cons] at hnd2
    have h3 : (x :: C) ++ [w] = mid := rfl
    rw [h3] at hnd2
    have hnd_r := (List.nodup_append.mp hnd2).2.1
    simp only [listEdges, List.nodup_cons] at hnd_r
    refine ⟨?_, hnd_r.1⟩
    intro hm
    exact (List.nodup_append.mp hnd2).2.2 s(w, y₁) hm s(w, y₁) (by simp [listEdges]) rfl
  refine ⟨Q, R, hQ_path, hR_path, ?_, ?_, ?_⟩
  · intro e heQ heR
    rw [hQ_edges] at heQ
    rw [hR_edges] at heR
    rcases heQ with hA' | rfl | rfl
    · rcases heR with hM | rfl | rfl | hB'
      · exact (hP_edge_disj e hA').1 hM
      · exact hnot1 z₁ x (Or.inr (Or.inr rfl)) ((hP_edges _).mpr (Or.inl hA'))
      · exact hnot1 y₁ z₁ (Or.inr (Or.inl rfl)) ((hP_edges _).mpr (Or.inl hA'))
      · exact (hP_edge_disj e hA').2.2 hB'
    · rcases heR with hM | heq | heq | hB'
      · exact hnot1 x y₁ (Or.inl rfl) ((hP_edges _).mpr (Or.inr (Or.inl hM)))
      · rw [Sym2.eq_iff] at heq; rcases heq with ⟨heq1, _⟩ | ⟨_, heq2⟩
        · exact hxz1 heq1
        · exact hyz1 heq2
      · rw [Sym2.eq_iff] at heq; rcases heq with ⟨heq1, _⟩ | ⟨heq1, _⟩
        · exact hxy1 heq1
        · exact hxz1 heq1
      · exact hnot1 x y₁ (Or.inl rfl) ((hP_edges _).mpr (Or.inr (Or.inr (Or.inr hB'))))
    · rcases heR with hM | heq | heq | hB'
      · exact hwy_not.1 hM
      · exact hnot1 z₁ x (Or.inr (Or.inr rfl)) (heq ▸ (hP_edges _).mpr (Or.inr (Or.inr (Or.inl rfl))))
      · exact hnot1 y₁ z₁ (Or.inr (Or.inl rfl)) (heq ▸ (hP_edges _).mpr (Or.inr (Or.inr (Or.inl rfl))))
      · exact hwy_not.2 hB'
  · intro e
    rw [hQ_edges, hR_edges, hP_edges]
    tauto
  · intro u hu
    rw [hBeq] at hu
    simp only [R, mid, List.mem_append, List.mem_reverse, List.mem_cons] at hu ⊢
    tauto

/-- Helper for `lemma1_step`: triangle `(x, y₁, z₁)` where `x` is first hit on `P`,
and both `y₁, z₁ ∈ B` with `y₁` before `z₁`. -/
private lemma lemma1_step_both_in {G : SimpleGraph V} {P A B : List V} {x y₁ z₁ : V}
    (hP : IsPathList G P) (hPeq : P = A ++ x :: B)
    (hT1 : IsTriSub G x y₁ z₁)
    (hy₁A : y₁ ∉ A) (hz₁A : z₁ ∉ A)
    (hBsplit : ∃ D₁ D₂ D₃ : List V, B = D₁ ++ y₁ :: D₂ ++ z₁ :: D₃)
    (hnot1 : ∀ u v, s(u, v) = s(x, y₁) ∨ s(u, v) = s(y₁, z₁) ∨ s(u, v) = s(z₁, x) →
      s(u, v) ∉ listEdges P) :
    ∃ Q R : List V,
      IsPathList G Q ∧ IsPathList G R ∧
      (∀ e, e ∈ listEdges Q → e ∉ listEdges R) ∧
      (∀ e, e ∈ listEdges Q ∨ e ∈ listEdges R ↔
        e ∈ listEdges P ∨ e = s(x, y₁) ∨ e = s(y₁, z₁) ∨ e = s(z₁, x)) ∧
      (∀ w ∈ x :: B, w ∈ R) := by
  have hacP : AdjChain G (A ++ x :: B) := hPeq ▸ hP.2.2
  obtain ⟨D₁, D₂, D₃, hBeq⟩ := hBsplit
  rcases hT1 with ⟨hxy1, hyz1, hxz1, h12, h23, h31⟩
  have hD2_ne : D₂ ≠ [] := by
    intro hnil
    subst hnil
    have : s(y₁, z₁) ∈ listEdges P := by
      rw [hPeq, hBeq]
      have h1 : A ++ x :: (D₁ ++ [y₁] ++ z₁ :: D₃) =
          (A ++ x :: D₁) ++ y₁ :: z₁ :: D₃ := by simp
      rw [h1, listEdges_append_cons]
      simp [listEdges]
    exact hnot1 y₁ z₁ (Or.inr (Or.inl rfl)) this
  obtain ⟨E, w, rfl⟩ := exists_snoc hD2_ne
  let mid : List V := (x :: D₁ ++ y₁ :: E) ++ [w]
  let Q : List V := A ++ [x, y₁, z₁, w]
  let R : List V := mid.reverse ++ z₁ :: D₃
  have hP_mid : P = A ++ mid ++ z₁ :: D₃ := by
    rw [hPeq, hBeq]; simp [mid]
  have hP_split3 : P = A ++ x :: ((D₁ ++ y₁ :: E) ++ w :: z₁ :: D₃) := by
    rw [hPeq, hBeq]; simp
  have hnd_all : (A ++ mid ++ z₁ :: D₃).Nodup := hP_mid ▸ hP.2.1
  have hA_nd : A.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).1
  have hmid_nd : mid.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).2.1
  have hD3_nd : (z₁ :: D₃).Nodup := (List.nodup_append.mp hnd_all).2.1
  have hP_ac_split : AdjChain G (A ++ [x]) ∧ AdjChain G mid ∧ G.Adj w z₁ ∧ AdjChain G (z₁ :: D₃) := by
    have h1 : AdjChain G (A ++ x :: ((D₁ ++ y₁ :: E) ++ w :: z₁ :: D₃)) := hP_split3 ▸ hP.2.2
    rw [adjChain_append_cons A x] at h1
    have h2 : AdjChain G ((x :: D₁ ++ y₁ :: E) ++ w :: z₁ :: D₃) := by simpa using h1.2
    rw [adjChain_append_cons (x :: D₁ ++ y₁ :: E) w (z₁ :: D₃)] at h2
    exact ⟨h1.1, h2.1, h2.2.1, h2.2.2⟩
  have hQ_path : IsPathList G Q := by
    refine ⟨by simp [Q], ?_, ?_⟩
    · rw [List.nodup_append]
      have hxw : x ≠ w := by
        intro heq
        have h1 : mid = x :: (D₁ ++ y₁ :: E ++ [w]) := by simp [mid]
        rw [h1, List.nodup_cons] at hmid_nd
        exact hmid_nd.1 (by rw [heq]; simp)
      have hyw : y₁ ≠ w := by
        intro heq
        have h1 : mid = (x :: D₁) ++ y₁ :: (E ++ [w]) := by simp [mid]
        rw [h1, List.nodup_append] at hmid_nd
        exact (List.nodup_cons.mp hmid_nd.2.1).1 (by rw [heq]; simp)
      have hzw : z₁ ≠ w := by
        intro heq
        have hw1 : w ∈ A ++ mid := by simp [mid]
        have hw2 : w ∈ z₁ :: D₃ := by rw [← heq]; simp
        exact (List.nodup_append.mp hnd_all).2.2 w hw1 w hw2 rfl
      refine ⟨hA_nd, by simp [hxy1, hxz1, hxw, hyz1, hyw, hzw], ?_⟩
      intro a ha b hb heq; subst heq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · exact (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).2.2 a ha a (by simp [mid]) rfl
      · exact hy₁A ha
      · exact hz₁A ha
      · exact (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).2.2 a ha a (by simp [mid]) rfl
    · have : Q = A ++ x :: [y₁, z₁, w] := rfl
      rw [this, adjChain_append_cons]
      exact ⟨hP_ac_split.1, h12, h23, adj_symm hP_ac_split.2.2.1, trivial⟩
  have hR_path : IsPathList G R := by
    refine ⟨by simp [R], ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨List.nodup_reverse.mpr hmid_nd, hD3_nd, ?_⟩
      intro a ha b hb heq; subst heq
      rw [List.mem_reverse] at ha
      exact (List.nodup_append.mp hnd_all).2.2 a (by simp [ha]) a hb rfl
    · have hmid_cons : mid = x :: (D₁ ++ y₁ :: E ++ [w]) := by simp [mid]
      have hmr : mid.reverse = (D₁ ++ y₁ :: E ++ [w]).reverse ++ [x] := by rw [hmid_cons]; simp
      have hR_eq : R = (D₁ ++ y₁ :: E ++ [w]).reverse ++ x :: z₁ :: D₃ := by simp [R, hmr]
      rw [hR_eq, adjChain_append_cons]
      refine ⟨?_, adj_symm h31, hP_ac_split.2.2.2⟩
      rw [← hmr]
      exact adjChain_reverse hP_ac_split.2.1
  have hP_edges : ∀ e, e ∈ listEdges P ↔
      e ∈ listEdges (A ++ [x]) ∨ e ∈ listEdges mid ∨ e = s(w, z₁) ∨ e ∈ listEdges (z₁ :: D₃) := by
    intro e
    rw [hP_split3, listEdges_append_cons A x]
    have h2 : x :: ((D₁ ++ y₁ :: E) ++ w :: z₁ :: D₃) =
        (x :: D₁ ++ y₁ :: E) ++ w :: z₁ :: D₃ := by simp
    rw [h2, listEdges_append_cons (x :: D₁ ++ y₁ :: E) w (z₁ :: D₃)]
    change e ∈ listEdges (A ++ [x]) ++ (listEdges mid ++ listEdges (w :: z₁ :: D₃)) ↔ _
    simp only [listEdges, List.mem_append, List.mem_cons]
  have hQ_edges : ∀ e, e ∈ listEdges Q ↔
      e ∈ listEdges (A ++ [x]) ∨ e = s(x, y₁) ∨ e = s(y₁, z₁) ∨ e = s(w, z₁) := by
    intro e
    have : Q = A ++ x :: [y₁, z₁, w] := rfl
    rw [this, listEdges_append_cons A x [y₁, z₁, w]]
    simp [listEdges, Sym2.eq_swap]
  have hR_edges : ∀ e, e ∈ listEdges R ↔
      e ∈ listEdges mid ∨ e = s(z₁, x) ∨ e ∈ listEdges (z₁ :: D₃) := by
    intro e
    have hmid_cons : mid = x :: (D₁ ++ y₁ :: E ++ [w]) := by simp [mid]
    have hmr : mid.reverse = (D₁ ++ y₁ :: E ++ [w]).reverse ++ [x] := by rw [hmid_cons]; simp
    have hR_eq : R = (D₁ ++ y₁ :: E ++ [w]).reverse ++ x :: z₁ :: D₃ := by simp [R, hmr]
    rw [hR_eq, listEdges_append_cons, ← hmr, List.mem_append, mem_listEdges_reverse]
    simp [listEdges, Sym2.eq_swap]
  have hPnd_edges : (listEdges P).Nodup := nodup_listEdges hP.2.1
  have hP_edge_disj : ∀ e, e ∈ listEdges (A ++ [x]) →
      e ∉ listEdges mid ∧ e ≠ s(w, z₁) ∧ e ∉ listEdges (z₁ :: D₃) := by
    intro e heA
    rw [hP_split3, listEdges_append_cons A x] at hPnd_edges
    have hnotR := (List.nodup_append.mp hPnd_edges).2.2 e heA
    have h2 : x :: ((D₁ ++ y₁ :: E) ++ w :: z₁ :: D₃) =
        (x :: D₁ ++ y₁ :: E) ++ w :: z₁ :: D₃ := by simp
    rw [h2, listEdges_append_cons] at hnotR
    change ∀ b ∈ listEdges mid ++ listEdges (w :: z₁ :: D₃), e ≠ b at hnotR
    refine ⟨?_, ?_, ?_⟩
    · intro hm; exact hnotR e (List.mem_append_left _ hm) rfl
    · rintro rfl; exact hnotR s(w, z₁) (List.mem_append_right _ (by simp [listEdges])) rfl
    · intro hm; exact hnotR e (List.mem_append_right _ (by simp [listEdges, hm])) rfl
  have hwz_not : s(w, z₁) ∉ listEdges mid ∧ s(w, z₁) ∉ listEdges (z₁ :: D₃) := by
    rw [hP_split3, listEdges_append_cons A x] at hPnd_edges
    have hnd2 := (List.nodup_append.mp hPnd_edges).2.1
    have h2 : x :: ((D₁ ++ y₁ :: E) ++ w :: z₁ :: D₃) =
        (x :: D₁ ++ y₁ :: E) ++ w :: z₁ :: D₃ := by simp
    rw [h2, listEdges_append_cons] at hnd2
    change (listEdges mid ++ listEdges (w :: z₁ :: D₃)).Nodup at hnd2
    have hnd_r := (List.nodup_append.mp hnd2).2.1
    simp only [listEdges, List.nodup_cons] at hnd_r
    refine ⟨?_, hnd_r.1⟩
    intro hm
    exact (List.nodup_append.mp hnd2).2.2 s(w, z₁) hm s(w, z₁) (by simp [listEdges]) rfl
  refine ⟨Q, R, hQ_path, hR_path, ?_, ?_, ?_⟩
  · intro e heQ heR
    rw [hQ_edges] at heQ
    rw [hR_edges] at heR
    rcases heQ with hA' | rfl | rfl | rfl
    · rcases heR with hM | rfl | hD'
      · exact (hP_edge_disj e hA').1 hM
      · exact hnot1 z₁ x (Or.inr (Or.inr rfl)) ((hP_edges _).mpr (Or.inl hA'))
      · exact (hP_edge_disj e hA').2.2 hD'
    · rcases heR with hM | heq | hD'
      · exact hnot1 x y₁ (Or.inl rfl) ((hP_edges _).mpr (Or.inr (Or.inl hM)))
      · rw [Sym2.eq_iff] at heq; rcases heq with ⟨heq1, _⟩ | ⟨_, heq2⟩
        · exact hxz1 heq1
        · exact hyz1 heq2
      · exact hnot1 x y₁ (Or.inl rfl) ((hP_edges _).mpr (Or.inr (Or.inr (Or.inr hD'))))
    · rcases heR with hM | heq | hD'
      · exact hnot1 y₁ z₁ (Or.inr (Or.inl rfl)) ((hP_edges _).mpr (Or.inr (Or.inl hM)))
      · rw [Sym2.eq_iff] at heq; rcases heq with ⟨heq1, _⟩ | ⟨heq1, _⟩
        · exact hyz1 heq1
        · exact hxy1 heq1.symm
      · exact hnot1 y₁ z₁ (Or.inr (Or.inl rfl)) ((hP_edges _).mpr (Or.inr (Or.inr (Or.inr hD'))))
    · rcases heR with hM | heq | hD'
      · exact hwz_not.1 hM
      · exact hnot1 z₁ x (Or.inr (Or.inr rfl)) (heq ▸ (hP_edges _).mpr (Or.inr (Or.inr (Or.inl rfl))))
      · exact hwz_not.2 hD'
  · intro e
    rw [hQ_edges, hR_edges, hP_edges]
    tauto
  · intro u hu
    rw [hBeq] at hu
    simp only [R, mid, List.mem_append, List.mem_reverse, List.mem_cons] at hu ⊢
    tauto

/-- One step of Lemma 1: given a simple path `P` and a triangle `(x, y, z)` edge-disjoint from `P`
such that `x` is the FIRST vertex along `P` belonging to `{x, y, z}`, we can decompose
`listGraph G P ⊔ triGraph G x y z` into TWO edge-disjoint simple paths `Q` and `R`, where every
vertex of `P` at or after `x` lies in `R`! -/
private lemma lemma1_step {G : SimpleGraph V} {P : List V} {x y z : V}
    (hP : IsPathList G P)
    (hT : IsTriSub G x y z)
    (hdisj : listGraph G P ⊓ triGraph G x y z = ⊥)
    (hA : ∃ A B : List V, P = A ++ x :: B ∧ y ∉ A ∧ z ∉ A) :
    ∃ Q R : List V,
      IsPathList G Q ∧ IsPathList G R ∧
      listGraph G Q ⊓ listGraph G R = ⊥ ∧
      listGraph G Q ⊔ listGraph G R = listGraph G P ⊔ triGraph G x y z ∧
      (∀ A B, P = A ++ x :: B → ∀ w ∈ x :: B, w ∈ R) := by
  obtain ⟨A, B, hPeq, hyA, hzA⟩ := hA
  rcases hT with ⟨hxy, hyz, hxz, hadj_xy, hadj_yz, hadj_zx⟩
  have hT' : IsTriSub G x y z := ⟨hxy, hyz, hxz, hadj_xy, hadj_yz, hadj_zx⟩
  have hndP : (A ++ x :: B).Nodup := hPeq ▸ hP.2.1
  have hacP : AdjChain G (A ++ x :: B) := hPeq ▸ hP.2.2
  have hnot_edge : ∀ u v, s(u, v) = s(x, y) ∨ s(u, v) = s(y, z) ∨ s(u, v) = s(z, x) →
      s(u, v) ∉ listEdges P := by
    intro u v hmem hPmem
    have htri : (triGraph G x y z).Adj u v := (mem_triGraph_iff hT').mpr hmem
    have hlg : (listGraph G P).Adj u v := ⟨htri.1, hPmem⟩
    have hinf : (listGraph G P ⊓ triGraph G x y z).Adj u v := ⟨hlg, htri⟩
    rw [hdisj] at hinf
    exact hinf
  have huniq_split : ∀ A' B', P = A' ++ x :: B' → A' = A ∧ B' = B := by
    intro A' B' hEq
    have hEq2 : A' ++ x :: B' = A ++ x :: B := hEq.symm.trans hPeq
    have hxA : x ∉ A := fun hx => (List.nodup_append.mp hndP).2.2 x hx x (by simp) rfl
    have hndP' : (A' ++ x :: B').Nodup := hEq ▸ hP.2.1
    have hxA' : x ∉ A' := fun hx => (List.nodup_append.mp hndP').2.2 x hx x (by simp) rfl
    have hidx : A'.length = A.length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmem : (A' ++ x :: B')[A'.length]'(by simp) = (A ++ x :: B)[A'.length]'(by simp; omega) := by
          simp [hEq2]
        rw [List.getElem_append_right le_rfl] at hmem
        simp only [Nat.sub_self, List.getElem_cons_zero] at hmem
        rw [List.getElem_append_left hlt] at hmem
        exact hxA (hmem ▸ List.getElem_mem hlt)
      · have hmem : (A ++ x :: B)[A.length]'(by simp) = (A' ++ x :: B')[A.length]'(by simp; omega) := by
          simp [hEq2]
        rw [List.getElem_append_right le_rfl] at hmem
        simp only [Nat.sub_self, List.getElem_cons_zero] at hmem
        rw [List.getElem_append_left hgt] at hmem
        exact hxA' (hmem ▸ List.getElem_mem hgt)
    have hAA : A' = A := by
      have := congrArg (List.take A.length) hEq2
      simpa [hidx] using this
    subst hAA
    have hBB : B' = B := by simpa using hEq2
    exact ⟨rfl, hBB⟩
  have mk_result : ∀ (Q R : List V),
      IsPathList G Q → IsPathList G R →
      (∀ e, e ∈ listEdges Q → e ∉ listEdges R) →
      (∀ e, e ∈ listEdges Q ∨ e ∈ listEdges R ↔
        e ∈ listEdges P ∨ e = s(x, y) ∨ e = s(y, z) ∨ e = s(z, x)) →
      (∀ w ∈ x :: B, w ∈ R) →
      ∃ Q' R' : List V,
        IsPathList G Q' ∧ IsPathList G R' ∧
        listGraph G Q' ⊓ listGraph G R' = ⊥ ∧
        listGraph G Q' ⊔ listGraph G R' = listGraph G P ⊔ triGraph G x y z ∧
        (∀ A' B', P = A' ++ x :: B' → ∀ w ∈ x :: B', w ∈ R') := by
    intro Q R hQ hR hQR_disj hQR_union hBsub
    refine ⟨Q, R, hQ, hR, ?_, ?_, ?_⟩
    · ext u v
      simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
      intro h1 h2
      exact hQR_disj s(u, v) h1.2 h2.2
    · ext u v
      simp only [SimpleGraph.sup_adj]
      constructor
      · rintro (h1 | h2)
        · have hmem := (hQR_union s(u, v)).mp (Or.inl h1.2)
          rcases hmem with hPmem | hTmem
          · exact Or.inl ⟨h1.1, hPmem⟩
          · exact Or.inr ((mem_triGraph_iff hT').mpr hTmem)
        · have hmem := (hQR_union s(u, v)).mp (Or.inr h2.2)
          rcases hmem with hPmem | hTmem
          · exact Or.inl ⟨h2.1, hPmem⟩
          · exact Or.inr ((mem_triGraph_iff hT').mpr hTmem)
      · rintro (h1 | h2)
        · have hmem := (hQR_union s(u, v)).mpr (Or.inl h1.2)
          rcases hmem with hQm | hRm
          · exact Or.inl ⟨h1.1, hQm⟩
          · exact Or.inr ⟨h1.1, hRm⟩
        · have hTmem := (mem_triGraph_iff hT').mp h2
          have hmem := (hQR_union s(u, v)).mpr (Or.inr hTmem)
          rcases hmem with hQm | hRm
          · exact Or.inl ⟨h2.1, hQm⟩
          · exact Or.inr ⟨h2.1, hRm⟩
    · intro A' B' hEq w hw
      obtain ⟨rfl, rfl⟩ := huniq_split A' B' hEq
      exact hBsub w hw
  by_cases hyB : y ∈ B <;> by_cases hzB : z ∈ B
  · obtain ⟨B₁, B₂, hBeq⟩ := List.append_of_mem hyB
    have hz_in : z ∈ B₁ ∨ z ∈ B₂ := by
      have : z ∈ B₁ ++ y :: B₂ := hBeq ▸ hzB
      simp only [List.mem_append, List.mem_cons] at this
      rcases this with h1 | rfl | h2
      · exact Or.inl h1
      · exact absurd rfl hyz
      · exact Or.inr h2
    rcases hz_in with hz1 | hz2
    · obtain ⟨D₁, D₂, hB1eq⟩ := List.append_of_mem hz1
      have hBsplit : B = D₁ ++ z :: D₂ ++ y :: B₂ := by rw [hBeq, hB1eq]
      have hTswap : IsTriSub G x z y :=
        ⟨hxz, hyz.symm, hxy, adj_symm hadj_zx, adj_symm hadj_yz, adj_symm hadj_xy⟩
      obtain ⟨Q, R, hQ, hR, hd, hu, hsub⟩ :=
        lemma1_step_both_in hP hPeq hTswap hzA hyA ⟨D₁, D₂, B₂, hBsplit⟩ (by
          intro u v h
          apply hnot_edge u v
          rcases h with h1 | h2 | h3
          · exact Or.inr (Or.inr (h1.trans Sym2.eq_swap))
          · exact Or.inr (Or.inl (h2.trans Sym2.eq_swap))
          · exact Or.inl (h3.trans Sym2.eq_swap))
      exact mk_result Q R hQ hR hd (fun e => by
        rw [hu e]
        have h1 : s(x, z) = s(z, x) := Sym2.eq_swap
        have h2 : s(z, y) = s(y, z) := Sym2.eq_swap
        have h3 : s(y, x) = s(x, y) := Sym2.eq_swap
        rw [h1, h2, h3]; tauto) hsub
    · obtain ⟨D₂, D₃, hB2eq⟩ := List.append_of_mem hz2
      have hBsplit : B = B₁ ++ y :: D₂ ++ z :: D₃ := by rw [hBeq, hB2eq]; simp
      obtain ⟨Q, R, hQ, hR, hd, hu, hsub⟩ :=
        lemma1_step_both_in hP hPeq hT' hyA hzA ⟨B₁, D₂, D₃, hBsplit⟩ hnot_edge
      exact mk_result Q R hQ hR hd hu hsub
  · obtain ⟨Q, R, hQ, hR, hd, hu, hsub⟩ :=
      lemma1_step_one_in hP hPeq hT' hyA hzA hyB hzB hnot_edge
    exact mk_result Q R hQ hR hd hu hsub
  · have hTswap : IsTriSub G x z y :=
      ⟨hxz, hyz.symm, hxy, adj_symm hadj_zx, adj_symm hadj_yz, adj_symm hadj_xy⟩
    obtain ⟨Q, R, hQ, hR, hd, hu, hsub⟩ :=
      lemma1_step_one_in hP hPeq hTswap hzA hyA hzB hyB (by
        intro u v h
        apply hnot_edge u v
        rcases h with h1 | h2 | h3
        · exact Or.inr (Or.inr (h1.trans Sym2.eq_swap))
        · exact Or.inr (Or.inl (h2.trans Sym2.eq_swap))
        · exact Or.inl (h3.trans Sym2.eq_swap))
    exact mk_result Q R hQ hR hd (fun e => by
      rw [hu e]
      have h1 : s(x, z) = s(z, x) := Sym2.eq_swap
      have h2 : s(z, y) = s(y, z) := Sym2.eq_swap
      have h3 : s(y, x) = s(x, y) := Sym2.eq_swap
      rw [h1, h2, h3]; tauto) hsub
  · let Q : List V := A ++ [x, y, z]
    let R : List V := z :: x :: B
    have hz_not_P : z ∉ P := by rw [hPeq]; simp [hzA, hzB, hxz.symm]
    have hP_ac := (adjChain_append_cons A x B).mp hacP
    have hQ_path : IsPathList G Q := by
      refine ⟨by simp [Q], ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨(List.nodup_append.mp hndP).1, by simp [hxy, hxz, hyz], ?_⟩
        intro a ha b hb heq; subst heq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl
        · exact (List.nodup_append.mp hndP).2.2 a ha a (by simp) rfl
        · exact hyA ha
        · exact hzA ha
      · have : Q = A ++ x :: [y, z] := rfl
        rw [this, adjChain_append_cons]
        exact ⟨hP_ac.1, hadj_xy, hadj_yz, trivial⟩
    have hR_path : IsPathList G R := by
      refine ⟨by simp [R], ?_, ?_⟩
      · refine List.nodup_cons.mpr ⟨?_, (List.nodup_append.mp hndP).2.1⟩
        intro hz
        exact hz_not_P (by rw [hPeq]; simp [hz])
      · exact ⟨hadj_zx, hP_ac.2⟩
    have hP_edges : ∀ e, e ∈ listEdges P ↔ e ∈ listEdges (A ++ [x]) ∨ e ∈ listEdges (x :: B) := by
      intro e; rw [hPeq, listEdges_append_cons, List.mem_append]
    have hQ_edges : ∀ e, e ∈ listEdges Q ↔
        e ∈ listEdges (A ++ [x]) ∨ e = s(x, y) ∨ e = s(y, z) := by
      intro e
      have : Q = A ++ x :: [y, z] := rfl
      rw [this, listEdges_append_cons]; simp [listEdges]
    have hR_edges : ∀ e, e ∈ listEdges R ↔ e = s(z, x) ∨ e ∈ listEdges (x :: B) := by
      intro e; simp [R, listEdges]
    have hPnd_edges : (listEdges P).Nodup := nodup_listEdges hP.2.1
    rw [hPeq, listEdges_append_cons] at hPnd_edges
    refine mk_result Q R hQ_path hR_path ?_ ?_ (fun w hw => List.mem_cons_of_mem z hw)
    · intro e heQ heR
      rw [hQ_edges] at heQ
      rw [hR_edges] at heR
      rcases heQ with hA' | rfl | rfl
      · rcases heR with rfl | hB'
        · exact hnot_edge z x (Or.inr (Or.inr rfl)) ((hP_edges _).mpr (Or.inl hA'))
        · exact (List.nodup_append.mp hPnd_edges).2.2 e hA' e hB' rfl
      · rcases heR with heq | hB'
        · rw [Sym2.eq_iff] at heq; rcases heq with ⟨heq1, _⟩ | ⟨_, heq2⟩
          · exact hxz heq1
          · exact hyz heq2
        · exact hnot_edge x y (Or.inl rfl) ((hP_edges _).mpr (Or.inr hB'))
      · rcases heR with heq | hB'
        · rw [Sym2.eq_iff] at heq; rcases heq with ⟨heq1, _⟩ | ⟨heq1, _⟩
          · exact hyz heq1
          · exact hxy heq1.symm
        · exact hnot_edge y z (Or.inr (Or.inl rfl)) ((hP_edges _).mpr (Or.inr hB'))
    · intro e
      rw [hQ_edges, hR_edges, hP_edges]
      tauto

private lemma tri_rotate {G : SimpleGraph V} {p q r u : V}
    (hT : IsTriSub G p q r) (hu : u ∈ triVerts (p, q, r)) :
    ∃ y z : V, triGraph G p q r = triGraph G u y z ∧
      triVerts (p, q, r) = ({u, y, z} : Finset V) ∧ IsTriSub G u y z := by
  rcases hT with ⟨hpq, hqr, hpr, h12, h23, h31⟩
  have hu_or : u = p ∨ u = q ∨ u = r := by simpa [triVerts] using hu
  rcases hu_or with rfl | rfl | rfl
  · exact ⟨q, r, rfl, rfl, hpq, hqr, hpr, h12, h23, h31⟩
  · refine ⟨r, p, ?_, ?_, hqr, hpr.symm, hpq.symm, h23, h31, h12⟩
    · ext s t; simp only [triGraph, Finset.mem_insert, Finset.mem_singleton]; tauto
    · ext s; simp only [triVerts, Finset.mem_insert, Finset.mem_singleton]; tauto
  · refine ⟨p, q, ?_, ?_, hpr.symm, hpq, hqr.symm, h31, h12, h23⟩
    · ext s t; simp only [triGraph, Finset.mem_insert, Finset.mem_singleton]; tauto
    · ext s; simp only [triVerts, Finset.mem_insert, Finset.mem_singleton]; tauto

/-- **Lemma 1 (Anto & Basavaraju 2023):** A simple path `P` together with `j` pairwise
vertex-disjoint triangles edge-disjoint from `P` and each intersecting `V(P)` decomposes into
`j + 1` edge-disjoint simple paths. -/
private lemma lemma1_path_triangles {G : SimpleGraph V} :
    ∀ (Ts : List (V × V × V)) (P : List V),
      IsPathList G P →
      (∀ T ∈ Ts, IsTriSub G T.1 T.2.1 T.2.2) →
      Ts.Pairwise (fun T₁ T₂ => Disjoint (triVerts T₁) (triVerts T₂)) →
      (∀ T ∈ Ts, listGraph G P ⊓ triGraph G T.1 T.2.1 T.2.2 = ⊥) →
      (∀ T ∈ Ts, ∃ v ∈ triVerts T, v ∈ P) →
      HasDecomp (listGraph G P ⊔ trisGraph G Ts) (Ts.length + 1) := by
  intro Ts
  induction hlen : Ts.length generalizing Ts with
  | zero =>
    intro P hP _ _ _ _
    cases Ts with
    | nil =>
      simpa [trisGraph] using hasDecomp_listGraph hP
    | cons _ _ => simp at hlen
  | succ j ih =>
    intro P hP hTsub hTdisj hPdisj hPhit
    have hTs_ne : Ts ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    -- Find the earliest vertex `x` along `P` that lies in `⋃ T ∈ Ts, triVerts T`
    have hex_hit : ∃ v ∈ P, ∃ T ∈ Ts, v ∈ triVerts T := by
      cases Ts with
      | nil => exact absurd rfl hTs_ne
      | cons T₀ _ =>
        obtain ⟨v, hvT, hvP⟩ := hPhit T₀ (List.mem_cons_self ..)
        exact ⟨v, hvP, T₀, List.mem_cons_self .., hvT⟩
    -- Find minimum index in `P` hitting some `T ∈ Ts`
    have hex_idx : ∃ k : ℕ, ∃ hk : k < P.length, ∃ T ∈ Ts, P[k] ∈ triVerts T := by
      obtain ⟨v, hvP, T, hT, hvT⟩ := hex_hit
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hvP
      exact ⟨k, hk, T, hT, hvT⟩
    set k₀ := Nat.find hex_idx
    obtain ⟨hk₀, T₀, hT₀_mem, hx_in_T₀⟩ := Nat.find_spec hex_idx
    have hk₀_min : ∀ m < k₀, ∀ hm : m < P.length, ∀ T ∈ Ts, P[m] ∉ triVerts T := by
      intro m hmlt hm T hT hmT
      exact Nat.find_min hex_idx hmlt ⟨hm, T, hT, hmT⟩
    set x := P[k₀]
    -- Split `P = A ++ x :: B` with `A = P.take k₀`
    let A := P.take k₀
    let B := P.drop (k₀ + 1)
    have hPeq : P = A ++ x :: B := by
      have h1 : P.take k₀ ++ P.drop k₀ = P := List.take_append_drop k₀ P
      rw [← h1, List.drop_eq_getElem_cons hk₀]
    have hA_nohit : ∀ T ∈ Ts, ∀ u ∈ triVerts T, u ∉ A := by
      intro T hT u hu huA
      obtain ⟨m, hmA, rfl⟩ := List.getElem_of_mem huA
      have hm_lt : m < k₀ := by
        have := hmA; simp only [A, List.length_take] at this; omega
      have hmP : m < P.length := lt_trans hm_lt hk₀
      have heq : A[m] = P[m] := List.getElem_take
      rw [heq] at hu
      exact hk₀_min m hm_lt hmP T hT hu
    -- Remove `T₀` from `Ts`
    obtain ⟨Ts₁, Ts₂, hTs_eq⟩ := List.append_of_mem hT₀_mem
    let Ts' := Ts₁ ++ Ts₂
    have hTs'_len : Ts'.length = j := by
      have : Ts.length = Ts₁.length + 1 + Ts₂.length := by rw [hTs_eq]; simp; omega
      have : Ts'.length = Ts₁.length + Ts₂.length := by simp [Ts']
      omega
    have hTs'_sub : ∀ T ∈ Ts', T ∈ Ts := by
      intro T hT
      rw [hTs_eq]
      simp only [Ts', List.mem_append, List.mem_cons] at hT ⊢
      tauto
    have hTs'_disj_T₀ : ∀ T ∈ Ts', Disjoint (triVerts T) (triVerts T₀) := by
      intro T hT
      rw [hTs_eq, List.pairwise_append] at hTdisj
      simp only [Ts', List.mem_append] at hT
      rcases hT with h1 | h2
      · exact hTdisj.2.2 T h1 T₀ (List.mem_cons_self ..)
      · exact (List.pairwise_cons.mp hTdisj.2.1).1 T h2 |>.symm
    have hTs'_pw : Ts'.Pairwise (fun T₁ T₂ => Disjoint (triVerts T₁) (triVerts T₂)) := by
      rw [hTs_eq, List.pairwise_append] at hTdisj
      rw [List.pairwise_append]
      exact ⟨hTdisj.1, (List.pairwise_cons.mp hTdisj.2.1).2,
        fun a ha b hb => hTdisj.2.2 a ha b (List.mem_cons_of_mem T₀ hb)⟩
    -- Reorder `T₀ = (a, b, c)` so `x` is the first vertex `(x, y, z)`
    rcases T₀ with ⟨a, b, c⟩
    have hT₀_sub : IsTriSub G a b c := hTsub (a, b, c) hT₀_mem
    obtain ⟨y, z, htri_eq, hverts_eq, hxyz_tri⟩ := tri_rotate hT₀_sub hx_in_T₀
    -- Apply `lemma1_step` to `P` and `(x, y, z)`
    have hPdisj₀ : listGraph G P ⊓ triGraph G x y z = ⊥ :=
      htri_eq ▸ hPdisj (a, b, c) hT₀_mem
    have hyA : y ∉ A := hA_nohit (a, b, c) hT₀_mem y (by rw [hverts_eq]; simp)
    have hzA : z ∉ A := hA_nohit (a, b, c) hT₀_mem z (by rw [hverts_eq]; simp)
    obtain ⟨Q, R, hQ, hR, hQR_disj, hQR_sup, hBsub⟩ :=
      lemma1_step hP hxyz_tri hPdisj₀ ⟨A, B, hPeq, hyA, hzA⟩
    -- Apply IH to `Ts'` and `R`!
    have hRdisj : ∀ T ∈ Ts', listGraph G R ⊓ triGraph G T.1 T.2.1 T.2.2 = ⊥ := by
      intro T hT
      have hR_le : listGraph G R ≤ listGraph G P ⊔ triGraph G x y z := by
        rw [← hQR_sup]; exact le_sup_right
      have hdisjP : listGraph G P ⊓ triGraph G T.1 T.2.1 T.2.2 = ⊥ :=
        hPdisj T (hTs'_sub T hT)
      have hdisjT0 : triGraph G x y z ⊓ triGraph G T.1 T.2.1 T.2.2 = ⊥ := by
        ext u v
        simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
        intro h1 h2
        have hdv := hTs'_disj_T₀ T hT
        rw [Finset.disjoint_left] at hdv
        have huT : u ∈ triVerts T := h2.2.1
        have hu0 : u ∈ triVerts (a, b, c) := by rw [hverts_eq]; exact h1.2.1
        exact hdv huT hu0
      ext u v
      simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
      intro hRuv hTuv
      have hsup_uv : (listGraph G P ⊔ triGraph G x y z).Adj u v := hR_le hRuv
      rcases hsup_uv with hPuv | h0uv
      · have : (listGraph G P ⊓ triGraph G T.1 T.2.1 T.2.2).Adj u v := ⟨hPuv, hTuv⟩
        rw [hdisjP] at this; exact this
      · have : (triGraph G x y z ⊓ triGraph G T.1 T.2.1 T.2.2).Adj u v := ⟨h0uv, hTuv⟩
        rw [hdisjT0] at this; exact this
    have hRhit : ∀ T ∈ Ts', ∃ v ∈ triVerts T, v ∈ R := by
      intro T hT
      obtain ⟨v, hvT, hvP⟩ := hPhit T (hTs'_sub T hT)
      have hv_notA : v ∉ A := hA_nohit T (hTs'_sub T hT) v hvT
      have hv_inB : v ∈ x :: B := by
        rw [hPeq, List.mem_append] at hvP
        exact hvP.resolve_left hv_notA
      exact ⟨v, hvT, hBsub A B hPeq v hv_inB⟩
    have hIH : HasDecomp (listGraph G R ⊔ trisGraph G Ts') (Ts'.length + 1) :=
      hTs'_len.symm ▸ ih Ts' hTs'_len R hR (fun T hT => hTsub T (hTs'_sub T hT)) hTs'_pw hRdisj hRhit
    -- Combine `Q` with `R ⊔ trisGraph G Ts'`
    have hQ_disj_Ts' : listGraph G Q ⊓ trisGraph G Ts' = ⊥ := by
      have hQ_le : listGraph G Q ≤ listGraph G P ⊔ triGraph G x y z := by
        rw [← hQR_sup]; exact le_sup_left
      have haux : ∀ L : List (V × V × V),
          (∀ T ∈ L, listGraph G P ⊓ triGraph G T.1 T.2.1 T.2.2 = ⊥) →
          (∀ T ∈ L, Disjoint (triVerts T) (triVerts (a, b, c))) →
          listGraph G Q ⊓ trisGraph G L = ⊥ := by
        intro L hLP hLT
        induction L with
        | nil => simp [trisGraph]
        | cons T L' ihL =>
          have h1 : listGraph G Q ⊓ triGraph G T.1 T.2.1 T.2.2 = ⊥ := by
            ext u v
            simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
            intro hQuv hTuv
            rcases hQ_le hQuv with hPuv | h0uv
            · have : (listGraph G P ⊓ triGraph G T.1 T.2.1 T.2.2).Adj u v := ⟨hPuv, hTuv⟩
              rw [hLP T (List.mem_cons_self ..)] at this; exact this
            · have hdv := hLT T (List.mem_cons_self ..)
              rw [Finset.disjoint_left] at hdv
              exact hdv hTuv.2.1 (by rw [hverts_eq]; exact h0uv.2.1)
          have h2 : listGraph G Q ⊓ trisGraph G L' = ⊥ :=
            ihL (fun U hU => hLP U (List.mem_cons_of_mem T hU))
                (fun U hU => hLT U (List.mem_cons_of_mem T hU))
          simp only [trisGraph, inf_sup_left, h1, h2, sup_idem]
      exact haux Ts' (fun T hT => hPdisj T (hTs'_sub T hT)) hTs'_disj_T₀
    have hQ_disj_all : listGraph G Q ⊓ (listGraph G R ⊔ trisGraph G Ts') = ⊥ := by
      rw [inf_sup_left, hQR_disj, hQ_disj_Ts', sup_idem]
    have htris_eq : trisGraph G Ts = triGraph G x y z ⊔ trisGraph G Ts' := by
      have htris_append : ∀ L₁ L₂ : List (V × V × V),
          trisGraph G (L₁ ++ L₂) = trisGraph G L₁ ⊔ trisGraph G L₂ := by
        intro L₁ L₂
        induction L₁ with
        | nil => simp [trisGraph]
        | cons T L₁' ihL => simp [trisGraph, ihL, sup_assoc]
      rw [hTs_eq, htris_append, trisGraph, ← htri_eq]
      rw [show trisGraph G Ts' = trisGraph G Ts₁ ⊔ trisGraph G Ts₂ from htris_append Ts₁ Ts₂]
      ac_rfl
    have hsup_eq : listGraph G P ⊔ trisGraph G Ts =
        listGraph G Q ⊔ (listGraph G R ⊔ trisGraph G Ts') := by
      rw [htris_eq, ← sup_assoc, ← hQR_sup, sup_assoc]
    rw [hsup_eq]
    have hcomb := hasDecomp_sup hQ_disj_all (hasDecomp_listGraph hQ) hIH
    exact hasDecomp_mono_k (by omega) hcomb

/-- **Remove Path and Resulting Triangle Components (`remove_path_and_triangles`)**:
Given `G' ≤ G` with `¬ HasTriComp G'` and a simple path `P` in `G'`, removes `P` and all triangle
components `Ts` of `G'' = G' \ listGraph G' P`, leaving `H` with `¬ HasTriComp H`, decomposing
`P ∪ Ts` into `≤ Ts.length + 1` paths, and preserving all degree-0 and degree-1 vertices of `G''`. -/
private lemma remove_path_and_triangles [Fintype V] {G' : SimpleGraph V} {P : List V}
    (hG'_noTri : ¬ HasTriComp G')
    (hP : IsPathList G' P) :
    ∃ (Ts : List (V × V × V)) (H : SimpleGraph V),
      let G'' := G' \ listGraph G' P
      let M := listGraph G' P ⊔ trisGraph G' Ts
      H ≤ G'' ∧
      H ⊓ M = ⊥ ∧
      H ⊔ M = G' ∧
      ¬ HasTriComp H ∧
      HasDecomp M (Ts.length + 1) ∧
      (∀ T ∈ Ts, IsTriComp G'' T.1 T.2.1 T.2.2) ∧
      Ts.Pairwise (fun T₁ T₂ => Disjoint (triVerts T₁) (triVerts T₂)) ∧
      (∀ v, deg G'' v = 0 → deg H v = 0) ∧
      (∀ v, deg G'' v = 1 → deg H v = 1) ∧
      (noniso H).card + 3 * Ts.length +
        (Finset.univ.filter (fun v => deg G'' v = 0)).card ≤ Fintype.card V := by
  let G'' := G' \ listGraph G' P
  -- Collect all triangle components of `G''` by induction on remaining non-isolated vertices
  have hcollect : ∀ (n : ℕ) (K : SimpleGraph V),
      (noniso K).card ≤ n →
      K ≤ G'' →
      (∀ u v, K.Adj u v → G''.Adj u v) →
      (∀ a b c, IsTriComp K a b c → IsTriComp G'' a b c) →
      ∃ (Ts : List (V × V × V)) (H : SimpleGraph V),
        H ≤ K ∧
        H ⊓ trisGraph G' Ts = ⊥ ∧
        H ⊔ trisGraph G' Ts = K ∧
        ¬ HasTriComp H ∧
        (∀ T ∈ Ts, IsTriComp G'' T.1 T.2.1 T.2.2) ∧
        Ts.Pairwise (fun T₁ T₂ => Disjoint (triVerts T₁) (triVerts T₂)) ∧
        (∀ T ∈ Ts, ∀ u ∈ triVerts T, u ∉ noniso H) := by
    intro n
    induction n with
    | zero =>
      intro K hcard _ _ _
      have hKbot : K = ⊥ := by
        ext u v
        simp only [SimpleGraph.bot_adj, iff_false]
        intro h
        have hu : u ∈ noniso K := mem_noniso.mpr ⟨v, h⟩
        have hpos : 0 < (noniso K).card := Finset.card_pos.mpr ⟨u, hu⟩
        omega
      refine ⟨[], ⊥, bot_le, by simp [trisGraph], by simp [trisGraph, hKbot], ?_,
              by simp, List.Pairwise.nil, by simp⟩
      rintro ⟨a, b, c, hT⟩
      exact hT.1.2.2.2.1
    | succ m ih =>
      intro K hcard hKle hKadj hKtri
      by_cases htri : HasTriComp K
      · obtain ⟨a, b, c, hT⟩ := htri
        have hTG'' : IsTriComp G'' a b c := hKtri a b c hT
        have htri_eq : triGraph G' a b c = triGraph K a b c := by
          ext u v
          constructor
          · rintro ⟨hG', hu, hv⟩
            have hne : u ≠ v := adj_ne hG'
            rcases hT.1 with ⟨hab, hbc, hac, h12, h23, h31⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
            rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
            · exact absurd rfl hne
            · exact ⟨h12, by simp, by simp⟩
            · exact ⟨adj_symm h31, by simp, by simp⟩
            · exact ⟨adj_symm h12, by simp, by simp⟩
            · exact absurd rfl hne
            · exact ⟨h23, by simp, by simp⟩
            · exact ⟨h31, by simp, by simp⟩
            · exact ⟨adj_symm h23, by simp, by simp⟩
            · exact absurd rfl hne
          · rintro ⟨hK, hu, hv⟩
            exact ⟨(hKle hK).1, hu, hv⟩
        let K' := K \ triGraph G' a b c
        have htri_le : triGraph G' a b c ≤ K := htri_eq ▸ triGraph_le a b c
        have hK'_le : K' ≤ K := sdiff_le
        -- Every vertex of `{a, b, c}` is isolated in `K'` and non-isolated in `K`
        have hnot_in_K' : ∀ u ∈ ({a, b, c} : Finset V), u ∉ noniso K' := by
          intro u hu hu_ni
          obtain ⟨w, hK'uw⟩ := mem_noniso.mp hu_ni
          have hw : w ∈ ({a, b, c} : Finset V) := hT.2 u hu w hK'uw.1
          exact hK'uw.2 ⟨(hKle hK'uw.1).1, hu, hw⟩
        have ha_in_K : a ∈ noniso K := mem_noniso.mpr ⟨b, hT.1.2.2.2.1⟩
        have hsub_ni : noniso K' ⊆ (noniso K).erase a := by
          intro u hu
          rw [Finset.mem_erase]
          refine ⟨?_, ?_⟩
          · intro heq
            exact hnot_in_K' u (by rw [heq]; simp) hu
          · obtain ⟨w, hw⟩ := mem_noniso.mp hu
            exact mem_noniso.mpr ⟨w, hK'_le hw⟩
        have hcard' : (noniso K').card ≤ m := by
          have h1 : (noniso K').card ≤ ((noniso K).erase a).card := Finset.card_le_card hsub_ni
          rw [Finset.card_erase_of_mem ha_in_K] at h1
          omega
        have hK'_tri : ∀ x y z, IsTriComp K' x y z → IsTriComp G'' x y z := by
          intro x y z hT'
          apply hKtri
          refine ⟨⟨hT'.1.1, hT'.1.2.1, hT'.1.2.2.1,
                   hK'_le hT'.1.2.2.2.1, hK'_le hT'.1.2.2.2.2.1, hK'_le hT'.1.2.2.2.2.2⟩, ?_⟩
          intro u hu w hKuw
          have hu_not_T : u ∉ ({a, b, c} : Finset V) := by
            intro huT
            have hu_ni : u ∈ noniso K' := by
              have hd2 := deg_eq_two_of_isTriComp hT' hu
              simp [noniso, hd2]
            exact hnot_in_K' u huT hu_ni
          have hK'uw : K'.Adj u w := ⟨hKuw, fun h => hu_not_T h.2.1⟩
          exact hT'.2 u hu w hK'uw
        obtain ⟨Ts', H, hHle, hHdisj, hHsup, hHnoTri, hTs'tri, hTs'pw, hTs'iso⟩ :=
          ih K' hcard' (le_trans hK'_le hKle) (fun _ _ h => hKle (hK'_le h)) hK'_tri
        -- Every `T ∈ Ts'` is disjoint from `{a, b, c}`
        have hdisj_abc : ∀ T ∈ Ts', Disjoint (triVerts (a, b, c)) (triVerts T) := by
          intro T hT'
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          have hT_K' : IsTriSub K' T.1 T.2.1 T.2.2 := by
            have hT_G'' := hTs'tri T hT'
            have hle_K' : triGraph G' T.1 T.2.1 T.2.2 ≤ K' := by
              rw [← hHsup]
              have hmem_le : ∀ L : List (V × V × V), ∀ U ∈ L,
                  triGraph G' U.1 U.2.1 U.2.2 ≤ trisGraph G' L := by
                intro L U hU
                induction L with
                | nil => simp at hU
                | cons X L' ihL =>
                  simp only [List.mem_cons] at hU
                  rcases hU with rfl | hU'
                  · exact le_sup_left
                  · exact le_trans (ihL hU') le_sup_right
              exact le_trans (hmem_le Ts' T hT') le_sup_right
            refine ⟨hT_G''.1.1, hT_G''.1.2.1, hT_G''.1.2.2.1, ?_, ?_, ?_⟩
            · exact hle_K' ⟨(hT_G''.1.2.2.2.1).1, by simp, by simp⟩
            · exact hle_K' ⟨(hT_G''.1.2.2.2.2.1).1, by simp, by simp⟩
            · exact hle_K' ⟨(hT_G''.1.2.2.2.2.2).1, by simp, by simp⟩
          have hu_ni : u ∈ noniso K' := by
            simp only [triVerts, Finset.mem_insert, Finset.mem_singleton] at hu2
            rcases hu2 with rfl | rfl | rfl
            · exact mem_noniso.mpr ⟨T.2.1, hT_K'.2.2.2.1⟩
            · exact mem_noniso.mpr ⟨T.2.2, hT_K'.2.2.2.2.1⟩
            · exact mem_noniso.mpr ⟨T.1, hT_K'.2.2.2.2.2⟩
          exact hnot_in_K' u hu1 hu_ni
        refine ⟨(a, b, c) :: Ts', H, le_trans hHle hK'_le, ?_, ?_, hHnoTri, ?_, ?_, ?_⟩
        · simp only [trisGraph, inf_sup_left, hHdisj, sup_bot_eq]
          ext u v
          simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
          intro hHuv hTuv
          exact (hHle hHuv).2 hTuv
        · simp only [trisGraph]
          rw [show H ⊔ (triGraph G' a b c ⊔ trisGraph G' Ts') =
              (H ⊔ trisGraph G' Ts') ⊔ triGraph G' a b c by ac_rfl,
              hHsup, sdiff_sup_cancel htri_le]
        · intro T hT'
          simp only [List.mem_cons] at hT'
          rcases hT' with rfl | hT''
          · exact hTG''
          · exact hTs'tri T hT''
        · exact List.pairwise_cons.mpr ⟨hdisj_abc, hTs'pw⟩
        · intro T hT' u hu
          simp only [List.mem_cons] at hT'
          rcases hT' with rfl | hT''
          · intro huH
            obtain ⟨w, hw⟩ := mem_noniso.mp huH
            exact hnot_in_K' u hu (mem_noniso.mpr ⟨w, hHle hw⟩)
          · exact hTs'iso T hT'' u hu
      · exact ⟨[], K, le_rfl, by simp [trisGraph], by simp [trisGraph], htri,
               by simp, List.Pairwise.nil, by simp⟩
  obtain ⟨Ts, H, hHle, hHdisjT, hHsupT, hHnoTri, hTs_tri, hTs_pw, hTs_iso⟩ :=
    hcollect (noniso G'').card G'' le_rfl le_rfl (fun _ _ h => h) (fun _ _ _ h => h)
  -- Every `T ∈ Ts` is edge-disjoint from `listGraph G' P` and intersects `P`!
  have hPdisj : ∀ T ∈ Ts, listGraph G' P ⊓ triGraph G' T.1 T.2.1 T.2.2 = ⊥ := by
    intro T hT
    have hle : triGraph G' T.1 T.2.1 T.2.2 ≤ G'' := by
      rw [← hHsupT]
      have hmem_le : ∀ L : List (V × V × V), ∀ U ∈ L,
          triGraph G' U.1 U.2.1 U.2.2 ≤ trisGraph G' L := by
        intro L U hU
        induction L with
        | nil => simp at hU
        | cons X L' ihL =>
          simp only [List.mem_cons] at hU
          rcases hU with rfl | hU'
          · exact le_sup_left
          · exact le_trans (ihL hU') le_sup_right
      exact le_trans (hmem_le Ts T hT) le_sup_right
    ext u v
    simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
    intro hPuv hTuv
    exact (hle hTuv).2 hPuv
  have hPhit : ∀ T ∈ Ts, ∃ v ∈ triVerts T, v ∈ P := by
    intro T hT
    by_contra hno
    push Not at hno
    -- Then `T` is ALSO a triangle component of `G'`!
    have hTG'' := hTs_tri T hT
    have hTG' : IsTriComp G' T.1 T.2.1 T.2.2 := by
      refine ⟨⟨hTG''.1.1, hTG''.1.2.1, hTG''.1.2.2.1,
               hTG''.1.2.2.2.1.1, hTG''.1.2.2.2.2.1.1, hTG''.1.2.2.2.2.2.1⟩, ?_⟩
      intro u hu w hG'uw
      have hnotP : ¬ (listGraph G' P).Adj u w := fun h => hno u hu (mem_of_mem_listEdges h.2).1
      exact hTG''.2 u hu w ⟨hG'uw, hnotP⟩
    exact hG'_noTri ⟨T.1, T.2.1, T.2.2, hTG'⟩
  have hTs_sub : ∀ T ∈ Ts, IsTriSub G' T.1 T.2.1 T.2.2 := fun T hT => by
    have h := (hTs_tri T hT).1
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.1, h.2.2.2.2.1.1, h.2.2.2.2.2.1⟩
  have hM_decomp : HasDecomp (listGraph G' P ⊔ trisGraph G' Ts) (Ts.length + 1) :=
    lemma1_path_triangles Ts P hP hTs_sub hTs_pw hPdisj hPhit
  have hHdisjP : H ⊓ listGraph G' P = ⊥ := by
    ext u v
    simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
    intro hHuv hPuv
    exact (hHle hHuv).2 hPuv
  -- Degree preservation & vertex count
  have hdeg_eq_outside : ∀ v, (∀ T ∈ Ts, v ∉ triVerts T) → deg H v = deg G'' v := by
    intro v hv_out
    have hnb : nbhd H v = nbhd G'' v := by
      ext u
      simp only [mem_nbhd]
      constructor
      · exact fun h => hHle h
      · intro hG''vu
        rw [← hHsupT] at hG''vu
        rcases hG''vu with hHvu | hTvu
        · exact hHvu
        · exfalso
          have hmem : ∀ L : List (V × V × V), (trisGraph G' L).Adj v u →
              ∃ T ∈ L, v ∈ triVerts T := by
            intro L hL
            induction L with
            | nil => exact False.elim hL
            | cons T L' ihL =>
              rcases hL with h1 | h2
              · exact ⟨T, List.mem_cons_self .., h1.2.1⟩
              · obtain ⟨U, hU, hvU⟩ := ihL h2
                exact ⟨U, List.mem_cons_of_mem T hU, hvU⟩
          obtain ⟨T, hT, hvT⟩ := hmem Ts hTvu
          exact hv_out T hT hvT
    rw [deg, deg, hnb]
  -- Disjointness & cardinality of `noniso H`, `⋃ T ∈ Ts, triVerts T`, and `deg G'' = 0`
  let Z := Finset.univ.filter (fun v => deg G'' v = 0)
  let U := Ts.foldr (fun T acc => triVerts T ∪ acc) ∅
  have hU_mem : ∀ v, v ∈ U ↔ ∃ T ∈ Ts, v ∈ triVerts T := by
    intro v
    have haux : ∀ L : List (V × V × V),
        v ∈ L.foldr (fun T acc => triVerts T ∪ acc) ∅ ↔ ∃ T ∈ L, v ∈ triVerts T := by
      intro L
      induction L with
      | nil => simp
      | cons T L' ihL => simp [ihL]
    exact haux Ts
  have hU_card : U.card = 3 * Ts.length := by
    dsimp only [U]
    have : ∀ (L : List (V × V × V)),
        (∀ T ∈ L, IsTriSub G' T.1 T.2.1 T.2.2) →
        L.Pairwise (fun T₁ T₂ => Disjoint (triVerts T₁) (triVerts T₂)) →
        (L.foldr (fun T acc => triVerts T ∪ acc) ∅).card = 3 * L.length := by
      intro L hLsub hLpw
      induction L with
      | nil => simp
      | cons T L' ihL =>
        rw [List.pairwise_cons] at hLpw
        simp only [List.foldr_cons, List.length_cons]
        have hdisj_acc : Disjoint (triVerts T) (L'.foldr (fun T acc => triVerts T ∪ acc) ∅) := by
          rw [Finset.disjoint_left]
          intro u hu huacc
          have hmemL : ∀ M : List (V × V × V), u ∈ M.foldr (fun T acc => triVerts T ∪ acc) ∅ →
              ∃ X ∈ M, u ∈ triVerts X := by
            intro M hM; induction M with
            | nil => simp at hM
            | cons X M' ihM =>
              simp only [List.foldr_cons, Finset.mem_union] at hM
              rcases hM with h1 | h2
              · exact ⟨X, List.mem_cons_self .., h1⟩
              · obtain ⟨Y, hY, huY⟩ := ihM h2; exact ⟨Y, List.mem_cons_of_mem X hY, huY⟩
          obtain ⟨X, hX, huX⟩ := hmemL L' huacc
          exact Finset.disjoint_left.mp (hLpw.1 X hX) hu huX
        have hTcard : (triVerts T).card = 3 := by
          rcases hLsub T (List.mem_cons_self ..) with ⟨h1, h2, h3, _⟩
          simp only [triVerts]
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [h2]
          · simp [h1, h3]
        rw [Finset.card_union_of_disjoint hdisj_acc, hTcard,
            ihL (fun X hX => hLsub X (List.mem_cons_of_mem T hX)) hLpw.2]
        omega
    exact this Ts hTs_sub hTs_pw
  have hdisj_HU : Disjoint (noniso H) U := by
    rw [Finset.disjoint_left]
    intro v hvH hvU
    obtain ⟨T, hT, hvT⟩ := (hU_mem v).mp hvU
    exact hTs_iso T hT v hvT hvH
  have hdisj_HZ : Disjoint (noniso H) Z := by
    rw [Finset.disjoint_left]
    intro v hvH hvZ
    simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hvZ
    have hle := deg_mono hHle v
    rw [hvZ] at hle
    simp only [noniso, Finset.mem_filter, Finset.mem_univ, true_and] at hvH
    omega
  have hdisj_UZ : Disjoint U Z := by
    rw [Finset.disjoint_left]
    intro v hvU hvZ
    obtain ⟨T, hT, hvT⟩ := (hU_mem v).mp hvU
    simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hvZ
    have hd2 := deg_eq_two_of_isTriComp (hTs_tri T hT) hvT
    omega
  refine ⟨Ts, H, hHle, by rw [inf_sup_left, hHdisjP, hHdisjT, sup_idem], ?_,
          hHnoTri, hM_decomp, hTs_tri, hTs_pw, ?_, ?_, ?_⟩
  · rw [show H ⊔ (listGraph G' P ⊔ trisGraph G' Ts) =
        (H ⊔ trisGraph G' Ts) ⊔ listGraph G' P by ac_rfl,
        hHsupT, sdiff_sup_cancel (listGraph_le P)]
  · intro v hv0
    have hle := deg_mono hHle v
    change deg (G' \ listGraph G' P) v = 0 at hv0
    change deg H v ≤ deg (G' \ listGraph G' P) v at hle
    omega
  · intro v hv1
    change deg (G' \ listGraph G' P) v = 1 at hv1
    apply (hdeg_eq_outside v ?_).trans hv1
    intro T hT hvT
    have hd2 := deg_eq_two_of_isTriComp (hTs_tri T hT) hvT
    change deg (G' \ listGraph G' P) v = 2 at hd2
    omega
  · have hcard_union : (noniso H ∪ U ∪ Z).card = (noniso H).card + U.card + Z.card := by
      rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint hdisj_HU]
      exact Finset.disjoint_union_left.mpr ⟨hdisj_HZ, hdisj_UZ⟩
    have hle_univ : (noniso H ∪ U ∪ Z).card ≤ Fintype.card V := by
      simpa using Finset.card_le_univ (noniso H ∪ U ∪ Z)
    rw [hcard_union, hU_card] at hle_univ
    exact hle_univ

end Lemma1

/-! ### Shortest Paths & Subgraph Reachability -/

section ShortestPaths

variable {V : Type*}

private lemma adjChain_of_walk {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    AdjChain G w.support ∧ w.support.head? = some u ∧ w.support.getLast? = some v := by
  induction w with
  | nil => simp [AdjChain]
  | @cons a b c hab w' ih =>
    rcases ih with ⟨hac, hhead, hlast⟩
    cases hs : w'.support with
    | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil w')
    | cons d t =>
      rw [hs] at hhead hlast hac
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      refine ⟨?_, by simp, ?_⟩
      · rw [SimpleGraph.Walk.support_cons, hs]
        exact ⟨hab, hac⟩
      · rw [SimpleGraph.Walk.support_cons, hs]
        have hne : (d :: t) ≠ [] := List.cons_ne_nil d t
        rw [show a :: d :: t = [a] ++ (d :: t) from rfl, List.getLast?_append_of_ne_nil _ hne]
        exact hlast

/-- Shortest path in `G` staying inside a vertex set `S`, from `u` to `v`. -/
private lemma exists_shortest_path_in {G : SimpleGraph V} {S : Set V} {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) (hreach : (G.induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    ∃ P : List V,
      IsPathList G P ∧ P.head? = some u ∧ P.getLast? = some v ∧ (∀ w ∈ P, w ∈ S) ∧
      ∀ Q : List V, AdjChain G Q → Q.head? = some u → Q.getLast? = some v →
        (∀ w ∈ Q, w ∈ S) → P.length ≤ Q.length := by
  have hex : ∃ n : ℕ, ∃ Q : List V, Q.length = n ∧ AdjChain G Q ∧
      Q.head? = some u ∧ Q.getLast? = some v ∧ ∀ w ∈ Q, w ∈ S := by
    obtain ⟨w⟩ := hreach
    let Q := w.support.map Subtype.val
    have h1 := adjChain_of_walk w
    have hacQ : AdjChain G Q := by
      have : ∀ (L : List S), AdjChain (G.induce S) L → AdjChain G (L.map Subtype.val) := by
        intro L hL
        induction L with
        | nil => trivial
        | cons a t ih =>
          cases t with
          | nil => trivial
          | cons b t' => exact ⟨hL.1, ih hL.2⟩
      exact this w.support h1.1
    refine ⟨Q.length, Q, rfl, hacQ, ?_, ?_, ?_⟩
    · dsimp only [Q]; rw [List.head?_map, h1.2.1]; rfl
    · dsimp only [Q]; rw [List.getLast?_map, h1.2.2]; rfl
    · intro x hx
      obtain ⟨⟨x', hx'⟩, _, rfl⟩ := List.mem_map.mp hx
      exact hx'
  let n₀ := Nat.find hex
  obtain ⟨P, hPlen, hPac, hPhead, hPlast, hPS⟩ := Nat.find_spec hex
  have hPmin : ∀ Q : List V, AdjChain G Q → Q.head? = some u → Q.getLast? = some v →
      (∀ w ∈ Q, w ∈ S) → P.length ≤ Q.length := by
    intro Q hQac hQh hQl hQS
    rw [hPlen]
    exact Nat.find_min' hex ⟨Q, rfl, hQac, hQh, hQl, hQS⟩
  have hPne : P ≠ [] := by intro h; rw [h] at hPhead; simp at hPhead
  have hPnd : P.Nodup := by
    by_contra hnot
    -- Find a duplicate in `P` and shortcut it!
    have hdup : ∃ A x B C, P = A ++ x :: B ++ x :: C := by
      clear hPmin hPac hPhead hPlast hPS hPne hPlen
      induction P with
      | nil => exact absurd List.nodup_nil hnot
      | cons a t ih =>
        rw [List.nodup_cons] at hnot
        by_cases ha : a ∈ t
        · obtain ⟨B, C, rfl⟩ := List.append_of_mem ha
          exact ⟨[], a, B, C, rfl⟩
        · obtain ⟨A, x, B, C, rfl⟩ := ih (fun h => hnot ⟨ha, h⟩)
          exact ⟨a :: A, x, B, C, rfl⟩
    obtain ⟨A, x, B, C, hPeq⟩ := hdup
    let Q := A ++ x :: C
    have hQac : AdjChain G Q := by
      have hPeq1 : P = A ++ x :: (B ++ x :: C) := by simpa using hPeq
      have h1 := (adjChain_append_cons A x (B ++ x :: C)).mp (hPeq1 ▸ hPac)
      have h2 := (adjChain_append_cons (A ++ x :: B) x C).mp (by simpa [hPeq] using hPac)
      exact (adjChain_append_cons A x C).mpr ⟨h1.1, h2.2⟩
    have hQh : Q.head? = some u := by
      cases A with
      | nil => simpa [Q, hPeq] using hPhead
      | cons a A' => simpa [Q, hPeq] using hPhead
    have hQl : Q.getLast? = some v := by
      cases C with
      | nil =>
        have : P = (A ++ x :: B) ++ [x] := by simp [hPeq]
        rw [this, List.getLast?_concat] at hPlast
        simpa [Q] using hPlast
      | cons c C' =>
        have h1 : (A ++ x :: B ++ x :: c :: C').getLast? = (c :: C').getLast? := by
          have : A ++ x :: B ++ x :: c :: C' = (A ++ x :: B ++ [x]) ++ (c :: C') := by simp
          rw [this, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil c C')]
        have h2 : (A ++ x :: c :: C').getLast? = (c :: C').getLast? := by
          have : A ++ x :: c :: C' = (A ++ [x]) ++ (c :: C') := by simp
          rw [this, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil c C')]
        rw [hPeq, h1] at hPlast
        simpa [Q, h2] using hPlast
    have hQS : ∀ w ∈ Q, w ∈ S := fun w hw => hPS w (by
      rw [hPeq]; simp only [Q, List.mem_append, List.mem_cons] at hw ⊢; tauto)
    have hle := hPmin Q hQac hQh hQl hQS
    have hlt : Q.length < P.length := by rw [hPeq]; simp [Q]
    omega
  exact ⟨P, ⟨hPne, hPnd, hPac⟩, hPhead, hPlast, hPS, hPmin⟩

/-- In a shortest `u`-`v` path `P` inside `S`, if `u` is adjacent to `w ∈ P`, then `w` must be
the second vertex `P[1]`! -/
private lemma shortest_path_head_nb {G : SimpleGraph V} {S : Set V} {u v : V} {P : List V}
    (hP : IsPathList G P) (hhead : P.head? = some u) (hlast : P.getLast? = some v)
    (hS : ∀ w ∈ P, w ∈ S)
    (hmin : ∀ Q : List V, AdjChain G Q → Q.head? = some u → Q.getLast? = some v →
      (∀ w ∈ Q, w ∈ S) → P.length ≤ Q.length)
    {w : V} (hw : G.Adj u w) (hwP : w ∈ P) :
    ∃ t, P = u :: w :: t := by
  cases P with
  | nil => simp at hhead
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at hwP
      exact absurd hw (hwP ▸ adj_irrefl w)
    | cons b t =>
      simp only [List.mem_cons] at hwP
      rcases hwP with rfl | rfl | hwt
      · exact absurd hw (adj_irrefl w)
      · exact ⟨t, rfl⟩
      · exfalso
        obtain ⟨B, C, rfl⟩ := List.append_of_mem hwt
        let Q := a :: w :: C
        have hQac : AdjChain G Q := by
          have h1 := (adjChain_append_cons (a :: b :: B) w C).mp (by simpa using hP.2.2)
          exact ⟨hw, h1.2⟩
        have hQl : Q.getLast? = some v := by
          have h1 : (a :: b :: (B ++ w :: C)).getLast? = (w :: C).getLast? := by
            have : a :: b :: (B ++ w :: C) = (a :: b :: B) ++ (w :: C) := by simp
            rw [this, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil w C)]
          rw [h1] at hlast
          simpa [Q] using hlast
        have hQS : ∀ x ∈ Q, x ∈ S := fun x hx => hS x (by
          simp only [Q, List.mem_cons, List.mem_append] at hx ⊢; tauto)
        have hle := hmin Q hQac rfl hQl hQS
        have hlt : Q.length < (a :: b :: (B ++ w :: C)).length := by simp [Q]
        omega

end ShortestPaths

/-! ## Module 2: Induction Hypothesis, Observations 1 & 2, Base Cases, Subclaims 1 & 2, Claim 1 -/

section ObsAndBase

/-- Strong induction hypothesis: every finite connected 2-degenerate non-triangle graph on
strictly fewer than `n` vertices decomposes into at most `|V| / 2` paths. -/
private def IHAt (n : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
    Fintype.card W < n → H.Connected → Is2Deg H → ¬ HasTriComp H →
    HasDecomp H (Fintype.card W / 2)

/-- Restrict graph `H` to edges with both endpoints in `S`. -/
private noncomputable def restrictGraph {V : Type*} (H : SimpleGraph V) (S : Finset V) :
    SimpleGraph V where
  Adj u v := H.Adj u v ∧ u ∈ S ∧ v ∈ S
  symm := ⟨fun _ _ h => ⟨adj_symm h.1, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun v h => adj_irrefl v h.1⟩

private lemma restrictGraph_le {V : Type*} {H : SimpleGraph V} (S : Finset V) :
    restrictGraph H S ≤ H := fun _ _ h => h.1

private lemma restrictGraph_sup_compl {V : Type*} [Fintype V] {H : SimpleGraph V} {S : Finset V}
    (hcl : ∀ u ∈ S, ∀ v, H.Adj u v → v ∈ S) :
    restrictGraph H S ⊔ restrictGraph H Sᶜ = H ∧
    restrictGraph H S ⊓ restrictGraph H Sᶜ = ⊥ := by
  constructor
  · ext u v
    simp only [SimpleGraph.sup_adj, restrictGraph, Finset.mem_compl]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro huv
      by_cases hu : u ∈ S
      · exact Or.inl ⟨huv, hu, hcl u hu v huv⟩
      · refine Or.inr ⟨huv, hu, ?_⟩
        intro hv
        exact hu (hcl v hv u (adj_symm huv))
  · ext u v
    simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false]
    rintro ⟨⟨_, hu, _⟩, ⟨_, hu', _⟩⟩
    exact (Finset.mem_compl.mp hu') hu

/-- Lift a path decomposition of `H.induce (S : Set V)` to `restrictGraph H S`. -/
private lemma hasDecomp_of_induce {V : Type*} {H : SimpleGraph V} {S : Finset V} {k : ℕ}
    (h : HasDecomp (H.induce (S : Set V)) k) :
    HasDecomp (restrictGraph H S) k := by
  obtain ⟨Ps, hlen, hPs⟩ := h
  let lift : List (S : Set V) → List V := fun L => L.map Subtype.val
  have hlift_edges : ∀ (L : List (S : Set V)) (u v : V) (hu : u ∈ S) (hv : v ∈ S),
      s(u, v) ∈ listEdges (L.map Subtype.val) ↔ s(⟨u, hu⟩, ⟨v, hv⟩) ∈ listEdges L := by
    intro L u v hu hv
    induction L with
    | nil => simp [listEdges]
    | cons a t ih =>
      cases t with
      | nil => simp [listEdges]
      | cons b t' =>
        change s(u, v) ∈ listEdges (a.val :: b.val :: t'.map Subtype.val) ↔ _
        simp only [listEdges, List.mem_cons]
        have ih' : s(u, v) ∈ listEdges (b.val :: t'.map Subtype.val) ↔
            s(⟨u, hu⟩, ⟨v, hv⟩) ∈ listEdges (b :: t') := ih
        rw [ih']
        have heq : s(u, v) = s(a.val, b.val) ↔ s(⟨u, hu⟩, ⟨v, hv⟩) = s(a, b) := by
          simp only [Sym2.eq_iff, Subtype.ext_iff]
        rw [heq]
  have hlift_path : ∀ L : List (S : Set V),
      IsPathList (H.induce (S : Set V)) L → IsPathList (restrictGraph H S) (lift L) := by
    intro L hL
    refine ⟨fun hm => hL.1 (List.map_eq_nil_iff.mp hm), List.Nodup.map Subtype.val_injective hL.2.1, ?_⟩
    have haux : ∀ M : List (S : Set V),
        AdjChain (H.induce (S : Set V)) M → AdjChain (restrictGraph H S) (M.map Subtype.val) := by
      intro M hM
      induction M with
      | nil => trivial
      | cons a t ih =>
        cases t with
        | nil => trivial
        | cons b t' => exact ⟨⟨hM.1, a.property, b.property⟩, ih hM.2⟩
    exact haux L hL.2.2
  refine ⟨Ps.map lift, by simpa using hlen, ?_, ?_⟩
  · intro L hL
    obtain ⟨L₀, hL₀, rfl⟩ := List.mem_map.mp hL
    exact hlift_path L₀ (hPs.1 L₀ hL₀)
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rcases he with ⟨huv, hu, hv⟩
      have he' : s(⟨u, hu⟩, ⟨v, hv⟩) ∈ (H.induce (S : Set V)).edgeSet := huv
      obtain ⟨i, hi, huniq⟩ := hPs.2 _ he'
      refine ⟨⟨i.val, by simp⟩, ?_, ?_⟩
      · change s(u, v) ∈ listEdges (Ps.map lift)[i.val]
        rw [List.getElem_map]
        exact (hlift_edges Ps[i] u v hu hv).mpr hi
      · intro j hj
        change s(u, v) ∈ listEdges (Ps.map lift)[j.val] at hj
        rw [List.getElem_map] at hj
        have hlt : j.val < Ps.length := by simpa using j.isLt
        have hj' : s(⟨u, hu⟩, ⟨v, hv⟩) ∈ listEdges Ps[j.val] :=
          (hlift_edges Ps[j.val] u v hu hv).mp hj
        have hval : j.val = i.val := congrArg Fin.val (huniq ⟨j.val, hlt⟩ hj')
        exact Fin.ext hval

/-- **Observation 1 (Anto & Basavaraju 2023):** Any subgraph `H` with `Is2Deg H`, `¬ HasTriComp H`,
and `(noniso H).card < n` decomposes into at most `(noniso H).card / 2` paths under `IHAt n`. -/
private lemma obs1_subgraph_decomp {V : Type} [Fintype V] {n : ℕ} (ihN : IHAt n)
    {H : SimpleGraph V} (h2deg : Is2Deg H) (hnoTri : ¬ HasTriComp H)
    (hlt : (noniso H).card < n) :
    HasDecomp H ((noniso H).card / 2) := by
  have hstrong : ∀ m : ℕ, ∀ (H : SimpleGraph V),
      (noniso H).card = m → m < n → Is2Deg H → ¬ HasTriComp H → HasDecomp H (m / 2) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ihM =>
      intro H hcard hmlt h2 hnt
      by_cases hne : (noniso H).Nonempty
      · obtain ⟨v₀, hv₀⟩ := hne
        obtain ⟨u₀, hvu₀⟩ := mem_noniso.mp hv₀
        let C : Finset V := Finset.univ.filter (H.Reachable v₀)
        have hC_cl : ∀ u ∈ C, ∀ v, H.Adj u v → v ∈ C := by
          intro u hu v huv
          simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          exact hu.trans huv.reachable
        have hC_sub : C ⊆ noniso H := by
          intro w hw
          simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          by_cases hwv : w = v₀
          · exact hwv ▸ hv₀
          · obtain ⟨walk⟩ := hw
            cases hwalk : walk.reverse with
            | nil => exact absurd rfl hwv
            | cons hadj _ => exact mem_noniso.mpr ⟨_, hadj⟩
        have hC_ge2 : 2 ≤ C.card := by
          have hvC : v₀ ∈ C := by simp [C]
          have huC : u₀ ∈ C := by simp [C, hvu₀.reachable]
          have hne' : v₀ ≠ u₀ := adj_ne hvu₀
          have hsub : ({v₀, u₀} : Finset V) ⊆ C := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have := Finset.card_le_card hsub
          rw [Finset.card_pair hne'] at this
          exact this
        let H₁ := restrictGraph H C
        let H₂ := restrictGraph H Cᶜ
        obtain ⟨hsup, hinf⟩ := restrictGraph_sup_compl hC_cl
        -- Component `H.induce C` is connected, 2-degenerate, and has no triangle component
        have hC_conn : (H.induce (C : Set V)).Connected := by
          have : Nonempty (C : Set V) := ⟨⟨v₀, by simp [C]⟩⟩
          refine ⟨fun a b => ?_⟩
          have hab : H.Reachable a.val b.val := by
            have ha : H.Reachable v₀ a.val := by simpa [C] using a.property
            have hb : H.Reachable v₀ b.val := by simpa [C] using b.property
            exact ha.symm.trans hb
          obtain ⟨w⟩ := hab
          have hlift : ∀ {x y : V} (wx : H.Walk x y) (hx : x ∈ C) (hy : y ∈ C),
              (H.induce (C : Set V)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
            intro x y wx
            induction wx with
            | nil => intro hx hy; exact SimpleGraph.Reachable.refl _
            | @cons x₁ x₂ x₃ hadj w' ihw =>
              intro hx₁ hx₃
              have hx₂ : x₂ ∈ C := hC_cl x₁ hx₁ x₂ hadj
              have hstep : (H.induce (C : Set V)).Adj ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ := hadj
              exact hstep.reachable.trans (ihw hx₂ hx₃)
          exact hlift w a.property b.property
        have hC_noTri : ¬ HasTriComp (H.induce (C : Set V)) := by
          rintro ⟨a, b, c, hT⟩
          apply hnt
          refine ⟨a.val, b.val, c.val,
            ⟨fun h => hT.1.1 (Subtype.ext h),
             fun h => hT.1.2.1 (Subtype.ext h),
             fun h => hT.1.2.2.1 (Subtype.ext h),
             hT.1.2.2.2.1, hT.1.2.2.2.2.1, hT.1.2.2.2.2.2⟩, ?_⟩
          intro u hu w huw
          have huC : u ∈ C := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl
            · exact a.property
            · exact b.property
            · exact c.property
          have hwC : w ∈ C := hC_cl u huC w huw
          have hu_in : (⟨u, huC⟩ : (C : Set V)) ∈ ({a, b, c} : Finset (C : Set V)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
            rcases hu with h1 | h2 | h3
            · left; exact Subtype.ext h1
            · right; left; exact Subtype.ext h2
            · right; right; exact Subtype.ext h3
          have hw_in := hT.2 ⟨u, huC⟩ (by convert hu_in) ⟨w, hwC⟩ huw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in ⊢
          rcases hw_in with h1 | h2 | h3
          · left; exact congrArg Subtype.val h1
          · right; left; exact congrArg Subtype.val h2
          · right; right; exact congrArg Subtype.val h3
        have hC_card_eq : Fintype.card (C : Set V) = C.card := Fintype.card_coe C
        have hC_lt : Fintype.card (C : Set V) < n := by
          rw [hC_card_eq]
          have := Finset.card_le_card hC_sub
          omega
        have hD1 : HasDecomp H₁ (C.card / 2) := by
          have := ihN (C : Set V) (H.induce (C : Set V)) hC_lt hC_conn (is2Deg_induce h2 _) hC_noTri
          rw [hC_card_eq] at this
          exact hasDecomp_of_induce this
        -- Remainder `H₂` has `noniso H₂ = noniso H \ C`
        have hni2 : noniso H₂ = noniso H \ C := by
          ext u
          simp only [Finset.mem_sdiff, mem_noniso, H₂, restrictGraph, Finset.mem_compl]
          constructor
          · rintro ⟨w, huw, huC, _⟩
            exact ⟨⟨w, huw⟩, huC⟩
          · rintro ⟨⟨w, huw⟩, huC⟩
            refine ⟨w, huw, huC, ?_⟩
            intro hwC
            exact huC (hC_cl w hwC u (adj_symm huw))
        have hcard2 : (noniso H₂).card + C.card = m := by
          rw [hni2, Finset.card_sdiff, Finset.inter_eq_left.mpr hC_sub]
          have hle := Finset.card_le_card hC_sub
          omega
        have hH₂_noTri : ¬ HasTriComp H₂ := by
          rintro ⟨a, b, c, hT⟩
          apply hnt
          refine ⟨a, b, c,
            ⟨hT.1.1, hT.1.2.1, hT.1.2.2.1,
             hT.1.2.2.2.1.1, hT.1.2.2.2.2.1.1, hT.1.2.2.2.2.2.1⟩, ?_⟩
          intro u hu w huw
          have hu_notC : u ∉ C := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl
            · exact Finset.mem_compl.mp hT.1.2.2.2.1.2.1
            · exact Finset.mem_compl.mp hT.1.2.2.2.2.1.2.1
            · exact Finset.mem_compl.mp hT.1.2.2.2.2.2.2.1
          have hw_notC : w ∉ C := fun hwC => hu_notC (hC_cl w hwC u (adj_symm huw))
          exact hT.2 u hu w ⟨huw, Finset.mem_compl.mpr hu_notC, Finset.mem_compl.mpr hw_notC⟩
        have hD2 : HasDecomp H₂ ((noniso H₂).card / 2) :=
          ihM (noniso H₂).card (by omega) H₂ rfl (by omega)
            (is2Deg_mono (restrictGraph_le Cᶜ) h2) hH₂_noTri
        have hcomb := hasDecomp_sup hinf hD1 hD2
        rw [hsup] at hcomb
        exact hasDecomp_mono_k (by omega) hcomb
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hbot : H = ⊥ := by
          ext u v
          simp only [SimpleGraph.bot_adj, iff_false]
          intro h
          have : u ∈ noniso H := mem_noniso.mpr ⟨v, h⟩
          rw [hne] at this
          exact Finset.notMem_empty u this
        rw [hbot]
        exact hasDecomp_mono_k (Nat.zero_le _) hasDecomp_bot
  exact hstrong (noniso H).card H rfl hlt h2deg hnoTri

/-- **Observation 2 (Anto & Basavaraju 2023):** Combining two edge-disjoint odd-sized
decompositions saves 1 path! -/
private lemma obs2_two_odd_decomp {V : Type*} {H₁ H₂ : SimpleGraph V} {k₁ k₂ : ℕ}
    (hinf : H₁ ⊓ H₂ = ⊥)
    (h1 : HasDecomp H₁ (k₁ / 2)) (h2 : HasDecomp H₂ (k₂ / 2))
    (ho1 : k₁ % 2 = 1) (ho2 : k₂ % 2 = 1) :
    HasDecomp (H₁ ⊔ H₂) ((k₁ + k₂) / 2 - 1) := by
  exact hasDecomp_mono_k (by omega) (hasDecomp_sup hinf h1 h2)

/-- Base cases `|V| ≤ 3` for connected non-triangle graphs. -/
private lemma base_le_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hnoTri : ¬ HasTriComp G) (hle : Fintype.card V ≤ 3) :
    HasDecomp G (Fintype.card V / 2) := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
  interval_cases hc : Fintype.card V
  · -- `|V| = 1`: `G = ⊥`, 0 paths
    have hbot : G = ⊥ := by
      ext u v
      simp only [SimpleGraph.bot_adj, iff_false]
      intro huv
      have : u = v := Fintype.card_le_one_iff.mp (by omega) u v
      exact adj_irrefl v (this ▸ huv)
    rw [hbot]
    exact hasDecomp_bot
  · -- `|V| = 2`: `G` is a single edge `[a, b]`, 1 path
    obtain ⟨a, b, hab, huniv⟩ := Finset.card_eq_two.mp (show Finset.univ.card = 2 from hc)
    have hG_ab : G.Adj a b := by
      obtain ⟨w⟩ := hconn a b
      cases w with
      | nil => exact absurd rfl hab
      | @cons _ c _ hac _ =>
        have hc_mem : c ∈ ({a, b} : Finset V) := huniv ▸ Finset.mem_univ c
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc_mem
        rcases hc_mem with rfl | rfl
        · exact absurd hac (adj_irrefl _)
        · exact hac
    have hP : IsPathList G [a, b] := ⟨by simp, by simp [hab], ⟨hG_ab, trivial⟩⟩
    have hEq : G = listGraph G [a, b] := by
      ext u v
      simp only [listGraph, listEdges, List.mem_singleton, iff_self_and]
      intro huv
      have hu : u ∈ ({a, b} : Finset V) := huniv ▸ Finset.mem_univ u
      have hv : v ∈ ({a, b} : Finset V) := huniv ▸ Finset.mem_univ v
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd huv (adj_irrefl _)
      · rfl
      · exact Sym2.eq_swap
      · exact absurd huv (adj_irrefl _)
    rw [hEq]
    exact hasDecomp_listGraph hP
  · -- `|V| = 3`: connected and not a triangle → `P_3` (`1` path ≤ `3 / 2 = 1`)
    obtain ⟨a, b, c, hab, hac, hbc, huniv⟩ :=
      Finset.card_eq_three.mp (show Finset.univ.card = 3 from hc)
    have hnot_all : ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) := by
      rintro ⟨h1, h2, h3⟩
      apply hnoTri
      exact ⟨a, b, c, ⟨hab, hbc, hac, h1, h2, h3⟩, fun _ _ v _ => huniv ▸ Finset.mem_univ v⟩
    have hp3 : ∀ x y z : V, x ≠ y → y ≠ z → x ≠ z →
        (∀ u : V, u = x ∨ u = y ∨ u = z) → ¬ G.Adj x z → HasDecomp G 1 := by
      intro x y z hxy hyz hxz hcov hnxz
      have hxy_adj : G.Adj x y := by
        obtain ⟨w⟩ := hconn x y
        cases w with
        | nil => exact absurd rfl hxy
        | @cons _ d _ hxd _ =>
          rcases hcov d with rfl | rfl | rfl
          · exact absurd hxd (adj_irrefl _)
          · exact hxd
          · exact absurd hxd hnxz
      have hyz_adj : G.Adj y z := by
        obtain ⟨w⟩ := hconn z y
        cases w with
        | nil => exact absurd rfl hyz.symm
        | @cons _ d _ hzd _ =>
          rcases hcov d with rfl | rfl | rfl
          · exact absurd (adj_symm hzd) hnxz
          · exact adj_symm hzd
          · exact absurd hzd (adj_irrefl _)
      have hP : IsPathList G [x, y, z] :=
        ⟨by simp, by simp [hxy, hxz, hyz], ⟨hxy_adj, hyz_adj, trivial⟩⟩
      have hEq : G = listGraph G [x, y, z] := by
        ext u v
        simp only [listGraph, listEdges, List.mem_cons, List.not_mem_nil, or_false, iff_self_and]
        intro huv
        rcases hcov u with rfl | rfl | rfl <;> rcases hcov v with rfl | rfl | rfl
        · exact absurd huv (adj_irrefl _)
        · left; rfl
        · exact absurd huv hnxz
        · left; exact Sym2.eq_swap
        · exact absurd huv (adj_irrefl _)
        · right; rfl
        · exact absurd (adj_symm huv) hnxz
        · right; exact Sym2.eq_swap
        · exact absurd huv (adj_irrefl _)
      rw [hEq]
      exact hasDecomp_listGraph hP
    have hcov : ∀ u : V, u = a ∨ u = b ∨ u = c := fun u => by
      have : u ∈ ({a, b, c} : Finset V) := huniv ▸ Finset.mem_univ u
      simpa using this
    by_cases h1 : G.Adj a b
    · by_cases h2 : G.Adj b c
      · have h3 : ¬ G.Adj c a := fun h => hnot_all ⟨h1, h2, h⟩
        exact hp3 a b c hab hbc hac hcov (fun h => h3 (adj_symm h))
      · exact hp3 b a c hab.symm hac hbc (fun u => by rcases hcov u with rfl | rfl | rfl <;> tauto) h2
    · exact hp3 a c b hac hbc.symm hab (fun u => by rcases hcov u with rfl | rfl | rfl <;> tauto) h1

/-- A connected graph with a triangle component (`K_3`) decomposes into `2` paths (`2 * 2 ≤ 3 + 1`). -/
private lemma tri_decomp_two {V : Type*} [Fintype V] {G : SimpleGraph V} {a b c : V}
    (hconn : G.Connected) (hT : IsTriComp G a b c) :
    HasDecomp G 2 ∧ Fintype.card V = 3 := by
  have huniv : ({a, b, c} : Finset V) = Finset.univ := by
    ext v
    simp only [Finset.mem_univ, iff_true]
    obtain ⟨w⟩ := hconn a v
    have hwalk : ∀ {x y : V} (wx : G.Walk x y),
        x ∈ ({a, b, c} : Finset V) → y ∈ ({a, b, c} : Finset V) := by
      intro x y wx
      induction wx with
      | nil => exact id
      | cons hadj _ ih => intro hx; exact ih (hT.2 _ hx _ hadj)
    exact hwalk w (by simp)
  rcases hT.1 with ⟨hab, hbc, hac, h12, h23, h31⟩
  have hcard : Fintype.card V = 3 := by
    rw [← Finset.card_univ, ← huniv]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbc]
    · simp [hab, hac]
  have hP1 : IsPathList G [a, b, c] := ⟨by simp, by simp [hab, hac, hbc], ⟨h12, h23, trivial⟩⟩
  have hP2 : IsPathList G [c, a] := ⟨by simp, by simp [hac.symm], ⟨h31, trivial⟩⟩
  have hdisj : listGraph G [a, b, c] ⊓ listGraph G [c, a] = ⊥ := by
    ext u v
    simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false]
    rintro ⟨h1, h2⟩
    have hm1 : s(u, v) = s(a, b) ∨ s(u, v) = s(b, c) := by simpa [listEdges] using h1.2
    have hm2 : s(u, v) = s(c, a) := by simpa [listEdges] using h2.2
    rw [hm2] at hm1
    rcases hm1 with heq | heq <;> rw [Sym2.eq_iff] at heq
    · rcases heq with ⟨heq1, _⟩ | ⟨heq1, _⟩
      · exact hac.symm heq1
      · exact hbc.symm heq1
    · rcases heq with ⟨heq1, _⟩ | ⟨_, heq2⟩
      · exact hbc.symm heq1
      · exact hab heq2
  have hsup : listGraph G [a, b, c] ⊔ listGraph G [c, a] = G := by
    ext u v
    simp only [SimpleGraph.sup_adj, listGraph, listEdges, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro huv
      have hu : u ∈ ({a, b, c} : Finset V) := huniv ▸ Finset.mem_univ u
      have hv : v ∈ ({a, b, c} : Finset V) := huniv ▸ Finset.mem_univ v
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact absurd huv (adj_irrefl _)
      · exact Or.inl ⟨huv, Or.inl rfl⟩
      · exact Or.inr ⟨huv, Sym2.eq_swap⟩
      · exact Or.inl ⟨huv, Or.inl Sym2.eq_swap⟩
      · exact absurd huv (adj_irrefl _)
      · exact Or.inl ⟨huv, Or.inr rfl⟩
      · exact Or.inr ⟨huv, rfl⟩
      · exact Or.inl ⟨huv, Or.inr Sym2.eq_swap⟩
      · exact absurd huv (adj_irrefl _)
  have hD := hasDecomp_sup hdisj (hasDecomp_listGraph hP1) (hasDecomp_listGraph hP2)
  rw [hsup] at hD
  exact ⟨hD, hcard⟩

end ObsAndBase

/-! ### Cycle Surgery & Claim 1 (Subclaims 1 & 2) -/

section Claim1

variable {V : Type*}

/-- Generic replacement primitive: given `G = G' ⊔ C` (`G' ⊓ C = ⊥`), a path decomposition `Ps`
of `G'`, a path `W = Ps[idx]`, and two edge-disjoint paths `Q₁, Q₂` in `G` whose edges partition
`listEdges W ∪ C.edgeSet`, we get a decomposition of `G` into `Ps.length + 1` paths! -/
private lemma replace_one_with_two {G G' C : SimpleGraph V} {Ps : List (List V)}
    {idx : Fin Ps.length} {Q₁ Q₂ : List V}
    (hinf : G' ⊓ C = ⊥) (hsup : G' ⊔ C = G)
    (hPs : IsPathDecomp G' Ps)
    (hQ₁ : IsPathList G Q₁) (hQ₂ : IsPathList G Q₂)
    (hQdisj : ∀ e, e ∈ listEdges Q₁ → e ∉ listEdges Q₂)
    (hQpart : ∀ e, e ∈ listEdges Q₁ ∨ e ∈ listEdges Q₂ ↔
      e ∈ listEdges Ps[idx] ∨ e ∈ C.edgeSet) :
    HasDecomp G (Ps.length + 1) := by
  -- Split `Ps = Ps₁ ++ [W] ++ Ps₂` via `take`/`drop`
  let Ps₁ := Ps.take idx.val
  let Ps₂ := Ps.drop (idx.val + 1)
  let W := Ps[idx]
  have hPs_eq : Ps = Ps₁ ++ W :: Ps₂ := by
    have h1 : Ps.take idx.val ++ Ps.drop idx.val = Ps := List.take_append_drop idx.val Ps
    rw [← h1, List.drop_eq_getElem_cons idx.isLt]
    rfl
  let Ps' := Q₁ :: Q₂ :: (Ps₁ ++ Ps₂)
  have hlen1 : Ps₁.length = idx.val := by simp [Ps₁]
  have hlen_app : (Ps₁ ++ Ps₂).length = Ps₁.length + Ps₂.length := List.length_append
  have hlen_tot : Ps.length = Ps₁.length + 1 + Ps₂.length := by rw [hPs_eq]; simp; omega
  have hlen : Ps'.length = Ps.length + 1 := by simp [Ps']; omega
  have hPs_le : G' ≤ G := hsup ▸ le_sup_left
  have hdisj_G'_C : ∀ e, e ∈ G'.edgeSet → e ∉ C.edgeSet := by
    intro e h1 h2
    induction e using Sym2.ind with
    | _ u v =>
      have : (G' ⊓ C).Adj u v := ⟨h1, h2⟩
      rw [hinf] at this; exact this
  have hidx_rest : ∀ (j : ℕ) (hj : j < (Ps₁ ++ Ps₂).length),
      ∃ (k : Fin Ps.length), k ≠ idx ∧ (Ps₁ ++ Ps₂)[j] = Ps[k] := by
    intro j hj
    by_cases hlt : j < Ps₁.length
    · refine ⟨⟨j, by omega⟩, fun h => by
        have hval : j = idx.val := congrArg Fin.val h; omega, ?_⟩
      rw [List.getElem_append_left hlt]
      simp [Ps₁]
    · have hge : Ps₁.length ≤ j := Nat.le_of_not_lt hlt
      refine ⟨⟨j + 1, by omega⟩, fun h => by
        have hval : j + 1 = idx.val := congrArg Fin.val h; omega, ?_⟩
      rw [List.getElem_append_right hge]
      simp only [Ps₂, List.getElem_drop]
      have hidx_eq : idx.val + 1 + (j - Ps₁.length) = j + 1 := by omega
      simp [hidx_eq]
  have hidx_back : ∀ (k : Fin Ps.length), k ≠ idx →
      ∃ (j : ℕ) (hj : j < (Ps₁ ++ Ps₂).length), (Ps₁ ++ Ps₂)[j] = Ps[k] := by
    intro k hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · refine ⟨k.val, by omega, ?_⟩
      rw [List.getElem_append_left (by omega)]
      simp [Ps₁]
    · refine ⟨k.val - 1, by omega, ?_⟩
      rw [List.getElem_append_right (by omega)]
      simp only [Ps₂, List.getElem_drop]
      have hidx_eq : idx.val + 1 + (k.val - 1 - Ps₁.length) = k.val := by omega
      simp [hidx_eq]
  have hrest_inj : ∀ (j₁ j₂ : ℕ) (h1 : j₁ < (Ps₁ ++ Ps₂).length) (h2 : j₂ < (Ps₁ ++ Ps₂).length)
      (e : Sym2 V), e ∈ listEdges (Ps₁ ++ Ps₂)[j₁] → e ∈ listEdges (Ps₁ ++ Ps₂)[j₂] → j₁ = j₂ := by
    intro j₁ j₂ h1 h2 e he1 he2
    have hmap : ∀ (j : ℕ) (hj : j < (Ps₁ ++ Ps₂).length),
        ∃ (k : Fin Ps.length), k.val = (if j < idx.val then j else j + 1) ∧
          (Ps₁ ++ Ps₂)[j] = Ps[k] := by
      intro j hj
      by_cases hlt : j < idx.val
      · refine ⟨⟨j, by omega⟩, by simp [hlt], ?_⟩
        rw [List.getElem_append_left (by omega)]; simp [Ps₁]
      · refine ⟨⟨j + 1, by omega⟩, by simp [hlt], ?_⟩
        rw [List.getElem_append_right (by omega)]
        simp only [Ps₂, List.getElem_drop]
        have hidx_eq : idx.val + 1 + (j - Ps₁.length) = j + 1 := by omega
        simp [hidx_eq]
    obtain ⟨m₁, hm1v, hm1eq⟩ := hmap j₁ h1
    obtain ⟨m₂, hm2v, hm2eq⟩ := hmap j₂ h2
    rw [hm1eq] at he1; rw [hm2eq] at he2
    have heG' : e ∈ G'.edgeSet :=
      mem_edgeSet_of_mem_listEdges (hPs.1 _ (List.getElem_mem _)).2.2 he1
    obtain ⟨i, _, huniq⟩ := hPs.2 e heG'
    have hm12 : m₁ = m₂ := (huniq m₁ he1).trans (huniq m₂ he2).symm
    have hv : m₁.val = m₂.val := congrArg Fin.val hm12
    rw [hm1v, hm2v] at hv
    split_ifs at hv <;> omega
  refine ⟨Ps', le_of_eq hlen, ?_, ?_⟩
  · intro L hL
    simp only [Ps', List.mem_cons] at hL
    rcases hL with rfl | rfl | hrest
    · exact hQ₁
    · exact hQ₂
    · have hmemPs : L ∈ Ps := by
        rw [hPs_eq]; simp only [List.mem_append, List.mem_cons] at hrest ⊢; tauto
      exact isPathList_mono hPs_le (hPs.1 L hmemPs)
  · intro e he
    have hdisj_Q_rest : ∀ (j : ℕ) (hj : j < (Ps₁ ++ Ps₂).length),
        (e ∈ listEdges Q₁ ∨ e ∈ listEdges Q₂) → e ∉ listEdges (Ps₁ ++ Ps₂)[j] := by
      intro j hj hQ hej
      obtain ⟨k, hkne, hkeq⟩ := hidx_rest j hj
      rw [hkeq] at hej
      have heG' : e ∈ G'.edgeSet :=
        mem_edgeSet_of_mem_listEdges (hPs.1 _ (List.getElem_mem _)).2.2 hej
      rcases (hQpart e).mp hQ with heW | heC
      · obtain ⟨i, _, huniq⟩ := hPs.2 e heG'
        exact hkne ((huniq k hej).trans (huniq idx heW).symm)
      · exact hdisj_G'_C e heG' heC
    by_cases hQ : e ∈ listEdges Q₁ ∨ e ∈ listEdges Q₂
    · rcases hQ with h1 | h2
      · refine ⟨⟨0, by simp [Ps']⟩, h1, ?_⟩
        intro j hj
        rcases j with ⟨jv, hjv⟩
        match jv with
        | 0 => rfl
        | 1 => exact absurd hj (hQdisj e h1)
        | j' + 2 =>
          exfalso
          have hj' : j' < (Ps₁ ++ Ps₂).length := by
            have : Ps'.length = (Ps₁ ++ Ps₂).length + 2 := by simp [Ps']
            omega
          exact hdisj_Q_rest j' hj' (Or.inl h1) hj
      · refine ⟨⟨1, by simp [Ps']⟩, h2, ?_⟩
        intro j hj
        rcases j with ⟨jv, hjv⟩
        match jv with
        | 0 => exact absurd h2 (hQdisj e hj)
        | 1 => rfl
        | j' + 2 =>
          exfalso
          have hj' : j' < (Ps₁ ++ Ps₂).length := by
            have : Ps'.length = (Ps₁ ++ Ps₂).length + 2 := by simp [Ps']
            omega
          exact hdisj_Q_rest j' hj' (Or.inr h2) hj
    · have he_or : e ∈ G'.edgeSet ∨ e ∈ C.edgeSet := by
        rw [← hsup] at he
        induction e using Sym2.ind with | _ u v => exact he
      have heG' : e ∈ G'.edgeSet :=
        he_or.resolve_right (fun heC => hQ ((hQpart e).mpr (Or.inr heC)))
      obtain ⟨k, hk_mem, hk_uniq⟩ := hPs.2 e heG'
      have hkne : k ≠ idx := fun heq => hQ ((hQpart e).mpr (Or.inl (heq ▸ hk_mem)))
      obtain ⟨j₀, hj₀, hj₀eq⟩ := hidx_back k hkne
      have hj₀_lt : j₀ + 2 < Ps'.length := by
        have : Ps'.length = (Ps₁ ++ Ps₂).length + 2 := by simp [Ps']
        omega
      refine ⟨⟨j₀ + 2, hj₀_lt⟩, by simpa [Ps', hj₀eq] using hk_mem, ?_⟩
      intro j hj
      rcases j with ⟨jv, hjv⟩
      match jv with
      | 0 => exact absurd hj (fun h => hQ (Or.inl h))
      | 1 => exact absurd hj (fun h => hQ (Or.inr h))
      | j' + 2 =>
        have hj' : j' < (Ps₁ ++ Ps₂).length := by
          have : Ps'.length = (Ps₁ ++ Ps₂).length + 2 := by simp [Ps']
          omega
        have heq := hrest_inj j' j₀ hj' hj₀ e hj (by rwa [hj₀eq])
        exact Fin.ext (show j' + 2 = j₀ + 2 by omega)

/-- Helper: if `W` is a path in `H` containing at least one edge `e₀ ∈ listEdges W`, then no
isolated vertex (`deg H w = 0`) can belong to `W`! -/
private lemma not_mem_of_deg_zero [Fintype V] {H : SimpleGraph V} {W : List V} {e₀ : Sym2 V}
    (hW : IsPathList H W) (he₀ : e₀ ∈ listEdges W) {w : V} (hw0 : deg H w = 0) : w ∉ W := by
  intro hwW
  have hnot : ∀ a b, s(a, b) ∈ listEdges W → a ≠ w ∧ b ≠ w := by
    intro a b hab
    have hadj := adj_of_mem_listEdges hW.2.2 hab
    exact ⟨fun h => (deg_eq_zero_iff.mp hw0) b (h ▸ hadj),
           fun h => (deg_eq_zero_iff.mp hw0) a (h ▸ adj_symm hadj)⟩
  obtain ⟨A, B, hWeq⟩ := List.append_of_mem hwW
  cases A with
  | nil =>
    cases B with
    | nil => rw [hWeq] at he₀; simp [listEdges] at he₀
    | cons b B' =>
      have : s(w, b) ∈ listEdges W := by rw [hWeq]; simp [listEdges]
      exact (hnot w b this).1 rfl
  | cons a A' =>
    obtain ⟨A'', p, hAp⟩ := exists_snoc (List.cons_ne_nil a A')
    have hEq' : W = A'' ++ p :: w :: B := by rw [hWeq, hAp]; simp
    have : s(p, w) ∈ listEdges W := by
      rw [hEq', listEdges_append_cons A'' p (w :: B)]
      simp [listEdges]
    exact (hnot p w this).2 rfl

/-- **Subclaim 1 (`C_3` case):** `C_3 = u - v - x - u` with `u, v` isolated in `G' = G \ C_3`
and `x` non-isolated in `G'`, given a decomposition `Ps` of `G'`, yields `HasDecomp G (Ps.length + 1)`. -/
private lemma subclaim1_c3_plus_path [Fintype V] {G : SimpleGraph V} {u v x : V}
    {Ps : List (List V)}
    (hC : IsTriSub G u v x)
    (hPs : IsPathDecomp (G \ triGraph G u v x) Ps)
    (hu_iso : deg (G \ triGraph G u v x) u = 0)
    (hv_iso : deg (G \ triGraph G u v x) v = 0)
    (hx_ni : 0 < deg (G \ triGraph G u v x) x) :
    HasDecomp G (Ps.length + 1) := by
  let C := triGraph G u v x
  let G' := G \ C
  change deg G' u = 0 at hu_iso
  change deg G' v = 0 at hv_iso
  change 0 < deg G' x at hx_ni
  rcases hC with ⟨huv, hvx, hux, h_uv, h_vx, h_xu⟩
  have hC_sub : IsTriSub G u v x := ⟨huv, hvx, hux, h_uv, h_vx, h_xu⟩
  obtain ⟨z, hxz⟩ := mem_noniso.mp (show x ∈ noniso G' by simp [noniso, hx_ni])
  obtain ⟨idx, hidx_mem, _⟩ := hPs.2 s(x, z) hxz
  let W := Ps[idx]
  change s(x, z) ∈ listEdges W at hidx_mem
  have hW : IsPathList G' W := hPs.1 W (List.getElem_mem _)
  have hxW : x ∈ W := (mem_of_mem_listEdges hidx_mem).1
  have huW : u ∉ W := not_mem_of_deg_zero hW hidx_mem hu_iso
  have hvW : v ∉ W := not_mem_of_deg_zero hW hidx_mem hv_iso
  obtain ⟨W₁, W₂, hWeq⟩ := List.append_of_mem hxW
  let Q₁ : List V := W₁ ++ [x, u, v]
  let Q₂ : List V := v :: x :: W₂
  have hndW : (W₁ ++ x :: W₂).Nodup := hWeq ▸ hW.2.1
  have hacW : AdjChain G (W₁ ++ x :: W₂) := adjChain_mono sdiff_le (hWeq ▸ hW.2.2)
  have hQ₁ : IsPathList G Q₁ := by
    refine ⟨by simp [Q₁], ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨(List.nodup_append.mp hndW).1, by simp [hux.symm, hvx.symm, huv], ?_⟩
      intro a ha b hb heq; subst heq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · exact (List.nodup_append.mp hndW).2.2 a ha a (by simp) rfl
      · exact huW (by rw [hWeq]; simp [ha])
      · exact hvW (by rw [hWeq]; simp [ha])
    · have : Q₁ = W₁ ++ x :: [u, v] := rfl
      rw [this, adjChain_append_cons]
      exact ⟨((adjChain_append_cons W₁ x W₂).mp hacW).1, h_xu, h_uv, trivial⟩
  have hQ₂ : IsPathList G Q₂ := by
    refine ⟨by simp [Q₂], ?_, ?_⟩
    · refine List.nodup_cons.mpr ⟨?_, (List.nodup_append.mp hndW).2.1⟩
      intro hv
      exact hvW (by rw [hWeq]; simp [hv])
    · exact ⟨h_vx, ((adjChain_append_cons W₁ x W₂).mp hacW).2⟩
  have hW_edges : ∀ e, e ∈ listEdges W ↔ e ∈ listEdges (W₁ ++ [x]) ∨ e ∈ listEdges (x :: W₂) := by
    intro e; rw [hWeq, listEdges_append_cons, List.mem_append]
  have hQ₁_edges : ∀ e, e ∈ listEdges Q₁ ↔
      e ∈ listEdges (W₁ ++ [x]) ∨ e = s(x, u) ∨ e = s(u, v) := by
    intro e
    have : Q₁ = W₁ ++ x :: [u, v] := rfl
    rw [this, listEdges_append_cons]; simp [listEdges]
  have hQ₂_edges : ∀ e, e ∈ listEdges Q₂ ↔ e = s(v, x) ∨ e ∈ listEdges (x :: W₂) := by
    intro e; simp [Q₂, listEdges]
  have hC_edges : ∀ e, e ∈ C.edgeSet ↔ e = s(u, v) ∨ e = s(v, x) ∨ e = s(x, u) := by
    intro e
    induction e using Sym2.ind with | _ a b => exact mem_triGraph_iff hC_sub
  have hW_not_C : ∀ e, e ∈ listEdges W → e ∉ C.edgeSet := by
    intro e heW heC
    have heG' : e ∈ G'.edgeSet := mem_edgeSet_of_mem_listEdges hW.2.2 heW
    induction e using Sym2.ind with | _ a b => exact heG'.2 heC
  have hWnd : (listEdges (W₁ ++ [x]) ++ listEdges (x :: W₂)).Nodup := by
    rw [← listEdges_append_cons, ← hWeq]; exact nodup_listEdges hW.2.1
  have hinf : G' ⊓ C = ⊥ := by ext a b; simp [G']
  have hsup : G' ⊔ C = G := sdiff_sup_cancel (triGraph_le u v x)
  refine replace_one_with_two (idx := idx) hinf hsup hPs hQ₁ hQ₂ ?_ ?_
  · intro e h1 h2
    rw [hQ₁_edges] at h1; rw [hQ₂_edges] at h2
    rcases h1 with hA | rfl | rfl
    · rcases h2 with rfl | hB
      · exact hW_not_C s(v, x) ((hW_edges _).mpr (Or.inl hA)) ((hC_edges _).mpr (Or.inr (Or.inl rfl)))
      · exact (List.nodup_append.mp hWnd).2.2 e hA e hB rfl
    · rcases h2 with heq | hB
      · rw [Sym2.eq_iff] at heq; rcases heq with ⟨heq1, _⟩ | ⟨_, heq2⟩
        · exact hvx.symm heq1
        · exact huv heq2
      · exact hW_not_C s(x, u) ((hW_edges _).mpr (Or.inr hB)) ((hC_edges _).mpr (Or.inr (Or.inr rfl)))
    · rcases h2 with heq | hB
      · rw [Sym2.eq_iff] at heq; rcases heq with ⟨heq1, _⟩ | ⟨heq1, _⟩
        · exact huv heq1
        · exact hux heq1
      · exact hW_not_C s(u, v) ((hW_edges _).mpr (Or.inr hB)) ((hC_edges _).mpr (Or.inl rfl))
  · intro e
    rw [hQ₁_edges, hQ₂_edges, hW_edges, hC_edges]
    tauto

/-- 4-cycle graph `u - y - v - x - u`. -/
private noncomputable def c4Graph (G : SimpleGraph V) (u y v x : V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧
    (s(a, b) = s(u, y) ∨ s(a, b) = s(y, v) ∨ s(a, b) = s(v, x) ∨ s(a, b) = s(x, u))
  symm := ⟨fun _ _ h => ⟨adj_symm h.1, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun a h => adj_irrefl a h.1⟩

private lemma c4Graph_le {G : SimpleGraph V} (u y v x : V) : c4Graph G u y v x ≤ G :=
  fun _ _ h => h.1

private lemma mem_c4Graph_edgeSet {G : SimpleGraph V} {u y v x : V}
    (h1 : G.Adj u y) (h2 : G.Adj y v) (h3 : G.Adj v x) (h4 : G.Adj x u) :
    ∀ e, e ∈ (c4Graph G u y v x).edgeSet ↔
      e = s(u, y) ∨ e = s(y, v) ∨ e = s(v, x) ∨ e = s(x, u) := by
  intro e
  induction e using Sym2.ind with
  | _ a b =>
    change (c4Graph G u y v x).Adj a b ↔ _
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      rcases h with h | h | h | h <;> rw [Sym2.eq_iff] at h
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h1; exact adj_symm h1
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h2; exact adj_symm h2
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h3; exact adj_symm h3
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h4; exact adj_symm h4

private lemma c4_decomp_two {G : SimpleGraph V} {u y v x : V}
    (huy : u ≠ y) (huv : u ≠ v) (hux : u ≠ x) (hyv : y ≠ v) (hyx : y ≠ x) (hvx : v ≠ x)
    (h1 : G.Adj u y) (h2 : G.Adj y v) (h3 : G.Adj v x) (h4 : G.Adj x u) :
    HasDecomp (c4Graph G u y v x) 2 := by
  let C := c4Graph G u y v x
  have h1' : C.Adj u y := ⟨h1, Or.inl rfl⟩
  have h2' : C.Adj y v := ⟨h2, Or.inr (Or.inl rfl)⟩
  have h3' : C.Adj v x := ⟨h3, Or.inr (Or.inr (Or.inl rfl))⟩
  have h4' : C.Adj x u := ⟨h4, Or.inr (Or.inr (Or.inr rfl))⟩
  have hP1 : IsPathList C [u, y, v] := ⟨by simp, by simp [huy, huv, hyv], ⟨h1', h2', trivial⟩⟩
  have hP2 : IsPathList C [v, x, u] := ⟨by simp, by simp [hvx, huv.symm, hux.symm], ⟨h3', h4', trivial⟩⟩
  have hdisj : listGraph C [u, y, v] ⊓ listGraph C [v, x, u] = ⊥ := by
    ext a b
    simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false]
    rintro ⟨ha, hb⟩
    have hm1 : s(a, b) = s(u, y) ∨ s(a, b) = s(y, v) := by simpa [listEdges] using ha.2
    have hm2 : s(a, b) = s(v, x) ∨ s(a, b) = s(x, u) := by simpa [listEdges] using hb.2
    rcases hm1 with heq1 | heq1 <;> rcases hm2 with heq2 | heq2 <;> rw [heq1] at heq2 <;>
      rw [Sym2.eq_iff] at heq2
    · rcases heq2 with ⟨heq3, _⟩ | ⟨heq3, _⟩; exact huv heq3; exact hux heq3
    · rcases heq2 with ⟨heq3, _⟩ | ⟨_, heq4⟩; exact hux heq3; exact hyx heq4
    · rcases heq2 with ⟨heq3, _⟩ | ⟨heq3, _⟩; exact hyv heq3; exact hyx heq3
    · rcases heq2 with ⟨heq3, _⟩ | ⟨heq3, _⟩; exact hyx heq3; exact huy.symm heq3
  have hsup : listGraph C [u, y, v] ⊔ listGraph C [v, x, u] = C := by
    ext a b
    simp only [SimpleGraph.sup_adj, listGraph, listEdges, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hab
      rcases hab.2 with h | h | h | h
      · exact Or.inl ⟨hab, Or.inl h⟩
      · exact Or.inl ⟨hab, Or.inr h⟩
      · exact Or.inr ⟨hab, Or.inl h⟩
      · exact Or.inr ⟨hab, Or.inr h⟩
  have hD := hasDecomp_sup hdisj (hasDecomp_listGraph hP1) (hasDecomp_listGraph hP2)
  rwa [hsup] at hD

/-- **Subclaim 1 (`C_4` case):** `C_4 = u - y - v - x - u` with `u, v` isolated in `G' = G \ C_4`
and `x` non-isolated in `G'`, given a decomposition `Ps` of `G'`, yields `HasDecomp G (Ps.length + 1)`. -/
private lemma subclaim1_c4_plus_path [Fintype V] {G : SimpleGraph V} {u y v x : V}
    {Ps : List (List V)}
    (huy : u ≠ y) (huv : u ≠ v) (hux : u ≠ x) (hyv : y ≠ v) (hyx : y ≠ x) (hvx : v ≠ x)
    (h1 : G.Adj u y) (h2 : G.Adj y v) (h3 : G.Adj v x) (h4 : G.Adj x u)
    (hPs : IsPathDecomp (G \ c4Graph G u y v x) Ps)
    (hu_iso : deg (G \ c4Graph G u y v x) u = 0)
    (hv_iso : deg (G \ c4Graph G u y v x) v = 0)
    (hx_ni : 0 < deg (G \ c4Graph G u y v x) x) :
    HasDecomp G (Ps.length + 1) := by
  let C := c4Graph G u y v x
  let G' := G \ C
  change deg G' u = 0 at hu_iso
  change deg G' v = 0 at hv_iso
  change 0 < deg G' x at hx_ni
  obtain ⟨z, hxz⟩ := mem_noniso.mp (show x ∈ noniso G' by simp [noniso, hx_ni])
  obtain ⟨idx, hidx_mem, _⟩ := hPs.2 s(x, z) hxz
  let W := Ps[idx]
  change s(x, z) ∈ listEdges W at hidx_mem
  have hW : IsPathList G' W := hPs.1 W (List.getElem_mem _)
  have hxW : x ∈ W := (mem_of_mem_listEdges hidx_mem).1
  have huW : u ∉ W := not_mem_of_deg_zero hW hidx_mem hu_iso
  have hvW : v ∉ W := not_mem_of_deg_zero hW hidx_mem hv_iso
  have hC_edges := mem_c4Graph_edgeSet h1 h2 h3 h4
  have hW_not_C : ∀ e, e ∈ listEdges W → e ∉ C.edgeSet := by
    intro e heW heC
    have heG' : e ∈ G'.edgeSet := mem_edgeSet_of_mem_listEdges hW.2.2 heW
    induction e using Sym2.ind with | _ a b => exact heG'.2 heC
  have hinf : G' ⊓ C = ⊥ := by ext a b; simp [G']
  have hsup : G' ⊔ C = G := sdiff_sup_cancel (c4Graph_le u y v x)
  by_cases hyW : y ∈ W
  · -- `W` contains BOTH `x` and `y`: orient `W` so `x` precedes `y`!
    obtain ⟨W₀, hW₀_path, hW₀_edges, hW₀_mem, hW₀_split⟩ :
        ∃ W₀ : List V, IsPathList G' W₀ ∧
          (∀ e, e ∈ listEdges W₀ ↔ e ∈ listEdges W) ∧
          (∀ w, w ∈ W₀ ↔ w ∈ W) ∧
          (∃ W₁ W₂ W₃ : List V, W₀ = W₁ ++ x :: W₂ ++ y :: W₃) := by
      obtain ⟨A, B, hWeq⟩ := List.append_of_mem hxW
      have hy_in : y ∈ A ∨ y ∈ B := by
        have : y ∈ A ++ x :: B := hWeq ▸ hyW
        simp only [List.mem_append, List.mem_cons] at this
        rcases this with hA | rfl | hB
        · exact Or.inl hA
        · exact absurd rfl hyx
        · exact Or.inr hB
      rcases hy_in with hyA | hyB
      · obtain ⟨A₁, A₂, hAeq⟩ := List.append_of_mem hyA
        refine ⟨W.reverse, isPathList_reverse hW, fun _ => mem_listEdges_reverse,
          fun _ => List.mem_reverse, B.reverse, A₂.reverse, A₁.reverse, ?_⟩
        rw [hWeq, hAeq]; simp
      · obtain ⟨B₁, B₂, hBeq⟩ := List.append_of_mem hyB
        exact ⟨W, hW, fun _ => Iff.rfl, fun _ => Iff.rfl, A, B₁, B₂, by rw [hWeq, hBeq]; simp⟩
    obtain ⟨W₁, W₂, W₃, hW₀eq⟩ := hW₀_split
    have huW₀ : u ∉ W₀ := fun h => huW ((hW₀_mem u).mp h)
    have hvW₀ : v ∉ W₀ := fun h => hvW ((hW₀_mem v).mp h)
    -- `Q₁ = (W₁ ++ x :: W₂) ++ [y, u]`, `Q₂ = u :: x :: v :: y :: W₃`!
    let pref : List V := (W₁ ++ x :: W₂) ++ [y]
    let Q₁ : List V := (W₁ ++ x :: W₂) ++ [y, u]
    let Q₂ : List V := u :: x :: v :: y :: W₃
    have hW₀_split' : W₀ = (W₁ ++ x :: W₂) ++ y :: W₃ := by simpa using hW₀eq
    have hnd0 : ((W₁ ++ x :: W₂) ++ y :: W₃).Nodup := hW₀_split' ▸ hW₀_path.2.1
    have hac0 : AdjChain G ((W₁ ++ x :: W₂) ++ y :: W₃) :=
      adjChain_mono sdiff_le (hW₀_split' ▸ hW₀_path.2.2)
    have hQ₁ : IsPathList G Q₁ := by
      refine ⟨by simp [Q₁], ?_, ?_⟩
      · have hpref_nd : pref.Nodup := by
          have h1 : pref = (W₁ ++ x :: W₂) ++ [y] := rfl
          rw [h1, List.nodup_append]
          refine ⟨(List.nodup_append.mp hnd0).1, List.nodup_singleton y, ?_⟩
          intro a ha b hb heq; subst heq
          simp only [List.mem_singleton] at hb; subst hb
          exact (List.nodup_append.mp hnd0).2.2 a ha a (by simp) rfl
        have hQ₁_eq : Q₁ = pref ++ [u] := by simp [Q₁, pref]
        rw [hQ₁_eq, List.nodup_append]
        refine ⟨hpref_nd, List.nodup_singleton u, ?_⟩
        intro a ha b hb heq; subst heq
        simp only [List.mem_singleton] at hb; subst hb
        apply huW₀
        rw [hW₀_split']
        simp only [pref, List.mem_append, List.mem_singleton] at ha
        rcases ha with h | rfl
        · simp only [List.mem_cons] at h
          rcases h with h1 | rfl | h2
          · simp [h1]
          · simp
          · simp [h2]
        · simp
      · have : Q₁ = (W₁ ++ x :: W₂) ++ y :: [u] := rfl
        rw [this, adjChain_append_cons]
        exact ⟨((adjChain_append_cons (W₁ ++ x :: W₂) y W₃).mp hac0).1, adj_symm h1, trivial⟩
    have hQ₂ : IsPathList G Q₂ := by
      refine ⟨by simp [Q₂], ?_, ?_⟩
      · have hnd_suf : (y :: W₃).Nodup := (List.nodup_append.mp hnd0).2.1
        have hx_not_suf : x ∉ y :: W₃ := fun hx =>
          (List.nodup_append.mp hnd0).2.2 x (by simp) x hx rfl
        have hu_not_suf : u ∉ y :: W₃ := fun hu => huW₀ (by rw [hW₀_split']; simp [hu])
        have hv_not_suf : v ∉ y :: W₃ := fun hv => hvW₀ (by rw [hW₀_split']; simp [hv])
        refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hnd_suf⟩⟩⟩
        · simp [hux, huv, hu_not_suf]
        · simp [hvx.symm, hx_not_suf]
        · exact hv_not_suf
      · exact ⟨adj_symm h4, adj_symm h3, adj_symm h2, ((adjChain_append_cons (W₁ ++ x :: W₂) y W₃).mp hac0).2⟩
    have hW_edges : ∀ e, e ∈ listEdges W ↔ e ∈ listEdges pref ∨ e ∈ listEdges (y :: W₃) := by
      intro e
      rw [← hW₀_edges, hW₀_split', listEdges_append_cons, List.mem_append]
    have hQ₁_edges : ∀ e, e ∈ listEdges Q₁ ↔ e ∈ listEdges pref ∨ e = s(u, y) := by
      intro e
      have : Q₁ = (W₁ ++ x :: W₂) ++ y :: [u] := rfl
      rw [this, listEdges_append_cons]; simp [pref, listEdges, Sym2.eq_swap]
    have hQ₂_edges : ∀ e, e ∈ listEdges Q₂ ↔
        e = s(x, u) ∨ e = s(v, x) ∨ e = s(y, v) ∨ e ∈ listEdges (y :: W₃) := by
      intro e; simp [Q₂, listEdges, Sym2.eq_swap]
    have hW₀nd : (listEdges pref ++ listEdges (y :: W₃)).Nodup := by
      rw [← listEdges_append_cons, ← hW₀_split']; exact nodup_listEdges hW₀_path.2.1
    refine replace_one_with_two (idx := idx) hinf hsup hPs hQ₁ hQ₂ ?_ ?_
    · intro e he1 he2
      rw [hQ₁_edges] at he1; rw [hQ₂_edges] at he2
      rcases he1 with hP | rfl
      · rcases he2 with rfl | rfl | rfl | hS
        · exact hW_not_C s(x, u) ((hW_edges _).mpr (Or.inl hP)) ((hC_edges _).mpr (Or.inr (Or.inr (Or.inr rfl))))
        · exact hW_not_C s(v, x) ((hW_edges _).mpr (Or.inl hP)) ((hC_edges _).mpr (Or.inr (Or.inr (Or.inl rfl))))
        · exact hW_not_C s(y, v) ((hW_edges _).mpr (Or.inl hP)) ((hC_edges _).mpr (Or.inr (Or.inl rfl)))
        · exact (List.nodup_append.mp hW₀nd).2.2 e hP e hS rfl
      · rcases he2 with heq | heq | heq | hS
        · rw [Sym2.eq_iff] at heq; rcases heq with ⟨heq1, _⟩ | ⟨_, heq2⟩
          · exact hux heq1
          · exact hyx heq2
        · rw [Sym2.eq_iff] at heq; rcases heq with ⟨heq1, _⟩ | ⟨heq1, _⟩
          · exact huv heq1
          · exact hux heq1
        · rw [Sym2.eq_iff] at heq; rcases heq with ⟨heq1, _⟩ | ⟨heq1, _⟩
          · exact huy heq1
          · exact huv heq1
        · exact hW_not_C s(u, y) ((hW_edges _).mpr (Or.inr hS)) ((hC_edges _).mpr (Or.inl rfl))
    · intro e
      rw [hQ₁_edges, hQ₂_edges, hW_edges, hC_edges]
      tauto
  · -- `y ∉ W`: split `W = W₁ ++ x :: W₂`!
    obtain ⟨W₁, W₂, hWeq⟩ := List.append_of_mem hxW
    let Q₁ : List V := W₁ ++ [x, u, y]
    let Q₂ : List V := y :: v :: x :: W₂
    have hndW : (W₁ ++ x :: W₂).Nodup := hWeq ▸ hW.2.1
    have hacW : AdjChain G (W₁ ++ x :: W₂) := adjChain_mono sdiff_le (hWeq ▸ hW.2.2)
    have hQ₁ : IsPathList G Q₁ := by
      refine ⟨by simp [Q₁], ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨(List.nodup_append.mp hndW).1, by simp [hux.symm, hyx.symm, huy], ?_⟩
        intro a ha b hb heq; subst heq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl
        · exact (List.nodup_append.mp hndW).2.2 a ha a (by simp) rfl
        · exact huW (by rw [hWeq]; simp [ha])
        · exact hyW (by rw [hWeq]; simp [ha])
      · have : Q₁ = W₁ ++ x :: [u, y] := rfl
        rw [this, adjChain_append_cons]
        exact ⟨((adjChain_append_cons W₁ x W₂).mp hacW).1, h4, h1, trivial⟩
    have hQ₂ : IsPathList G Q₂ := by
      refine ⟨by simp [Q₂], ?_, ?_⟩
      · refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, (List.nodup_append.mp hndW).2.1⟩⟩
        · simp only [List.mem_cons]
          rintro (rfl | h)
          · exact hyv rfl
          · exact hyW (by rw [hWeq]; simp [h])
        · intro hv; exact hvW (by rw [hWeq]; simp [hv])
      · exact ⟨h2, h3, ((adjChain_append_cons W₁ x W₂).mp hacW).2⟩
    have hW_edges : ∀ e, e ∈ listEdges W ↔ e ∈ listEdges (W₁ ++ [x]) ∨ e ∈ listEdges (x :: W₂) := by
      intro e; rw [hWeq, listEdges_append_cons, List.mem_append]
    have hQ₁_edges : ∀ e, e ∈ listEdges Q₁ ↔
        e ∈ listEdges (W₁ ++ [x]) ∨ e = s(x, u) ∨ e = s(u, y) := by
      intro e
      have : Q₁ = W₁ ++ x :: [u, y] := rfl
      rw [this, listEdges_append_cons]; simp [listEdges]
    have hQ₂_edges : ∀ e, e ∈ listEdges Q₂ ↔
        e = s(y, v) ∨ e = s(v, x) ∨ e ∈ listEdges (x :: W₂) := by
      intro e; simp [Q₂, listEdges]
    have hWnd : (listEdges (W₁ ++ [x]) ++ listEdges (x :: W₂)).Nodup := by
      rw [← listEdges_append_cons, ← hWeq]; exact nodup_listEdges hW.2.1
    refine replace_one_with_two (idx := idx) hinf hsup hPs hQ₁ hQ₂ ?_ ?_
    · intro e he1 he2
      rw [hQ₁_edges] at he1; rw [hQ₂_edges] at he2
      rcases he1 with hA | rfl | rfl
      · rcases he2 with rfl | rfl | hB
        · exact hW_not_C s(y, v) ((hW_edges _).mpr (Or.inl hA)) ((hC_edges _).mpr (Or.inr (Or.inl rfl)))
        · exact hW_not_C s(v, x) ((hW_edges _).mpr (Or.inl hA)) ((hC_edges _).mpr (Or.inr (Or.inr (Or.inl rfl))))
        · exact (List.nodup_append.mp hWnd).2.2 e hA e hB rfl
      · rcases he2 with heq | heq | hB
        · rw [Sym2.eq_iff] at heq; rcases heq with ⟨heq1, _⟩ | ⟨heq1, _⟩
          · exact hyx.symm heq1
          · exact hvx.symm heq1
        · rw [Sym2.eq_iff] at heq; rcases heq with ⟨heq1, _⟩ | ⟨_, heq2⟩
          · exact hvx.symm heq1
          · exact huv heq2
        · exact hW_not_C s(x, u) ((hW_edges _).mpr (Or.inr hB)) ((hC_edges _).mpr (Or.inr (Or.inr (Or.inr rfl))))
      · rcases he2 with heq | heq | hB
        · rw [Sym2.eq_iff] at heq; rcases heq with ⟨heq1, _⟩ | ⟨heq1, _⟩
          · exact huy heq1
          · exact huv heq1
        · rw [Sym2.eq_iff] at heq; rcases heq with ⟨heq1, _⟩ | ⟨heq1, _⟩
          · exact huv heq1
          · exact hux heq1
        · exact hW_not_C s(u, y) ((hW_edges _).mpr (Or.inr hB)) ((hC_edges _).mpr (Or.inl rfl))
    · intro e
      rw [hQ₁_edges, hQ₂_edges, hW_edges, hC_edges]
      tauto

/-- **Subclaim 2 (`C_3` case):** `C_3 = u - v - x - u` and a triangle `T = {x, a, b}` with
`a, b ∉ {u, v, x}` decompose into `2` paths (`[u, v, x, a, b]` and `[u, x, b]`). -/
private lemma subclaim2_c3_plus_tri {G : SimpleGraph V} {u v x a b : V}
    (hC : IsTriSub G u v x) (hT : IsTriSub G x a b)
    (hau : a ≠ u) (hav : a ≠ v) (hbu : b ≠ u) (hbv : b ≠ v) :
    HasDecomp (triGraph G u v x ⊔ triGraph G x a b) 2 := by
  rcases hC with ⟨huv, hvx, hux, h_uv, h_vx, h_xu⟩
  rcases hT with ⟨hxa, hab, hxb, h_xa, h_ab, h_bx⟩
  have hC' : IsTriSub G u v x := ⟨huv, hvx, hux, h_uv, h_vx, h_xu⟩
  have hT' : IsTriSub G x a b := ⟨hxa, hab, hxb, h_xa, h_ab, h_bx⟩
  let M := triGraph G u v x ⊔ triGraph G x a b
  have hM_uv : M.Adj u v := Or.inl ((mem_triGraph_iff hC').mpr (Or.inl rfl))
  have hM_vx : M.Adj v x := Or.inl ((mem_triGraph_iff hC').mpr (Or.inr (Or.inl rfl)))
  have hM_ux : M.Adj u x := Or.inl ((mem_triGraph_iff hC').mpr (Or.inr (Or.inr Sym2.eq_swap)))
  have hM_xa : M.Adj x a := Or.inr ((mem_triGraph_iff hT').mpr (Or.inl rfl))
  have hM_ab : M.Adj a b := Or.inr ((mem_triGraph_iff hT').mpr (Or.inr (Or.inl rfl)))
  have hM_xb : M.Adj x b := Or.inr ((mem_triGraph_iff hT').mpr (Or.inr (Or.inr Sym2.eq_swap)))
  have hQ₁ : IsPathList M [u, v, x, a, b] :=
    ⟨by simp, by simp [huv, hux, hau.symm, hbu.symm, hvx, hav.symm, hbv.symm, hxa, hxb, hab],
     ⟨hM_uv, hM_vx, hM_xa, hM_ab, trivial⟩⟩
  have hQ₂ : IsPathList M [u, x, b] :=
    ⟨by simp, by simp [hux, hbu.symm, hxb], ⟨hM_ux, hM_xb, trivial⟩⟩
  have hdisj : listGraph M [u, v, x, a, b] ⊓ listGraph M [u, x, b] = ⊥ := by
    ext p q
    simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false]
    rintro ⟨h1, h2⟩
    have hm1 : s(p, q) = s(u, v) ∨ s(p, q) = s(v, x) ∨ s(p, q) = s(x, a) ∨ s(p, q) = s(a, b) := by
      simpa [listEdges] using h1.2
    have hm2 : s(p, q) = s(u, x) ∨ s(p, q) = s(x, b) := by
      simpa [listEdges] using h2.2
    rcases hm1 with heq1 | heq1 | heq1 | heq1 <;> rcases hm2 with heq2 | heq2 <;>
      rw [heq1] at heq2 <;> rw [Sym2.eq_iff] at heq2
    · rcases heq2 with ⟨_, h⟩ | ⟨h, _⟩; exact hvx h; exact hux h
    · rcases heq2 with ⟨h, _⟩ | ⟨h, _⟩; exact hux h; exact hbu.symm h
    · rcases heq2 with ⟨h, _⟩ | ⟨h, _⟩; exact huv.symm h; exact hvx h
    · rcases heq2 with ⟨h, _⟩ | ⟨h, _⟩; exact hvx h; exact hbv.symm h
    · rcases heq2 with ⟨h, _⟩ | ⟨_, h⟩; exact hux.symm h; exact hau h
    · rcases heq2 with ⟨_, h⟩ | ⟨h, _⟩; exact hab h; exact hxb h
    · rcases heq2 with ⟨h, _⟩ | ⟨h, _⟩; exact hau h; exact hxa.symm h
    · rcases heq2 with ⟨h, _⟩ | ⟨h, _⟩; exact hxa.symm h; exact hab h
  have hsup : listGraph M [u, v, x, a, b] ⊔ listGraph M [u, x, b] = M := by
    ext p q
    simp only [SimpleGraph.sup_adj, listGraph, listEdges, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hMpq
      rcases hMpq with h1 | h2
      · have hmem := (mem_triGraph_iff hC').mp h1
        rcases hmem with h | h | h
        · exact Or.inl ⟨Or.inl h1, Or.inl h⟩
        · exact Or.inl ⟨Or.inl h1, Or.inr (Or.inl h)⟩
        · exact Or.inr ⟨Or.inl h1, Or.inl (h.trans Sym2.eq_swap)⟩
      · have hmem := (mem_triGraph_iff hT').mp h2
        rcases hmem with h | h | h
        · exact Or.inl ⟨Or.inr h2, Or.inr (Or.inr (Or.inl h))⟩
        · exact Or.inl ⟨Or.inr h2, Or.inr (Or.inr (Or.inr h))⟩
        · exact Or.inr ⟨Or.inr h2, Or.inr (h.trans Sym2.eq_swap)⟩
  have hD := hasDecomp_sup hdisj (hasDecomp_listGraph hQ₁) (hasDecomp_listGraph hQ₂)
  rwa [hsup] at hD

/-- **Subclaim 2 (`C_4` case):** `C_4 = u - y - v - x - u` and an edge-disjoint triangle
`T = {x, y, a}` with `a ∉ {u, y, v, x}` decompose into `2` paths
(`[u, y, v, x, a]` and `[u, x, y, a]`). -/
private lemma subclaim2_c4_plus_tri {G : SimpleGraph V} {u y v x a : V}
    (huy : u ≠ y) (huv : u ≠ v) (hux : u ≠ x) (hyv : y ≠ v) (hyx : y ≠ x) (hvx : v ≠ x)
    (hau : a ≠ u) (hav : a ≠ v)
    (h1 : G.Adj u y) (h2 : G.Adj y v) (h3 : G.Adj v x) (h4 : G.Adj x u)
    (hT : IsTriSub G x y a) :
    HasDecomp (c4Graph G u y v x ⊔ triGraph G x y a) 2 := by
  rcases hT with ⟨hxy, hya, hxa, h_xy, h_ya, h_ax⟩
  have hT' : IsTriSub G x y a := ⟨hxy, hya, hxa, h_xy, h_ya, h_ax⟩
  let M := c4Graph G u y v x ⊔ triGraph G x y a
  have hM_uy : M.Adj u y := Or.inl ⟨h1, Or.inl rfl⟩
  have hM_yv : M.Adj y v := Or.inl ⟨h2, Or.inr (Or.inl rfl)⟩
  have hM_vx : M.Adj v x := Or.inl ⟨h3, Or.inr (Or.inr (Or.inl rfl))⟩
  have hM_ux : M.Adj u x := Or.inl ⟨adj_symm h4, Or.inr (Or.inr (Or.inr Sym2.eq_swap))⟩
  have hM_xy : M.Adj x y := Or.inr ((mem_triGraph_iff hT').mpr (Or.inl rfl))
  have hM_ya : M.Adj y a := Or.inr ((mem_triGraph_iff hT').mpr (Or.inr (Or.inl rfl)))
  have hM_xa : M.Adj x a := Or.inr ((mem_triGraph_iff hT').mpr (Or.inr (Or.inr Sym2.eq_swap)))
  have hQ₁ : IsPathList M [u, y, v, x, a] :=
    ⟨by simp, by simp [huy, huv, hux, hau.symm, hyv, hyx, hya, hvx, hav.symm, hxa],
     ⟨hM_uy, hM_yv, hM_vx, hM_xa, trivial⟩⟩
  have hQ₂ : IsPathList M [u, x, y, a] :=
    ⟨by simp, by simp [hux, huy, hau.symm, hxy, hxa, hya], ⟨hM_ux, hM_xy, hM_ya, trivial⟩⟩
  have hdisj : listGraph M [u, y, v, x, a] ⊓ listGraph M [u, x, y, a] = ⊥ := by
    ext p q
    simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false]
    rintro ⟨hA, hB⟩
    have hm1 : s(p, q) = s(u, y) ∨ s(p, q) = s(y, v) ∨ s(p, q) = s(v, x) ∨ s(p, q) = s(x, a) := by
      simpa [listEdges] using hA.2
    have hm2 : s(p, q) = s(u, x) ∨ s(p, q) = s(x, y) ∨ s(p, q) = s(y, a) := by
      simpa [listEdges] using hB.2
    rcases hm1 with heq1 | heq1 | heq1 | heq1 <;> rcases hm2 with heq2 | heq2 | heq2 <;>
      rw [heq1] at heq2 <;> rw [Sym2.eq_iff] at heq2
    · rcases heq2 with ⟨_, h⟩ | ⟨h, _⟩; exact hyx h; exact hux h
    · rcases heq2 with ⟨h, _⟩ | ⟨h, _⟩; exact hux h; exact huy h
    · rcases heq2 with ⟨h, _⟩ | ⟨h, _⟩; exact huy h; exact hau.symm h
    · rcases heq2 with ⟨h, _⟩ | ⟨h, _⟩; exact huy.symm h; exact hyx h
    · rcases heq2 with ⟨h, _⟩ | ⟨_, h⟩; exact hyx h; exact hvx h
    · rcases heq2 with ⟨_, h⟩ | ⟨h, _⟩; exact hav.symm h; exact hya h
    · rcases heq2 with ⟨h, _⟩ | ⟨h, _⟩; exact huv.symm h; exact hvx h
    · rcases heq2 with ⟨h, _⟩ | ⟨h, _⟩; exact hvx h; exact hyv.symm h
    · rcases heq2 with ⟨h, _⟩ | ⟨h, _⟩; exact hyv.symm h; exact hav.symm h
    · rcases heq2 with ⟨h, _⟩ | ⟨_, h⟩; exact hux.symm h; exact hau h
    · rcases heq2 with ⟨_, h⟩ | ⟨h, _⟩; exact hya.symm h; exact hxy h
    · rcases heq2 with ⟨h, _⟩ | ⟨h, _⟩; exact hxy h; exact hxa h
  have hsup : listGraph M [u, y, v, x, a] ⊔ listGraph M [u, x, y, a] = M := by
    ext p q
    simp only [SimpleGraph.sup_adj, listGraph, listEdges, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hMpq
      rcases hMpq with hC4 | hTri
      · rcases hC4.2 with h | h | h | h
        · exact Or.inl ⟨Or.inl hC4, Or.inl h⟩
        · exact Or.inl ⟨Or.inl hC4, Or.inr (Or.inl h)⟩
        · exact Or.inl ⟨Or.inl hC4, Or.inr (Or.inr (Or.inl h))⟩
        · exact Or.inr ⟨Or.inl hC4, Or.inl (h.trans Sym2.eq_swap)⟩
      · have hmem := (mem_triGraph_iff hT').mp hTri
        rcases hmem with h | h | h
        · exact Or.inr ⟨Or.inr hTri, Or.inr (Or.inl h)⟩
        · exact Or.inr ⟨Or.inr hTri, Or.inr (Or.inr h)⟩
        · exact Or.inl ⟨Or.inr hTri, Or.inr (Or.inr (Or.inr (h.trans Sym2.eq_swap)))⟩
  have hD := hasDecomp_sup hdisj (hasDecomp_listGraph hQ₁) (hasDecomp_listGraph hQ₂)
  rwa [hsup] at hD

/-- Helper: removing a simple path `P` that isolates TWO distinct vertices `u ≠ v` in a connected
2-degenerate graph `G` (`|V| > 3`) immediately produces a decomposition of `G` into `|V| / 2` paths! -/
private lemma decomp_of_isolating_path {V : Type} [Fintype V] {G : SimpleGraph V}
    (ihN : IHAt (Fintype.card V)) (h2deg : Is2Deg G) (hnoTri : ¬ HasTriComp G)
    {P : List V} (hP : IsPathList G P)
    {u v : V} (huv : u ≠ v)
    (hu0 : deg (G \ listGraph G P) u = 0) (hv0 : deg (G \ listGraph G P) v = 0) :
    HasDecomp G (Fintype.card V / 2) := by
  obtain ⟨Ts, H, hHle, hHinf, hHsup, hHnoTri, hMdec, _, _, _, _, hcount⟩ :=
    remove_path_and_triangles hnoTri hP
  have hZge2 : 2 ≤ (Finset.univ.filter (fun w => deg (G \ listGraph G P) w = 0)).card := by
    have hsub : ({u, v} : Finset V) ⊆ Finset.univ.filter (fun w => deg (G \ listGraph G P) w = 0) := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hw with rfl | rfl <;> assumption
    have := Finset.card_le_card hsub
    rw [Finset.card_pair huv] at this
    exact this
  have hH_lt : (noniso H).card < Fintype.card V := by omega
  have hHdec : HasDecomp H ((noniso H).card / 2) :=
    obs1_subgraph_decomp ihN (is2Deg_mono (le_trans hHle sdiff_le) h2deg) hHnoTri hH_lt
  have hcomb := hasDecomp_sup hHinf hHdec hMdec
  rw [hHsup] at hcomb
  exact hasDecomp_mono_k (by omega) hcomb

/-- Standalone `C_3` case of Claim 1 (clean context, zero `Nat.find` overhead). -/
private lemma claim1_c3_case {V : Type} [Fintype V] {G : SimpleGraph V}
    (h2deg : Is2Deg G) (hnoTriG : ¬ HasTriComp G) (ihN : IHAt (Fintype.card V))
    {u v x : V} (hC_sub : IsTriSub G u v x)
    (hu0 : deg (G \ triGraph G u v x) u = 0)
    (hv0 : deg (G \ triGraph G u v x) v = 0) :
    HasDecomp G (Fintype.card V / 2) := by
  let C := triGraph G u v x
  let G' := G \ C
  change deg G' u = 0 at hu0
  change deg G' v = 0 at hv0
  rcases hC_sub with ⟨huv, hvx, hux, h_uv, h_vx, h_xu⟩
  have hC_sub' : IsTriSub G u v x := ⟨huv, hvx, hux, h_uv, h_vx, h_xu⟩
  by_cases htri : HasTriComp G'
  · obtain ⟨a₀, b₀, c₀, hT₀⟩ := htri
    have hx_in_T₀ : x ∈ ({a₀, b₀, c₀} : Finset V) := by
      by_contra hxnot
      have hu_not : u ∉ ({a₀, b₀, c₀} : Finset V) := fun hu => by
        have := deg_eq_two_of_isTriComp hT₀ hu; omega
      have hv_not : v ∉ ({a₀, b₀, c₀} : Finset V) := fun hv => by
        have := deg_eq_two_of_isTriComp hT₀ hv; omega
      have hT_in_G : IsTriComp G a₀ b₀ c₀ := by
        refine ⟨⟨hT₀.1.1, hT₀.1.2.1, hT₀.1.2.2.1,
          hT₀.1.2.2.2.1.1, hT₀.1.2.2.2.2.1.1, hT₀.1.2.2.2.2.2.1⟩, ?_⟩
        intro p hp q hpq
        have hnotC : ¬ C.Adj p q := by
          rintro ⟨_, hpC, _⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpC
          rcases hpC with rfl | rfl | rfl
          · exact hu_not hp
          · exact hv_not hp
          · exact hxnot hp
        exact hT₀.2 p hp q ⟨hpq, hnotC⟩
      exact hnoTriG ⟨a₀, b₀, c₀, hT_in_G⟩
    have hT₀_subG : IsTriSub G a₀ b₀ c₀ :=
      ⟨hT₀.1.1, hT₀.1.2.1, hT₀.1.2.2.1,
       hT₀.1.2.2.2.1.1, hT₀.1.2.2.2.2.1.1, hT₀.1.2.2.2.2.2.1⟩
    obtain ⟨a, b, htri_eq, hverts_eq, hT_xab⟩ := tri_rotate hT₀_subG hx_in_T₀
    have hG'_adj_in : ∀ p q : V, p ∈ ({a₀, b₀, c₀} : Finset V) → q ∈ ({a₀, b₀, c₀} : Finset V) →
        p ≠ q → G'.Adj p q := by
      intro p q hp hq hpq
      rcases hT₀.1 with ⟨_, _, _, e1, e2, e3⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · exact absurd rfl hpq
      · exact e1
      · exact adj_symm e3
      · exact adj_symm e1
      · exact absurd rfl hpq
      · exact e2
      · exact e3
      · exact adj_symm e2
      · exact absurd rfl hpq
    have hx0 : x ∈ ({a₀, b₀, c₀} : Finset V) := hx_in_T₀
    have ha0 : a ∈ ({a₀, b₀, c₀} : Finset V) := by
      change a ∈ triVerts (a₀, b₀, c₀); rw [hverts_eq]; simp
    have hb0 : b ∈ ({a₀, b₀, c₀} : Finset V) := by
      change b ∈ triVerts (a₀, b₀, c₀); rw [hverts_eq]; simp
    have hT_comp_xab : IsTriComp G' x a b := by
      refine ⟨⟨hT_xab.1, hT_xab.2.1, hT_xab.2.2.1,
        hG'_adj_in x a hx0 ha0 hT_xab.1,
        hG'_adj_in a b ha0 hb0 hT_xab.2.1,
        hG'_adj_in b x hb0 hx0 hT_xab.2.2.1.symm⟩, ?_⟩
      intro p hp q hpq
      have hp0 : p ∈ ({a₀, b₀, c₀} : Finset V) := by
        change p ∈ triVerts (a₀, b₀, c₀); rw [hverts_eq]; exact hp
      have hq0 := hT₀.2 p hp0 q hpq
      change q ∈ triVerts (a₀, b₀, c₀) at hq0
      rwa [hverts_eq] at hq0
    have hau : a ≠ u := fun h => by
      have := deg_eq_two_of_isTriComp hT_comp_xab (by simp : a ∈ ({x, a, b} : Finset V))
      rw [h] at this; omega
    have hav : a ≠ v := fun h => by
      have := deg_eq_two_of_isTriComp hT_comp_xab (by simp : a ∈ ({x, a, b} : Finset V))
      rw [h] at this; omega
    have hbu : b ≠ u := fun h => by
      have := deg_eq_two_of_isTriComp hT_comp_xab (by simp : b ∈ ({x, a, b} : Finset V))
      rw [h] at this; omega
    have hbv : b ≠ v := fun h => by
      have := deg_eq_two_of_isTriComp hT_comp_xab (by simp : b ∈ ({x, a, b} : Finset V))
      rw [h] at this; omega
    let T := triGraph G x a b
    let H := G' \ T
    have hT_le_G' : T ≤ G' := by
      intro p q hpq
      exact ((mem_triGraph_iff hT_comp_xab.1).mpr ((mem_triGraph_iff hT_xab).mp hpq)).1
    have hT_iso_H : ∀ w ∈ ({x, a, b} : Finset V), deg H w = 0 := by
      intro w hw
      rw [deg_eq_zero_iff]; intro z hHz
      exact hHz.2 ⟨hHz.1.1, hw, hT_comp_xab.2 w hw z hHz.1⟩
    have hu_iso_H : deg H u = 0 := by
      have h1 := deg_mono (sdiff_le : H ≤ G') u
      change deg H u ≤ deg G' u at h1
      omega
    have hv_iso_H : deg H v = 0 := by
      have h1 := deg_mono (sdiff_le : H ≤ G') v
      change deg H v ≤ deg G' v at h1
      omega
    have hH_noTri : ¬ HasTriComp H := by
      rintro ⟨p, q, r, hTpqr⟩
      have hnot_in_C : ∀ w ∈ ({p, q, r} : Finset V), w ∉ ({u, v, x} : Finset V) := by
        intro w hw hwC
        have hd2 := deg_eq_two_of_isTriComp hTpqr hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwC
        rcases hwC with heq | heq | heq
        · rw [heq] at hd2; omega
        · rw [heq] at hd2; omega
        · have hx0H := hT_iso_H x (by simp); rw [heq] at hd2; omega
      have hT_in_G : IsTriComp G p q r := by
        refine ⟨⟨hTpqr.1.1, hTpqr.1.2.1, hTpqr.1.2.2.1,
          hTpqr.1.2.2.2.1.1.1, hTpqr.1.2.2.2.2.1.1.1, hTpqr.1.2.2.2.2.2.1.1⟩, ?_⟩
        intro w hw z hwz
        have hnotC : ¬ C.Adj w z := fun h => hnot_in_C w hw h.2.1
        have hnotT : ¬ T.Adj w z := fun h => by
          have hd2 := deg_eq_two_of_isTriComp hTpqr hw
          have := hT_iso_H w h.2.1; omega
        exact hTpqr.2 w hw z ⟨⟨hwz, hnotC⟩, hnotT⟩
      exact hnoTriG ⟨p, q, r, hT_in_G⟩
    have h5_disj : Disjoint (noniso H) ({u, v, x, a, b} : Finset V) := by
      rw [Finset.disjoint_left]; intro w hwH hw5
      simp only [noniso, Finset.mem_filter, Finset.mem_univ, true_and] at hwH
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw5
      rcases hw5 with heq | heq | heq | heq | heq
      · rw [heq] at hwH; omega
      · rw [heq] at hwH; omega
      · have := hT_iso_H x (by simp); rw [heq] at hwH; omega
      · have := hT_iso_H a (by simp); rw [heq] at hwH; omega
      · have := hT_iso_H b (by simp); rw [heq] at hwH; omega
    have h5_card : ({u, v, x, a, b} : Finset V).card = 5 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hT_xab.2.1]
      · simp [hT_xab.1, hT_xab.2.2.1]
      · simp [hvx, hav.symm, hbv.symm]
      · simp [huv, hux, hau.symm, hbu.symm]
    have hH_card : (noniso H).card + 5 ≤ Fintype.card V := by
      have := Finset.card_le_univ (noniso H ∪ ({u, v, x, a, b} : Finset V))
      rw [Finset.card_union_of_disjoint h5_disj, h5_card] at this
      simpa using this
    have hHdec : HasDecomp H ((noniso H).card / 2) :=
      obs1_subgraph_decomp ihN (is2Deg_mono (le_trans sdiff_le sdiff_le) h2deg) hH_noTri (by omega)
    have hCTdec : HasDecomp (C ⊔ T) 2 := subclaim2_c3_plus_tri hC_sub' hT_xab hau hav hbu hbv
    have hH_inf_CT : H ⊓ (C ⊔ T) = ⊥ := by
      ext p q; simp only [SimpleGraph.inf_adj, SimpleGraph.sup_adj, SimpleGraph.bot_adj,
        iff_false, not_and]; intro hHpq hCT
      rcases hCT with hC1 | hT1
      · exact hHpq.1.2 hC1
      · exact hHpq.2 hT1
    have hH_sup_CT : H ⊔ (C ⊔ T) = G := by
      rw [show H ⊔ (C ⊔ T) = (H ⊔ T) ⊔ C by ac_rfl,
          sdiff_sup_cancel hT_le_G', sdiff_sup_cancel (triGraph_le u v x)]
    have hcomb := hasDecomp_sup hH_inf_CT hHdec hCTdec
    rw [hH_sup_CT] at hcomb
    exact hasDecomp_mono_k (by omega) hcomb
  · have hG'_card : (noniso G').card + 2 ≤ Fintype.card V := by
      have hdisj2 : Disjoint (noniso G') ({u, v} : Finset V) := by
        rw [Finset.disjoint_left]; intro w hwG' hw2
        simp only [noniso, Finset.mem_filter, Finset.mem_univ, true_and] at hwG'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw2
        rcases hw2 with heq | heq
        · rw [heq] at hwG'; omega
        · rw [heq] at hwG'; omega
      have := Finset.card_le_univ (noniso G' ∪ ({u, v} : Finset V))
      rw [Finset.card_union_of_disjoint hdisj2, Finset.card_pair huv] at this
      simpa using this
    have hx_pos : 0 < deg G' x := by
      by_contra hx0
      have hx0' : deg G' x = 0 := by omega
      apply hnoTriG
      refine ⟨u, v, x, hC_sub', ?_⟩
      intro w hw z hwz
      by_contra hznot
      have hnotC : ¬ C.Adj w z := fun h => hznot h.2.2
      have hG'wz : G'.Adj w z := ⟨hwz, hnotC⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact deg_eq_zero_iff.mp hu0 z hG'wz
      · exact deg_eq_zero_iff.mp hv0 z hG'wz
      · exact deg_eq_zero_iff.mp hx0' z hG'wz
    have hG'_lt : (noniso G').card < Fintype.card V := by omega
    obtain ⟨Ps, hPslen, hPs⟩ := obs1_subgraph_decomp ihN (is2Deg_mono (sdiff_le : G' ≤ G) h2deg) htri hG'_lt
    change Ps.length ≤ (noniso G').card / 2 at hPslen
    have hGdec := subclaim1_c3_plus_path hC_sub' hPs hu0 hv0 hx_pos
    exact hasDecomp_mono_k (by omega) hGdec

/-- Standalone `C_4` case of Claim 1 (clean context, zero `Nat.find` overhead). -/
private lemma claim1_c4_case {V : Type} [Fintype V] {G : SimpleGraph V}
    (hcard_gt : 3 < Fintype.card V) (hconn : G.Connected)
    (h2deg : Is2Deg G) (hnoTriG : ¬ HasTriComp G) (ihN : IHAt (Fintype.card V))
    (hno_adj_deg2 : ∀ p q : V, p ≠ q → deg G p ≤ 2 → deg G q ≤ 2 → ¬ G.Adj p q)
    {u y v x : V}
    (huy : u ≠ y) (huv : u ≠ v) (hux : u ≠ x) (hyv : y ≠ v) (hyx : y ≠ x) (hvx : v ≠ x)
    (h_uy : G.Adj u y) (h_yv : G.Adj y v) (h_vx : G.Adj v x) (h_xu : G.Adj x u)
    (hu0 : deg (G \ c4Graph G u y v x) u = 0)
    (hv0 : deg (G \ c4Graph G u y v x) v = 0) :
    HasDecomp G (Fintype.card V / 2) := by
  let C := c4Graph G u y v x
  let G' := G \ C
  change deg G' u = 0 at hu0
  change deg G' v = 0 at hv0
  by_cases htri : HasTriComp G'
  · obtain ⟨a₀, b₀, c₀, hT₀⟩ := htri
    have hdeg2_of_T : ∀ w ∈ ({a₀, b₀, c₀} : Finset V), w ≠ x → w ≠ y → deg G w = 2 := by
      intro w hw hwx hwy
      have hwu : w ≠ u := fun h => by
        have := deg_eq_two_of_isTriComp hT₀ hw; rw [h] at this; omega
      have hwv : w ≠ v := fun h => by
        have := deg_eq_two_of_isTriComp hT₀ hw; rw [h] at this; omega
      have hnb_eq : nbhd G w = nbhd G' w := by
        ext z; simp only [mem_nbhd]
        constructor
        · intro hwz
          refine ⟨hwz, fun hC => ?_⟩
          rcases hC.2 with h | h | h | h <;> rw [Sym2.eq_iff] at h
          · rcases h with ⟨heq, _⟩ | ⟨heq, _⟩; exact hwu heq; exact hwy heq
          · rcases h with ⟨heq, _⟩ | ⟨heq, _⟩; exact hwy heq; exact hwv heq
          · rcases h with ⟨heq, _⟩ | ⟨heq, _⟩; exact hwv heq; exact hwx heq
          · rcases h with ⟨heq, _⟩ | ⟨heq, _⟩; exact hwx heq; exact hwu heq
        · exact fun h => h.1
      have := deg_eq_two_of_isTriComp hT₀ hw
      unfold deg at this ⊢; rwa [hnb_eq]
    have hG'_adj_in : ∀ p q : V, p ∈ ({a₀, b₀, c₀} : Finset V) → q ∈ ({a₀, b₀, c₀} : Finset V) →
        p ≠ q → G'.Adj p q := by
      intro p q hp hq hpq
      rcases hT₀.1 with ⟨_, _, _, e1, e2, e3⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · exact absurd rfl hpq
      · exact e1
      · exact adj_symm e3
      · exact adj_symm e1
      · exact absurd rfl hpq
      · exact e2
      · exact e3
      · exact adj_symm e2
      · exact absurd rfl hpq
    have hno_two : ∀ p q : V, p ∈ ({a₀, b₀, c₀} : Finset V) → q ∈ ({a₀, b₀, c₀} : Finset V) →
        p ≠ q → p ≠ x → p ≠ y → q ≠ x → q ≠ y → False := by
      intro p q hp hq hpq hpx hpy hqx hqy
      have hp2 := hdeg2_of_T p hp hpx hpy
      have hq2 := hdeg2_of_T q hq hqx hqy
      exact hno_adj_deg2 p q hpq (by omega) (by omega) (hG'_adj_in p q hp hq hpq).1
    have hxy_in_T₀ : x ∈ ({a₀, b₀, c₀} : Finset V) ∧ y ∈ ({a₀, b₀, c₀} : Finset V) := by
      rcases hT₀.1 with ⟨hab, hbc, hac, _⟩
      constructor
      · by_contra hxnot
        by_cases ha : a₀ = y
        · exact hno_two b₀ c₀ (by simp) (by simp) hbc (fun h => hxnot (h ▸ by simp)) (ha ▸ hab.symm)
            (fun h => hxnot (h ▸ by simp)) (ha ▸ hac.symm)
        · by_cases hb : b₀ = y
          · exact hno_two a₀ c₀ (by simp) (by simp) hac (fun h => hxnot (h ▸ by simp)) ha
              (fun h => hxnot (h ▸ by simp)) (hb ▸ hbc.symm)
          · exact hno_two a₀ b₀ (by simp) (by simp) hab (fun h => hxnot (h ▸ by simp)) ha
              (fun h => hxnot (h ▸ by simp)) hb
      · by_contra hynot
        by_cases ha : a₀ = x
        · exact hno_two b₀ c₀ (by simp) (by simp) hbc (ha ▸ hab.symm) (fun h => hynot (h ▸ by simp))
            (ha ▸ hac.symm) (fun h => hynot (h ▸ by simp))
        · by_cases hb : b₀ = x
          · exact hno_two a₀ c₀ (by simp) (by simp) hac ha (fun h => hynot (h ▸ by simp))
              (hb ▸ hbc.symm) (fun h => hynot (h ▸ by simp))
          · exact hno_two a₀ b₀ (by simp) (by simp) hab ha (fun h => hynot (h ▸ by simp))
              hb (fun h => hynot (h ▸ by simp))
    have hT₀_subG : IsTriSub G a₀ b₀ c₀ :=
      ⟨hT₀.1.1, hT₀.1.2.1, hT₀.1.2.2.1,
       hT₀.1.2.2.2.1.1, hT₀.1.2.2.2.2.1.1, hT₀.1.2.2.2.2.2.1⟩
    obtain ⟨b₁, c₁, htri_eq1, hverts_eq1, hT1⟩ := tri_rotate hT₀_subG hxy_in_T₀.1
    have hy_in_bc : y = b₁ ∨ y = c₁ := by
      have hy1 : y ∈ ({x, b₁, c₁} : Finset V) := by
        rw [← hverts_eq1]; exact hxy_in_T₀.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy1
      exact hy1.resolve_left hyx
    obtain ⟨a, hverts_eq, hT_xya⟩ :
        ∃ a : V, triVerts (a₀, b₀, c₀) = ({x, y, a} : Finset V) ∧ IsTriSub G x y a := by
      rcases hy_in_bc with rfl | rfl
      · exact ⟨c₁, hverts_eq1, hT1⟩
      · refine ⟨b₁, ?_, hT1.2.2.1, hT1.2.1.symm, hT1.1,
          adj_symm hT1.2.2.2.2.2, adj_symm hT1.2.2.2.2.1, adj_symm hT1.2.2.2.1⟩
        rw [hverts_eq1]; ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hx0 : x ∈ ({a₀, b₀, c₀} : Finset V) := hxy_in_T₀.1
    have hy0 : y ∈ ({a₀, b₀, c₀} : Finset V) := hxy_in_T₀.2
    have ha0 : a ∈ ({a₀, b₀, c₀} : Finset V) := by
      change a ∈ triVerts (a₀, b₀, c₀); rw [hverts_eq]; simp
    have hT_comp_xya : IsTriComp G' x y a := by
      refine ⟨⟨hT_xya.1, hT_xya.2.1, hT_xya.2.2.1,
        hG'_adj_in x y hx0 hy0 hT_xya.1,
        hG'_adj_in y a hy0 ha0 hT_xya.2.1,
        hG'_adj_in a x ha0 hx0 hT_xya.2.2.1.symm⟩, ?_⟩
      intro p hp q hpq
      have hp0 : p ∈ ({a₀, b₀, c₀} : Finset V) := by
        change p ∈ triVerts (a₀, b₀, c₀); rw [hverts_eq]; exact hp
      have hq0 := hT₀.2 p hp0 q hpq
      change q ∈ triVerts (a₀, b₀, c₀) at hq0
      rwa [hverts_eq] at hq0
    have hau : a ≠ u := fun h => by
      have := deg_eq_two_of_isTriComp hT_comp_xya (by simp : a ∈ ({x, y, a} : Finset V))
      rw [h] at this; omega
    have hav : a ≠ v := fun h => by
      have := deg_eq_two_of_isTriComp hT_comp_xya (by simp : a ∈ ({x, y, a} : Finset V))
      rw [h] at this; omega
    let T := triGraph G x y a
    let H := G' \ T
    have hT_le_G' : T ≤ G' := by
      intro p q hpq
      exact ((mem_triGraph_iff hT_comp_xya.1).mpr ((mem_triGraph_iff hT_xya).mp hpq)).1
    have hT_iso_H : ∀ w ∈ ({x, y, a} : Finset V), deg H w = 0 := by
      intro w hw
      rw [deg_eq_zero_iff]; intro z hHz
      exact hHz.2 ⟨hHz.1.1, hw, hT_comp_xya.2 w hw z hHz.1⟩
    have hu_iso_H : deg H u = 0 := by
      have h1 := deg_mono (sdiff_le : H ≤ G') u
      change deg H u ≤ deg G' u at h1
      omega
    have hv_iso_H : deg H v = 0 := by
      have h1 := deg_mono (sdiff_le : H ≤ G') v
      change deg H v ≤ deg G' v at h1
      omega
    have hH_noTri : ¬ HasTriComp H := by
      rintro ⟨p, q, r, hTpqr⟩
      have hnot_4 : ∀ w ∈ ({p, q, r} : Finset V), w ∉ ({u, v, x, y} : Finset V) := by
        intro w hw hw4
        have hd2 := deg_eq_two_of_isTriComp hTpqr hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw4
        rcases hw4 with heq | heq | heq | heq
        · rw [heq] at hd2; omega
        · rw [heq] at hd2; omega
        · have := hT_iso_H x (by simp); rw [heq] at hd2; omega
        · have := hT_iso_H y (by simp); rw [heq] at hd2; omega
      have hT_in_G : IsTriComp G p q r := by
        refine ⟨⟨hTpqr.1.1, hTpqr.1.2.1, hTpqr.1.2.2.1,
          hTpqr.1.2.2.2.1.1.1, hTpqr.1.2.2.2.2.1.1.1, hTpqr.1.2.2.2.2.2.1.1⟩, ?_⟩
        intro w hw z hwz
        have hnotC : ¬ C.Adj w z := fun hC => by
          have hw4 := hnot_4 w hw
          rcases hC.2 with h | h | h | h <;> rw [Sym2.eq_iff] at h
          · rcases h with ⟨heq, _⟩ | ⟨heq, _⟩ <;> exact hw4 (by rw [heq]; simp)
          · rcases h with ⟨heq, _⟩ | ⟨heq, _⟩ <;> exact hw4 (by rw [heq]; simp)
          · rcases h with ⟨heq, _⟩ | ⟨heq, _⟩ <;> exact hw4 (by rw [heq]; simp)
          · rcases h with ⟨heq, _⟩ | ⟨heq, _⟩ <;> exact hw4 (by rw [heq]; simp)
        have hnotT : ¬ T.Adj w z := fun h => by
          have hd2 := deg_eq_two_of_isTriComp hTpqr hw
          have := hT_iso_H w h.2.1; omega
        exact hTpqr.2 w hw z ⟨⟨hwz, hnotC⟩, hnotT⟩
      exact hnoTriG ⟨p, q, r, hT_in_G⟩
    have h5_disj : Disjoint (noniso H) ({u, v, x, y, a} : Finset V) := by
      rw [Finset.disjoint_left]; intro w hwH hw5
      simp only [noniso, Finset.mem_filter, Finset.mem_univ, true_and] at hwH
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw5
      rcases hw5 with heq | heq | heq | heq | heq
      · rw [heq] at hwH; omega
      · rw [heq] at hwH; omega
      · have := hT_iso_H x (by simp); rw [heq] at hwH; omega
      · have := hT_iso_H y (by simp); rw [heq] at hwH; omega
      · have := hT_iso_H a (by simp); rw [heq] at hwH; omega
    have h5_card : ({u, v, x, y, a} : Finset V).card = 5 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hT_xya.2.1]
      · simp [hyx.symm, hT_xya.2.2.1]
      · simp [hvx, hyv.symm, hav.symm]
      · simp [huv, hux, huy, hau.symm]
    have hH_card : (noniso H).card + 5 ≤ Fintype.card V := by
      have := Finset.card_le_univ (noniso H ∪ ({u, v, x, y, a} : Finset V))
      rw [Finset.card_union_of_disjoint h5_disj, h5_card] at this
      simpa using this
    have hHdec : HasDecomp H ((noniso H).card / 2) :=
      obs1_subgraph_decomp ihN (is2Deg_mono (le_trans sdiff_le sdiff_le) h2deg) hH_noTri (by omega)
    have hCTdec : HasDecomp (C ⊔ T) 2 :=
      subclaim2_c4_plus_tri huy huv hux hyv hyx hvx hau hav h_uy h_yv h_vx h_xu hT_xya
    have hH_inf_CT : H ⊓ (C ⊔ T) = ⊥ := by
      ext p q; simp only [SimpleGraph.inf_adj, SimpleGraph.sup_adj, SimpleGraph.bot_adj,
        iff_false, not_and]; intro hHpq hCT
      rcases hCT with hC1 | hT1
      · exact hHpq.1.2 hC1
      · exact hHpq.2 hT1
    have hH_sup_CT : H ⊔ (C ⊔ T) = G := by
      rw [show H ⊔ (C ⊔ T) = (H ⊔ T) ⊔ C by ac_rfl,
          sdiff_sup_cancel hT_le_G', sdiff_sup_cancel (c4Graph_le u y v x)]
    have hcomb := hasDecomp_sup hH_inf_CT hHdec hCTdec
    rw [hH_sup_CT] at hcomb
    exact hasDecomp_mono_k (by omega) hcomb
  · have hG'_card : (noniso G').card + 2 ≤ Fintype.card V := by
      have hdisj2 : Disjoint (noniso G') ({u, v} : Finset V) := by
        rw [Finset.disjoint_left]; intro w hwG' hw2
        simp only [noniso, Finset.mem_filter, Finset.mem_univ, true_and] at hwG'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw2
        rcases hw2 with heq | heq
        · rw [heq] at hwG'; omega
        · rw [heq] at hwG'; omega
      have := Finset.card_le_univ (noniso G' ∪ ({u, v} : Finset V))
      rw [Finset.card_union_of_disjoint hdisj2, Finset.card_pair huv] at this
      simpa using this
    by_cases hx_pos : 0 < deg G' x
    · have hG'_lt : (noniso G').card < Fintype.card V := by omega
      obtain ⟨Ps, hPslen, hPs⟩ := obs1_subgraph_decomp ihN (is2Deg_mono (sdiff_le : G' ≤ G) h2deg) htri hG'_lt
      change Ps.length ≤ (noniso G').card / 2 at hPslen
      have hGdec := subclaim1_c4_plus_path huy huv hux hyv hyx hvx
        h_uy h_yv h_vx h_xu hPs hu0 hv0 hx_pos
      exact hasDecomp_mono_k (by omega) hGdec
    · by_cases hy_pos : 0 < deg G' y
      · have hc4_sym : c4Graph G u x v y = C := by
          ext p q; simp only [C, c4Graph]
          have e1 : s(u, x) = s(x, u) := Sym2.eq_swap
          have e2 : s(x, v) = s(v, x) := Sym2.eq_swap
          have e3 : s(v, y) = s(y, v) := Sym2.eq_swap
          have e4 : s(y, u) = s(u, y) := Sym2.eq_swap
          rw [e1, e2, e3, e4]; tauto
        have hG'_lt : (noniso G').card < Fintype.card V := by omega
        obtain ⟨Ps, hPslen, hPs⟩ := obs1_subgraph_decomp ihN (is2Deg_mono (sdiff_le : G' ≤ G) h2deg) htri hG'_lt
        change Ps.length ≤ (noniso G').card / 2 at hPslen
        change IsPathDecomp (G \ C) Ps at hPs
        change deg (G \ C) u = 0 at hu0
        change deg (G \ C) v = 0 at hv0
        change 0 < deg (G \ C) y at hy_pos
        rw [← hc4_sym] at hPs hu0 hv0 hy_pos
        have hGdec := subclaim1_c4_plus_path hux huv huy hvx.symm hyx.symm hyv.symm
          (adj_symm h_xu) (adj_symm h_vx) (adj_symm h_yv) (adj_symm h_uy) hPs hu0 hv0 hy_pos
        exact hasDecomp_mono_k (by omega) hGdec
      · have hx0 : deg G' x = 0 := by omega
        have hy0 : deg G' y = 0 := by omega
        have hcl : ∀ w ∈ ({u, y, v, x} : Finset V), ∀ z, G.Adj w z → z ∈ ({u, y, v, x} : Finset V) := by
          intro w hw z hwz
          by_contra hznot
          have hnotC : ¬ C.Adj w z := fun hC => by
            rcases hC.2 with h | h | h | h <;> rw [Sym2.eq_iff] at h
            · rcases h with ⟨_, heq⟩ | ⟨_, heq⟩ <;> exact hznot (by rw [heq]; simp)
            · rcases h with ⟨_, heq⟩ | ⟨_, heq⟩ <;> exact hznot (by rw [heq]; simp)
            · rcases h with ⟨_, heq⟩ | ⟨_, heq⟩ <;> exact hznot (by rw [heq]; simp)
            · rcases h with ⟨_, heq⟩ | ⟨_, heq⟩ <;> exact hznot (by rw [heq]; simp)
          have hG'wz : G'.Adj w z := ⟨hwz, hnotC⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl
          · exact deg_eq_zero_iff.mp hu0 z hG'wz
          · exact deg_eq_zero_iff.mp hy0 z hG'wz
          · exact deg_eq_zero_iff.mp hv0 z hG'wz
          · exact deg_eq_zero_iff.mp hx0 z hG'wz
        have huniv : ({u, y, v, x} : Finset V) = Finset.univ := by
          ext z; simp only [Finset.mem_univ, iff_true]
          obtain ⟨w⟩ := hconn u z
          have hwalk : ∀ {p q : V} (wx : G.Walk p q),
              p ∈ ({u, y, v, x} : Finset V) → q ∈ ({u, y, v, x} : Finset V) := by
            intro p q wx; induction wx with
            | nil => exact id
            | cons hadj _ ih => intro hp; exact ih (hcl _ hp _ hadj)
          exact hwalk w (by simp)
        have hG_eq_C : G = C := by
          ext p q
          constructor
          · intro hpq
            by_contra hnotC
            have hG'pq : G'.Adj p q := ⟨hpq, hnotC⟩
            have hp : p ∈ ({u, y, v, x} : Finset V) := huniv ▸ Finset.mem_univ p
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl | rfl | rfl
            · exact deg_eq_zero_iff.mp hu0 q hG'pq
            · exact deg_eq_zero_iff.mp hy0 q hG'pq
            · exact deg_eq_zero_iff.mp hv0 q hG'pq
            · exact deg_eq_zero_iff.mp hx0 q hG'pq
          · exact fun h => h.1
        have hD : HasDecomp C 2 := c4_decomp_two huy huv hux hyv hyx hvx h_uy h_yv h_vx h_xu
        rw [← hG_eq_C] at hD
        exact hasDecomp_mono_k (by omega) hD

/-- **Claim 1 (Anto & Basavaraju 2023):** Any minimum counterexample `G` (`|V| > 3`, connected,
2-degenerate, `IHAt |V|`, `¬ HasDecomp G (|V| / 2)`) has AT MOST ONE vertex of degree `≤ 2`! -/
private lemma claim1_unique_deg_le2 {V : Type} [Fintype V] {G : SimpleGraph V}
    (hcard_gt : 3 < Fintype.card V) (hconn : G.Connected) (h2deg : Is2Deg G)
    (ihN : IHAt (Fintype.card V)) (hnot : ¬ HasDecomp G (Fintype.card V / 2)) :
    ∀ u v : V, deg G u ≤ 2 → deg G v ≤ 2 → u = v := by
  have hnoTriG : ¬ HasTriComp G := by
    rintro ⟨a, b, c, hT⟩
    have := (tri_decomp_two hconn hT).2
    omega
  intro u₀ v₀ hu₀ hv₀
  by_contra hne0
  -- Minimize length over ALL pairs `(u, v)` with `u ≠ v`, `deg G u ≤ 2`, `deg G v ≤ 2`,
  -- and all `AdjChain G P'` from `u` to `v`!
  have hex : ∃ len : ℕ, ∃ u v : V, ∃ P' : List V,
      u ≠ v ∧ deg G u ≤ 2 ∧ deg G v ≤ 2 ∧
      P'.length = len ∧ AdjChain G P' ∧ P'.head? = some u ∧ P'.getLast? = some v := by
    obtain ⟨w⟩ := hconn u₀ v₀
    have h1 := adjChain_of_walk w
    exact ⟨w.support.length, u₀, v₀, w.support, hne0, hu₀, hv₀, rfl, h1.1, h1.2.1, h1.2.2⟩
  let len₀ := Nat.find hex
  obtain ⟨u, v, P', huv, hdu, hdv, hPlen, hPac, hPhead, hPlast⟩ := Nat.find_spec hex
  have hPmin : ∀ a b : V, ∀ Q : List V,
      a ≠ b → deg G a ≤ 2 → deg G b ≤ 2 →
      AdjChain G Q → Q.head? = some a → Q.getLast? = some b → P'.length ≤ Q.length := by
    intro a b Q hab hda hdb hQac hQh hQl
    rw [hPlen]
    exact Nat.find_min' hex ⟨a, b, Q, hab, hda, hdb, rfl, hQac, hQh, hQl⟩
  -- `P'` is a shortest `u`-`v` path in `Set.univ`, hence `Nodup`!
  have hPne : P' ≠ [] := by intro h; rw [h] at hPhead; simp at hPhead
  have hPnd : P'.Nodup := by
    by_contra hnot_nd
    have hdup : ∃ A x B C, P' = A ++ x :: B ++ x :: C := by
      clear hPmin hPac hPhead hPlast hPne hPlen
      induction P' with
      | nil => exact absurd List.nodup_nil hnot_nd
      | cons a t ih =>
        rw [List.nodup_cons] at hnot_nd
        by_cases ha : a ∈ t
        · obtain ⟨B, C, rfl⟩ := List.append_of_mem ha
          exact ⟨[], a, B, C, rfl⟩
        · obtain ⟨A, x, B, C, rfl⟩ := ih (fun h => hnot_nd ⟨ha, h⟩)
          exact ⟨a :: A, x, B, C, rfl⟩
    obtain ⟨A, x, B, C, hPeq⟩ := hdup
    let Q := A ++ x :: C
    have hQac : AdjChain G Q := by
      have hPeq1 : P' = A ++ x :: (B ++ x :: C) := by simpa using hPeq
      have h1 := (adjChain_append_cons A x (B ++ x :: C)).mp (hPeq1 ▸ hPac)
      have h2 := (adjChain_append_cons (A ++ x :: B) x C).mp (by simpa [hPeq] using hPac)
      exact (adjChain_append_cons A x C).mpr ⟨h1.1, h2.2⟩
    have hQh : Q.head? = some u := by
      cases A with | nil => simpa [Q, hPeq] using hPhead | cons _ _ => simpa [Q, hPeq] using hPhead
    have hQl : Q.getLast? = some v := by
      cases C with
      | nil =>
        have : P' = (A ++ x :: B) ++ [x] := by simp [hPeq]
        rw [this, List.getLast?_concat] at hPlast
        simpa [Q] using hPlast
      | cons c C' =>
        have h1 : (A ++ x :: B ++ x :: c :: C').getLast? = (c :: C').getLast? := by
          have : A ++ x :: B ++ x :: c :: C' = (A ++ x :: B ++ [x]) ++ (c :: C') := by simp
          rw [this, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil c C')]
        have h2 : (A ++ x :: c :: C').getLast? = (c :: C').getLast? := by
          have : A ++ x :: c :: C' = (A ++ [x]) ++ (c :: C') := by simp
          rw [this, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil c C')]
        rw [hPeq, h1] at hPlast
        simpa [Q, h2] using hPlast
    have hle := hPmin u v Q huv hdu hdv hQac hQh hQl
    have hlt : Q.length < P'.length := by rw [hPeq]; simp [Q]
    omega
  have hPpath : IsPathList G P' := ⟨hPne, hPnd, hPac⟩
  -- Since `u ≠ v`, `P'.length ≥ 2`, so `P' = u :: u1 :: ...` and `P' = ... ++ [v1, v]`
  obtain ⟨u1, t_u, hPu_eq⟩ : ∃ u1 t_u, P' = u :: u1 :: t_u := by
    cases P' with
    | nil => simp at hPhead
    | cons a rest =>
      simp only [List.head?_cons, Option.some.injEq] at hPhead; subst hPhead
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hPlast
        exact absurd hPlast huv
      | cons b t => exact ⟨b, t, rfl⟩
  obtain ⟨t_v, v1, hPv_eq⟩ : ∃ t_v v1, P' = t_v ++ [v1, v] := by
    obtain ⟨A, z, hAz⟩ := exists_snoc hPne
    have hzv : z = v := by rw [hAz, List.getLast?_concat] at hPlast; exact Option.some.inj hPlast
    subst hzv
    have hA_ne : A ≠ [] := by
      intro hnil; subst hnil
      rw [hAz] at hPhead
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hPhead
      exact huv hPhead.symm
    obtain ⟨t_v, v1, rfl⟩ := exists_snoc hA_ne
    exact ⟨t_v, v1, by simpa using hAz⟩
  have hPmin_uv : ∀ Q : List V, AdjChain G Q → Q.head? = some u → Q.getLast? = some v →
      (∀ w ∈ Q, w ∈ (Set.univ : Set V)) → P'.length ≤ Q.length :=
    fun Q hQac hQh hQl _ => hPmin u v Q huv hdu hdv hQac hQh hQl
  have hPmin_vu : ∀ Q : List V, AdjChain G Q → Q.head? = some v → Q.getLast? = some u →
      (∀ w ∈ Q, w ∈ (Set.univ : Set V)) → P'.reverse.length ≤ Q.length := by
    intro Q hQac hQh hQl _
    rw [List.length_reverse]
    exact hPmin v u Q huv.symm hdv hdu hQac hQh hQl
  -- Any neighbor `w` of `u` with `w ≠ u1` is NOT in `P'`!
  have hu_other_not_in : ∀ w, G.Adj u w → w ≠ u1 → w ∉ P' := by
    intro w huw hwu1 hwP
    obtain ⟨t', ht'⟩ := shortest_path_head_nb hPpath hPhead hPlast (fun _ _ => Set.mem_univ _) hPmin_uv huw hwP
    rw [hPu_eq] at ht'
    exact hwu1 (List.cons.inj (List.cons.inj ht').2).1.symm
  -- Any neighbor `w` of `v` with `w ≠ v1` is NOT in `P'`!
  have hv_other_not_in : ∀ w, G.Adj v w → w ≠ v1 → w ∉ P' := by
    intro w hvw hwv1 hwP
    have hrev_path := isPathList_reverse hPpath
    have hrev_head : P'.reverse.head? = some v := by rw [List.head?_reverse]; exact hPlast
    have hrev_last : P'.reverse.getLast? = some u := by rw [List.getLast?_reverse]; exact hPhead
    have hwPrev : w ∈ P'.reverse := List.mem_reverse.mpr hwP
    obtain ⟨t', ht'⟩ := shortest_path_head_nb hrev_path hrev_head hrev_last
      (fun _ _ => Set.mem_univ _) hPmin_vu hvw hwPrev
    have hrev_eq : P'.reverse = v :: v1 :: t_v.reverse := by rw [hPv_eq]; simp
    rw [hrev_eq] at ht'
    exact hwv1 (List.cons.inj (List.cons.inj ht').2).1.symm
  -- Note `deg G u ≥ 1` and `deg G v ≥ 1` (since `G.Adj u u1` and `G.Adj v1 v`)
  have h_uu1 : G.Adj u u1 := (hPu_eq ▸ hPac).1
  have h_v1v : G.Adj v1 v := by
    have h1 := hPv_eq ▸ hPac
    have h2 : t_v ++ [v1, v] = t_v ++ v1 :: [v] := rfl
    rw [h2, adjChain_append_cons] at h1
    exact h1.2.1
  have hdu_pos : 1 ≤ deg G u := Finset.card_pos.mpr ⟨u1, mem_nbhd.mpr h_uu1⟩
  have hdv_pos : 1 ≤ deg G v := Finset.card_pos.mpr ⟨v1, mem_nbhd.mpr (adj_symm h_v1v)⟩
  -- Helper: if `deg G w = 2` and `G.Adj w a`, there is a unique other neighbor `w'` with `w' ≠ a`
  have deg2_other : ∀ w a : V, deg G w = 2 → G.Adj w a →
      ∃ w', G.Adj w w' ∧ w' ≠ a ∧ ∀ z, G.Adj w z → z = a ∨ z = w' := by
    intro w a hdw hwa
    have ha_mem : a ∈ nbhd G w := mem_nbhd.mpr hwa
    have hcard_er : ((nbhd G w).erase a).card = 1 := by
      rw [Finset.card_erase_of_mem ha_mem]; unfold deg at hdw; omega
    obtain ⟨w', hw'eq⟩ := Finset.card_eq_one.mp hcard_er
    have hw'_in : w' ∈ (nbhd G w).erase a := by rw [hw'eq]; simp
    rw [Finset.mem_erase, mem_nbhd] at hw'_in
    refine ⟨w', hw'_in.2, hw'_in.1, ?_⟩
    intro z hwz
    by_cases hza : z = a
    · exact Or.inl hza
    · right
      have hz_in : z ∈ (nbhd G w).erase a := Finset.mem_erase.mpr ⟨hza, mem_nbhd.mpr hwz⟩
      rw [hw'eq, Finset.mem_singleton] at hz_in
      exact hz_in
  -- Case split on `(deg G u, deg G v) ∈ {1, 2} × {1, 2}`
  have hdu_cases : deg G u = 1 ∨ deg G u = 2 := by omega
  have hdv_cases : deg G v = 1 ∨ deg G v = 2 := by omega
  rcases hdu_cases with hdu1 | hdu2 <;> rcases hdv_cases with hdv1 | hdv2
  · -- Both degree 1: `P'` itself isolates `u` and `v`!
    have hu0 : deg (G \ listGraph G P') u = 0 := by
      have h1 := deg_sdiff (listGraph_le (G := G) P') u
      have h2 : deg (listGraph G P') u = 1 := by rw [hPu_eq]; exact deg_listGraph_head (hPu_eq ▸ hPpath)
      omega
    have hv0 : deg (G \ listGraph G P') v = 0 := by
      have h1 := deg_sdiff (listGraph_le (G := G) P') v
      have h2 : deg (listGraph G P') v = 1 := by rw [hPv_eq]; exact deg_listGraph_last (hPv_eq ▸ hPpath)
      omega
    exact hnot (decomp_of_isolating_path ihN h2deg hnoTriG hPpath huv hu0 hv0)
  · -- `deg u = 1`, `deg v = 2`: extend `P'` by `v'`!
    obtain ⟨v', hvv', hv'ne, _⟩ := deg2_other v v1 hdv2 (adj_symm h_v1v)
    have hv'_not : v' ∉ P' := hv_other_not_in v' hvv' hv'ne
    let P := P' ++ [v']
    have hP : IsPathList G P := by
      refine ⟨by simp [P], ?_, ?_⟩
      · rw [List.nodup_append]
        exact ⟨hPnd, List.nodup_singleton v', fun a ha b hb heq => by
          simp only [List.mem_singleton] at hb; subst hb; exact hv'_not (heq ▸ ha)⟩
      · have hPeq : P = (t_v ++ [v1]) ++ v :: [v'] := by simp [P, hPv_eq]
        rw [hPeq, adjChain_append_cons]
        exact ⟨by simpa [hPv_eq] using hPac, hvv', trivial⟩
    have hu0 : deg (G \ listGraph G P) u = 0 := by
      have h1 := deg_sdiff (listGraph_le (G := G) P) u
      have hP_head : P = u :: u1 :: (t_u ++ [v']) := by simp [P, hPu_eq]
      have h2 : deg (listGraph G P) u = 1 := by rw [hP_head]; exact deg_listGraph_head (hP_head ▸ hP)
      omega
    have hv0 : deg (G \ listGraph G P) v = 0 := by
      have h1 := deg_sdiff (listGraph_le (G := G) P) v
      have hP_int : P = t_v ++ [v1, v, v'] ++ [] := by simp [P, hPv_eq]
      have h2 : deg (listGraph G P) v = 2 := by rw [hP_int]; exact deg_listGraph_internal (hP_int ▸ hP)
      omega
    exact hnot (decomp_of_isolating_path ihN h2deg hnoTriG hP huv hu0 hv0)
  · -- `deg u = 2`, `deg v = 1`: extend `P'` by `u'`!
    obtain ⟨u', huu', hu'ne, _⟩ := deg2_other u u1 hdu2 h_uu1
    have hu'_not : u' ∉ P' := hu_other_not_in u' huu' hu'ne
    let P := u' :: P'
    have hP : IsPathList G P := by
      refine ⟨by simp [P], List.nodup_cons.mpr ⟨hu'_not, hPnd⟩, ?_⟩
      dsimp only [P]; rw [hPu_eq]; exact ⟨adj_symm huu', hPu_eq ▸ hPac⟩
    have hu0 : deg (G \ listGraph G P) u = 0 := by
      have h1 := deg_sdiff (listGraph_le (G := G) P) u
      have hP_int : P = [] ++ [u', u, u1] ++ t_u := by simp [P, hPu_eq]
      have h2 : deg (listGraph G P) u = 2 := by rw [hP_int]; exact deg_listGraph_internal (hP_int ▸ hP)
      omega
    have hv0 : deg (G \ listGraph G P) v = 0 := by
      have h1 := deg_sdiff (listGraph_le (G := G) P) v
      have hP_last : P = (u' :: t_v) ++ [v1, v] := by simp [P, hPv_eq]
      have h2 : deg (listGraph G P) v = 1 := by rw [hP_last]; exact deg_listGraph_last (hP_last ▸ hP)
      omega
    exact hnot (decomp_of_isolating_path ihN h2deg hnoTriG hP huv hu0 hv0)
  · -- BOTH `deg G u = 2` and `deg G v = 2`!
    obtain ⟨u', huu', hu'ne, hu_nb⟩ := deg2_other u u1 hdu2 h_uu1
    obtain ⟨v', hvv', hv'ne, hv_nb⟩ := deg2_other v v1 hdv2 (adj_symm h_v1v)
    have hu'_not : u' ∉ P' := hu_other_not_in u' huu' hu'ne
    have hv'_not : v' ∉ P' := hv_other_not_in v' hvv' hv'ne
    by_cases hsame : u' = v'
    · set x := u'
      have hxv : G.Adj v x := hsame ▸ hvv'
      have hlen_le3 : P'.length ≤ 3 := by
        have h3 : AdjChain G [u, x, v] := ⟨huu', adj_symm hxv, trivial⟩
        exact hPmin u v [u, x, v] huv hdu hdv h3 rfl rfl
      have hlen_ge2 : 2 ≤ P'.length := by rw [hPu_eq]; simp
      have hxu : x ≠ u := (adj_ne huu').symm
      have hx_ne_v : x ≠ v := (adj_ne hxv).symm
      have hlen_or : P'.length = 2 ∨ P'.length = 3 := by omega
      rcases hlen_or with hlen2 | hlen3
      · have hP'_eq : P' = [u, v] := by
          rw [hPu_eq] at hlen2 hPlast ⊢
          cases t_u with
          | nil =>
            simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hPlast
            rw [hPlast]
          | cons _ _ => simp at hlen2
        have hu1_eq : u1 = v := by
          have := hPu_eq.symm.trans hP'_eq
          exact (List.cons.inj (List.cons.inj this).2).1
        have h_uv : G.Adj u v := hu1_eq ▸ h_uu1
        have hC_sub : IsTriSub G u v x := ⟨huv, hx_ne_v.symm, hxu.symm, h_uv, hxv, adj_symm huu'⟩
        have hu0 : deg (G \ triGraph G u v x) u = 0 := by
          rw [deg_eq_zero_iff]; intro w hw
          rcases hu_nb w hw.1 with rfl | rfl
          · exact hw.2 ⟨hw.1, by simp, by rw [hu1_eq]; simp⟩
          · exact hw.2 ⟨hw.1, by simp, by simp [x]⟩
        have hv0 : deg (G \ triGraph G u v x) v = 0 := by
          have hv1_eq : v1 = u := by
            have := hPv_eq.symm.trans hP'_eq
            cases t_v with
            | nil => exact (List.cons.inj this).1
            | cons _ _ => have := congrArg List.length this; simp at this
          rw [deg_eq_zero_iff]; intro w hw
          rcases hv_nb w hw.1 with rfl | rfl
          · exact hw.2 ⟨hw.1, by simp, by rw [hv1_eq]; simp⟩
          · exact hw.2 ⟨hw.1, by simp, by rw [← hsame]; simp [x]⟩
        exact hnot (claim1_c3_case h2deg hnoTriG ihN hC_sub hu0 hv0)
      · set y := u1
        have hP'_eq : P' = [u, y, v] := by
          rw [hPu_eq] at hlen3 hPlast ⊢
          cases t_u with
          | nil => simp at hlen3
          | cons z t2 =>
            cases t2 with
            | nil =>
              simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hPlast
              rw [hPlast]
            | cons _ _ => simp at hlen3
        have hv1_eq : v1 = y := by
          have := hPv_eq.symm.trans hP'_eq
          cases t_v with
          | nil => have := congrArg List.length this; simp at this
          | cons a t2 =>
            cases t2 with
            | nil => exact (List.cons.inj (List.cons.inj this).2).1
            | cons _ _ => have := congrArg List.length this; simp at this
        have huy : u ≠ y := adj_ne h_uu1
        have hyv : y ≠ v := hv1_eq ▸ adj_ne h_v1v
        have hyx : y ≠ x := fun heq => hu'_not (by rw [hP'_eq, heq]; simp)
        have h_uy : G.Adj u y := h_uu1
        have h_yv : G.Adj y v := hv1_eq ▸ h_v1v
        have h_vx : G.Adj v x := hxv
        have h_xu : G.Adj x u := adj_symm huu'
        have hu0 : deg (G \ c4Graph G u y v x) u = 0 := by
          rw [deg_eq_zero_iff]; intro w hw
          rcases hu_nb w hw.1 with rfl | rfl
          · exact hw.2 ⟨hw.1, Or.inl rfl⟩
          · exact hw.2 ⟨hw.1, Or.inr (Or.inr (Or.inr Sym2.eq_swap))⟩
        have hv0 : deg (G \ c4Graph G u y v x) v = 0 := by
          rw [deg_eq_zero_iff]; intro w hw
          rcases hv_nb w hw.1 with rfl | rfl
          · exact hw.2 ⟨hw.1, Or.inr (Or.inl (by rw [hv1_eq]; exact Sym2.eq_swap))⟩
          · exact hw.2 ⟨hw.1, Or.inr (Or.inr (Or.inl (by rw [← hsame])))⟩
        have hno_adj_deg2 : ∀ p q : V, p ≠ q → deg G p ≤ 2 → deg G q ≤ 2 → ¬ G.Adj p q := by
          intro p q hpq hp2 hq2 hpq_adj
          have hle := hPmin p q [p, q] hpq hp2 hq2 ⟨hpq_adj, trivial⟩ rfl rfl
          simp at hle; omega
        exact hnot (claim1_c4_case hcard_gt hconn h2deg hnoTriG ihN hno_adj_deg2
          huy huv hxu.symm hyv hyx hx_ne_v.symm h_uy h_yv h_vx h_xu hu0 hv0)
    · let P := u' :: (P' ++ [v'])
      have hP : IsPathList G P := by
        refine ⟨by simp [P], ?_, ?_⟩
        · refine List.nodup_cons.mpr ⟨?_, ?_⟩
          · simp [hu'_not, hsame]
          · rw [List.nodup_append]
            exact ⟨hPnd, List.nodup_singleton v', fun a ha b hb heq => by
              simp only [List.mem_singleton] at hb; subst hb; exact hv'_not (heq ▸ ha)⟩
        · have h1 : AdjChain G (u' :: P') := by rw [hPu_eq]; exact ⟨adj_symm huu', hPu_eq ▸ hPac⟩
          have hP2 : P = (u' :: t_v ++ [v1]) ++ v :: [v'] := by simp [P, hPv_eq]
          rw [hP2, adjChain_append_cons]
          exact ⟨by simpa [hPv_eq] using h1, hvv', trivial⟩
      have hu0 : deg (G \ listGraph G P) u = 0 := by
        have h1 := deg_sdiff (listGraph_le (G := G) P) u
        have hP_int : P = [] ++ [u', u, u1] ++ (t_u ++ [v']) := by simp [P, hPu_eq]
        have h2 : deg (listGraph G P) u = 2 := by rw [hP_int]; exact deg_listGraph_internal (hP_int ▸ hP)
        omega
      have hv0 : deg (G \ listGraph G P) v = 0 := by
        have h1 := deg_sdiff (listGraph_le (G := G) P) v
        have hP_int : P = (u' :: t_v) ++ [v1, v, v'] ++ [] := by simp [P, hPv_eq]
        have h2 : deg (listGraph G P) v = 2 := by rw [hP_int]; exact deg_listGraph_internal (hP_int ▸ hP)
        omega
      exact hnot (decomp_of_isolating_path ihN h2deg hnoTriG hP huv hu0 hv0)

end Claim1

/-! ## Module 3: Master Extension Lemma, Claims 2, 3, 4, Final Cases 1, 2.1, 2.2, and Main Theorem -/

section Module3Helpers

/-- **Master Path-Removal + Deg-1 Extension Lemma:**
Given `Q` (a simple path in `G` starting at `y`), `G' = G \ listGraph G Q` with `¬ HasTriComp G'`,
a simple path `P` in `G'`, two distinct vertices `z₁ ≠ z₂` isolated in `G'' = G' \ listGraph G' P`,
`deg G'' y = 1`, and `∀ u ∈ Q.tail, ¬ G''.Reachable y u`:
then `HasDecomp G (Fintype.card V / 2)`! -/
private lemma decomp_via_path_and_extend {V : Type} [Fintype V] {G : SimpleGraph V}
    (ihN : IHAt (Fintype.card V)) (h2deg : Is2Deg G)
    {Q P : List V} {y z₁ z₂ : V}
    (hQ : IsPathList G Q) (hQhead : Q.head? = some y)
    (hG'_noTri : ¬ HasTriComp (G \ listGraph G Q))
    (hP : IsPathList (G \ listGraph G Q) P)
    (hzne : z₁ ≠ z₂)
    (hz₁0 : deg ((G \ listGraph G Q) \ listGraph (G \ listGraph G Q) P) z₁ = 0)
    (hz₂0 : deg ((G \ listGraph G Q) \ listGraph (G \ listGraph G Q) P) z₂ = 0)
    (hy1 : deg ((G \ listGraph G Q) \ listGraph (G \ listGraph G Q) P) y = 1)
    (hnoReach : ∀ u ∈ Q.tail,
      ¬ ((G \ listGraph G Q) \ listGraph (G \ listGraph G Q) P).Reachable y u) :
    HasDecomp G (Fintype.card V / 2) := by
  let K := listGraph G Q
  let G' := G \ K
  let G'' := G' \ listGraph G' P
  obtain ⟨Ts, H, hHle, hHinfM, hHsupM, hHnoTri, hMdec, _, _, _, hH_deg1, hcount⟩ :=
    remove_path_and_triangles hG'_noTri hP
  change H ≤ G'' at hHle
  let M := listGraph G' P ⊔ trisGraph G' Ts
  change H ⊓ M = ⊥ at hHinfM
  change H ⊔ M = G' at hHsupM
  change HasDecomp M (Ts.length + 1) at hMdec
  change (noniso H).card + 3 * Ts.length +
    (Finset.univ.filter (fun v => deg G'' v = 0)).card ≤ Fintype.card V at hcount
  have hHy1 : deg H y = 1 := hH_deg1 y hy1
  have hZge2 : 2 ≤ (Finset.univ.filter (fun v => deg G'' v = 0)).card := by
    have hsub : ({z₁, z₂} : Finset V) ⊆ Finset.univ.filter (fun v => deg G'' v = 0) := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hw with rfl | rfl <;> assumption
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hzne] at this
    exact this
  have hH_lt : (noniso H).card < Fintype.card V := by omega
  obtain ⟨Ps, hPslen, hPs⟩ :=
    obs1_subgraph_decomp ihN (is2Deg_mono (le_trans hHle (le_trans sdiff_le sdiff_le)) h2deg) hHnoTri hH_lt
  change Ps.length ≤ (noniso H).card / 2 at hPslen
  have hHleG : H ≤ G := le_trans hHle (le_trans sdiff_le sdiff_le)
  have hH_inf_K : H ⊓ K = ⊥ := by
    ext u v; simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false]
    rintro ⟨hHuv, hKuv⟩
    have hG'uv : G'.Adj u v := (sdiff_le : G'' ≤ G') (hHle hHuv)
    exact hG'uv.2 hKuv
  have hnoReachH : ∀ u ∈ Q.tail, ¬ H.Reachable y u := fun u hu hreach =>
    hnoReach u hu (hreach.mono hHle)
  obtain ⟨Ps', hPs'len, hPs'⟩ := extend_deg1_endpoint hHleG hPs hHy1 hQ hQhead hH_inf_K hnoReachH
  have hHQ_dec : HasDecomp (H ⊔ K) Ps.length := ⟨Ps', le_of_eq hPs'len, hPs'⟩
  have hM_le_G' : M ≤ G' := hHsupM ▸ le_sup_right
  have hK_inf_M : K ⊓ M = ⊥ := by
    ext u v; simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false]
    rintro ⟨hKuv, hMuv⟩
    exact (hM_le_G' hMuv).2 hKuv
  have hHQ_inf_M : (H ⊔ K) ⊓ M = ⊥ := by
    rw [inf_sup_right, hHinfM, hK_inf_M, sup_idem]
  have hHQ_sup_M : (H ⊔ K) ⊔ M = G := by
    rw [show (H ⊔ K) ⊔ M = (H ⊔ M) ⊔ K by ac_rfl, hHsupM, sdiff_sup_cancel (listGraph_le Q)]
  have hcomb := hasDecomp_sup hHQ_inf_M hHQ_dec hMdec
  rw [hHQ_sup_M] at hcomb
  exact hasDecomp_mono_k (by omega) hcomb

private lemma not_reachable_of_deg_zero {V : Type*} [Fintype V] {H : SimpleGraph V} {y u : V}
    (hne : y ≠ u) (hu0 : deg H u = 0) : ¬ H.Reachable y u := by
  rintro ⟨w⟩
  cases w.reverse with
  | nil => exact hne rfl
  | cons hadj _ => exact deg_eq_zero_iff.mp hu0 _ hadj

private lemma not_reachable_of_closed {V : Type*} {H : SimpleGraph V} {S : Finset V} {y u : V}
    (hcl : ∀ a ∈ S, ∀ b, H.Adj a b → b ∈ S) (hy : y ∈ S) (hu : u ∉ S) :
    ¬ H.Reachable y u := by
  rintro ⟨w⟩
  have hwalk : ∀ {a b : V} (wx : H.Walk a b), a ∈ S → b ∈ S := by
    intro a b wx; induction wx with
    | nil => exact id
    | cons hadj _ ih => intro ha; exact ih (hcl _ ha _ hadj)
  exact hu (hwalk w hy)

/-- Neighborhood enumeration for degree-2 vertex with known neighbor `a`. -/
private lemma deg2_nbhd_eq {V : Type*} [Fintype V] {G : SimpleGraph V} {u a : V}
    (hdu : deg G u = 2) (hua : G.Adj u a) :
    ∃ b : V, b ≠ a ∧ G.Adj u b ∧ nbhd G u = {a, b} := by
  have ha_mem : a ∈ nbhd G u := mem_nbhd.mpr hua
  have hcard : ((nbhd G u).erase a).card = 1 := by
    rw [Finset.card_erase_of_mem ha_mem]; unfold deg at hdu; omega
  obtain ⟨b, hbeq⟩ := Finset.card_eq_one.mp hcard
  have hb_in : b ∈ (nbhd G u).erase a := by rw [hbeq]; simp
  rw [Finset.mem_erase, mem_nbhd] at hb_in
  refine ⟨b, hb_in.1, hb_in.2, ?_⟩
  ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hz
    by_cases hza : z = a
    · exact Or.inl hza
    · right
      have : z ∈ (nbhd G u).erase a := Finset.mem_erase.mpr ⟨hza, hz⟩
      rwa [hbeq, Finset.mem_singleton] at this
  · rintro (rfl | rfl); exact ha_mem; exact mem_nbhd.mpr hb_in.2

/-- Neighborhood enumeration for degree-3 vertex with known neighbor `a`. -/
private lemma deg3_nbhd_eq {V : Type*} [Fintype V] {G : SimpleGraph V} {u a : V}
    (hdu : deg G u = 3) (hua : G.Adj u a) :
    ∃ b c : V, b ≠ c ∧ b ≠ a ∧ c ≠ a ∧ G.Adj u b ∧ G.Adj u c ∧ nbhd G u = {a, b, c} := by
  have ha_mem : a ∈ nbhd G u := mem_nbhd.mpr hua
  have hcard : ((nbhd G u).erase a).card = 2 := by
    rw [Finset.card_erase_of_mem ha_mem]; unfold deg at hdu; omega
  obtain ⟨b, c, hbc, hbceq⟩ := Finset.card_eq_two.mp hcard
  have hb_in : b ∈ (nbhd G u).erase a := by rw [hbceq]; simp
  have hc_in : c ∈ (nbhd G u).erase a := by rw [hbceq]; simp
  rw [Finset.mem_erase, mem_nbhd] at hb_in hc_in
  refine ⟨b, c, hbc, hb_in.1, hc_in.1, hb_in.2, hc_in.2, ?_⟩
  ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hz
    by_cases hza : z = a
    · exact Or.inl hza
    · right
      have : z ∈ (nbhd G u).erase a := Finset.mem_erase.mpr ⟨hza, hz⟩
      rw [hbceq, Finset.mem_insert, Finset.mem_singleton] at this
      exact this
  · rintro (rfl | rfl | rfl)
    · exact ha_mem
    · exact mem_nbhd.mpr hb_in.2
    · exact mem_nbhd.mpr hc_in.2

/-- No triangle component after removing a 1-edge path `[a, b]` when `∀ u ≠ v, 3 ≤ deg G u`. -/
private lemma no_triComp_of_Q2 {V : Type*} [Fintype V] {G : SimpleGraph V} {v a b : V}
    (huniq : ∀ u, u ≠ v → 3 ≤ deg G u) (hab : G.Adj a b) :
    ¬ HasTriComp (G \ listGraph G [a, b]) := by
  rintro ⟨p, q, r, hT⟩
  obtain ⟨⟨h1, h2, h3⟩, hdeg⟩ := triComp_sdiff_criterion huniq hT
  have hK_mem : ∀ u, (∃ w, (listGraph G [a, b]).Adj u w) → u = a ∨ u = b := by
    rintro u ⟨w, _, hw⟩
    simp only [listEdges, List.mem_singleton, Sym2.eq_iff] at hw
    rcases hw with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact Or.inl rfl; exact Or.inr rfl
  have hK_ab : (listGraph G [a, b]).Adj a b := ⟨hab, by simp [listEdges]⟩
  have hsub : ∀ u ∈ ({p, q, r} : Finset V), u ≠ v → u = a ∨ u = b := fun u hu huv =>
    hK_mem u (hdeg u hu huv)
  have hpqr_ind : ∀ x ∈ ({p, q, r} : Finset V), ∀ y ∈ ({p, q, r} : Finset V),
      ¬ (listGraph G [a, b]).Adj x y := by
    intro x hx y hy hxy
    have hne : x ≠ y := adj_ne hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact hne rfl
    · exact h1 hxy
    · exact h3 (adj_symm hxy)
    · exact h1 (adj_symm hxy)
    · exact hne rfl
    · exact h2 hxy
    · exact h3 hxy
    · exact h2 (adj_symm hxy)
    · exact hne rfl
  rcases hT.1 with ⟨hpq, hqr, hpr, _⟩
  by_cases hpv : p = v
  · have hq := hsub q (by simp) (hpv ▸ hpq.symm)
    have hr := hsub r (by simp) (hpv ▸ hpr.symm)
    rcases hq with hq1 | hq1 <;> rcases hr with hr1 | hr1
    · exact hqr (hq1.trans hr1.symm)
    · exact hpqr_ind a (hq1 ▸ by simp) b (hr1 ▸ by simp) hK_ab
    · exact hpqr_ind b (hq1 ▸ by simp) a (hr1 ▸ by simp) (adj_symm hK_ab)
    · exact hqr (hq1.trans hr1.symm)
  · by_cases hqv : q = v
    · have hp := hsub p (by simp) hpv
      have hr := hsub r (by simp) (hqv ▸ hqr.symm)
      rcases hp with hp1 | hp1 <;> rcases hr with hr1 | hr1
      · exact hpr (hp1.trans hr1.symm)
      · exact hpqr_ind a (hp1 ▸ by simp) b (hr1 ▸ by simp) hK_ab
      · exact hpqr_ind b (hp1 ▸ by simp) a (hr1 ▸ by simp) (adj_symm hK_ab)
      · exact hpr (hp1.trans hr1.symm)
    · have hp := hsub p (by simp) hpv
      have hq := hsub q (by simp) hqv
      rcases hp with hp1 | hp1 <;> rcases hq with hq1 | hq1
      · exact hpq (hp1.trans hq1.symm)
      · exact hpqr_ind a (hp1 ▸ by simp) b (hq1 ▸ by simp) hK_ab
      · exact hpqr_ind b (hp1 ▸ by simp) a (hq1 ▸ by simp) (adj_symm hK_ab)
      · exact hpq (hp1.trans hq1.symm)

/-- No triangle component after removing a 2-edge path `[a, b, c]` containing `v`
when `∀ u ≠ v, 3 ≤ deg G u`. -/
private lemma no_triComp_of_Q3 {V : Type*} [Fintype V] {G : SimpleGraph V} {v a b c : V}
    (huniq : ∀ u, u ≠ v → 3 ≤ deg G u)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hv : v = a ∨ v = b ∨ v = c) :
    ¬ HasTriComp (G \ listGraph G [a, b, c]) := by
  rintro ⟨p, q, r, hT⟩
  obtain ⟨⟨h1, h2, h3⟩, hdeg⟩ := triComp_sdiff_criterion huniq hT
  have hK_ab : (listGraph G [a, b, c]).Adj a b := ⟨hab, by simp [listEdges]⟩
  have hK_bc : (listGraph G [a, b, c]).Adj b c := ⟨hbc, by simp [listEdges]⟩
  have hK_mem : ∀ u, (∃ w, (listGraph G [a, b, c]).Adj u w) → u = a ∨ u = b ∨ u = c := by
    rintro u ⟨w, _, hw⟩
    simp only [listEdges, List.mem_cons, List.not_mem_nil, or_false, Sym2.eq_iff] at hw
    rcases hw with (⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> tauto
  have hsub : ∀ u ∈ ({p, q, r} : Finset V), u = a ∨ u = b ∨ u = c := by
    intro u hu
    by_cases huv : u = v
    · exact huv ▸ hv
    · exact hK_mem u (hdeg u hu huv)
  have hcard_le : ({p, q, r} : Finset V) ⊆ ({a, b, c} : Finset V) := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hsub u hu
  have hpqr_card : ({p, q, r} : Finset V).card = 3 := by
    rcases hT.1 with ⟨hpq, hqr, hpr, _⟩
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hqr]
    · simp [hpq, hpr]
  have habc_card : ({a, b, c} : Finset V).card ≤ 3 :=
    le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
  have hEq : ({p, q, r} : Finset V) = ({a, b, c} : Finset V) :=
    Finset.eq_of_subset_of_card_le hcard_le (by omega)
  have ha_in : a ∈ ({p, q, r} : Finset V) := by rw [hEq]; simp
  have hb_in : b ∈ ({p, q, r} : Finset V) := by rw [hEq]; simp
  have hne : a ≠ b := adj_ne hab
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in hb_in
  rcases ha_in with rfl | rfl | rfl <;> rcases hb_in with rfl | rfl | rfl
  · exact hne rfl
  · exact h1 hK_ab
  · exact h3 (adj_symm hK_ab)
  · exact h1 (adj_symm hK_ab)
  · exact hne rfl
  · exact h2 hK_ab
  · exact h3 hK_ab
  · exact h2 (adj_symm hK_ab)
  · exact hne rfl

/-- No triangle component after removing a 3-edge path `[a, w, x, v]` ending at `v`
when `∀ u ≠ v, 3 ≤ deg G u`. -/
private lemma no_triComp_of_Q4 {V : Type*} [Fintype V] {G : SimpleGraph V} {a w x v : V}
    (huniq : ∀ u, u ≠ v → 3 ≤ deg G u)
    (haw : G.Adj a w) (hwx : G.Adj w x) (hxv : G.Adj x v) :
    ¬ HasTriComp (G \ listGraph G [a, w, x, v]) := by
  rintro ⟨p, q, r, hT⟩
  obtain ⟨⟨h1, h2, h3⟩, hdeg⟩ := triComp_sdiff_criterion huniq hT
  have hK_aw : (listGraph G [a, w, x, v]).Adj a w := ⟨haw, by simp [listEdges]⟩
  have hK_xv : (listGraph G [a, w, x, v]).Adj x v := ⟨hxv, by simp [listEdges]⟩
  have hK_mem : ∀ u, (∃ z, (listGraph G [a, w, x, v]).Adj u z) → u = a ∨ u = w ∨ u = x ∨ u = v := by
    rintro u ⟨z, _, hz⟩
    simp only [listEdges, List.mem_cons, List.not_mem_nil, or_false, Sym2.eq_iff] at hz
    rcases hz with (⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> tauto
  have hsub : ∀ u ∈ ({p, q, r} : Finset V), u = a ∨ u = w ∨ u = x ∨ u = v := by
    intro u hu
    by_cases huv : u = v
    · exact Or.inr (Or.inr (Or.inr huv))
    · exact hK_mem u (hdeg u hu huv)
  have hind : ∀ u ∈ ({p, q, r} : Finset V), ∀ z ∈ ({p, q, r} : Finset V),
      ¬ (listGraph G [a, w, x, v]).Adj u z := by
    intro u hu z hz huz
    have hne : u ≠ z := adj_ne huz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hz
    rcases hu with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl
    · exact hne rfl
    · exact h1 huz
    · exact h3 (adj_symm huz)
    · exact h1 (adj_symm huz)
    · exact hne rfl
    · exact h2 huz
    · exact h3 huz
    · exact h2 (adj_symm huz)
    · exact hne rfl
  have hpqr_card : ({p, q, r} : Finset V).card = 3 := by
    rcases hT.1 with ⟨hpq, hqr, hpr, _⟩
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hqr]
    · simp [hpq, hpr]
  by_cases hvT : v ∈ ({p, q, r} : Finset V)
  · -- `v ∈ T`, so `x ∉ T` (`xv` in `K`), hence `T ⊆ {a, w, v}`, so `a, w ∈ T`, contradicting `aw` in `K`!
    have hx_not : x ∉ ({p, q, r} : Finset V) := fun hxT => hind x hxT v hvT hK_xv
    have hsub3 : ({p, q, r} : Finset V) ⊆ ({a, w, v} : Finset V) := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hsub u hu with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd hu hx_not
      · exact Or.inr (Or.inr rfl)
    have h3le : ({a, w, v} : Finset V).card ≤ 3 :=
      le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
    have hEq := Finset.eq_of_subset_of_card_le hsub3 (by omega)
    exact hind a (hEq ▸ by simp) w (hEq ▸ by simp) hK_aw
  · -- `v ∉ T`, so `T ⊆ {a, w, x}`, so `a, w ∈ T`, contradicting `aw` in `K`!
    have hsub3 : ({p, q, r} : Finset V) ⊆ ({a, w, x} : Finset V) := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hsub u hu with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd hu hvT
    have h3le : ({a, w, x} : Finset V).card ≤ 3 :=
      le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
    have hEq := Finset.eq_of_subset_of_card_le hsub3 (by omega)
    exact hind a (hEq ▸ by simp) w (hEq ▸ by simp) hK_aw

/-- Helper: if `S ⊆ Finset.univ` has at most ONE vertex `s₀` with an edge in `G` leaving `S`,
and `v ∉ S` (so every vertex in `S` has `deg G ≥ 3`), then `restrictGraph G S` has NO triangle
component! -/
private lemma no_triComp_restrict_one_exit {V : Type*} [Fintype V] {G : SimpleGraph V}
    {v s₀ : V} {S : Finset V}
    (huniq : ∀ u, u ≠ v → 3 ≤ deg G u)
    (hv_not : v ∉ S)
    (hexit : ∀ u ∈ S, u ≠ s₀ → ∀ z, G.Adj u z → z ∈ S) :
    ¬ HasTriComp (restrictGraph G S) := by
  rintro ⟨a, b, c, hT⟩
  rcases hT.1 with ⟨hab, hbc, hac, _⟩
  have hsubS : ∀ u ∈ ({a, b, c} : Finset V), u ∈ S := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact hT.1.2.2.2.1.2.1
    · exact hT.1.2.2.2.2.1.2.1
    · exact hT.1.2.2.2.2.2.2.1
  -- At least one of `a, b` is `≠ s₀`!
  have hex_ne : ∃ u ∈ ({a, b, c} : Finset V), u ≠ s₀ := by
    by_cases ha : a = s₀
    · exact ⟨b, by simp, ha ▸ hab.symm⟩
    · exact ⟨a, by simp, ha⟩
  obtain ⟨u, huT, hus₀⟩ := hex_ne
  have huS : u ∈ S := hsubS u huT
  have huv : u ≠ v := fun h => hv_not (h ▸ huS)
  have hd3 : 3 ≤ deg G u := huniq u huv
  have hd2 : deg (restrictGraph G S) u = 2 := deg_eq_two_of_isTriComp hT huT
  have hnb_sub : nbhd G u ⊆ nbhd (restrictGraph G S) u := by
    intro z hz
    rw [mem_nbhd] at hz ⊢
    exact ⟨hz, huS, hexit u huS hus₀ z hz⟩
  have hle : deg G u ≤ deg (restrictGraph G S) u := Finset.card_le_card hnb_sub
  omega

/-- Helper: if `S` has `v ∉ S`, `w ∈ S` with `deg (restrictGraph G S) w ≤ 1`, and at most one
vertex `s₀ ∈ S \ {w}` has an edge in `G` leaving `S`, then `restrictGraph G S` has NO triangle
component! -/
private lemma no_triComp_restrict_deg1_and_one_exit {V : Type*} [Fintype V] {G : SimpleGraph V}
    {v w s₀ : V} {S : Finset V}
    (huniq : ∀ u, u ≠ v → 3 ≤ deg G u)
    (hv_not : v ∉ S)
    (hw_deg1 : deg (restrictGraph G S) w ≤ 1)
    (hexit : ∀ u ∈ S, u ≠ w → u ≠ s₀ → ∀ z, G.Adj u z → z ∈ S) :
    ¬ HasTriComp (restrictGraph G S) := by
  rintro ⟨a, b, c, hT⟩
  rcases hT.1 with ⟨hab, hbc, hac, _⟩
  have hw_not : w ∉ ({a, b, c} : Finset V) := fun hwT => by
    have := deg_eq_two_of_isTriComp hT hwT; omega
  have hsubS : ∀ u ∈ ({a, b, c} : Finset V), u ∈ S := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact hT.1.2.2.2.1.2.1
    · exact hT.1.2.2.2.2.1.2.1
    · exact hT.1.2.2.2.2.2.2.1
  have hex_ne : ∃ u ∈ ({a, b, c} : Finset V), u ≠ s₀ := by
    by_cases ha : a = s₀
    · exact ⟨b, by simp, ha ▸ hab.symm⟩
    · exact ⟨a, by simp, ha⟩
  obtain ⟨u, huT, hus₀⟩ := hex_ne
  have huS : u ∈ S := hsubS u huT
  have huw : u ≠ w := fun h => hw_not (h ▸ huT)
  have huv : u ≠ v := fun h => hv_not (h ▸ huS)
  have hd3 : 3 ≤ deg G u := huniq u huv
  have hd2 : deg (restrictGraph G S) u = 2 := deg_eq_two_of_isTriComp hT huT
  have hnb_sub : nbhd G u ⊆ nbhd (restrictGraph G S) u := by
    intro z hz
    rw [mem_nbhd] at hz ⊢
    exact ⟨hz, huS, hexit u huS huw hus₀ z hz⟩
  have hle : deg G u ≤ deg (restrictGraph G S) u := Finset.card_le_card hnb_sub
  omega

/-- Helper: given `Is2Deg G`, `huniq : ∀ u ≠ v, 3 ≤ deg G u`, and a nonempty `S ⊆ Finset.univ`
with `v ∉ S` such that EVERY edge leaving `S` goes to a single vertex `p ∉ S` (so every `u ∈ S`
has `N_G(u) ⊆ S ∪ {p}`), there exists `u ∈ S` adjacent to `p` with `deg G u = 3`! -/
private lemma exists_deg3_nb_in_set {V : Type*} [Fintype V] {G : SimpleGraph V}
    {v p : V} {S : Finset V}
    (h2deg : Is2Deg G) (huniq : ∀ u, u ≠ v → 3 ≤ deg G u)
    (hSne : S.Nonempty) (hv_not : v ∉ S) (hp_not : p ∉ S)
    (hbound : ∀ u ∈ S, ∀ z, G.Adj u z → z ∈ S ∨ z = p) :
    ∃ u ∈ S, G.Adj p u ∧ deg G u = 3 := by
  obtain ⟨u, huS, hcard⟩ := h2deg S hSne
  have huv : u ≠ v := fun h => hv_not (h ▸ huS)
  have hd3 : 3 ≤ deg G u := huniq u huv
  have hsub : nbhd G u ⊆ S.filter (G.Adj u) ∪ {p} := by
    intro z hz
    rw [mem_nbhd] at hz
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
    rcases hbound u huS z hz with hzS | rfl
    · exact Or.inl ⟨hzS, hz⟩
    · exact Or.inr rfl
  have hcard_le : deg G u ≤ (S.filter (G.Adj u)).card + 1 := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (S.filter (G.Adj u)) {p}
    simp only [Finset.card_singleton] at h2
    exact le_trans h1 h2
  have hdu3 : deg G u = 3 := by omega
  have hup : G.Adj u p := by
    by_contra hnop
    have hsub' : nbhd G u ⊆ S.filter (G.Adj u) := by
      intro z hz
      rw [mem_nbhd] at hz
      rcases hbound u huS z hz with hzS | rfl
      · exact Finset.mem_filter.mpr ⟨hzS, hz⟩
      · exact absurd hz hnop
    have := Finset.card_le_card hsub'
    unfold deg at hd3; omega
  exact ⟨u, huS, adj_symm hup, hdu3⟩

end Module3Helpers

/-! ### Claim 2: The unique vertex `v` of degree ≤ 2 cannot have degree 1 -/

section Claim2

/-- Case 2 of Claim 2 with `J.card` even (`I` and `J` are the two sides of `G - {v, x}`,
`w ∈ J`, `z ∈ I`, `deg G w = 3`, `J` connected component of `G - {v, x}`). -/
private lemma claim2_case2_even {V : Type} [Fintype V] {G : SimpleGraph V}
    (ihN : IHAt (Fintype.card V)) (h2deg : Is2Deg G)
    {v x w z : V} {I J : Finset V}
    (huniq : ∀ u, u ≠ v → 3 ≤ deg G u)
    (hvx : G.Adj v x) (hnbv : nbhd G v = {x})
    (hxw : G.Adj x w) (hxz : G.Adj x z) (hnbx : nbhd G x = {v, w, z})
    (hwz : w ≠ z) (hvw : v ≠ w) (hvz : v ≠ z)
    (hwJ : w ∈ J) (hzI : z ∈ I)
    (hv_notI : v ∉ I) (hx_notI : x ∉ I) (hv_notJ : v ∉ J) (hx_notJ : x ∉ J)
    (hdisjIJ : Disjoint I J)
    (hcov : ∀ u : V, u = v ∨ u = x ∨ u ∈ I ∨ u ∈ J)
    (hnoIJ : ∀ a ∈ I, ∀ b ∈ J, ¬ G.Adj a b)
    (hJeven : J.card % 2 = 0)
    (hdw3 : deg G w = 3) :
    HasDecomp G (Fintype.card V / 2) := by
  have hcard_tot : I.card + J.card + 2 = Fintype.card V := by
    have hvx_ne : v ≠ x := adj_ne hvx
    have hdisj1 : Disjoint ({v, x} : Finset V) (I ∪ J) := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu1
      simp only [Finset.mem_union] at hu2
      rcases hu1 with rfl | rfl <;> rcases hu2 with h | h
      · exact hv_notI h
      · exact hv_notJ h
      · exact hx_notI h
      · exact hx_notJ h
    have huniv : ({v, x} : Finset V) ∪ (I ∪ J) = Finset.univ := by
      ext u; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
      rcases hcov u with rfl | rfl | h | h <;> tauto
    have h1 := congrArg Finset.card huniv
    rw [Finset.card_union_of_disjoint hdisj1, Finset.card_pair hvx_ne,
        Finset.card_union_of_disjoint hdisjIJ, Finset.card_univ] at h1
    omega
  have hI_exit : ∀ u ∈ I, u ≠ z → ∀ q, G.Adj u q → q ∈ I := by
    intro u huI huz q huq
    rcases hcov q with hqv | hqx | hqI | hqJ
    · have : u ∈ nbhd G v := mem_nbhd.mpr (adj_symm (hqv ▸ huq))
      rw [hnbv, Finset.mem_singleton] at this; exact absurd (this ▸ huI) hx_notI
    · have : u ∈ nbhd G x := mem_nbhd.mpr (adj_symm (hqx ▸ huq))
      rw [hnbx] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h | h
      · exact absurd (h ▸ huI) hv_notI
      · exact absurd hwJ (Finset.disjoint_left.mp hdisjIJ (h ▸ huI))
      · exact absurd h huz
    · exact hqI
    · exact absurd huq (hnoIJ u huI q hqJ)
  have hJ_exit : ∀ u ∈ J, u ≠ w → ∀ q, G.Adj u q → q ∈ J := by
    intro u huJ huw q huq
    rcases hcov q with hqv | hqx | hqI | hqJ
    · have : u ∈ nbhd G v := mem_nbhd.mpr (adj_symm (hqv ▸ huq))
      rw [hnbv, Finset.mem_singleton] at this; exact absurd (this ▸ huJ) hx_notJ
    · have : u ∈ nbhd G x := mem_nbhd.mpr (adj_symm (hqx ▸ huq))
      rw [hnbx] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h | h
      · exact absurd (h ▸ huJ) hv_notJ
      · exact absurd h huw
      · exact absurd hzI (Finset.disjoint_right.mp hdisjIJ (h ▸ huJ))
    · exact absurd (adj_symm huq) (hnoIJ q hqI u huJ)
    · exact hqJ
  obtain ⟨a, b, hab, hax, hbx, hwa, hwb, hnbw⟩ := deg3_nbhd_eq hdw3 (adj_symm hxw)
  have haJ : a ∈ J := by
    rcases hcov a with hav | hax' | haI | haJ
    · have : w ∈ nbhd G v := mem_nbhd.mpr (adj_symm (hav ▸ hwa))
      rw [hnbv, Finset.mem_singleton] at this; exact absurd (this ▸ hwJ) hx_notJ
    · exact absurd hax' hax
    · exact absurd (adj_symm hwa) (hnoIJ a haI w hwJ)
    · exact haJ
  have hbJ : b ∈ J := by
    rcases hcov b with hbv | hbx' | hbI | hbJ
    · have : w ∈ nbhd G v := mem_nbhd.mpr (adj_symm (hbv ▸ hwb))
      rw [hnbv, Finset.mem_singleton] at this; exact absurd (this ▸ hwJ) hx_notJ
    · exact absurd hbx' hbx
    · exact absurd (adj_symm hwb) (hnoIJ b hbI w hwJ)
    · exact hbJ
  let Jw : Finset V := J.erase w
  have haJw : a ∈ Jw := Finset.mem_erase.mpr ⟨(adj_ne hwa).symm, haJ⟩
  have hbJw : b ∈ Jw := Finset.mem_erase.mpr ⟨(adj_ne hwb).symm, hbJ⟩
  by_cases hreach_ab : (G.induce (Jw : Set V)).Reachable ⟨a, haJw⟩ ⟨b, hbJw⟩
  · -- Subcase 2.2: `a` and `b` ARE reachable in `J \ {w}`!
    -- Apply `exists_deg3_nb_in_set` to `Jw` (every exit from `Jw` goes to `w`!)
    have hJw_bound : ∀ u ∈ Jw, ∀ q, G.Adj u q → q ∈ Jw ∨ q = w := by
      intro u huJw q huq
      rw [Finset.mem_erase] at huJw
      have hqJ := hJ_exit u huJw.2 huJw.1 q huq
      by_cases hqw : q = w
      · exact Or.inr hqw
      · exact Or.inl (Finset.mem_erase.mpr ⟨hqw, hqJ⟩)
    obtain ⟨u₀, hu₀Jw, hwu₀, hdu₀3⟩ :=
      exists_deg3_nb_in_set h2deg huniq ⟨a, haJw⟩
        (fun hv => hv_notJ (Finset.mem_of_mem_erase hv))
        (Finset.notMem_erase w J) hJw_bound
    have hu₀_or : u₀ = a ∨ u₀ = b := by
      have : u₀ ∈ nbhd G w := mem_nbhd.mpr hwu₀
      rw [hnbw] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl
      · exact absurd (Finset.mem_of_mem_erase hu₀Jw) hx_notJ
      · exact Or.inl rfl
      · exact Or.inr rfl
    -- WLOG let `(a₁, b₁)` be `(a, b)` or `(b, a)` so `deg G a₁ = 3`!
    obtain ⟨a₁, b₁, ha₁Jw, hb₁Jw, ha₁b₁, hwa₁, hwb₁, hda₁3, hreach1, hnbw1⟩ :
        ∃ (a₁ b₁ : V) (ha₁Jw : a₁ ∈ Jw) (hb₁Jw : b₁ ∈ Jw),
          a₁ ≠ b₁ ∧ G.Adj w a₁ ∧ G.Adj w b₁ ∧
          deg G a₁ = 3 ∧ (G.induce (Jw : Set V)).Reachable ⟨a₁, ha₁Jw⟩ ⟨b₁, hb₁Jw⟩ ∧
          nbhd G w = {x, a₁, b₁} := by
      rcases hu₀_or with hu₀a | hu₀b
      · exact ⟨a, b, haJw, hbJw, hab, hwa, hwb, hu₀a ▸ hdu₀3, hreach_ab, hnbw⟩
      · refine ⟨b, a, hbJw, haJw, hab.symm, hwb, hwa, hu₀b ▸ hdu₀3, hreach_ab.symm, ?_⟩
        rw [hnbw]; ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    -- Shortest `a₁`-`b₁` path `P'` in `Jw`!
    obtain ⟨P', hP'path, hP'head, hP'last, hP'sub, _⟩ :=
      exists_shortest_path_in ha₁Jw hb₁Jw hreach1
    -- `Q = [a₁, w, x, v]` (`G' = G \ listGraph G Q`) and `P = P' ++ [w]`!
    have ha₁_not_v : a₁ ≠ v := fun h => hv_notJ (h ▸ Finset.mem_of_mem_erase ha₁Jw)
    have ha₁_not_x : a₁ ≠ x := fun h => hx_notJ (h ▸ Finset.mem_of_mem_erase ha₁Jw)
    have ha₁_not_w : a₁ ≠ w := (Finset.mem_erase.mp ha₁Jw).1
    have hwx_ne : w ≠ x := (adj_ne hxw).symm
    have hxv_ne : x ≠ v := (adj_ne hvx).symm
    let Q : List V := [a₁, w, x, v]
    have hQ : IsPathList G Q :=
      ⟨by simp [Q], by simp [Q, ha₁_not_w, ha₁_not_x, ha₁_not_v, hwx_ne, hvw.symm, hxv_ne],
       ⟨adj_symm hwa₁, adj_symm hxw, adj_symm hvx, trivial⟩⟩
    have hG'_noTri : ¬ HasTriComp (G \ listGraph G Q) :=
      no_triComp_of_Q4 huniq (adj_symm hwa₁) (adj_symm hxw) (adj_symm hvx)
    have hw_not_P' : w ∉ P' := fun hw => (Finset.mem_erase.mp (hP'sub w hw)).1 rfl
    have hx_not_P' : x ∉ P' := fun hx => hx_notJ (Finset.mem_of_mem_erase (hP'sub x hx))
    have hv_not_P' : v ∉ P' := fun hv => hv_notJ (Finset.mem_of_mem_erase (hP'sub v hv))
    let P : List V := P' ++ [w]
    -- Split `P' = a₁ :: p₁ :: ...` and `P' = ... ++ [b₁]`
    obtain ⟨p₁, t_p, hP'_cons⟩ : ∃ p₁ t_p, P' = a₁ :: p₁ :: t_p := by
      cases P' with
      | nil => simp at hP'head
      | cons u rest =>
        simp only [List.head?_cons, Option.some.injEq] at hP'head; subst hP'head
        cases rest with
        | nil => simp at hP'last; exact absurd hP'last ha₁b₁
        | cons u2 t => exact ⟨u2, t, rfl⟩
    obtain ⟨A_p, hP'_snoc⟩ : ∃ A_p, P' = A_p ++ [b₁] := by
      obtain ⟨A, last, hAl⟩ := exists_snoc hP'path.1
      have : last = b₁ := by rw [hAl, List.getLast?_concat] at hP'last; exact Option.some.inj hP'last
      exact ⟨A, this ▸ hAl⟩
    have hP_G : IsPathList G P := by
      refine ⟨by simp [P], ?_, ?_⟩
      · rw [List.nodup_append]
        exact ⟨hP'path.2.1, List.nodup_singleton w, fun p hp q hq heq => by
          simp only [List.mem_singleton] at hq; subst hq; exact hw_not_P' (heq ▸ hp)⟩
      · have hPeq : P = A_p ++ b₁ :: [w] := by simp [P, hP'_snoc]
        rw [hPeq, adjChain_append_cons]
        exact ⟨hP'_snoc ▸ hP'path.2.2, adj_symm hwb₁, trivial⟩
    have hP_G' : IsPathList (G \ listGraph G Q) P := by
      refine ⟨hP_G.1, hP_G.2.1, ?_⟩
      have haux : ∀ M : List V, AdjChain G M → (∀ e ∈ listEdges M, e ∉ listEdges Q) →
          AdjChain (G \ listGraph G Q) M := by
        intro M hM hdisj
        induction M with
        | nil => trivial
        | cons u t ih =>
          cases t with
          | nil => trivial
          | cons u2 t' =>
            refine ⟨⟨hM.1, fun hQ' => hdisj s(u, u2) (by simp [listEdges]) hQ'.2⟩,
                    ih hM.2 (fun e he => hdisj e (by simp [listEdges, he]))⟩
      refine haux P hP_G.2.2 (fun e heP heQ => ?_)
      have hP_split : e ∈ listEdges P' ∨ e = s(b₁, w) := by
        have hPeq : P = A_p ++ b₁ :: [w] := by simp [P, hP'_snoc]
        rw [hPeq, listEdges_append_cons, List.mem_append, ← hP'_snoc] at heP
        simpa [listEdges] using heP
      simp only [Q, listEdges, List.mem_cons, List.not_mem_nil, or_false] at heQ
      rcases hP_split with heP' | rfl
      · rcases heQ with rfl | rfl | rfl
        · exact hw_not_P' (mem_of_mem_listEdges heP').2
        · exact hw_not_P' (mem_of_mem_listEdges heP').1
        · exact hx_not_P' (mem_of_mem_listEdges heP').1
      · rcases heQ with heq | heq | heq <;> rw [Sym2.eq_iff] at heq
        · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩; exact ha₁b₁.symm h1; exact (adj_ne hwb₁).symm h1
        · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact (adj_ne hwb₁).symm h1
          · exact hx_notJ (h1 ▸ Finset.mem_of_mem_erase hb₁Jw)
        · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hx_notJ (h1 ▸ Finset.mem_of_mem_erase hb₁Jw)
          · exact hv_notJ (h1 ▸ Finset.mem_of_mem_erase hb₁Jw)
    -- Compute degrees in `G'' = (G \ listGraph G Q) \ listGraph (G \ listGraph G Q) P`!
    let K := listGraph G Q
    let G' := G \ K
    let G'' := G' \ listGraph G' P
    have hK_le : K ≤ G := listGraph_le Q
    have hP_le : listGraph G' P ≤ G' := listGraph_le P
    have hK_deg_v : deg K v = 1 := by
      have hQlast : Q = [a₁, w] ++ [x, v] := rfl
      rw [show K = listGraph G ([a₁, w] ++ [x, v]) from rfl]
      exact deg_listGraph_last (hQlast ▸ hQ)
    have hK_deg_w : deg K w = 2 := by
      have hQint : Q = [] ++ [a₁, w, x] ++ [v] := rfl
      rw [show K = listGraph G ([] ++ [a₁, w, x] ++ [v]) from rfl]
      exact deg_listGraph_internal (hQint ▸ hQ)
    have hK_deg_a₁ : deg K a₁ = 1 := deg_listGraph_head hQ
    have hP_deg_w : deg (listGraph G' P) w = 1 := by
      have hPeq : P = A_p ++ [b₁, w] := by simp [P, hP'_snoc]
      rw [show listGraph G' P = listGraph G' (A_p ++ [b₁, w]) from by rw [hPeq]]
      exact deg_listGraph_last (hPeq ▸ hP_G')
    have hP_deg_a₁ : deg (listGraph G' P) a₁ = 1 := by
      have hPeq : P = a₁ :: p₁ :: (t_p ++ [w]) := by simp [P, hP'_cons]
      rw [show listGraph G' P = listGraph G' (a₁ :: p₁ :: (t_p ++ [w])) from by rw [hPeq]]
      exact deg_listGraph_head (hPeq ▸ hP_G')
    have hdv1 : deg G v = 1 := by unfold deg; rw [hnbv, Finset.card_singleton]
    have hv0 : deg G'' v = 0 := by
      have h1 := deg_sdiff hK_le v
      have h2 := deg_mono (sdiff_le : G'' ≤ G') v
      change deg G' v + deg K v = deg G v at h1
      change deg G'' v ≤ deg G' v at h2
      omega
    have hw0 : deg G'' w = 0 := by
      have h1 := deg_sdiff hK_le w
      have h2 := deg_sdiff hP_le w
      change deg G' w + deg K w = deg G w at h1
      change deg G'' w + deg (listGraph G' P) w = deg G' w at h2
      omega
    have ha₁1 : deg G'' a₁ = 1 := by
      have h1 := deg_sdiff hK_le a₁
      have h2 := deg_sdiff hP_le a₁
      change deg G' a₁ + deg K a₁ = deg G a₁ at h1
      change deg G'' a₁ + deg (listGraph G' P) a₁ = deg G' a₁ at h2
      omega
    -- `Q.tail = [w, x, v]`: `w, v` isolated in `G''`, and `x ∉ J` while `J` is closed under `G''.Adj`!
    have hJ_cl_G'' : ∀ u ∈ J, ∀ q, G''.Adj u q → q ∈ J := by
      intro u huJ q huq
      by_cases huw : u = w
      · exact absurd (huw ▸ huq) (deg_eq_zero_iff.mp hw0 q)
      · exact hJ_exit u huJ huw q huq.1.1
    have hnoReach : ∀ u ∈ Q.tail, ¬ G''.Reachable a₁ u := by
      intro u hu
      simp only [Q, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl
      · exact not_reachable_of_deg_zero ha₁_not_w hw0
      · exact not_reachable_of_closed hJ_cl_G'' (Finset.mem_of_mem_erase ha₁Jw) hx_notJ
      · exact not_reachable_of_deg_zero ha₁_not_v hv0
    exact decomp_via_path_and_extend ihN h2deg hQ rfl hG'_noTri hP_G' hvw hv0 hw0 ha₁1 hnoReach
  · -- Subcase 2.1: `a` and `b` NOT reachable in `Jw = J \ {w}`!
    let J₁ : Finset V := Jw.filter (fun u =>
      ∃ hu : u ∈ Jw, (G.induce (Jw : Set V)).Reachable ⟨a, haJw⟩ ⟨u, hu⟩)
    let J₂ : Finset V := Jw \ J₁
    have hJ₁_sub : J₁ ⊆ Jw := Finset.filter_subset _ _
    have hdisj12 : Disjoint J₁ J₂ := disjoint_sdiff_self_right
    have hunion12 : J₁ ∪ J₂ = Jw := Finset.union_sdiff_of_subset hJ₁_sub
    have haJ₁ : a ∈ J₁ := Finset.mem_filter.mpr ⟨haJw, haJw, SimpleGraph.Reachable.refl _⟩
    have hbJ₂ : b ∈ J₂ := Finset.mem_sdiff.mpr ⟨hbJw, fun h => by
      obtain ⟨_, _, hr⟩ := Finset.mem_filter.mp h; exact hreach_ab hr⟩
    have hno12 : ∀ p ∈ J₁, ∀ q ∈ J₂, ¬ G.Adj p q := by
      intro p hp q hq hpq
      obtain ⟨hpJw, _, hrap⟩ := Finset.mem_filter.mp hp
      obtain ⟨hqJw, hqnot⟩ := Finset.mem_sdiff.mp hq
      have hstep : (G.induce (Jw : Set V)).Adj ⟨p, hpJw⟩ ⟨q, hqJw⟩ := hpq
      exact hqnot (Finset.mem_filter.mpr ⟨hqJw, hqJw, hrap.trans hstep.reachable⟩)
    have hcard_J : J₁.card + J₂.card + 1 = J.card := by
      have h1 : (J₁ ∪ J₂).card = Jw.card := congrArg Finset.card hunion12
      rw [Finset.card_union_of_disjoint hdisj12] at h1
      have h2 : Jw.card + 1 = J.card := by
        dsimp only [Jw]; rw [Finset.card_erase_of_mem hwJ]
        have := Finset.card_pos.mpr ⟨w, hwJ⟩; omega
      omega
    -- One of `J₁.card, J₂.card` is odd and the other is even! Swap so `A` is odd, `B` is even!
    obtain ⟨A, B, a₁, b₁, ha₁A, hb₁B, hAB_disj, hAB_union, hnoAB, hAodd, hBeven, hwa₁, hwb₁, hnbw1⟩ :
        ∃ (A B : Finset V) (a₁ b₁ : V),
          a₁ ∈ A ∧ b₁ ∈ B ∧ Disjoint A B ∧ A ∪ B = Jw ∧
          (∀ p ∈ A, ∀ q ∈ B, ¬ G.Adj p q) ∧
          A.card % 2 = 1 ∧ B.card % 2 = 0 ∧
          G.Adj w a₁ ∧ G.Adj w b₁ ∧ nbhd G w = {x, a₁, b₁} := by
      by_cases h1 : J₁.card % 2 = 1
      · exact ⟨J₁, J₂, a, b, haJ₁, hbJ₂, hdisj12, hunion12, hno12, h1, by omega, hwa, hwb, hnbw⟩
      · refine ⟨J₂, J₁, b, a, hbJ₂, haJ₁, hdisj12.symm, by rw [Finset.union_comm, hunion12],
          fun p hp q hq hpq => hno12 q hq p hp (adj_symm hpq), by omega, by omega, hwb, hwa, ?_⟩
        rw [hnbw]; ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    -- Partition `G` into 5 edge-disjoint subgraphs:
    -- `H_I := restrictGraph G I`, `H_A := restrictGraph G A`, `H_Bw := restrictGraph G (insert w B)`,
    -- `P₁ := listGraph G [a₁, w, x, z]`, `P₂ := listGraph G [v, x]`!
    let Bw := insert w B
    have hA_subJ : A ⊆ J := fun u hu => Finset.mem_of_mem_erase (hAB_union ▸ Finset.mem_union_left B hu)
    have hB_subJ : B ⊆ J := fun u hu => Finset.mem_of_mem_erase (hAB_union ▸ Finset.mem_union_right A hu)
    have hw_notA : w ∉ A := fun hw => (Finset.notMem_erase w J) (show w ∈ Jw from hAB_union ▸ Finset.mem_union_left B hw)
    have hw_notB : w ∉ B := fun hw => (Finset.notMem_erase w J) (show w ∈ Jw from hAB_union ▸ Finset.mem_union_right A hw)
    have ha₁_ne_w : a₁ ≠ w := fun h => hw_notA (h ▸ ha₁A)
    have ha₁_ne_x : a₁ ≠ x := fun h => hx_notJ (h ▸ hA_subJ ha₁A)
    have ha₁_ne_z : a₁ ≠ z := fun h => Finset.disjoint_left.mp hdisjIJ hzI (h ▸ hA_subJ ha₁A)
    have hwx_ne : w ≠ x := (adj_ne hxw).symm
    have hxz_ne : x ≠ z := adj_ne hxz
    have hP₁ : IsPathList G [a₁, w, x, z] :=
      ⟨by simp, by simp [ha₁_ne_w, ha₁_ne_x, ha₁_ne_z, hwx_ne, hwz, hxz_ne],
       ⟨adj_symm hwa₁, adj_symm hxw, hxz, trivial⟩⟩
    have hP₂ : IsPathList G [v, x] := ⟨by simp, by simp [adj_ne hvx], ⟨hvx, trivial⟩⟩
    -- No triangle components in `H_I`, `H_A`, `H_Bw`
    have hHI_noTri : ¬ HasTriComp (restrictGraph G I) :=
      no_triComp_restrict_one_exit huniq hv_notI hI_exit
    have hA_exit : ∀ u ∈ A, u ≠ a₁ → ∀ q, G.Adj u q → q ∈ A := by
      intro u huA hua₁ q huq
      have huw : u ≠ w := fun h => hw_notA (h ▸ huA)
      have hqJ := hJ_exit u (hA_subJ huA) huw q huq
      by_cases hqw : q = w
      · subst q
        have : u ∈ nbhd G w := mem_nbhd.mpr (adj_symm huq)
        rw [hnbw1] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h | h
        · exact absurd (hA_subJ (h ▸ huA)) hx_notJ
        · exact absurd h hua₁
        · exact absurd hb₁B (Finset.disjoint_left.mp hAB_disj (h ▸ huA))
      · have hqJw : q ∈ Jw := Finset.mem_erase.mpr ⟨hqw, hqJ⟩
        rw [← hAB_union, Finset.mem_union] at hqJw
        exact hqJw.resolve_right (fun hqB => hnoAB u huA q hqB huq)
    have hHA_noTri : ¬ HasTriComp (restrictGraph G A) :=
      no_triComp_restrict_one_exit huniq (fun hv => hv_notJ (hA_subJ hv)) hA_exit
    have hBw_degw : deg (restrictGraph G Bw) w ≤ 1 := by
      have hsub : nbhd (restrictGraph G Bw) w ⊆ {b₁} := by
        intro q hq
        rw [mem_nbhd] at hq
        have hqw : q ∈ nbhd G w := mem_nbhd.mpr hq.1
        rw [hnbw1] at hqw; simp only [Finset.mem_insert, Finset.mem_singleton] at hqw
        rcases hqw with rfl | rfl | rfl
        · exfalso
          have hqBw := hq.2.2
          simp only [Bw, Finset.mem_insert] at hqBw
          rcases hqBw with rfl | hqB
          · exact hwx_ne.symm rfl
          · exact hx_notJ (hB_subJ hqB)
        · exfalso
          have hqBw := hq.2.2
          simp only [Bw, Finset.mem_insert] at hqBw
          rcases hqBw with rfl | hqB
          · exact ha₁_ne_w rfl
          · exact Finset.disjoint_left.mp hAB_disj ha₁A hqB
        · simp
      exact le_trans (Finset.card_le_card hsub) (by simp)
    have hBw_exit : ∀ u ∈ Bw, u ≠ w → u ≠ b₁ → ∀ q, G.Adj u q → q ∈ Bw := by
      intro u huBw huw hub₁ q huq
      have huB : u ∈ B := by
        simp only [Bw, Finset.mem_insert] at huBw; exact huBw.resolve_left huw
      have hqJ := hJ_exit u (hB_subJ huB) huw q huq
      by_cases hqw : q = w
      · exact hqw ▸ Finset.mem_insert_self w B
      · have hqJw : q ∈ Jw := Finset.mem_erase.mpr ⟨hqw, hqJ⟩
        rw [← hAB_union, Finset.mem_union] at hqJw
        rcases hqJw with hqA | hqB
        · exact absurd (adj_symm huq) (hnoAB q hqA u huB)
        · exact Finset.mem_insert_of_mem hqB
    have hHBw_noTri : ¬ HasTriComp (restrictGraph G Bw) :=
      no_triComp_restrict_deg1_and_one_exit huniq
        (fun hv => by simp only [Bw, Finset.mem_insert] at hv; rcases hv with rfl | h; exact hvw rfl; exact hv_notJ (hB_subJ h))
        hBw_degw hBw_exit
    -- Cardinalities `< Fintype.card V`
    have hBw_card : Bw.card = B.card + 1 := Finset.card_insert_of_notMem hw_notB
    have hI_lt : (noniso (restrictGraph G I)).card < Fintype.card V := by
      have hsub : noniso (restrictGraph G I) ⊆ I := fun u hu => by
        obtain ⟨q, hq⟩ := mem_noniso.mp hu; exact hq.2.1
      have := Finset.card_le_card hsub
      have := Finset.card_pos.mpr ⟨w, hwJ⟩
      omega
    have hA_lt : (noniso (restrictGraph G A)).card < Fintype.card V := by
      have hsub : noniso (restrictGraph G A) ⊆ A := fun u hu => by
        obtain ⟨q, hq⟩ := mem_noniso.mp hu; exact hq.2.1
      have := Finset.card_le_card hsub
      have := Finset.card_le_card hA_subJ
      omega
    have hBw_lt : (noniso (restrictGraph G Bw)).card < Fintype.card V := by
      have hsub : noniso (restrictGraph G Bw) ⊆ Bw := fun u hu => by
        obtain ⟨q, hq⟩ := mem_noniso.mp hu; exact hq.2.1
      have h1 := Finset.card_le_card hsub
      have h2 : B.card < J.card := by
        have : A.card + B.card + 1 = J.card := by
          have h3 := congrArg Finset.card hAB_union
          rw [Finset.card_union_of_disjoint hAB_disj] at h3
          have h4 : Jw.card + 1 = J.card := by
            dsimp only [Jw]; rw [Finset.card_erase_of_mem hwJ]
            have := Finset.card_pos.mpr ⟨w, hwJ⟩; omega
          omega
        omega
      omega
    have hDI : HasDecomp (restrictGraph G I) (I.card / 2) := by
      have h := obs1_subgraph_decomp ihN (is2Deg_mono (restrictGraph_le I) h2deg) hHI_noTri hI_lt
      have hsub : noniso (restrictGraph G I) ⊆ I := fun u hu => (mem_noniso.mp hu).choose_spec.2.1
      exact hasDecomp_mono_k (Nat.div_le_div_right (Finset.card_le_card hsub)) h
    have hDA : HasDecomp (restrictGraph G A) (A.card / 2) := by
      have h := obs1_subgraph_decomp ihN (is2Deg_mono (restrictGraph_le A) h2deg) hHA_noTri hA_lt
      have hsub : noniso (restrictGraph G A) ⊆ A := fun u hu => (mem_noniso.mp hu).choose_spec.2.1
      exact hasDecomp_mono_k (Nat.div_le_div_right (Finset.card_le_card hsub)) h
    have hDBw : HasDecomp (restrictGraph G Bw) ((B.card + 1) / 2) := by
      have h := obs1_subgraph_decomp ihN (is2Deg_mono (restrictGraph_le Bw) h2deg) hHBw_noTri hBw_lt
      have hsub : noniso (restrictGraph G Bw) ⊆ Bw := fun u hu => (mem_noniso.mp hu).choose_spec.2.1
      have hle : (noniso (restrictGraph G Bw)).card ≤ B.card + 1 := hBw_card ▸ Finset.card_le_card hsub
      exact hasDecomp_mono_k (Nat.div_le_div_right hle) h
    -- Edge-disjointness & union of the 5 graphs = `G`!
    let H1 := restrictGraph G I
    let H2 := restrictGraph G A
    let H3 := restrictGraph G Bw
    let H4 := listGraph G [a₁, w, x, z]
    let H5 := listGraph G [v, x]
    have hinf12 : H1 ⊓ H2 = ⊥ := by
      ext p q; simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false]
      rintro ⟨⟨_, hpI, _⟩, ⟨_, hpA, _⟩⟩; exact Finset.disjoint_left.mp hdisjIJ hpI (hA_subJ hpA)
    have hinf12_3 : (H1 ⊔ H2) ⊓ H3 = ⊥ := by
      ext p q; simp only [SimpleGraph.inf_adj, SimpleGraph.sup_adj, SimpleGraph.bot_adj, iff_false]
      rintro ⟨(⟨_, hpI, _⟩ | ⟨_, hpA, _⟩), ⟨_, hpBw, _⟩⟩
      · simp only [Bw, Finset.mem_insert] at hpBw
        rcases hpBw with rfl | hpB
        · exact Finset.disjoint_left.mp hdisjIJ hpI hwJ
        · exact Finset.disjoint_left.mp hdisjIJ hpI (hB_subJ hpB)
      · simp only [Bw, Finset.mem_insert] at hpBw
        rcases hpBw with rfl | hpB
        · exact hw_notA hpA
        · exact Finset.disjoint_left.mp hAB_disj hpA hpB
    have hinf45 : H4 ⊓ H5 = ⊥ := by
      ext p q; simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false]
      rintro ⟨h4, h5⟩
      have hm4 : s(p, q) = s(a₁, w) ∨ s(p, q) = s(w, x) ∨ s(p, q) = s(x, z) := by
        simpa [listEdges] using h4.2
      have hm5 : s(p, q) = s(v, x) := by simpa [listEdges] using h5.2
      rw [hm5] at hm4
      rcases hm4 with heq | heq | heq <;> rw [Sym2.eq_iff] at heq
      · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hv_notJ (h1 ▸ hA_subJ ha₁A)
        · exact hvw h1
      · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hvw h1
        · exact (adj_ne hvx) h1
      · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (adj_ne hvx) h1
        · exact hvz h1
    have hinf123_45 : (H1 ⊔ H2 ⊔ H3) ⊓ (H4 ⊔ H5) = ⊥ := by
      ext p q; simp only [SimpleGraph.inf_adj, SimpleGraph.sup_adj, SimpleGraph.bot_adj, iff_false]
      rintro ⟨(⟨_, hpI, hqI⟩ | ⟨_, hpA, hqA⟩) | ⟨_, hpBw, hqBw⟩, (h4 | h5)⟩
      · have hm4 : s(p, q) = s(a₁, w) ∨ s(p, q) = s(w, x) ∨ s(p, q) = s(x, z) := by simpa [listEdges] using h4.2
        rcases hm4 with heq | heq | heq <;> rw [Sym2.eq_iff] at heq
        · rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact Finset.disjoint_left.mp hdisjIJ hpI (hA_subJ ha₁A)
          · exact Finset.disjoint_left.mp hdisjIJ hpI hwJ
        · rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact Finset.disjoint_left.mp hdisjIJ hpI hwJ
          · exact hx_notI hpI
        · rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact hx_notI hpI
          · exact hx_notI hqI
      · have hm5 : s(p, q) = s(v, x) := by simpa [listEdges] using h5.2
        rw [Sym2.eq_iff] at hm5
        rcases hm5 with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hv_notI hpI; exact hx_notI hpI
      · have hm4 : s(p, q) = s(a₁, w) ∨ s(p, q) = s(w, x) ∨ s(p, q) = s(x, z) := by simpa [listEdges] using h4.2
        rcases hm4 with heq | heq | heq <;> rw [Sym2.eq_iff] at heq
        · rcases heq with ⟨_, rfl⟩ | ⟨rfl, _⟩; exact hw_notA hqA; exact hw_notA hpA
        · rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hw_notA hpA; exact hx_notJ (hA_subJ hpA)
        · rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hx_notJ (hA_subJ hpA); exact Finset.disjoint_left.mp hdisjIJ hzI (hA_subJ hpA)
      · have hm5 : s(p, q) = s(v, x) := by simpa [listEdges] using h5.2
        rw [Sym2.eq_iff] at hm5
        rcases hm5 with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hv_notJ (hA_subJ hpA); exact hx_notJ (hA_subJ hpA)
      · have hBw_subJ : ∀ u ∈ Bw, u ∈ J := fun u hu => by
          simp only [Bw, Finset.mem_insert] at hu; rcases hu with rfl | h; exact hwJ; exact hB_subJ h
        have hm4 : s(p, q) = s(a₁, w) ∨ s(p, q) = s(w, x) ∨ s(p, q) = s(x, z) := by simpa [listEdges] using h4.2
        rcases hm4 with heq | heq | heq <;> rw [Sym2.eq_iff] at heq
        · rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · simp only [Bw, Finset.mem_insert] at hpBw
            rcases hpBw with h | h; exact ha₁_ne_w h; exact Finset.disjoint_left.mp hAB_disj ha₁A h
          · simp only [Bw, Finset.mem_insert] at hqBw
            rcases hqBw with h | h; exact ha₁_ne_w h; exact Finset.disjoint_left.mp hAB_disj ha₁A h
        · rcases heq with ⟨_, h⟩ | ⟨h, _⟩
          · exact hx_notJ (hBw_subJ x (h ▸ hqBw))
          · exact hx_notJ (hBw_subJ x (h ▸ hpBw))
        · rcases heq with ⟨h, _⟩ | ⟨h, _⟩
          · exact hx_notJ (hBw_subJ x (h ▸ hpBw))
          · exact Finset.disjoint_left.mp hdisjIJ hzI (hBw_subJ z (h ▸ hpBw))
      · have hBw_subJ : ∀ u ∈ Bw, u ∈ J := fun u hu => by
          simp only [Bw, Finset.mem_insert] at hu; rcases hu with rfl | h; exact hwJ; exact hB_subJ h
        have hm5 : s(p, q) = s(v, x) := by simpa [listEdges] using h5.2
        rw [Sym2.eq_iff] at hm5
        rcases hm5 with ⟨h, _⟩ | ⟨h, _⟩
        · exact hv_notJ (hBw_subJ v (h ▸ hpBw))
        · exact hx_notJ (hBw_subJ x (h ▸ hpBw))
    have hsup_all : (H1 ⊔ H2 ⊔ H3) ⊔ (H4 ⊔ H5) = G := by
      ext p q; simp only [SimpleGraph.sup_adj]
      constructor
      · rintro (((h | h) | h) | (h | h)) <;> exact h.1
      · intro hpq
        rcases hcov p with hpv | hpx | hpI | hpJ
        · subst p
          have : q ∈ nbhd G v := mem_nbhd.mpr hpq
          rw [hnbv, Finset.mem_singleton] at this; subst q
          exact Or.inr (Or.inr ⟨hpq, by simp [listEdges]⟩)
        · subst p
          have : q ∈ nbhd G x := mem_nbhd.mpr hpq
          rw [hnbx] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h | h <;> subst q
          · exact Or.inr (Or.inr ⟨hpq, by simp [listEdges, Sym2.eq_swap]⟩)
          · exact Or.inr (Or.inl ⟨hpq, by simp [listEdges, Sym2.eq_swap]⟩)
          · exact Or.inr (Or.inl ⟨hpq, by simp [listEdges]⟩)
        · rcases hcov q with hqv | hqx | hqI | hqJ
          · have : p ∈ nbhd G v := mem_nbhd.mpr (adj_symm (hqv ▸ hpq))
            rw [hnbv, Finset.mem_singleton] at this; exact absurd (this ▸ hpI) hx_notI
          · subst q
            have : p ∈ nbhd G x := mem_nbhd.mpr (adj_symm hpq)
            rw [hnbx] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with h | h | h
            · exact absurd (h ▸ hpI) hv_notI
            · exact absurd hwJ (Finset.disjoint_left.mp hdisjIJ (h ▸ hpI))
            · subst p; exact Or.inr (Or.inl ⟨hpq, by simp [listEdges, Sym2.eq_swap]⟩)
          · exact Or.inl (Or.inl (Or.inl ⟨hpq, hpI, hqI⟩))
          · exact absurd hpq (hnoIJ p hpI q hqJ)
        · rcases hcov q with hqv | hqx | hqI | hqJ
          · have : p ∈ nbhd G v := mem_nbhd.mpr (adj_symm (hqv ▸ hpq))
            rw [hnbv, Finset.mem_singleton] at this; exact absurd (this ▸ hpJ) hx_notJ
          · subst q
            have : p ∈ nbhd G x := mem_nbhd.mpr (adj_symm hpq)
            rw [hnbx] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with h | h | h
            · exact absurd (h ▸ hpJ) hv_notJ
            · subst p; exact Or.inr (Or.inl ⟨hpq, by simp [listEdges]⟩)
            · exact absurd hzI (Finset.disjoint_right.mp hdisjIJ (h ▸ hpJ))
          · exact absurd (adj_symm hpq) (hnoIJ q hqI p hpJ)
          · by_cases hpw : p = w
            · subst p
              have : q ∈ nbhd G w := mem_nbhd.mpr hpq
              rw [hnbw1] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with h | h | h
              · exact absurd (h ▸ hqJ) hx_notJ
              · subst q; exact Or.inr (Or.inl ⟨hpq, by simp [listEdges, Sym2.eq_swap]⟩)
              · subst q; exact Or.inl (Or.inr ⟨hpq, Finset.mem_insert_self w B, Finset.mem_insert_of_mem hb₁B⟩)
            · by_cases hqw : q = w
              · subst q
                have : p ∈ nbhd G w := mem_nbhd.mpr (adj_symm hpq)
                rw [hnbw1] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with h | h | h
                · exact absurd (h ▸ hpJ) hx_notJ
                · subst p; exact Or.inr (Or.inl ⟨hpq, by simp [listEdges]⟩)
                · subst p; exact Or.inl (Or.inr ⟨hpq, Finset.mem_insert_of_mem hb₁B, Finset.mem_insert_self w B⟩)
              · have hpAB : p ∈ A ∨ p ∈ B := by
                  have : p ∈ Jw := Finset.mem_erase.mpr ⟨hpw, hpJ⟩
                  rwa [← hAB_union, Finset.mem_union] at this
                have hqAB : q ∈ A ∨ q ∈ B := by
                  have : q ∈ Jw := Finset.mem_erase.mpr ⟨hqw, hqJ⟩
                  rwa [← hAB_union, Finset.mem_union] at this
                rcases hpAB with hpA | hpB <;> rcases hqAB with hqA | hqB
                · exact Or.inl (Or.inl (Or.inr ⟨hpq, hpA, hqA⟩))
                · exact absurd hpq (hnoAB p hpA q hqB)
                · exact absurd (adj_symm hpq) (hnoAB q hqA p hpB)
                · exact Or.inl (Or.inr ⟨hpq, Finset.mem_insert_of_mem hpB, Finset.mem_insert_of_mem hqB⟩)
    have hD12 := hasDecomp_sup hinf12 hDI hDA
    have hD123 := hasDecomp_sup hinf12_3 hD12 hDBw
    have hD45 := hasDecomp_sup hinf45 (hasDecomp_listGraph hP₁) (hasDecomp_listGraph hP₂)
    have hDall := hasDecomp_sup hinf123_45 hD123 hD45
    rw [hsup_all] at hDall
    have hAB_card : A.card + B.card + 1 = J.card := by
      have h3 := congrArg Finset.card hAB_union
      rw [Finset.card_union_of_disjoint hAB_disj] at h3
      have h4 : Jw.card + 1 = J.card := by
        dsimp only [Jw]; rw [Finset.card_erase_of_mem hwJ]
        have := Finset.card_pos.mpr ⟨w, hwJ⟩; omega
      omega
    exact hasDecomp_mono_k (by omega) hDall

/-- Case 2 of Claim 2 with BOTH `I.card` and `J.card` odd (Observation 2). -/
private lemma claim2_case2_odd {V : Type} [Fintype V] {G : SimpleGraph V}
    (ihN : IHAt (Fintype.card V)) (h2deg : Is2Deg G)
    {v x w z : V} {I J : Finset V}
    (huniq : ∀ u, u ≠ v → 3 ≤ deg G u)
    (hvx : G.Adj v x) (hnbv : nbhd G v = {x})
    (hxw : G.Adj x w) (hxz : G.Adj x z) (hnbx : nbhd G x = {v, w, z})
    (hwz : w ≠ z) (hvw : v ≠ w) (hvz : v ≠ z)
    (hwJ : w ∈ J) (hzI : z ∈ I)
    (hv_notI : v ∉ I) (hx_notI : x ∉ I) (hv_notJ : v ∉ J) (hx_notJ : x ∉ J)
    (hdisjIJ : Disjoint I J)
    (hcov : ∀ u : V, u = v ∨ u = x ∨ u ∈ I ∨ u ∈ J)
    (hnoIJ : ∀ a ∈ I, ∀ b ∈ J, ¬ G.Adj a b)
    (hIodd : I.card % 2 = 1) (hJodd : J.card % 2 = 1) :
    HasDecomp G (Fintype.card V / 2) := by
  have hI_exit : ∀ u ∈ I, u ≠ z → ∀ q, G.Adj u q → q ∈ I := by
    intro u huI huz q huq
    rcases hcov q with hqv | hqx | hqI | hqJ
    · have : u ∈ nbhd G v := mem_nbhd.mpr (adj_symm (hqv ▸ huq))
      rw [hnbv, Finset.mem_singleton] at this; exact absurd (this ▸ huI) hx_notI
    · have : u ∈ nbhd G x := mem_nbhd.mpr (adj_symm (hqx ▸ huq))
      rw [hnbx] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h | h
      · exact absurd (h ▸ huI) hv_notI
      · exact absurd hwJ (Finset.disjoint_left.mp hdisjIJ (h ▸ huI))
      · exact absurd h huz
    · exact hqI
    · exact absurd huq (hnoIJ u huI q hqJ)
  have hJ_exit : ∀ u ∈ J, u ≠ w → ∀ q, G.Adj u q → q ∈ J := by
    intro u huJ huw q huq
    rcases hcov q with hqv | hqx | hqI | hqJ
    · have : u ∈ nbhd G v := mem_nbhd.mpr (adj_symm (hqv ▸ huq))
      rw [hnbv, Finset.mem_singleton] at this; exact absurd (this ▸ huJ) hx_notJ
    · have : u ∈ nbhd G x := mem_nbhd.mpr (adj_symm (hqx ▸ huq))
      rw [hnbx] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h | h
      · exact absurd (h ▸ huJ) hv_notJ
      · exact absurd h huw
      · exact absurd hzI (Finset.disjoint_right.mp hdisjIJ (h ▸ huJ))
    · exact absurd (adj_symm huq) (hnoIJ q hqI u huJ)
    · exact hqJ
  have hcard_tot : I.card + J.card + 2 = Fintype.card V := by
    have hdisj1 : Disjoint ({v, x} : Finset V) (I ∪ J) := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu1
      simp only [Finset.mem_union] at hu2
      rcases hu1 with rfl | rfl <;> rcases hu2 with h | h
      · exact hv_notI h
      · exact hv_notJ h
      · exact hx_notI h
      · exact hx_notJ h
    have huniv : ({v, x} : Finset V) ∪ (I ∪ J) = Finset.univ := by
      ext u; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
      rcases hcov u with rfl | rfl | h | h <;> tauto
    have h1 := congrArg Finset.card huniv
    rw [Finset.card_union_of_disjoint hdisj1, Finset.card_pair (adj_ne hvx),
        Finset.card_union_of_disjoint hdisjIJ, Finset.card_univ] at h1
    omega
  have hDI : HasDecomp (restrictGraph G I) (I.card / 2) := by
    have hsub : noniso (restrictGraph G I) ⊆ I := fun u hu => (mem_noniso.mp hu).choose_spec.2.1
    have hlt : (noniso (restrictGraph G I)).card < Fintype.card V := by
      have := Finset.card_le_card hsub; omega
    exact hasDecomp_mono_k (Nat.div_le_div_right (Finset.card_le_card hsub))
      (obs1_subgraph_decomp ihN (is2Deg_mono (restrictGraph_le I) h2deg)
        (no_triComp_restrict_one_exit huniq hv_notI hI_exit) hlt)
  have hDJ : HasDecomp (restrictGraph G J) (J.card / 2) := by
    have hsub : noniso (restrictGraph G J) ⊆ J := fun u hu => (mem_noniso.mp hu).choose_spec.2.1
    have hlt : (noniso (restrictGraph G J)).card < Fintype.card V := by
      have := Finset.card_le_card hsub; omega
    exact hasDecomp_mono_k (Nat.div_le_div_right (Finset.card_le_card hsub))
      (obs1_subgraph_decomp ihN (is2Deg_mono (restrictGraph_le J) h2deg)
        (no_triComp_restrict_one_exit huniq hv_notJ hJ_exit) hlt)
  have hP₁ : IsPathList G [w, x, z] :=
    ⟨by simp, by simp [(adj_ne hxw).symm, hwz, adj_ne hxz], ⟨adj_symm hxw, hxz, trivial⟩⟩
  have hP₂ : IsPathList G [v, x] := ⟨by simp, by simp [adj_ne hvx], ⟨hvx, trivial⟩⟩
  let H1 := restrictGraph G I
  let H2 := restrictGraph G J
  let H3 := listGraph G [w, x, z]
  let H4 := listGraph G [v, x]
  have hinf12 : H1 ⊓ H2 = ⊥ := by
    ext p q; simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false]
    rintro ⟨⟨_, hpI, _⟩, ⟨_, hpJ, _⟩⟩; exact Finset.disjoint_left.mp hdisjIJ hpI hpJ
  have hinf34 : H3 ⊓ H4 = ⊥ := by
    ext p q; simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false]
    rintro ⟨h3, h4⟩
    have hm3 : s(p, q) = s(w, x) ∨ s(p, q) = s(x, z) := by simpa [listEdges] using h3.2
    have hm4 : s(p, q) = s(v, x) := by simpa [listEdges] using h4.2
    rw [hm4] at hm3
    rcases hm3 with heq | heq <;> rw [Sym2.eq_iff] at heq
    · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hvw h1; exact (adj_ne hvx) h1
    · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩; exact (adj_ne hvx) h1; exact hvz h1
  have hinf12_34 : (H1 ⊔ H2) ⊓ (H3 ⊔ H4) = ⊥ := by
    ext p q; simp only [SimpleGraph.inf_adj, SimpleGraph.sup_adj, SimpleGraph.bot_adj, iff_false]
    rintro ⟨(⟨_, hpI, hqI⟩ | ⟨_, hpJ, hqJ⟩), (h3 | h4)⟩
    · have hm3 : s(p, q) = s(w, x) ∨ s(p, q) = s(x, z) := by simpa [listEdges] using h3.2
      rcases hm3 with heq | heq <;> rw [Sym2.eq_iff] at heq
      · rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Finset.disjoint_left.mp hdisjIJ hpI hwJ
        · exact hx_notI hpI
      · rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩; exact hx_notI hpI; exact hx_notI hqI
    · have hm4 : s(p, q) = s(v, x) := by simpa [listEdges] using h4.2
      rw [Sym2.eq_iff] at hm4
      rcases hm4 with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hv_notI hpI; exact hx_notI hpI
    · have hm3 : s(p, q) = s(w, x) ∨ s(p, q) = s(x, z) := by simpa [listEdges] using h3.2
      rcases hm3 with heq | heq <;> rw [Sym2.eq_iff] at heq
      · rcases heq with ⟨_, rfl⟩ | ⟨rfl, _⟩; exact hx_notJ hqJ; exact hx_notJ hpJ
      · rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hx_notJ hpJ
        · exact Finset.disjoint_left.mp hdisjIJ hzI hpJ
    · have hm4 : s(p, q) = s(v, x) := by simpa [listEdges] using h4.2
      rw [Sym2.eq_iff] at hm4
      rcases hm4 with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hv_notJ hpJ; exact hx_notJ hpJ
  have hsup_all : (H1 ⊔ H2) ⊔ (H3 ⊔ H4) = G := by
    ext p q; simp only [SimpleGraph.sup_adj]
    constructor
    · rintro ((h | h) | (h | h)) <;> exact h.1
    · intro hpq
      rcases hcov p with hpv | hpx | hpI | hpJ
      · subst p
        have : q ∈ nbhd G v := mem_nbhd.mpr hpq
        rw [hnbv, Finset.mem_singleton] at this; subst q
        exact Or.inr (Or.inr ⟨hpq, by simp [listEdges]⟩)
      · subst p
        have : q ∈ nbhd G x := mem_nbhd.mpr hpq
        rw [hnbx] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h | h <;> subst q
        · exact Or.inr (Or.inr ⟨hpq, by simp [listEdges, Sym2.eq_swap]⟩)
        · exact Or.inr (Or.inl ⟨hpq, by simp [listEdges, Sym2.eq_swap]⟩)
        · exact Or.inr (Or.inl ⟨hpq, by simp [listEdges]⟩)
      · rcases hcov q with hqv | hqx | hqI | hqJ
        · have : p ∈ nbhd G v := mem_nbhd.mpr (adj_symm (hqv ▸ hpq))
          rw [hnbv, Finset.mem_singleton] at this; exact absurd (this ▸ hpI) hx_notI
        · subst q
          have : p ∈ nbhd G x := mem_nbhd.mpr (adj_symm hpq)
          rw [hnbx] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h | h
          · exact absurd (h ▸ hpI) hv_notI
          · exact absurd hwJ (Finset.disjoint_left.mp hdisjIJ (h ▸ hpI))
          · subst p; exact Or.inr (Or.inl ⟨hpq, by simp [listEdges, Sym2.eq_swap]⟩)
        · exact Or.inl (Or.inl ⟨hpq, hpI, hqI⟩)
        · exact absurd hpq (hnoIJ p hpI q hqJ)
      · rcases hcov q with hqv | hqx | hqI | hqJ
        · have : p ∈ nbhd G v := mem_nbhd.mpr (adj_symm (hqv ▸ hpq))
          rw [hnbv, Finset.mem_singleton] at this; exact absurd (this ▸ hpJ) hx_notJ
        · subst q
          have : p ∈ nbhd G x := mem_nbhd.mpr (adj_symm hpq)
          rw [hnbx] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h | h
          · exact absurd (h ▸ hpJ) hv_notJ
          · subst p; exact Or.inr (Or.inl ⟨hpq, by simp [listEdges]⟩)
          · exact absurd hzI (Finset.disjoint_right.mp hdisjIJ (h ▸ hpJ))
        · exact absurd (adj_symm hpq) (hnoIJ q hqI p hpJ)
        · exact Or.inl (Or.inr ⟨hpq, hpJ, hqJ⟩)
  have hD12 := obs2_two_odd_decomp hinf12 hDI hDJ hIodd hJodd
  have hD34 := hasDecomp_sup hinf34 (hasDecomp_listGraph hP₁) (hasDecomp_listGraph hP₂)
  have hDall := hasDecomp_sup hinf12_34 hD12 hD34
  rw [hsup_all] at hDall
  exact hasDecomp_mono_k (by omega) hDall

/-- **Claim 2 (Anto & Basavaraju 2023):** The unique vertex `v` of degree ≤ 2 in a minimum
counterexample `G` cannot have `deg G v = 1`! -/
private lemma claim2_no_pendant {V : Type} [Fintype V] {G : SimpleGraph V}
    (hcard_gt : 3 < Fintype.card V) (h2deg : Is2Deg G)
    (ihN : IHAt (Fintype.card V)) (hnot : ¬ HasDecomp G (Fintype.card V / 2))
    {v : V} (huniq : ∀ u, u ≠ v → 3 ≤ deg G u) :
    deg G v ≠ 1 := by
  intro hdv1
  obtain ⟨x, hvx, huniq_x⟩ := deg_eq_one_iff.mp hdv1
  have hnbv : nbhd G v = {x} := by
    ext u; simp only [mem_nbhd, Finset.mem_singleton]
    exact ⟨huniq_x u, fun h => h ▸ hvx⟩
  -- `G - v` is 2-degenerate, so `x` MUST have `deg G x = 3` (only vertex adjacent to `v`)!
  have hdx3 : deg G x = 3 := by
    have hne : (Finset.univ.erase v).Nonempty := by
      have : 1 < (Finset.univ : Finset V).card := by rw [Finset.card_univ]; omega
      exact Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_univ v)]; omega)
    obtain ⟨u, hu, hvu, hdu3⟩ := exists_deg3_nb_in_set h2deg huniq hne
      (Finset.notMem_erase v _) (Finset.notMem_erase v _) (fun a _ z _ => by
        by_cases hzv : z = v; exact Or.inr hzv; exact Or.inl (Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ z⟩))
    have : u = x := huniq_x u hvu
    exact this ▸ hdu3
  obtain ⟨w₀, z₀, hwz0, hwx0, hzx0, hxw0, hxz0, hnbx0⟩ := deg3_nbhd_eq hdx3 (adj_symm hvx)
  -- `G - {v, x}` is 2-degenerate and nonempty → at least one of `w₀, z₀` has `deg G = 3`!
  let S : Finset V := Finset.univ \ {v, x}
  have hw₀S : w₀ ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
    simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl)
    · exact hwx0 rfl
    · exact (adj_ne hxw0).symm rfl⟩
  have hz₀S : z₀ ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
    simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl)
    · exact hzx0 rfl
    · exact (adj_ne hxz0).symm rfl⟩
  have hS_bound : ∀ u ∈ S, ∀ q, G.Adj u q → q ∈ S ∨ q = x := by
    intro u huS q huq
    by_cases hqx : q = x
    · exact Or.inr hqx
    · left
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl)
      · have : u = x := huniq_x u (adj_symm huq)
        exact (Finset.mem_sdiff.mp huS).2 (by rw [this]; simp)
      · exact hqx rfl
  obtain ⟨u₀, hu₀S, hxu₀, hdu₀3⟩ :=
    exists_deg3_nb_in_set h2deg huniq ⟨w₀, hw₀S⟩
      (by simp [S]) (by simp [S]) hS_bound
  have hu₀_or : u₀ = w₀ ∨ u₀ = z₀ := by
    have : u₀ ∈ nbhd G x := mem_nbhd.mpr hxu₀
    rw [hnbx0] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl
    · exact absurd hu₀S (by simp [S])
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨w, z, hwz, hxw, hxz, hwS, hzS, hdw3, hnbx⟩ :
      ∃ w z : V, w ≠ z ∧ G.Adj x w ∧ G.Adj x z ∧ w ∈ S ∧ z ∈ S ∧ deg G w = 3 ∧
        nbhd G x = {v, w, z} := by
    rcases hu₀_or with h1 | h2
    · exact ⟨w₀, z₀, hwz0, hxw0, hxz0, hw₀S, hz₀S, h1 ▸ hdu₀3, hnbx0⟩
    · refine ⟨z₀, w₀, hwz0.symm, hxz0, hxw0, hz₀S, hw₀S, h2 ▸ hdu₀3, ?_⟩
      rw [hnbx0]; ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hvw : v ≠ w := fun h => (Finset.mem_sdiff.mp hwS).2 (by rw [← h]; simp)
  have hvz : v ≠ z := fun h => (Finset.mem_sdiff.mp hzS).2 (by rw [← h]; simp)
  by_cases hreach : (G.induce (S : Set V)).Reachable ⟨w, hwS⟩ ⟨z, hzS⟩
  · -- Case 1: `w` and `z` reachable in `G - {v, x}`!
    obtain ⟨P', hP'path, hP'head, hP'last, hP'sub, _⟩ := exists_shortest_path_in hwS hzS hreach
    have hv_not_P' : v ∉ P' := fun hv => (Finset.mem_sdiff.mp (hP'sub v hv)).2 (by simp)
    have hx_not_P' : x ∉ P' := fun hx => (Finset.mem_sdiff.mp (hP'sub x hx)).2 (by simp)
    let Q : List V := [w, x, v]
    have hQ : IsPathList G Q :=
      ⟨by simp [Q], by simp [Q, (adj_ne hxw).symm, hvw.symm, (adj_ne hvx).symm],
       ⟨adj_symm hxw, adj_symm hvx, trivial⟩⟩
    have hG'_noTri : ¬ HasTriComp (G \ listGraph G Q) :=
      no_triComp_of_Q3 huniq (adj_symm hxw) (adj_symm hvx) (Or.inr (Or.inr rfl))
    obtain ⟨p₁, t_p, hP'_cons⟩ : ∃ p₁ t_p, P' = w :: p₁ :: t_p := by
      cases P' with
      | nil => simp at hP'head
      | cons a rest =>
        simp only [List.head?_cons, Option.some.injEq] at hP'head; subst hP'head
        cases rest with
        | nil => simp at hP'last; exact absurd hP'last hwz
        | cons b t => exact ⟨b, t, rfl⟩
    obtain ⟨A_p, hP'_snoc⟩ : ∃ A_p, P' = A_p ++ [z] := by
      obtain ⟨A, last, hAl⟩ := exists_snoc hP'path.1
      have : last = z := by rw [hAl, List.getLast?_concat] at hP'last; exact Option.some.inj hP'last
      exact ⟨A, this ▸ hAl⟩
    let P : List V := P' ++ [x]
    have hP_G : IsPathList G P := by
      refine ⟨by simp [P], ?_, ?_⟩
      · rw [List.nodup_append]
        exact ⟨hP'path.2.1, List.nodup_singleton x, fun p hp q hq heq => by
          simp only [List.mem_singleton] at hq; subst hq; exact hx_not_P' (heq ▸ hp)⟩
      · have hPeq : P = A_p ++ z :: [x] := by simp [P, hP'_snoc]
        rw [hPeq, adjChain_append_cons]
        exact ⟨hP'_snoc ▸ hP'path.2.2, adj_symm hxz, trivial⟩
    have hP_G' : IsPathList (G \ listGraph G Q) P := by
      refine ⟨hP_G.1, hP_G.2.1, ?_⟩
      have haux : ∀ M : List V, AdjChain G M → (∀ e ∈ listEdges M, e ∉ listEdges Q) →
          AdjChain (G \ listGraph G Q) M := by
        intro M hM hdisj; induction M with
        | nil => trivial
        | cons a t ih =>
          cases t with
          | nil => trivial
          | cons b t' =>
            refine ⟨⟨hM.1, fun hQ' => hdisj s(a, b) (by simp [listEdges]) hQ'.2⟩,
                    ih hM.2 (fun e he => hdisj e (by simp [listEdges, he]))⟩
      refine haux P hP_G.2.2 (fun e heP heQ => ?_)
      have hP_split : e ∈ listEdges P' ∨ e = s(z, x) := by
        have hPeq : P = A_p ++ z :: [x] := by simp [P, hP'_snoc]
        rw [hPeq, listEdges_append_cons, List.mem_append, ← hP'_snoc] at heP
        simpa [listEdges] using heP
      simp only [Q, listEdges, List.mem_cons, List.not_mem_nil, or_false] at heQ
      rcases hP_split with heP' | rfl
      · rcases heQ with rfl | rfl
        · exact hx_not_P' (mem_of_mem_listEdges heP').2
        · exact hx_not_P' (mem_of_mem_listEdges heP').1
      · rcases heQ with heq | heq <;> rw [Sym2.eq_iff] at heq
        · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hwz.symm h1; exact (adj_ne hxz).symm h1
        · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩; exact (adj_ne hxz).symm h1; exact hvz.symm h1
    let K := listGraph G Q
    let G' := G \ K
    let G'' := G' \ listGraph G' P
    have hK_deg_v : deg K v = 1 := by
      have : Q = [w] ++ [x, v] := rfl
      rw [show K = listGraph G ([w] ++ [x, v]) from rfl]
      exact deg_listGraph_last (this ▸ hQ)
    have hK_deg_x : deg K x = 2 := by
      have : Q = [] ++ [w, x, v] ++ [] := rfl
      rw [show K = listGraph G ([] ++ [w, x, v] ++ []) from rfl]
      exact deg_listGraph_internal (this ▸ hQ)
    have hK_deg_w : deg K w = 1 := deg_listGraph_head hQ
    have hP_deg_x : deg (listGraph G' P) x = 1 := by
      have hPeq : P = A_p ++ [z, x] := by simp [P, hP'_snoc]
      rw [show listGraph G' P = listGraph G' (A_p ++ [z, x]) from by rw [hPeq]]
      exact deg_listGraph_last (hPeq ▸ hP_G')
    have hP_deg_w : deg (listGraph G' P) w = 1 := by
      have hPeq : P = w :: p₁ :: (t_p ++ [x]) := by simp [P, hP'_cons]
      rw [show listGraph G' P = listGraph G' (w :: p₁ :: (t_p ++ [x])) from by rw [hPeq]]
      exact deg_listGraph_head (hPeq ▸ hP_G')
    have hv0 : deg G'' v = 0 := by
      have h1 := deg_sdiff (listGraph_le (G := G) Q) v
      have h2 := deg_mono (sdiff_le : G'' ≤ G') v
      change deg G' v + deg K v = deg G v at h1
      change deg G'' v ≤ deg G' v at h2
      omega
    have hx0 : deg G'' x = 0 := by
      have h1 := deg_sdiff (listGraph_le (G := G) Q) x
      have h2 := deg_sdiff (listGraph_le (G := G') P) x
      change deg G' x + deg K x = deg G x at h1
      change deg G'' x + deg (listGraph G' P) x = deg G' x at h2
      omega
    have hw1 : deg G'' w = 1 := by
      have h1 := deg_sdiff (listGraph_le (G := G) Q) w
      have h2 := deg_sdiff (listGraph_le (G := G') P) w
      change deg G' w + deg K w = deg G w at h1
      change deg G'' w + deg (listGraph G' P) w = deg G' w at h2
      omega
    have hnoReach : ∀ u ∈ Q.tail, ¬ G''.Reachable w u := by
      intro u hu
      simp only [Q, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact not_reachable_of_deg_zero (adj_ne hxw).symm hx0
      · exact not_reachable_of_deg_zero hvw.symm hv0
    exact hnot (decomp_via_path_and_extend ihN h2deg hQ rfl hG'_noTri hP_G' (adj_ne hvx) hv0 hx0 hw1 hnoReach)
  · -- Case 2: `w` and `z` NOT reachable in `S = G - {v, x}`!
    let J : Finset V := S.filter (fun u =>
      ∃ hu : u ∈ S, (G.induce (S : Set V)).Reachable ⟨w, hwS⟩ ⟨u, hu⟩)
    let I : Finset V := S \ J
    have hJ_sub : J ⊆ S := Finset.filter_subset _ _
    have hdisjIJ : Disjoint I J := disjoint_sdiff_self_left
    have hunionIJ : I ∪ J = S := by rw [Finset.union_comm]; exact Finset.union_sdiff_of_subset hJ_sub
    have hwJ : w ∈ J := Finset.mem_filter.mpr ⟨hwS, hwS, SimpleGraph.Reachable.refl _⟩
    have hzI : z ∈ I := Finset.mem_sdiff.mpr ⟨hzS, fun h => by
      obtain ⟨_, _, hr⟩ := Finset.mem_filter.mp h; exact hreach hr⟩
    have hv_notI : v ∉ I := fun h => (Finset.mem_sdiff.mp (Finset.sdiff_subset h)).2 (by simp)
    have hx_notI : x ∉ I := fun h => (Finset.mem_sdiff.mp (Finset.sdiff_subset h)).2 (by simp)
    have hv_notJ : v ∉ J := fun h => (Finset.mem_sdiff.mp (hJ_sub h)).2 (by simp)
    have hx_notJ : x ∉ J := fun h => (Finset.mem_sdiff.mp (hJ_sub h)).2 (by simp)
    have hcov : ∀ u : V, u = v ∨ u = x ∨ u ∈ I ∨ u ∈ J := by
      intro u
      by_cases huv : u = v; exact Or.inl huv
      by_cases hux : u = x; exact Or.inr (Or.inl hux)
      have huS : u ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, by simp [huv, hux]⟩
      rw [← hunionIJ, Finset.mem_union] at huS
      exact Or.inr (Or.inr huS)
    have hnoIJ : ∀ a ∈ I, ∀ b ∈ J, ¬ G.Adj a b := by
      intro a ha b hb hab
      obtain ⟨hbS, _, hrb⟩ := Finset.mem_filter.mp hb
      obtain ⟨haS, hanot⟩ := Finset.mem_sdiff.mp ha
      have hstep : (G.induce (S : Set V)).Adj ⟨b, hbS⟩ ⟨a, haS⟩ := adj_symm hab
      exact hanot (Finset.mem_filter.mpr ⟨haS, haS, hrb.trans hstep.reachable⟩)
    -- Both `I` and `J` have single exits `z` and `w` respectively, so `deg G z = 3` too!
    have hI_bound : ∀ u ∈ I, ∀ q, G.Adj u q → q ∈ I ∨ q = x := by
      intro u huI q huq
      rcases hS_bound u (Finset.sdiff_subset huI) q huq with hqS | rfl
      · rw [← hunionIJ, Finset.mem_union] at hqS
        exact Or.inl (hqS.resolve_right (fun hqJ => hnoIJ u huI q hqJ huq))
      · exact Or.inr rfl
    have hdz3 : deg G z = 3 := by
      obtain ⟨u, huI, hxu, hdu3⟩ := exists_deg3_nb_in_set h2deg huniq ⟨z, hzI⟩ hv_notI hx_notI hI_bound
      have : u ∈ nbhd G x := mem_nbhd.mpr hxu
      rw [hnbx] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl
      · exact absurd huI hv_notI
      · exact absurd hwJ (Finset.disjoint_left.mp hdisjIJ huI)
      · exact hdu3
    by_cases hJeven : J.card % 2 = 0
    · exact hnot (claim2_case2_even ihN h2deg huniq hvx hnbv hxw hxz hnbx hwz hvw hvz
        hwJ hzI hv_notI hx_notI hv_notJ hx_notJ hdisjIJ hcov hnoIJ hJeven hdw3)
    · by_cases hIeven : I.card % 2 = 0
      · have hnbx' : nbhd G x = {v, z, w} := by
          rw [hnbx]; ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        exact hnot (claim2_case2_even ihN h2deg huniq hvx hnbv hxz hxw hnbx' hwz.symm hvz hvw
          hzI hwJ hv_notJ hx_notJ hv_notI hx_notI hdisjIJ.symm
          (fun u => match hcov u with
            | Or.inl h => Or.inl h
            | Or.inr (Or.inl h) => Or.inr (Or.inl h)
            | Or.inr (Or.inr (Or.inl h)) => Or.inr (Or.inr (Or.inr h))
            | Or.inr (Or.inr (Or.inr h)) => Or.inr (Or.inr (Or.inl h)))
          (fun a ha b hb hab => hnoIJ b hb a ha (adj_symm hab)) hIeven hdz3)
      · exact hnot (claim2_case2_odd ihN h2deg huniq hvx hnbv hxw hxz hnbx hwz hvw hvz
          hwJ hzI hv_notI hx_notI hv_notJ hx_notJ hdisjIJ hcov hnoIJ (by omega) (by omega))

end Claim2

/-! ### Claims 3 & 4, Final Cases 1, 2.1, 2.2, and Main Theorem -/

section FinalProof

/-- **Claim 3 (Anto & Basavaraju 2023):** The unique degree-2 vertex `v` (`N_G(v) = {x, y}`) is
NOT a cut vertex of `G`: `x` and `y` are reachable in `G - v`! -/
private lemma claim3_v_not_cut {V : Type} [Fintype V] {G : SimpleGraph V}
    (ihN : IHAt (Fintype.card V)) (h2deg : Is2Deg G)
    (hnot : ¬ HasDecomp G (Fintype.card V / 2))
    {v x y : V} (huniq : ∀ u, u ≠ v → 3 ≤ deg G u)
    (hxy : x ≠ y) (hvx : G.Adj v x) (hvy : G.Adj v y) (hnbv : nbhd G v = {x, y}) :
    (G.induce ({v}ᶜ : Set V)).Reachable ⟨x, (adj_ne hvx).symm⟩ ⟨y, (adj_ne hvy).symm⟩ := by
  by_contra hnot_reach
  let Sv : Finset V := Finset.univ.erase v
  have hxSv : x ∈ Sv := Finset.mem_erase.mpr ⟨(adj_ne hvx).symm, Finset.mem_univ x⟩
  have hySv : y ∈ Sv := Finset.mem_erase.mpr ⟨(adj_ne hvy).symm, Finset.mem_univ y⟩
  have hSv_eq : (Sv : Set V) = ({v}ᶜ : Set V) := by ext u; simp [Sv]
  have hnot_reach' : ¬ (G.induce (Sv : Set V)).Reachable ⟨x, hxSv⟩ ⟨y, hySv⟩ := by
    intro hr; apply hnot_reach
    obtain ⟨w⟩ := hr
    have hlift : ∀ {a b : (Sv : Set V)} (wx : (G.induce (Sv : Set V)).Walk a b),
        (G.induce ({v}ᶜ : Set V)).Reachable ⟨a.val, (Finset.mem_erase.mp a.property).1⟩
          ⟨b.val, (Finset.mem_erase.mp b.property).1⟩ := by
      intro a b wx; induction wx with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a₁ a₂ a₃ hadj _ ih =>
        have hstep : (G.induce ({v}ᶜ : Set V)).Adj
            ⟨a₁.val, (Finset.mem_erase.mp a₁.property).1⟩
            ⟨a₂.val, (Finset.mem_erase.mp a₂.property).1⟩ := hadj
        exact hstep.reachable.trans ih
    exact hlift w
  let X : Finset V := Sv.filter (fun u =>
    ∃ hu : u ∈ Sv, (G.induce (Sv : Set V)).Reachable ⟨x, hxSv⟩ ⟨u, hu⟩)
  let Y : Finset V := Sv \ X
  have hX_sub : X ⊆ Sv := Finset.filter_subset _ _
  have hdisjXY : Disjoint X Y := disjoint_sdiff_self_right
  have hunionXY : X ∪ Y = Sv := Finset.union_sdiff_of_subset hX_sub
  have hxX : x ∈ X := Finset.mem_filter.mpr ⟨hxSv, hxSv, SimpleGraph.Reachable.refl _⟩
  have hyY : y ∈ Y := Finset.mem_sdiff.mpr ⟨hySv, fun h => by
    obtain ⟨_, _, hr⟩ := Finset.mem_filter.mp h; exact hnot_reach' hr⟩
  have hv_notX : v ∉ X := fun hv => (Finset.notMem_erase v Finset.univ) (hX_sub hv)
  have hv_notY : v ∉ Y := fun hv => (Finset.notMem_erase v Finset.univ) (Finset.sdiff_subset hv)
  have hnoXY : ∀ a ∈ X, ∀ b ∈ Y, ¬ G.Adj a b := by
    intro a ha b hb hab
    obtain ⟨haSv, _, hra⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbSv, hbnot⟩ := Finset.mem_sdiff.mp hb
    have hstep : (G.induce (Sv : Set V)).Adj ⟨a, haSv⟩ ⟨b, hbSv⟩ := hab
    exact hbnot (Finset.mem_filter.mpr ⟨hbSv, hbSv, hra.trans hstep.reachable⟩)
  let Xv := insert v X
  have hXv_card : Xv.card = X.card + 1 := Finset.card_insert_of_notMem hv_notX
  have hcard_tot : X.card + Y.card + 1 = Fintype.card V := by
    have h1 := congrArg Finset.card hunionXY
    rw [Finset.card_union_of_disjoint hdisjXY] at h1
    have h2 : Sv.card + 1 = Fintype.card V := by
      dsimp only [Sv]; rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
      have := Fintype.card_pos_iff.mpr ⟨v⟩; omega
    omega
  -- `H1 := restrictGraph G Xv`, `H2 := restrictGraph G Y`, `Q := [v, y]`!
  let H1 := restrictGraph G Xv
  let H2 := restrictGraph G Y
  let Q : List V := [v, y]
  have hQ : IsPathList G Q := ⟨by simp [Q], by simp [Q, adj_ne hvy], ⟨hvy, trivial⟩⟩
  have hH1_degv : deg H1 v = 1 := by
    rw [deg_eq_one_iff]
    refine ⟨x, ⟨hvx, Finset.mem_insert_self v X, Finset.mem_insert_of_mem hxX⟩, ?_⟩
    intro u ⟨hvu, _, huXv⟩
    have : u ∈ nbhd G v := mem_nbhd.mpr hvu
    rw [hnbv] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · rfl
    · exfalso
      simp only [Xv, Finset.mem_insert] at huXv
      rcases huXv with h | h
      · exact (adj_ne hvy).symm h
      · exact Finset.disjoint_left.mp hdisjXY h hyY
  have hH1_noTri : ¬ HasTriComp H1 := by
    rintro ⟨a, b, c, hT⟩
    have hv_notT : v ∉ ({a, b, c} : Finset V) := fun hvT => by
      have := deg_eq_two_of_isTriComp hT hvT; omega
    have hsubX : ∀ u ∈ ({a, b, c} : Finset V), u ∈ X := fun u hu => by
      have huXv : u ∈ Xv := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact hT.1.2.2.2.1.2.1
        · exact hT.1.2.2.2.2.1.2.1
        · exact hT.1.2.2.2.2.2.2.1
      simp only [Xv, Finset.mem_insert] at huXv
      exact huXv.resolve_left (fun h => hv_notT (h ▸ hu))
    -- Every vertex in `{a, b, c}` has `deg H1 = 2`, while `deg G ≥ 3`, and EVERY `u ∈ X`
    -- has `N_G(u) ⊆ X ∪ {v} = Xv`!! Wait: `u ∈ X` can't touch `Y`, so `N_G(u) ⊆ Xv` ALREADY!
    have haX : a ∈ X := hsubX a (by simp)
    have hav : a ≠ v := fun h => hv_notX (h ▸ haX)
    have hd3 : 3 ≤ deg G a := huniq a hav
    have hd2 : deg H1 a = 2 := deg_eq_two_of_isTriComp hT (by simp)
    have hnb_sub : nbhd G a ⊆ nbhd H1 a := by
      intro q hq; rw [mem_nbhd] at hq ⊢
      refine ⟨hq, Finset.mem_insert_of_mem haX, ?_⟩
      by_cases hqv : q = v
      · exact hqv ▸ Finset.mem_insert_self v X
      · have hqSv : q ∈ Sv := Finset.mem_erase.mpr ⟨hqv, Finset.mem_univ q⟩
        rw [← hunionXY, Finset.mem_union] at hqSv
        exact Finset.mem_insert_of_mem (hqSv.resolve_right (fun hqY => hnoXY a haX q hqY hq))
    have hle : deg G a ≤ deg H1 a := Finset.card_le_card hnb_sub
    omega
  have hY_exit : ∀ u ∈ Y, u ≠ y → ∀ q, G.Adj u q → q ∈ Y := by
    intro u huY huy q huq
    by_cases hqv : q = v
    · subst q
      have : u ∈ nbhd G v := mem_nbhd.mpr (adj_symm huq)
      rw [hnbv] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact absurd hxX (Finset.disjoint_right.mp hdisjXY huY)
      · exact absurd rfl huy
    · have hqSv : q ∈ Sv := Finset.mem_erase.mpr ⟨hqv, Finset.mem_univ q⟩
      rw [← hunionXY, Finset.mem_union] at hqSv
      exact hqSv.resolve_left (fun hqX => hnoXY q hqX u huY (adj_symm huq))
  have hH2_noTri : ¬ HasTriComp H2 := no_triComp_restrict_one_exit huniq hv_notY hY_exit
  have hH1_lt : (noniso H1).card < Fintype.card V := by
    have hsub : noniso H1 ⊆ Xv := fun u hu => (mem_noniso.mp hu).choose_spec.2.1
    have := Finset.card_le_card hsub
    have := Finset.card_pos.mpr ⟨y, hyY⟩
    omega
  have hH2_lt : (noniso H2).card < Fintype.card V := by
    have hsub : noniso H2 ⊆ Y := fun u hu => (mem_noniso.mp hu).choose_spec.2.1
    have := Finset.card_le_card hsub
    omega
  obtain ⟨Ps1, hPs1len, hPs1⟩ := obs1_subgraph_decomp ihN (is2Deg_mono (restrictGraph_le Xv) h2deg) hH1_noTri hH1_lt
  change Ps1.length ≤ (noniso H1).card / 2 at hPs1len
  have hPs1_le : Ps1.length ≤ (X.card + 1) / 2 := by
    have hsub : noniso H1 ⊆ Xv := fun u hu => (mem_noniso.mp hu).choose_spec.2.1
    have := Finset.card_le_card hsub
    omega
  have hD2 : HasDecomp H2 (Y.card / 2) := by
    have h := obs1_subgraph_decomp ihN (is2Deg_mono (restrictGraph_le Y) h2deg) hH2_noTri hH2_lt
    have hsub : noniso H2 ⊆ Y := fun u hu => (mem_noniso.mp hu).choose_spec.2.1
    exact hasDecomp_mono_k (Nat.div_le_div_right (Finset.card_le_card hsub)) h
  -- Extend `Ps1` at `v` (`deg H1 v = 1`) by `Q = [v, y]`!
  have hy_notXv : y ∉ Xv := by
    simp only [Xv, Finset.mem_insert]; rintro (h | h)
    · exact (adj_ne hvy).symm h
    · exact Finset.disjoint_left.mp hdisjXY h hyY
  have hH1_inf_Q : H1 ⊓ listGraph G Q = ⊥ := by
    ext p q; simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false]
    rintro ⟨⟨_, hpXv, hqXv⟩, hQ'⟩
    have hm : s(p, q) = s(v, y) := by simpa [Q, listEdges] using hQ'.2
    rw [Sym2.eq_iff] at hm
    rcases hm with ⟨_, rfl⟩ | ⟨rfl, _⟩; exact hy_notXv hqXv; exact hy_notXv hpXv
  have hnoReach1 : ∀ u ∈ Q.tail, ¬ H1.Reachable v u := by
    intro u hu; simp only [Q, List.tail_cons, List.mem_singleton] at hu; subst hu
    exact not_reachable_of_closed (fun _ _ _ h => h.2.2) (Finset.mem_insert_self v X) hy_notXv
  obtain ⟨Ps1', hPs1'len, hPs1'⟩ :=
    extend_deg1_endpoint (restrictGraph_le Xv) hPs1 hH1_degv hQ rfl hH1_inf_Q hnoReach1
  have hD1Q : HasDecomp (H1 ⊔ listGraph G Q) ((X.card + 1) / 2) :=
    ⟨Ps1', by omega, hPs1'⟩
  have hinf_all : (H1 ⊔ listGraph G Q) ⊓ H2 = ⊥ := by
    ext p q; simp only [SimpleGraph.inf_adj, SimpleGraph.sup_adj, SimpleGraph.bot_adj, iff_false]
    rintro ⟨(⟨_, hpXv, _⟩ | hQ'), ⟨_, hpY, hqY⟩⟩
    · simp only [Xv, Finset.mem_insert] at hpXv
      rcases hpXv with rfl | hpX
      · exact hv_notY hpY
      · exact Finset.disjoint_left.mp hdisjXY hpX hpY
    · have hm : s(p, q) = s(v, y) := by simpa [Q, listEdges] using hQ'.2
      rw [Sym2.eq_iff] at hm
      rcases hm with ⟨rfl, _⟩ | ⟨_, rfl⟩; exact hv_notY hpY; exact hv_notY hqY
  have hsup_all : (H1 ⊔ listGraph G Q) ⊔ H2 = G := by
    ext p q; simp only [SimpleGraph.sup_adj]
    constructor
    · rintro ((h | h) | h) <;> exact h.1
    · intro hpq
      by_cases hpv : p = v
      · subst p
        have : q ∈ nbhd G v := mem_nbhd.mpr hpq
        rw [hnbv] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact Or.inl (Or.inl ⟨hpq, Finset.mem_insert_self v X, Finset.mem_insert_of_mem hxX⟩)
        · exact Or.inl (Or.inr ⟨hpq, by simp [Q, listEdges]⟩)
      · by_cases hqv : q = v
        · subst q
          have : p ∈ nbhd G v := mem_nbhd.mpr (adj_symm hpq)
          rw [hnbv] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl
          · exact Or.inl (Or.inl ⟨hpq, Finset.mem_insert_of_mem hxX, Finset.mem_insert_self v X⟩)
          · exact Or.inl (Or.inr ⟨hpq, by simp [Q, listEdges, Sym2.eq_swap]⟩)
        · have hpXY : p ∈ X ∨ p ∈ Y := by
            have : p ∈ Sv := Finset.mem_erase.mpr ⟨hpv, Finset.mem_univ p⟩
            rwa [← hunionXY, Finset.mem_union] at this
          have hqXY : q ∈ X ∨ q ∈ Y := by
            have : q ∈ Sv := Finset.mem_erase.mpr ⟨hqv, Finset.mem_univ q⟩
            rwa [← hunionXY, Finset.mem_union] at this
          rcases hpXY with hpX | hpY <;> rcases hqXY with hqX | hqY
          · exact Or.inl (Or.inl ⟨hpq, Finset.mem_insert_of_mem hpX, Finset.mem_insert_of_mem hqX⟩)
          · exact absurd hpq (hnoXY p hpX q hqY)
          · exact absurd (adj_symm hpq) (hnoXY q hqX p hpY)
          · exact Or.inr ⟨hpq, hpY, hqY⟩
  have hcomb := hasDecomp_sup hinf_all hD1Q hD2
  rw [hsup_all] at hcomb
  exact hnot (hasDecomp_mono_k (by omega) hcomb)

/-- **Claim 4 (Anto & Basavaraju 2023):** Every degree-3 neighbor `x` of the unique degree-2
vertex `v` is NOT a cut vertex of `G`: `G.induce ({x}ᶜ)` is connected! -/
private lemma claim4_deg3_nb_not_cut {V : Type} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (ihN : IHAt (Fintype.card V)) (h2deg : Is2Deg G)
    (hnot : ¬ HasDecomp G (Fintype.card V / 2))
    {v x y : V} (huniq : ∀ u, u ≠ v → 3 ≤ deg G u)
    (hxy : x ≠ y) (hvx : G.Adj v x) (hvy : G.Adj v y) (hnbv : nbhd G v = {x, y})
    (hdx3 : deg G x = 3) :
    (G.induce ({x}ᶜ : Set V)).Connected := by
  have hreach_xy := claim3_v_not_cut ihN h2deg hnot huniq hxy hvx hvy hnbv
  obtain ⟨R, hRpath, hRhead, hRlast, hRsub, _⟩ :=
    exists_shortest_path_in (adj_ne hvx).symm (adj_ne hvy).symm hreach_xy
  -- Split `R = x :: z :: t` (so `G.Adj x z`, `z ≠ v`, and `z` is reachable from `y` in `G - {v, x}`!)
  obtain ⟨z, t_r, hR_cons⟩ : ∃ z t_r, R = x :: z :: t_r := by
    cases R with
    | nil => simp at hRhead
    | cons a rest =>
      simp only [List.head?_cons, Option.some.injEq] at hRhead; subst hRhead
      cases rest with
      | nil => simp at hRlast; exact absurd hRlast hxy
      | cons b t => exact ⟨b, t, rfl⟩
  have hxz : G.Adj x z := (hR_cons ▸ hRpath.2.2).1
  have hzv : z ≠ v := hRsub z (by rw [hR_cons]; simp)
  have hzx : z ≠ x := (adj_ne hxz).symm
  have hvy_ne : v ≠ y := adj_ne hvy
  -- `z` is reachable from `v` in `G - x` via `z :: t_r` (to `y`) + edge `yv`!
  have hv_reach_z : (G.induce ({x}ᶜ : Set V)).Reachable ⟨v, adj_ne hvx⟩ ⟨z, hzx⟩ := by
    have hx_not_tail : x ∉ z :: t_r := fun hx =>
      (List.nodup_cons.mp (hR_cons ▸ hRpath.2.1)).1 hx
    have hreach_list : ∀ (L : List V) (hL : AdjChain G L) (hxL : x ∉ L) (a b : V)
        (ha : a ∈ L) (hb : b ∈ L),
        (G.induce ({x}ᶜ : Set V)).Reachable ⟨a, fun h => hxL (h ▸ ha)⟩ ⟨b, fun h => hxL (h ▸ hb)⟩ := by
      intro L hL hxL
      induction L with
      | nil => intro _ _ ha; simp at ha
      | cons p t ih =>
        cases t with
        | nil =>
          intro a b ha hb
          simp only [List.mem_singleton] at ha hb
          subst ha; subst hb; exact SimpleGraph.Reachable.refl _
        | cons q t' =>
          have hx_tail : x ∉ q :: t' := fun h => hxL (List.mem_cons_of_mem p h)
          have hstep : (G.induce ({x}ᶜ : Set V)).Adj
              ⟨p, fun h => hxL (h ▸ List.mem_cons_self ..)⟩
              ⟨q, fun h => hx_tail (h ▸ List.mem_cons_self ..)⟩ := hL.1
          have hreach_q : ∀ u (hu : u ∈ p :: q :: t'),
              (G.induce ({x}ᶜ : Set V)).Reachable
                ⟨q, fun h => hx_tail (h ▸ List.mem_cons_self ..)⟩
                ⟨u, fun h => hxL (h ▸ hu)⟩ := by
            intro u hu
            rw [List.mem_cons] at hu
            rcases hu with rfl | hu'
            · exact hstep.symm.reachable
            · exact ih hL.2 hx_tail q u (List.mem_cons_self ..) hu'
          intro a b ha hb
          exact (hreach_q a ha).symm.trans (hreach_q b hb)
    have hy_in_tail : y ∈ z :: t_r := by
      have hlast' : (z :: t_r).getLast? = some y := by
        rw [hR_cons, show x :: z :: t_r = [x] ++ (z :: t_r) from rfl,
            List.getLast?_append_of_ne_nil _ (List.cons_ne_nil z t_r)] at hRlast
        exact hRlast
      exact List.mem_of_getLast? hlast'
    have hzy : (G.induce ({x}ᶜ : Set V)).Reachable ⟨z, hzx⟩ ⟨y, hxy.symm⟩ :=
      hreach_list (z :: t_r) (hR_cons ▸ hRpath.2.2).2 hx_not_tail z y (List.mem_cons_self ..) hy_in_tail
    have hvy_step : (G.induce ({x}ᶜ : Set V)).Adj ⟨v, adj_ne hvx⟩ ⟨y, hxy.symm⟩ := hvy
    exact hvy_step.reachable.trans hzy.symm
  -- Enumerate the 3 neighbors of `x`: `nbhd G x = {v, z, w}`!
  obtain ⟨u1, u2, hu12, hu1v, hu2v, hxu1, hxu2, hnbx0⟩ := deg3_nbhd_eq hdx3 (adj_symm hvx)
  have hz_or : z = u1 ∨ z = u2 := by
    have : z ∈ nbhd G x := mem_nbhd.mpr hxz
    rw [hnbx0] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    exact this.resolve_left hzv
  obtain ⟨w, hzw, hwv, hxw, hnbx⟩ :
      ∃ w : V, z ≠ w ∧ w ≠ v ∧ G.Adj x w ∧ nbhd G x = {v, z, w} := by
    rcases hz_or with rfl | rfl
    · exact ⟨u2, hu12, hu2v, hxu2, hnbx0⟩
    · refine ⟨u1, hu12.symm, hu1v, hxu1, ?_⟩
      rw [hnbx0]; ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hwx : w ≠ x := (adj_ne hxw).symm
  -- Every vertex `u ≠ x` is reachable in `G - x` from SOME neighbor of `x` (by `G.Connected`!)
  have hreach_nb_x : ∀ (u : V) (hux : u ≠ x),
      (G.induce ({x}ᶜ : Set V)).Reachable ⟨v, adj_ne hvx⟩ ⟨u, hux⟩ ∨
      (G.induce ({x}ᶜ : Set V)).Reachable ⟨w, hwx⟩ ⟨u, hux⟩ := by
    intro u hux
    have hreach_univ : (G.induce (Set.univ : Set V)).Reachable ⟨u, Set.mem_univ u⟩ ⟨x, Set.mem_univ x⟩ := by
      obtain ⟨wx⟩ := hconn u x
      have hlift : ∀ {a b : V} (wa : G.Walk a b),
          (G.induce (Set.univ : Set V)).Reachable ⟨a, Set.mem_univ a⟩ ⟨b, Set.mem_univ b⟩ := by
        intro a b wa; induction wa with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a₁ a₂ a₃ hadj _ ih =>
          have hstep : (G.induce (Set.univ : Set V)).Adj ⟨a₁, Set.mem_univ a₁⟩ ⟨a₂, Set.mem_univ a₂⟩ := hadj
          exact hstep.reachable.trans ih
      exact hlift wx
    obtain ⟨P, hPpath, hPhead, hPlast, _, _⟩ :=
      exists_shortest_path_in (Set.mem_univ u) (Set.mem_univ x) hreach_univ
    -- `P = ... ++ [p, x]` where `x ∉ ... ++ [p]` and `G.Adj p x`, so `p ∈ {v, z, w}`!
    obtain ⟨A, last, hAl⟩ := exists_snoc hPpath.1
    have hlastx : last = x := by rw [hAl, List.getLast?_concat] at hPlast; exact Option.some.inj hPlast
    subst last
    have hA_ne : A ≠ [] := by
      intro hnil; subst hnil; rw [hAl] at hPhead
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hPhead
      exact hux hPhead.symm
    obtain ⟨A', p, rfl⟩ := exists_snoc hA_ne
    have hP_eq : P = (A' ++ [p]) ++ [x] := hAl
    have hx_notA : x ∉ A' ++ [p] := fun hx =>
      (List.nodup_append.mp (hP_eq ▸ hPpath.2.1)).2.2 x hx x (by simp) rfl
    have hA_ac : AdjChain G (A' ++ [p]) := adjChain_of_append_left (hP_eq ▸ hPpath.2.2)
    have hpx : G.Adj p x := by
      have h1 : P = A' ++ p :: [x] := by simp [hP_eq]
      exact ((adjChain_append_cons A' p [x]).mp (h1 ▸ hPpath.2.2)).2.1
    have huA : u ∈ A' ++ [p] := by
      have h1 : (A' ++ [p]).head? = some u := by
        rw [hP_eq] at hPhead
        rwa [List.head?_append_of_ne_nil _ (by simp)] at hPhead
      exact List.mem_of_head? h1
    have hpA : p ∈ A' ++ [p] := by simp
    -- Reachability from `p` to `u` inside `G - x`
    have hreach_pu : (G.induce ({x}ᶜ : Set V)).Reachable ⟨p, adj_ne hpx⟩ ⟨u, hux⟩ := by
      have hrl : ∀ (L : List V) (hL : AdjChain G L) (hxL : x ∉ L) (a b : V)
          (ha : a ∈ L) (hb : b ∈ L),
          (G.induce ({x}ᶜ : Set V)).Reachable ⟨a, fun h => hxL (h ▸ ha)⟩ ⟨b, fun h => hxL (h ▸ hb)⟩ := by
        intro L hL hxL; induction L with
        | nil => intro _ _ ha; simp at ha
        | cons a1 t ih =>
          cases t with
          | nil =>
            intro a b ha hb; simp only [List.mem_singleton] at ha hb
            subst ha; subst hb; exact SimpleGraph.Reachable.refl _
          | cons a2 t' =>
            have hxt : x ∉ a2 :: t' := fun h => hxL (List.mem_cons_of_mem a1 h)
            have hstep : (G.induce ({x}ᶜ : Set V)).Adj
                ⟨a1, fun h => hxL (h ▸ List.mem_cons_self ..)⟩
                ⟨a2, fun h => hxt (h ▸ List.mem_cons_self ..)⟩ := hL.1
            have hrq : ∀ q (hq : q ∈ a1 :: a2 :: t'),
                (G.induce ({x}ᶜ : Set V)).Reachable
                  ⟨a2, fun h => hxt (h ▸ List.mem_cons_self ..)⟩
                  ⟨q, fun h => hxL (h ▸ hq)⟩ := by
              intro q hq; rw [List.mem_cons] at hq
              rcases hq with rfl | hq'; exact hstep.symm.reachable
              exact ih hL.2 hxt a2 q (List.mem_cons_self ..) hq'
            intro a b ha hb; exact (hrq a ha).symm.trans (hrq b hb)
      exact hrl (A' ++ [p]) hA_ac hx_notA p u hpA huA
    have hp_nb : p ∈ nbhd G x := mem_nbhd.mpr (adj_symm hpx)
    rw [hnbx] at hp_nb; simp only [Finset.mem_insert, Finset.mem_singleton] at hp_nb
    rcases hp_nb with rfl | rfl | rfl
    · exact Or.inl hreach_pu
    · exact Or.inl (hv_reach_z.trans hreach_pu)
    · exact Or.inr hreach_pu
  -- Now if `v` and `w` ARE reachable in `G - x`, then `G - x` is connected!
  by_cases hvw_reach : (G.induce ({x}ᶜ : Set V)).Reachable ⟨v, adj_ne hvx⟩ ⟨w, hwx⟩
  · have : Nonempty ({x}ᶜ : Set V) := ⟨⟨v, adj_ne hvx⟩⟩
    refine ⟨fun a b => ?_⟩
    have ha : (G.induce ({x}ᶜ : Set V)).Reachable ⟨v, adj_ne hvx⟩ a := by
      rcases hreach_nb_x a.val a.property with h | h
      · exact h
      · exact hvw_reach.trans h
    have hb : (G.induce ({x}ᶜ : Set V)).Reachable ⟨v, adj_ne hvx⟩ b := by
      rcases hreach_nb_x b.val b.property with h | h
      · exact h
      · exact hvw_reach.trans h
    exact ha.symm.trans hb
  · -- Otherwise `G - x` splits into `A` (containing `v, z`) and `B` (containing `w`) → contradiction!
    exfalso
    let Sx : Finset V := Finset.univ.erase x
    let A : Finset V := Sx.filter (fun u =>
      ∃ hux : u ≠ x, (G.induce ({x}ᶜ : Set V)).Reachable ⟨v, adj_ne hvx⟩ ⟨u, hux⟩)
    let B : Finset V := Sx \ A
    have hA_sub : A ⊆ Sx := Finset.filter_subset _ _
    have hdisjAB : Disjoint A B := disjoint_sdiff_self_right
    have hunionAB : A ∪ B = Sx := Finset.union_sdiff_of_subset hA_sub
    have hvA : v ∈ A := Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨adj_ne hvx, Finset.mem_univ v⟩, adj_ne hvx, SimpleGraph.Reachable.refl _⟩
    have hzA : z ∈ A := Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨hzx, Finset.mem_univ z⟩, hzx, hv_reach_z⟩
    have hwB : w ∈ B := Finset.mem_sdiff.mpr
      ⟨Finset.mem_erase.mpr ⟨hwx, Finset.mem_univ w⟩, fun h => by
        obtain ⟨_, _, hr⟩ := Finset.mem_filter.mp h; exact hvw_reach hr⟩
    have hx_notA : x ∉ A := fun hx => (Finset.notMem_erase x Finset.univ) (hA_sub hx)
    have hx_notB : x ∉ B := fun hx => (Finset.notMem_erase x Finset.univ) (Finset.sdiff_subset hx)
    have hv_notB : v ∉ B := fun hv => Finset.disjoint_left.mp hdisjAB hvA hv
    have hnoAB : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
      intro a ha b hb hab
      obtain ⟨_, hax, hra⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbSx, hbnot⟩ := Finset.mem_sdiff.mp hb
      have hbx : b ≠ x := (Finset.mem_erase.mp hbSx).1
      have hstep : (G.induce ({x}ᶜ : Set V)).Adj ⟨a, hax⟩ ⟨b, hbx⟩ := hab
      exact hbnot (Finset.mem_filter.mpr ⟨hbSx, hbx, hra.trans hstep.reachable⟩)
    have hyA : y ∈ A := by
      have hySx : y ∈ Sx := Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
      rw [← hunionAB, Finset.mem_union] at hySx
      exact hySx.resolve_right (fun hyB => hnoAB v hvA y hyB hvy)
    let Bx := insert x B
    have hBx_card : Bx.card = B.card + 1 := Finset.card_insert_of_notMem hx_notB
    have hcard_tot : A.card + B.card + 1 = Fintype.card V := by
      have h1 := congrArg Finset.card hunionAB
      rw [Finset.card_union_of_disjoint hdisjAB] at h1
      have h2 : Sx.card + 1 = Fintype.card V := by
        dsimp only [Sx]; rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
        have := Fintype.card_pos_iff.mpr ⟨x⟩; omega
      omega
    -- `H1 := restrictGraph G A`, `H2 := restrictGraph G Bx`, `Q1 := [v, x]`, `Q2 := [x, z]`!
    let H1 := restrictGraph G A
    let H2 := restrictGraph G Bx
    let Q1 : List V := [v, x]
    let Q2 : List V := [x, z]
    have hQ1 : IsPathList G Q1 := ⟨by simp [Q1], by simp [Q1, adj_ne hvx], ⟨hvx, trivial⟩⟩
    have hQ2 : IsPathList G Q2 := ⟨by simp [Q2], by simp [Q2, adj_ne hxz], ⟨hxz, trivial⟩⟩
    have hH1_degv : deg H1 v = 1 := by
      rw [deg_eq_one_iff]
      refine ⟨y, ⟨hvy, hvA, hyA⟩, ?_⟩
      intro u ⟨hvu, _, huA⟩
      have : u ∈ nbhd G v := mem_nbhd.mpr hvu
      rw [hnbv] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact absurd huA hx_notA
      · rfl
    have hH2_degx : deg H2 x = 1 := by
      rw [deg_eq_one_iff]
      refine ⟨w, ⟨hxw, Finset.mem_insert_self x B, Finset.mem_insert_of_mem hwB⟩, ?_⟩
      intro u ⟨hxu, _, huBx⟩
      have : u ∈ nbhd G x := mem_nbhd.mpr hxu
      rw [hnbx] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl
      · exfalso; simp only [Bx, Finset.mem_insert] at huBx
        rcases huBx with h | h; exact adj_ne hvx h; exact hv_notB h
      · exfalso; simp only [Bx, Finset.mem_insert] at huBx
        rcases huBx with h | h; exact hzx h; exact Finset.disjoint_left.mp hdisjAB hzA h
      · rfl
    have hH1_noTri : ¬ HasTriComp H1 := by
      rintro ⟨a, b, c, hT⟩
      have hv_notT : v ∉ ({a, b, c} : Finset V) := fun hvT => by
        have := deg_eq_two_of_isTriComp hT hvT; omega
      have hsubA : ∀ u ∈ ({a, b, c} : Finset V), u ∈ A := fun u hu => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact hT.1.2.2.2.1.2.1
        · exact hT.1.2.2.2.2.1.2.1
        · exact hT.1.2.2.2.2.2.2.1
      have hex_ne : ∃ u ∈ ({a, b, c} : Finset V), u ≠ z := by
        by_cases ha : a = z
        · exact ⟨b, by simp, ha ▸ hT.1.1.symm⟩
        · exact ⟨a, by simp, ha⟩
      obtain ⟨u, huT, huz⟩ := hex_ne
      have huA : u ∈ A := hsubA u huT
      have huv : u ≠ v := fun h => hv_notT (h ▸ huT)
      have hd3 : 3 ≤ deg G u := huniq u huv
      have hd2 : deg H1 u = 2 := deg_eq_two_of_isTriComp hT huT
      have hnb_sub : nbhd G u ⊆ nbhd H1 u := by
        intro q hq; rw [mem_nbhd] at hq ⊢
        refine ⟨hq, huA, ?_⟩
        by_cases hqx : q = x
        · subst q
          have : u ∈ nbhd G x := mem_nbhd.mpr (adj_symm hq)
          rw [hnbx] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl
          · exact absurd rfl huv
          · exact absurd rfl huz
          · exact absurd hwB (Finset.disjoint_left.mp hdisjAB huA)
        · have hqSx : q ∈ Sx := Finset.mem_erase.mpr ⟨hqx, Finset.mem_univ q⟩
          rw [← hunionAB, Finset.mem_union] at hqSx
          exact hqSx.resolve_right (fun hqB => hnoAB u huA q hqB hq)
      have hle : deg G u ≤ deg H1 u := Finset.card_le_card hnb_sub
      omega
    have hH2_noTri : ¬ HasTriComp H2 := by
      refine no_triComp_restrict_deg1_and_one_exit (s₀ := w) huniq
        (fun hv => by simp only [Bx, Finset.mem_insert] at hv; rcases hv with h | h; exact adj_ne hvx h; exact hv_notB h)
        (by omega : deg H2 x ≤ 1) ?_
      intro u huBx hux _ q huq
      have huB : u ∈ B := by simp only [Bx, Finset.mem_insert] at huBx; exact huBx.resolve_left hux
      by_cases hqx : q = x
      · exact hqx ▸ Finset.mem_insert_self x B
      · have hqSx : q ∈ Sx := Finset.mem_erase.mpr ⟨hqx, Finset.mem_univ q⟩
        rw [← hunionAB, Finset.mem_union] at hqSx
        rcases hqSx with hqA | hqB
        · exact absurd (adj_symm huq) (hnoAB q hqA u huB)
        · exact Finset.mem_insert_of_mem hqB
    have hA_ge2 : 2 ≤ A.card := by
      have hsub : ({v, z} : Finset V) ⊆ A := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl; exact hvA; exact hzA
      have := Finset.card_le_card hsub; rw [Finset.card_pair hzv.symm] at this; exact this
    have hH1_lt : (noniso H1).card < Fintype.card V := by
      have hsub : noniso H1 ⊆ A := fun u hu => (mem_noniso.mp hu).choose_spec.2.1
      have := Finset.card_le_card hsub; omega
    have hH2_lt : (noniso H2).card < Fintype.card V := by
      have hsub : noniso H2 ⊆ Bx := fun u hu => (mem_noniso.mp hu).choose_spec.2.1
      have := Finset.card_le_card hsub; omega
    obtain ⟨Ps1, hPs1len, hPs1⟩ := obs1_subgraph_decomp ihN (is2Deg_mono (restrictGraph_le A) h2deg) hH1_noTri hH1_lt
    obtain ⟨Ps2, hPs2len, hPs2⟩ := obs1_subgraph_decomp ihN (is2Deg_mono (restrictGraph_le Bx) h2deg) hH2_noTri hH2_lt
    change Ps1.length ≤ (noniso H1).card / 2 at hPs1len
    change Ps2.length ≤ (noniso H2).card / 2 at hPs2len
    have hPs1_le : Ps1.length ≤ A.card / 2 := by
      have hsub : noniso H1 ⊆ A := fun u hu => (mem_noniso.mp hu).choose_spec.2.1
      have := Finset.card_le_card hsub; omega
    have hPs2_le : Ps2.length ≤ (B.card + 1) / 2 := by
      have hsub : noniso H2 ⊆ Bx := fun u hu => (mem_noniso.mp hu).choose_spec.2.1
      have := Finset.card_le_card hsub; omega
    have hH1_inf_Q1 : H1 ⊓ listGraph G Q1 = ⊥ := by
      ext p q; simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false]
      rintro ⟨⟨_, hpA, hqA⟩, hQ'⟩
      have hm : s(p, q) = s(v, x) := by simpa [Q1, listEdges] using hQ'.2
      rw [Sym2.eq_iff] at hm
      rcases hm with ⟨_, rfl⟩ | ⟨rfl, _⟩; exact hx_notA hqA; exact hx_notA hpA
    have hnoR1 : ∀ u ∈ Q1.tail, ¬ H1.Reachable v u := by
      intro u hu; simp only [Q1, List.tail_cons, List.mem_singleton] at hu; subst hu
      exact not_reachable_of_closed (fun _ _ _ h => h.2.2) hvA hx_notA
    obtain ⟨Ps1', hPs1'len, hPs1'⟩ :=
      extend_deg1_endpoint (restrictGraph_le A) hPs1 hH1_degv hQ1 rfl hH1_inf_Q1 hnoR1
    have hz_notBx : z ∉ Bx := by
      simp only [Bx, Finset.mem_insert]; rintro (h | h)
      · exact hzx h
      · exact Finset.disjoint_left.mp hdisjAB hzA h
    have hH2_inf_Q2 : H2 ⊓ listGraph G Q2 = ⊥ := by
      ext p q; simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false]
      rintro ⟨⟨_, hpBx, hqBx⟩, hQ'⟩
      have hm : s(p, q) = s(x, z) := by simpa [Q2, listEdges] using hQ'.2
      rw [Sym2.eq_iff] at hm
      rcases hm with ⟨_, rfl⟩ | ⟨rfl, _⟩; exact hz_notBx hqBx; exact hz_notBx hpBx
    have hnoR2 : ∀ u ∈ Q2.tail, ¬ H2.Reachable x u := by
      intro u hu; simp only [Q2, List.tail_cons, List.mem_singleton] at hu; subst hu
      exact not_reachable_of_closed (fun _ _ _ h => h.2.2) (Finset.mem_insert_self x B) hz_notBx
    obtain ⟨Ps2', hPs2'len, hPs2'⟩ :=
      extend_deg1_endpoint (restrictGraph_le Bx) hPs2 hH2_degx hQ2 rfl hH2_inf_Q2 hnoR2
    have hD1 : HasDecomp (H1 ⊔ listGraph G Q1) (A.card / 2) := ⟨Ps1', by omega, hPs1'⟩
    have hD2 : HasDecomp (H2 ⊔ listGraph G Q2) ((B.card + 1) / 2) := ⟨Ps2', by omega, hPs2'⟩
    have hinf_all : (H1 ⊔ listGraph G Q1) ⊓ (H2 ⊔ listGraph G Q2) = ⊥ := by
      ext p q; simp only [SimpleGraph.inf_adj, SimpleGraph.sup_adj, SimpleGraph.bot_adj, iff_false]
      rintro ⟨(⟨_, hpA, hqA⟩ | h1), (⟨_, hpBx, hqBx⟩ | h2)⟩
      · simp only [Bx, Finset.mem_insert] at hpBx
        rcases hpBx with rfl | hpB; exact hx_notA hpA; exact Finset.disjoint_left.mp hdisjAB hpA hpB
      · have hm : s(p, q) = s(x, z) := by simpa [Q2, listEdges] using h2.2
        rw [Sym2.eq_iff] at hm
        rcases hm with ⟨rfl, _⟩ | ⟨_, rfl⟩; exact hx_notA hpA; exact hx_notA hqA
      · have hm : s(p, q) = s(v, x) := by simpa [Q1, listEdges] using h1.2
        rw [Sym2.eq_iff] at hm
        rcases hm with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · simp only [Bx, Finset.mem_insert] at hpBx
          rcases hpBx with h | h; exact adj_ne hvx h; exact hv_notB h
        · simp only [Bx, Finset.mem_insert] at hqBx
          rcases hqBx with h | h; exact adj_ne hvx h; exact hv_notB h
      · have hm1 : s(p, q) = s(v, x) := by simpa [Q1, listEdges] using h1.2
        have hm2 : s(p, q) = s(x, z) := by simpa [Q2, listEdges] using h2.2
        rw [hm1, Sym2.eq_iff] at hm2
        rcases hm2 with ⟨h, _⟩ | ⟨h, _⟩; exact adj_ne hvx h; exact hzv.symm h
    have hsup_all : (H1 ⊔ listGraph G Q1) ⊔ (H2 ⊔ listGraph G Q2) = G := by
      ext p q; simp only [SimpleGraph.sup_adj]
      constructor
      · rintro ((h | h) | (h | h)) <;> exact h.1
      · intro hpq
        by_cases hpx : p = x
        · subst p
          have : q ∈ nbhd G x := mem_nbhd.mpr hpq
          rw [hnbx] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl
          · exact Or.inl (Or.inr ⟨hpq, by simp [Q1, listEdges, Sym2.eq_swap]⟩)
          · exact Or.inr (Or.inr ⟨hpq, by simp [Q2, listEdges]⟩)
          · exact Or.inr (Or.inl ⟨hpq, Finset.mem_insert_self x B, Finset.mem_insert_of_mem hwB⟩)
        · by_cases hqx : q = x
          · subst q
            have : p ∈ nbhd G x := mem_nbhd.mpr (adj_symm hpq)
            rw [hnbx] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl | rfl
            · exact Or.inl (Or.inr ⟨hpq, by simp [Q1, listEdges]⟩)
            · exact Or.inr (Or.inr ⟨hpq, by simp [Q2, listEdges, Sym2.eq_swap]⟩)
            · exact Or.inr (Or.inl ⟨hpq, Finset.mem_insert_of_mem hwB, Finset.mem_insert_self x B⟩)
          · have hpAB : p ∈ A ∨ p ∈ B := by
              have : p ∈ Sx := Finset.mem_erase.mpr ⟨hpx, Finset.mem_univ p⟩
              rwa [← hunionAB, Finset.mem_union] at this
            have hqAB : q ∈ A ∨ q ∈ B := by
              have : q ∈ Sx := Finset.mem_erase.mpr ⟨hqx, Finset.mem_univ q⟩
              rwa [← hunionAB, Finset.mem_union] at this
            rcases hpAB with hpA | hpB <;> rcases hqAB with hqA | hqB
            · exact Or.inl (Or.inl ⟨hpq, hpA, hqA⟩)
            · exact absurd hpq (hnoAB p hpA q hqB)
            · exact absurd (adj_symm hpq) (hnoAB q hqA p hpB)
            · exact Or.inr (Or.inl ⟨hpq, Finset.mem_insert_of_mem hpB, Finset.mem_insert_of_mem hqB⟩)
    have hcomb := hasDecomp_sup hinf_all hD1 hD2
    rw [hsup_all] at hcomb
    exact hnot (hasDecomp_mono_k (by omega) hcomb)

/-- **Final Case 1:** If a degree-3 neighbor `x` of `v` (not a cut vertex) has a neighbor `z ≠ v`
with `deg G z = 3`, then `HasDecomp G (Fintype.card V / 2)`! -/
private lemma final_case1 {V : Type} [Fintype V] {G : SimpleGraph V}
    (ihN : IHAt (Fintype.card V)) (h2deg : Is2Deg G)
    {v x y z : V} (huniq : ∀ u, u ≠ v → 3 ≤ deg G u)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hdv2 : deg G v = 2)
    (hdx3 : deg G x = 3) (hx_conn : (G.induce ({x}ᶜ : Set V)).Connected)
    (hxz : G.Adj x z) (hzv : z ≠ v) (hdz3 : deg G z = 3) :
    HasDecomp G (Fintype.card V / 2) := by
  have hzx : z ≠ x := (adj_ne hxz).symm
  obtain ⟨P', hP'path, hP'head, hP'last, hP'sub, hP'min⟩ :=
    exists_shortest_path_in hzx (adj_ne hvx) (hx_conn ⟨z, hzx⟩ ⟨v, adj_ne hvx⟩)
  have hx_not_P' : x ∉ P' := fun hx => hP'sub x hx rfl
  -- Split `P' = z :: z₁ :: t_p` and `P' = A_p ++ [v₁, v]`
  obtain ⟨z₁, t_p, hP'_cons⟩ : ∃ z₁ t_p, P' = z :: z₁ :: t_p := by
    cases P' with
    | nil => simp at hP'head
    | cons a rest =>
      simp only [List.head?_cons, Option.some.injEq] at hP'head; subst hP'head
      cases rest with
      | nil => simp at hP'last; exact absurd hP'last hzv
      | cons b t => exact ⟨b, t, rfl⟩
  obtain ⟨A_p, v₁, hP'_snoc⟩ : ∃ A_p v₁, P' = A_p ++ [v₁, v] := by
    obtain ⟨A, last, hAl⟩ := exists_snoc hP'path.1
    have hlv : last = v := by rw [hAl, List.getLast?_concat] at hP'last; exact Option.some.inj hP'last
    subst hlv
    have hA_ne : A ≠ [] := by
      intro hnil; subst hnil; rw [hAl] at hP'head
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hP'head
      exact hzv hP'head.symm
    obtain ⟨A_p, v₁, rfl⟩ := exists_snoc hA_ne
    exact ⟨A_p, v₁, by simpa using hAl⟩
  have hzz₁ : G.Adj z z₁ := (hP'_cons ▸ hP'path.2.2).1
  have hz₁x : z₁ ≠ x := fun h => hx_not_P' (by rw [hP'_cons, h]; simp)
  -- Pick the 3rd neighbor `t` of `z` (`t ≠ x`, `t ≠ z₁`)!
  obtain ⟨b₁, b₂, hb12, hb1x, hb2x, hzb1, hzb2, hnbz⟩ := deg3_nbhd_eq hdz3 (adj_symm hxz)
  have hz₁_or : z₁ = b₁ ∨ z₁ = b₂ := by
    have : z₁ ∈ nbhd G z := mem_nbhd.mpr hzz₁
    rw [hnbz] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    exact this.resolve_left hz₁x
  obtain ⟨t, htx, htz₁, hzt⟩ : ∃ t : V, t ≠ x ∧ t ≠ z₁ ∧ G.Adj z t := by
    rcases hz₁_or with rfl | rfl
    · exact ⟨b₂, hb2x, hb12.symm, hzb2⟩
    · exact ⟨b₁, hb1x, hb12, hzb1⟩
  have ht_not_P' : t ∉ P' := by
    intro htP
    obtain ⟨t', ht'⟩ := shortest_path_head_nb hP'path hP'head hP'last hP'sub hP'min hzt htP
    rw [hP'_cons] at ht'
    exact htz₁ (List.cons.inj (List.cons.inj ht').2).1.symm
  -- `Q = [x, z]` (`G' = G \ listGraph G Q`, no triComp by `no_triComp_of_Q2`), `P = t :: (P' ++ [x])`!
  let Q : List V := [x, z]
  have hQ : IsPathList G Q := ⟨by simp [Q], by simp [Q, adj_ne hxz], ⟨hxz, trivial⟩⟩
  have hG'_noTri : ¬ HasTriComp (G \ listGraph G Q) := no_triComp_of_Q2 huniq hxz
  let P : List V := t :: (P' ++ [x])
  have hP_G : IsPathList G P := by
    refine ⟨by simp [P], ?_, ?_⟩
    · refine List.nodup_cons.mpr ⟨?_, ?_⟩
      · simp [ht_not_P', htx]
      · rw [List.nodup_append]
        exact ⟨hP'path.2.1, List.nodup_singleton x, fun p hp q hq heq => by
          simp only [List.mem_singleton] at hq; subst hq; exact hx_not_P' (heq ▸ hp)⟩
    · have h1 : AdjChain G (t :: P') := by rw [hP'_cons]; exact ⟨adj_symm hzt, hP'_cons ▸ hP'path.2.2⟩
      have hP2 : P = (t :: A_p ++ [v₁]) ++ v :: [x] := by simp [P, hP'_snoc]
      rw [hP2, adjChain_append_cons]
      exact ⟨by simpa [hP'_snoc] using h1, hvx, trivial⟩
  have hP_G' : IsPathList (G \ listGraph G Q) P := by
    refine ⟨hP_G.1, hP_G.2.1, ?_⟩
    have haux : ∀ M : List V, AdjChain G M → (∀ e ∈ listEdges M, e ∉ listEdges Q) →
        AdjChain (G \ listGraph G Q) M := by
      intro M hM hdisj; induction M with
      | nil => trivial
      | cons a rest ih =>
        cases rest with
        | nil => trivial
        | cons b rest' =>
          refine ⟨⟨hM.1, fun hQ' => hdisj s(a, b) (by simp [listEdges]) hQ'.2⟩,
                  ih hM.2 (fun e he => hdisj e (by simp [listEdges, he]))⟩
    refine haux P hP_G.2.2 (fun e heP heQ => ?_)
    have he_eq : e = s(x, z) := by simpa [Q, listEdges] using heQ
    subst he_eq
    have hP_split : s(x, z) = s(t, z) ∨ s(x, z) ∈ listEdges P' ∨ s(x, z) = s(v, x) := by
      have h1 : P = t :: P' ++ [x] := rfl
      have h2 : P = (t :: A_p ++ [v₁]) ++ v :: [x] := by simp [P, hP'_snoc]
      rw [h2, listEdges_append_cons] at heP
      have h3 : t :: A_p ++ [v₁] ++ [v] = t :: P' := by simp [hP'_snoc]
      rw [h3] at heP
      simp only [List.mem_append, listEdges, List.mem_singleton] at heP
      rcases heP with hL | hR
      · rw [hP'_cons] at hL
        change s(x, z) ∈ s(t, z) :: listEdges (z :: z₁ :: t_p) at hL
        rw [List.mem_cons] at hL
        rcases hL with h | h; exact Or.inl h; exact Or.inr (Or.inl (by rwa [hP'_cons]))
      · exact Or.inr (Or.inr hR)
    rcases hP_split with heq | hmem | heq
    · rw [Sym2.eq_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨h, _⟩; exact htx.symm h; exact hzx.symm h
    · exact hx_not_P' (mem_of_mem_listEdges hmem).1
    · rw [Sym2.eq_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨_, h⟩; exact (adj_ne hvx).symm h; exact hzv h
  let K := listGraph G Q
  let G' := G \ K
  let G'' := G' \ listGraph G' P
  have hK_v : deg K v = 0 := deg_listGraph_not_mem (by simp [Q, adj_ne hvx, hzv.symm])
  have hK_z : deg K z = 1 := by
    have : Q = [] ++ [x, z] := rfl
    rw [show K = listGraph G ([] ++ [x, z]) from rfl]
    exact deg_listGraph_last (this ▸ hQ)
  have hK_x : deg K x = 1 := deg_listGraph_head hQ
  have hP_v : deg (listGraph G' P) v = 2 := by
    have hPeq : P = (t :: A_p) ++ [v₁, v, x] ++ [] := by simp [P, hP'_snoc]
    rw [show listGraph G' P = listGraph G' ((t :: A_p) ++ [v₁, v, x] ++ []) from by rw [hPeq]]
    exact deg_listGraph_internal (hPeq ▸ hP_G')
  have hP_z : deg (listGraph G' P) z = 2 := by
    have hPeq : P = [] ++ [t, z, z₁] ++ (t_p ++ [x]) := by simp [P, hP'_cons]
    rw [show listGraph G' P = listGraph G' ([] ++ [t, z, z₁] ++ (t_p ++ [x])) from by rw [hPeq]]
    exact deg_listGraph_internal (hPeq ▸ hP_G')
  have hP_x : deg (listGraph G' P) x = 1 := by
    have hPeq : P = (t :: A_p ++ [v₁]) ++ [v, x] := by simp [P, hP'_snoc]
    rw [show listGraph G' P = listGraph G' ((t :: A_p ++ [v₁]) ++ [v, x]) from by rw [hPeq]]
    exact deg_listGraph_last (hPeq ▸ hP_G')
  have hv0 : deg G'' v = 0 := by
    have h1 := deg_sdiff (listGraph_le (G := G) Q) v
    have h2 := deg_sdiff (listGraph_le (G := G') P) v
    change deg G' v + deg K v = deg G v at h1
    change deg G'' v + deg (listGraph G' P) v = deg G' v at h2
    omega
  have hz0 : deg G'' z = 0 := by
    have h1 := deg_sdiff (listGraph_le (G := G) Q) z
    have h2 := deg_sdiff (listGraph_le (G := G') P) z
    change deg G' z + deg K z = deg G z at h1
    change deg G'' z + deg (listGraph G' P) z = deg G' z at h2
    omega
  have hx1 : deg G'' x = 1 := by
    have h1 := deg_sdiff (listGraph_le (G := G) Q) x
    have h2 := deg_sdiff (listGraph_le (G := G') P) x
    change deg G' x + deg K x = deg G x at h1
    change deg G'' x + deg (listGraph G' P) x = deg G' x at h2
    omega
  have hnoReach : ∀ u ∈ Q.tail, ¬ G''.Reachable x u := by
    intro u hu; simp only [Q, List.tail_cons, List.mem_singleton] at hu; subst hu
    exact not_reachable_of_deg_zero hzx.symm hz0
  exact decomp_via_path_and_extend ihN h2deg hQ rfl hG'_noTri hP_G' hzv.symm hv0 hz0 hx1 hnoReach

/-- **Final Case 2.1:** `deg G x = 3`, `deg G y = 3`, and neither `x` nor `y` has a deg-3
neighbor other than `v`! -/
private lemma final_case2_1 {V : Type} [Fintype V] {G : SimpleGraph V}
    (hcard_gt : 3 < Fintype.card V) (ihN : IHAt (Fintype.card V)) (h2deg : Is2Deg G)
    {v x y : V} (huniq : ∀ u, u ≠ v → 3 ≤ deg G u)
    (hxy : x ≠ y) (hvx : G.Adj v x) (hvy : G.Adj v y) (hnbv : nbhd G v = {x, y})
    (hdv2 : deg G v = 2) (hdx3 : deg G x = 3) (hdy3 : deg G y = 3)
    (hno_x : ∀ z, G.Adj x z → z ≠ v → deg G z ≠ 3)
    (hno_y : ∀ z, G.Adj y z → z ≠ v → deg G z ≠ 3) :
    HasDecomp G (Fintype.card V / 2) := by
  have hnot_xy : ¬ G.Adj x y := fun h => hno_x y h (adj_ne hvy).symm hdy3
  -- `S := Finset.univ \ {v, x, y}` is nonempty since `3 < Fintype.card V`!
  let S : Finset V := Finset.univ \ {v, x, y}
  have hSne : S.Nonempty := by
    have h3le : ({v, x, y} : Finset V).card ≤ 3 :=
      le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
    have hcardS : 0 < S.card := by
      have : S.card = (Finset.univ : Finset V).card - ({v, x, y} : Finset V).card := by
        dsimp only [S]; rw [Finset.card_sdiff, Finset.inter_univ]
      rw [Finset.card_univ] at this; omega
    exact Finset.card_pos.mp hcardS
  obtain ⟨z, hzS, hz_card⟩ := h2deg S hSne
  have hzv : z ≠ v := fun h => (Finset.mem_sdiff.mp hzS).2 (by rw [h]; simp)
  have hzx : z ≠ x := fun h => (Finset.mem_sdiff.mp hzS).2 (by rw [h]; simp)
  have hzy : z ≠ y := fun h => (Finset.mem_sdiff.mp hzS).2 (by rw [h]; simp)
  have hnot_zv : ¬ G.Adj z v := fun h => by
    have : z ∈ nbhd G v := mem_nbhd.mpr (adj_symm h)
    rw [hnbv] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl; exact hzx rfl; exact hzy rfl
  have hdz3 : 3 ≤ deg G z := huniq z hzv
  -- Every neighbor of `z` outside `S` is in `{x, y}`!
  have hsub_xy : nbhd G z ⊆ S.filter (G.Adj z) ∪ ({x, y} : Finset V) := by
    intro q hq; rw [mem_nbhd] at hq
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    by_cases hqx : q = x; exact Or.inr (Or.inl hqx)
    by_cases hqy : q = y; exact Or.inr (Or.inr hqy)
    have hqv : q ≠ v := fun h => hnot_zv (h ▸ hq)
    exact Or.inl ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, by simp [hqv, hqx, hqy]⟩, hq⟩
  -- `z` MUST be adjacent to BOTH `x` and `y`!
  have hzx_adj : G.Adj z x := by
    by_contra hnox
    have hsub_y : nbhd G z ⊆ S.filter (G.Adj z) ∪ {y} := by
      intro q hq
      have := hsub_xy hq
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with h | rfl | rfl
      · exact Or.inl h
      · exact absurd (mem_nbhd.mp hq) hnox
      · exact Or.inr rfl
    have hle : deg G z ≤ (S.filter (G.Adj z)).card + 1 :=
      le_trans (Finset.card_le_card hsub_y) (by simpa using Finset.card_union_le (S.filter (G.Adj z)) {y})
    have hdz_eq3 : deg G z = 3 := by omega
    have hzy_adj : G.Adj z y := by
      by_contra hnoy
      have hsub' : nbhd G z ⊆ S.filter (G.Adj z) := by
        intro q hq
        have := hsub_y hq; simp only [Finset.mem_union, Finset.mem_singleton] at this
        exact this.resolve_right (fun h => hnoy (h ▸ mem_nbhd.mp hq))
      have := Finset.card_le_card hsub'; unfold deg at hdz3; omega
    exact hno_y z (adj_symm hzy_adj) hzv hdz_eq3
  have hzy_adj : G.Adj z y := by
    by_contra hnoy
    have hsub_x : nbhd G z ⊆ S.filter (G.Adj z) ∪ {x} := by
      intro q hq
      have := hsub_xy hq
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with h | rfl | rfl
      · exact Or.inl h
      · exact Or.inr rfl
      · exact absurd (mem_nbhd.mp hq) hnoy
    have hle : deg G z ≤ (S.filter (G.Adj z)).card + 1 :=
      le_trans (Finset.card_le_card hsub_x) (by simpa using Finset.card_union_le (S.filter (G.Adj z)) {x})
    exact hno_x z (adj_symm hzx_adj) hzv (by omega)
  -- Pick the 3rd neighbor `w` of `x` (`nbhd G x = {v, z, w}`)!
  obtain ⟨u1, u2, hu12, hu1v, hu2v, hxu1, hxu2, hnbx0⟩ := deg3_nbhd_eq hdx3 (adj_symm hvx)
  have hz_or : z = u1 ∨ z = u2 := by
    have : z ∈ nbhd G x := mem_nbhd.mpr (adj_symm hzx_adj)
    rw [hnbx0] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    exact this.resolve_left hzv
  obtain ⟨w, hzw, hwv, hxw⟩ : ∃ w : V, z ≠ w ∧ w ≠ v ∧ G.Adj x w := by
    rcases hz_or with rfl | rfl
    · exact ⟨u2, hu12, hu2v, hxu2⟩
    · exact ⟨u1, hu12.symm, hu1v, hxu1⟩
  have hwx : w ≠ x := (adj_ne hxw).symm
  have hwy : w ≠ y := fun h => hnot_xy (h ▸ hxw)
  -- `Q = [y, v, x]`, `P = [y, z, x, w]`!
  let Q : List V := [y, v, x]
  have hQ : IsPathList G Q :=
    ⟨by simp [Q], by simp [Q, (adj_ne hvy).symm, hxy.symm, adj_ne hvx],
     ⟨adj_symm hvy, hvx, trivial⟩⟩
  have hG'_noTri : ¬ HasTriComp (G \ listGraph G Q) :=
    no_triComp_of_Q3 huniq (adj_symm hvy) hvx (Or.inr (Or.inl rfl))
  let P : List V := [y, z, x, w]
  have hP_G' : IsPathList (G \ listGraph G Q) P := by
    refine ⟨by simp [P], by simp [P, hzy.symm, hxy.symm, hwy.symm, hzx, hzw, hwx.symm], ?_⟩
    have hne_Q : ∀ a b : V, a ≠ v → b ≠ v → ¬ (listGraph G Q).Adj a b := by
      intro a b hav hbv hQ'
      have hm : s(a, b) = s(y, v) ∨ s(a, b) = s(v, x) := by simpa [Q, listEdges] using hQ'.2
      rcases hm with heq | heq <;> rw [Sym2.eq_iff] at heq
      · rcases heq with ⟨_, h⟩ | ⟨h, _⟩; exact hbv h; exact hav h
      · rcases heq with ⟨h, _⟩ | ⟨_, h⟩; exact hav h; exact hbv h
    exact ⟨⟨adj_symm hzy_adj, hne_Q y z (adj_ne hvy).symm hzv⟩,
           ⟨hzx_adj, hne_Q z x hzv (adj_ne hvx).symm⟩,
           ⟨hxw, hne_Q x w (adj_ne hvx).symm hwv⟩, trivial⟩
  let K := listGraph G Q
  let G' := G \ K
  let G'' := G' \ listGraph G' P
  have hK_v : deg K v = 2 := by
    have : Q = [] ++ [y, v, x] ++ [] := rfl
    rw [show K = listGraph G ([] ++ [y, v, x] ++ []) from rfl]
    exact deg_listGraph_internal (this ▸ hQ)
  have hK_x : deg K x = 1 := by
    have : Q = [y] ++ [v, x] := rfl
    rw [show K = listGraph G ([y] ++ [v, x]) from rfl]
    exact deg_listGraph_last (this ▸ hQ)
  have hK_y : deg K y = 1 := deg_listGraph_head hQ
  have hP_x : deg (listGraph G' P) x = 2 := by
    have : P = [y] ++ [z, x, w] ++ [] := rfl
    rw [show listGraph G' P = listGraph G' ([y] ++ [z, x, w] ++ []) from rfl]
    exact deg_listGraph_internal (this ▸ hP_G')
  have hP_y : deg (listGraph G' P) y = 1 := deg_listGraph_head hP_G'
  have hv0 : deg G'' v = 0 := by
    have h1 := deg_sdiff (listGraph_le (G := G) Q) v
    have h2 := deg_mono (sdiff_le : G'' ≤ G') v
    change deg G' v + deg K v = deg G v at h1
    change deg G'' v ≤ deg G' v at h2
    omega
  have hx0 : deg G'' x = 0 := by
    have h1 := deg_sdiff (listGraph_le (G := G) Q) x
    have h2 := deg_sdiff (listGraph_le (G := G') P) x
    change deg G' x + deg K x = deg G x at h1
    change deg G'' x + deg (listGraph G' P) x = deg G' x at h2
    omega
  have hy1 : deg G'' y = 1 := by
    have h1 := deg_sdiff (listGraph_le (G := G) Q) y
    have h2 := deg_sdiff (listGraph_le (G := G') P) y
    change deg G' y + deg K y = deg G y at h1
    change deg G'' y + deg (listGraph G' P) y = deg G' y at h2
    omega
  have hnoReach : ∀ u ∈ Q.tail, ¬ G''.Reachable y u := by
    intro u hu; simp only [Q, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact not_reachable_of_deg_zero (adj_ne hvy).symm hv0
    · exact not_reachable_of_deg_zero hxy.symm hx0
  exact decomp_via_path_and_extend ihN h2deg hQ rfl hG'_noTri hP_G' (adj_ne hvx) hv0 hx0 hy1 hnoReach

/-- **Final Case 2.2:** `deg G x = 3`, `x` is not a cut vertex, `x` has no deg-3 neighbor other
than `v`, and `4 ≤ deg G y`! -/
private lemma final_case2_2 {V : Type} [Fintype V] {G : SimpleGraph V}
    (ihN : IHAt (Fintype.card V)) (h2deg : Is2Deg G)
    {v x y : V} (huniq : ∀ u, u ≠ v → 3 ≤ deg G u)
    (hxy : x ≠ y) (hvx : G.Adj v x) (hvy : G.Adj v y) (hnbv : nbhd G v = {x, y})
    (hdv2 : deg G v = 2) (hdx3 : deg G x = 3) (hdy4 : 4 ≤ deg G y)
    (hx_conn : (G.induce ({x}ᶜ : Set V)).Connected)
    (hno_x : ∀ z, G.Adj x z → z ≠ v → deg G z ≠ 3) :
    HasDecomp G (Fintype.card V / 2) := by
  -- Apply `Is2Deg G` to `S := Finset.univ \ {v, x}` (nonempty since `y ∈ S`)!
  let S : Finset V := Finset.univ \ {v, x}
  have hyS : y ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, by simp [(adj_ne hvy).symm, hxy.symm]⟩
  obtain ⟨a, haS, ha_card⟩ := h2deg S ⟨y, hyS⟩
  have hav : a ≠ v := fun h => (Finset.mem_sdiff.mp haS).2 (by rw [h]; simp)
  have hax : a ≠ x := fun h => (Finset.mem_sdiff.mp haS).2 (by rw [h]; simp)
  -- Must have `a = y` (else `¬ G.Adj a v`, so `deg G a = 3` and `G.Adj x a`, contradicting `hno_x`!)
  have hay : a = y := by
    by_contra hne
    have hnot_av : ¬ G.Adj a v := fun h => by
      have : a ∈ nbhd G v := mem_nbhd.mpr (adj_symm h)
      rw [hnbv] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl; exact hax rfl; exact hne rfl
    have hsub : nbhd G a ⊆ S.filter (G.Adj a) ∪ {x} := by
      intro q hq; rw [mem_nbhd] at hq
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
      by_cases hqx : q = x; exact Or.inr hqx
      have hqv : q ≠ v := fun h => hnot_av (h ▸ hq)
      exact Or.inl ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, by simp [hqv, hqx]⟩, hq⟩
    have hle : deg G a ≤ (S.filter (G.Adj a)).card + 1 :=
      le_trans (Finset.card_le_card hsub) (by simpa using Finset.card_union_le (S.filter (G.Adj a)) {x})
    have hda3 : 3 ≤ deg G a := huniq a hav
    have hax_adj : G.Adj a x := by
      by_contra hnox
      have hsub' : nbhd G a ⊆ S.filter (G.Adj a) := by
        intro q hq; have := hsub hq; simp only [Finset.mem_union, Finset.mem_singleton] at this
        exact this.resolve_right (fun h => hnox (h ▸ mem_nbhd.mp hq))
      have := Finset.card_le_card hsub'; unfold deg at hda3; omega
    exact hno_x a (adj_symm hax_adj) hav (by omega)
  subst a
  -- Hence `deg G y = 4` AND `G.Adj x y`!
  have hsub_y : nbhd G y ⊆ S.filter (G.Adj y) ∪ ({v, x} : Finset V) := by
    intro q hq; rw [mem_nbhd] at hq
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    by_cases hqv : q = v; exact Or.inr (Or.inl hqv)
    by_cases hqx : q = x; exact Or.inr (Or.inr hqx)
    exact Or.inl ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, by simp [hqv, hqx]⟩, hq⟩
  have hdy_eq4 : deg G y = 4 := by
    have hle : deg G y ≤ (S.filter (G.Adj y)).card + ({v, x} : Finset V).card :=
      le_trans (Finset.card_le_card hsub_y) (Finset.card_union_le _ _)
    rw [Finset.card_pair (adj_ne hvx)] at hle; omega
  have hxy_adj : G.Adj x y := by
    by_contra hnox
    have hsub' : nbhd G y ⊆ S.filter (G.Adj y) ∪ {v} := by
      intro q hq; have := hsub_y hq
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with h | rfl | rfl
      · exact Or.inl h
      · exact Or.inr rfl
      · exact absurd (adj_symm (mem_nbhd.mp hq)) hnox
    have hle : deg G y ≤ (S.filter (G.Adj y)).card + 1 :=
      le_trans (Finset.card_le_card hsub') (by simpa using Finset.card_union_le (S.filter (G.Adj y)) {v})
    omega
  -- Pick the 3rd neighbor `z` of `x` (`nbhd G x = {v, y, z}`)!
  obtain ⟨u1, u2, hu12, hu1v, hu2v, hxu1, hxu2, hnbx0⟩ := deg3_nbhd_eq hdx3 (adj_symm hvx)
  have hy_or : y = u1 ∨ y = u2 := by
    have : y ∈ nbhd G x := mem_nbhd.mpr hxy_adj
    rw [hnbx0] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    exact this.resolve_left (adj_ne hvy).symm
  obtain ⟨z, hzy, hzv, hxz⟩ : ∃ z : V, z ≠ y ∧ z ≠ v ∧ G.Adj x z := by
    rcases hy_or with rfl | rfl
    · exact ⟨u2, hu12.symm, hu2v, hxu2⟩
    · exact ⟨u1, hu12, hu1v, hxu1⟩
  have hzx : z ≠ x := (adj_ne hxz).symm
  -- Shortest `z`-`v` path `P'` in `G - x`! Since `N_G(v) = {x, y}`, `P'` ends with `[y, v]`!
  obtain ⟨P', hP'path, hP'head, hP'last, hP'sub, _⟩ :=
    exists_shortest_path_in hzx (adj_ne hvx) (hx_conn ⟨z, hzx⟩ ⟨v, adj_ne hvx⟩)
  have hx_not_P' : x ∉ P' := fun hx => hP'sub x hx rfl
  obtain ⟨A_p, v₁, hP'_snoc⟩ : ∃ A_p v₁, P' = A_p ++ [v₁, v] := by
    obtain ⟨A, last, hAl⟩ := exists_snoc hP'path.1
    have hlv : last = v := by rw [hAl, List.getLast?_concat] at hP'last; exact Option.some.inj hP'last
    subst hlv
    have hA_ne : A ≠ [] := by
      intro hnil; subst hnil; rw [hAl] at hP'head
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hP'head
      exact hzv hP'head.symm
    obtain ⟨A_p, v₁, rfl⟩ := exists_snoc hA_ne
    exact ⟨A_p, v₁, by simpa using hAl⟩
  have hv₁_eq_y : v₁ = y := by
    have hv₁v : G.Adj v₁ v := by
      have h1 : P' = A_p ++ v₁ :: [v] := hP'_snoc
      exact ((adjChain_append_cons A_p v₁ [v]).mp (h1 ▸ hP'path.2.2)).2.1
    have : v₁ ∈ nbhd G v := mem_nbhd.mpr (adj_symm hv₁v)
    rw [hnbv] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h1 | h2
    · exact absurd (by rw [hP'_snoc, ← h1]; simp : x ∈ P') hx_not_P'
    · exact h2
  subst v₁
  -- `A_p ≠ []` because `P'.head? = some z` and `z ≠ y`!
  have hAp_ne : A_p ≠ [] := by
    intro hnil; subst hnil; rw [hP'_snoc] at hP'head
    simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hP'head
    exact hzy hP'head.symm
  obtain ⟨A_p', y₁, rfl⟩ := exists_snoc hAp_ne
  -- `Q = [y, x, v]` (`G' = G \ listGraph G Q`, no triComp by `no_triComp_of_Q3`) and `P = x :: P'`!
  let Q : List V := [y, x, v]
  have hQ : IsPathList G Q :=
    ⟨by simp [Q], by simp [Q, hxy.symm, (adj_ne hvy).symm, (adj_ne hvx).symm],
     ⟨adj_symm hxy_adj, adj_symm hvx, trivial⟩⟩
  have hG'_noTri : ¬ HasTriComp (G \ listGraph G Q) :=
    no_triComp_of_Q3 huniq (adj_symm hxy_adj) (adj_symm hvx) (Or.inr (Or.inr rfl))
  let P : List V := x :: P'
  have hP'_head_eq : ∃ rest, P' = z :: rest := by
    cases P' with
    | nil => simp at hP'head
    | cons a rest =>
      simp only [List.head?_cons, Option.some.injEq] at hP'head; subst hP'head
      exact ⟨rest, rfl⟩
  obtain ⟨restP, hP'_cons⟩ := hP'_head_eq
  have hP_G : IsPathList G P := by
    refine ⟨by simp [P], List.nodup_cons.mpr ⟨hx_not_P', hP'path.2.1⟩, ?_⟩
    dsimp only [P]; rw [hP'_cons]; exact ⟨hxz, hP'_cons ▸ hP'path.2.2⟩
  have hP_G' : IsPathList (G \ listGraph G Q) P := by
    refine ⟨hP_G.1, hP_G.2.1, ?_⟩
    have haux : ∀ M : List V, AdjChain G M → (∀ e ∈ listEdges M, e ∉ listEdges Q) →
        AdjChain (G \ listGraph G Q) M := by
      intro M hM hdisj; induction M with
      | nil => trivial
      | cons a rest ih =>
        cases rest with
        | nil => trivial
        | cons b rest' =>
          refine ⟨⟨hM.1, fun hQ' => hdisj s(a, b) (by simp [listEdges]) hQ'.2⟩,
                  ih hM.2 (fun e he => hdisj e (by simp [listEdges, he]))⟩
    refine haux P hP_G.2.2 (fun e heP heQ => ?_)
    have hP_split : e = s(x, z) ∨ e ∈ listEdges P' := by
      dsimp only [P] at heP; rw [hP'_cons] at heP
      simp only [listEdges, List.mem_cons] at heP
      rcases heP with rfl | h; exact Or.inl rfl; exact Or.inr (by rwa [hP'_cons])
    simp only [Q, listEdges, List.mem_cons, List.not_mem_nil, or_false] at heQ
    rcases hP_split with rfl | heP'
    · rcases heQ with heq | heq <;> rw [Sym2.eq_iff] at heq
      · rcases heq with ⟨h, _⟩ | ⟨_, h⟩; exact hxy h; exact hzy h
      · rcases heq with ⟨_, h⟩ | ⟨h, _⟩; exact hzv h; exact (adj_ne hvx).symm h
    · rcases heQ with rfl | rfl
      · exact hx_not_P' (mem_of_mem_listEdges heP').2
      · exact hx_not_P' (mem_of_mem_listEdges heP').1
  let K := listGraph G Q
  let G' := G \ K
  let G'' := G' \ listGraph G' P
  have hK_v : deg K v = 1 := by
    have : Q = [y] ++ [x, v] := rfl
    rw [show K = listGraph G ([y] ++ [x, v]) from rfl]
    exact deg_listGraph_last (this ▸ hQ)
  have hK_x : deg K x = 2 := by
    have : Q = [] ++ [y, x, v] ++ [] := rfl
    rw [show K = listGraph G ([] ++ [y, x, v] ++ []) from rfl]
    exact deg_listGraph_internal (this ▸ hQ)
  have hK_y : deg K y = 1 := deg_listGraph_head hQ
  have hP_v : deg (listGraph G' P) v = 1 := by
    have hPeq : P = (x :: A_p' ++ [y₁]) ++ [y, v] := by simp [P, hP'_snoc]
    rw [show listGraph G' P = listGraph G' ((x :: A_p' ++ [y₁]) ++ [y, v]) from by rw [hPeq]]
    exact deg_listGraph_last (hPeq ▸ hP_G')
  have hP_x : deg (listGraph G' P) x = 1 := by
    have hPeq : P = x :: z :: restP := by simp [P, hP'_cons]
    rw [show listGraph G' P = listGraph G' (x :: z :: restP) from by rw [hPeq]]
    exact deg_listGraph_head (hPeq ▸ hP_G')
  have hP_y : deg (listGraph G' P) y = 2 := by
    have hPeq : P = (x :: A_p') ++ [y₁, y, v] ++ [] := by simp [P, hP'_snoc]
    rw [show listGraph G' P = listGraph G' ((x :: A_p') ++ [y₁, y, v] ++ []) from by rw [hPeq]]
    exact deg_listGraph_internal (hPeq ▸ hP_G')
  have hv0 : deg G'' v = 0 := by
    have h1 := deg_sdiff (listGraph_le (G := G) Q) v
    have h2 := deg_sdiff (listGraph_le (G := G') P) v
    change deg G' v + deg K v = deg G v at h1
    change deg G'' v + deg (listGraph G' P) v = deg G' v at h2
    omega
  have hx0 : deg G'' x = 0 := by
    have h1 := deg_sdiff (listGraph_le (G := G) Q) x
    have h2 := deg_sdiff (listGraph_le (G := G') P) x
    change deg G' x + deg K x = deg G x at h1
    change deg G'' x + deg (listGraph G' P) x = deg G' x at h2
    omega
  have hy1 : deg G'' y = 1 := by
    have h1 := deg_sdiff (listGraph_le (G := G) Q) y
    have h2 := deg_sdiff (listGraph_le (G := G') P) y
    change deg G' y + deg K y = deg G y at h1
    change deg G'' y + deg (listGraph G' P) y = deg G' y at h2
    omega
  have hnoReach : ∀ u ∈ Q.tail, ¬ G''.Reachable y u := by
    intro u hu; simp only [Q, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact not_reachable_of_deg_zero hxy.symm hx0
    · exact not_reachable_of_deg_zero (adj_ne hvy).symm hv0
  exact decomp_via_path_and_extend ihN h2deg hQ rfl hG'_noTri hP_G' (adj_ne hvx) hv0 hx0 hy1 hnoReach

/-- **Anto & Basavaraju (2023), Theorem 1:** Every finite connected 2-degenerate non-triangle graph
on `n` vertices decomposes into at most `n / 2` paths! -/
private theorem theorem1_non_triangle :
    ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → G.Connected → Is2Deg G → ¬ HasTriComp G →
      HasDecomp G (n / 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ G hcard hconn h2deg hnoTri
    by_cases hle3 : n ≤ 3
    · rw [← hcard]
      exact base_le_three hconn hnoTri (by omega)
    · have hgt3 : 3 < Fintype.card V := by omega
      have ihN : IHAt (Fintype.card V) := fun W _ H hlt hWc hW2 hWnt =>
        ih (Fintype.card W) (by omega) W H rfl hWc hW2 hWnt
      by_contra hnot
      rw [← hcard] at hnot
      -- Claim 1: unique vertex `v` of degree `≤ 2`
      have huniv_ne : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty_iff.mpr hconn.nonempty
      obtain ⟨v, _, hv_card⟩ := h2deg Finset.univ huniv_ne
      have hdv_le2 : deg G v ≤ 2 := hv_card
      have huniq : ∀ u, u ≠ v → 3 ≤ deg G u := by
        intro u huv
        by_contra hle2
        exact huv (claim1_unique_deg_le2 hgt3 hconn h2deg ihN hnot u v (by omega) hdv_le2)
      -- Connected with `|V| > 3` implies `deg G v ≥ 1`
      have hdv_pos : 1 ≤ deg G v := by
        have hex_ne : ∃ u : V, u ≠ v := by
          have : 1 < (Finset.univ : Finset V).card := by rw [Finset.card_univ]; omega
          obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp this
          by_cases hav : a = v; exact ⟨b, hav ▸ hab.symm⟩; exact ⟨a, hav⟩
        obtain ⟨u, huv⟩ := hex_ne
        obtain ⟨w⟩ := hconn v u
        cases w with
        | nil => exact absurd rfl huv
        | cons hadj _ => exact Finset.card_pos.mpr ⟨_, mem_nbhd.mpr hadj⟩
      -- Claim 2: `deg G v ≠ 1`, hence `deg G v = 2`!
      have hdv_ne1 : deg G v ≠ 1 := claim2_no_pendant hgt3 h2deg ihN hnot huniq
      have hdv2 : deg G v = 2 := by omega
      -- `G - v` is 2-degenerate, so `v` has a neighbor `x` of degree 3!
      have hne_Sv : (Finset.univ.erase v).Nonempty := by
        have : 1 < (Finset.univ : Finset V).card := by rw [Finset.card_univ]; omega
        exact Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_univ v)]; omega)
      obtain ⟨x, _, hvx, hdx3⟩ := exists_deg3_nb_in_set h2deg huniq hne_Sv
        (Finset.notMem_erase v _) (Finset.notMem_erase v _) (fun a _ q _ => by
          by_cases hqv : q = v; exact Or.inr hqv; exact Or.inl (Finset.mem_erase.mpr ⟨hqv, Finset.mem_univ q⟩))
      obtain ⟨y, hyx, hvy, hnbv⟩ := deg2_nbhd_eq hdv2 hvx
      -- Claim 4: `x` is not a cut vertex!
      have hx_conn := claim4_deg3_nb_not_cut hconn ihN h2deg hnot huniq hyx.symm hvx hvy hnbv hdx3
      -- Case 1: does `x` have a degree-3 neighbor `z ≠ v`?
      by_cases hcase1 : ∃ z, G.Adj x z ∧ z ≠ v ∧ deg G z = 3
      · obtain ⟨z, hxz, hzv, hdz3⟩ := hcase1
        exact hnot (final_case1 ihN h2deg huniq hvx hvy hdv2 hdx3 hx_conn hxz hzv hdz3)
      · push Not at hcase1
        have hdy_ge3 : 3 ≤ deg G y := huniq y (adj_ne hvy).symm
        by_cases hdy3 : deg G y = 3
        · -- Case 2.1: `deg G y = 3`! Apply Claim 4 & Case 1 symmetrically to `y`!
          have hnbv' : nbhd G v = {y, x} := by
            rw [hnbv]; ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          have hy_conn := claim4_deg3_nb_not_cut hconn ihN h2deg hnot huniq hyx hvy hvx hnbv' hdy3
          have hno_y : ∀ z, G.Adj y z → z ≠ v → deg G z ≠ 3 := fun z hyz hzv hdz3 =>
            hnot (final_case1 ihN h2deg huniq hvy hvx hdv2 hdy3 hy_conn hyz hzv hdz3)
          exact hnot (final_case2_1 hgt3 ihN h2deg huniq hyx.symm hvx hvy hnbv hdv2 hdx3 hdy3 hcase1 hno_y)
        · -- Case 2.2: `4 ≤ deg G y`!
          exact hnot (final_case2_2 ihN h2deg huniq hyx.symm hvx hvy hnbv hdv2 hdx3 (by omega) hx_conn hcase1)

/-- Bridge from `theorem1_non_triangle` + `tri_decomp_two` to `H1`. -/
private theorem main_H1 : H1 := by
  intro V _ G hconn h2deg_ncard
  have h2deg : Is2Deg G := is2Deg_of_ncard h2deg_ncard
  by_cases htri : HasTriComp G
  · obtain ⟨a, b, c, hT⟩ := htri
    obtain ⟨hD, hcard⟩ := tri_decomp_two hconn hT
    obtain ⟨m, hmle, hmdec⟩ := hasDecomp_to_hasPathDecomposition hD
    exact ⟨m, by omega, hmdec⟩
  · have hD := theorem1_non_triangle (Fintype.card V) V G rfl hconn h2deg htri
    obtain ⟨m, hmle, hmdec⟩ := hasDecomp_to_hasPathDecomposition hD
    exact ⟨m, by omega, hmdec⟩

end FinalProof

end OMA.P_opg_decomposing_a_connected_graph_into_paths_H1

theorem OMA.solution : OMA.R_opg_decomposing_a_connected_graph_into_paths_R1.H1 :=
  OMA.P_opg_decomposing_a_connected_graph_into_paths_H1.main_H1
