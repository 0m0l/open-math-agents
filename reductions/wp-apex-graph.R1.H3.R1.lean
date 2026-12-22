import OMAReductions.R_wp_apex_graph_R1
import Mathlib

/-!
# Jorgensen's conjecture, growth step: graphs on at most nine vertices

Step `wp-apex-graph.R1.H3` asks that a `6`-connected graph with no `K_6` minor be apex in minor
form (some vertex deletion kills every `K_5` and `K_{3,3}` minor), given that all larger such
graphs are. This reduction settles every graph on at most `9` vertices: a `6`-connected graph
on `7`, `8` or `9` vertices always has a `K_6` minor, so the hypothesis is never met there
(and `6`-connectedness needs at least `7` vertices).

* `|V| = 7`: minimum degree `6` makes the graph complete.
* `|V| = 8`: every vertex has at most one non-neighbour, so the vertices split into four pairs
  covering all non-edges; contracting two cross edges between pairs gives a `K_6` minor
  (the argument of `proofs/opg-jorgensens-conjecture.R1.H1`, the same case for another
  formalization of the conjecture).
* `|V| = 9`: every vertex has at most two non-neighbours. Take a triangle `s₁ s₂ s₃` and let
  `R` be the other six vertices. Call a pair `{a, b} ⊆ R` bad if `a ≁ b` or `a ≁ sᵢ ≁ b` for
  some `i`. Each vertex of `R` lies in at most two bad pairs, and a finite case analysis on the
  `15` pairs of `R` finds a perfect matching `{a₁b₁, a₂b₂, a₃b₃}` of good pairs whose pairs are
  pairwise joined by good cross pairs. Then `{s₁}, {s₂}, {s₃}, {a₁, b₁}, {a₂, b₂}, {a₃, b₃}`
  are the branch sets of a `K_6` minor.

The remaining cases of the step are
* `H1`: `|V| = 10`;
* `H2`: `|V| ≥ 11`.
-/

namespace OMA.R_wp_apex_graph_R1_H3_R1

open OMA.S_wp_apex_graph OMA.R_wp_apex_graph_R1 SimpleGraph

/-- Step `H3` for graphs on exactly `10` vertices. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    Fintype.card V = 10 →
    (∀ (W : Type) [Fintype W] (G' : SimpleGraph W), Fintype.card V < Fintype.card W →
      IsKVertexConnected G' 6 → ¬ IsMinor (⊤ : SimpleGraph (Fin 6)) G' →
      ∃ w : W, ¬ IsMinor (⊤ : SimpleGraph (Fin 5)) (G'.induce ({w}ᶜ : Set W)) ∧
        ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) (G'.induce ({w}ᶜ : Set W))) →
    IsKVertexConnected G 6 → ¬ IsMinor (⊤ : SimpleGraph (Fin 6)) G →
    ∃ v : V, ¬ IsMinor (⊤ : SimpleGraph (Fin 5)) (G.induce ({v}ᶜ : Set V)) ∧
      ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) (G.induce ({v}ᶜ : Set V))

/-- Step `H3` for graphs on at least `11` vertices. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    11 ≤ Fintype.card V →
    (∀ (W : Type) [Fintype W] (G' : SimpleGraph W), Fintype.card V < Fintype.card W →
      IsKVertexConnected G' 6 → ¬ IsMinor (⊤ : SimpleGraph (Fin 6)) G' →
      ∃ w : W, ¬ IsMinor (⊤ : SimpleGraph (Fin 5)) (G'.induce ({w}ᶜ : Set W)) ∧
        ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) (G'.induce ({w}ᶜ : Set W))) →
    IsKVertexConnected G 6 → ¬ IsMinor (⊤ : SimpleGraph (Fin 6)) G →
    ∃ v : V, ¬ IsMinor (⊤ : SimpleGraph (Fin 5)) (G.induce ({v}ᶜ : Set V)) ∧
      ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) (G.induce ({v}ᶜ : Set V))

/-- Every `k`-connected graph has minimum degree at least `k`. -/
lemma isKVertexConnected_le_degree {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : IsKVertexConnected G k) (v : V) : k ≤ G.degree v := by
  by_contra hlt
  push Not at hlt
  let S : Finset V := G.neighborFinset v
  have hS_card : S.card < k := by
    rw [G.card_neighborFinset_eq_degree]
    exact hlt
  have hconn := hk.2 S hS_card
  have hv_not : v ∉ S := G.notMem_neighborFinset_self v
  have h_insert_lt : (insert v S).card < Fintype.card V := by
    rw [Finset.card_insert_of_notMem hv_not]
    have := hk.1
    omega
  have h_diff_ne : (Finset.univ \ insert v S).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Finset.univ ⊆ insert v S := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ] at hle
    omega
  obtain ⟨w, hw⟩ := h_diff_ne
  rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hw
  have hwv : v ≠ w := Ne.symm hw.2.1
  have hw_not : w ∉ S := hw.2.2
  have hreach := hconn.preconnected ⟨v, hv_not⟩ ⟨w, hw_not⟩
  obtain ⟨p⟩ := hreach
  cases p with
  | nil => exact hwv rfl
  | @cons _ u _ hu _ =>
    have hu_adj : G.Adj v u := hu
    exact u.property ((G.mem_neighborFinset v u.val).mpr hu_adj)

/-- A `6`-connected graph on `7` vertices is complete, hence contains a `K_6` minor. -/
lemma card_seven_hasK6Minor {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 7) (h6 : IsKVertexConnected G 6) :
    IsMinor (⊤ : SimpleGraph (Fin 6)) G := by
  have hadj_all : ∀ u v : V, u ≠ v → G.Adj u v := by
    intro u v huv
    have hdeg : 6 ≤ (G.neighborFinset u).card := by
      rw [G.card_neighborFinset_eq_degree]
      exact isKVertexConnected_le_degree G h6 u
    have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := by
      intro x hx
      rw [Finset.mem_erase]
      exact ⟨(G.ne_of_adj ((G.mem_neighborFinset u x).mp hx)).symm, Finset.mem_univ x⟩
    have herase_card : (Finset.univ.erase u : Finset V).card = 6 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard]
    have heq : G.neighborFinset u = Finset.univ.erase u :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [← G.mem_neighborFinset, heq, Finset.mem_erase]
    exact ⟨huv.symm, Finset.mem_univ v⟩
  let e := (Fintype.equivFin V).symm
  let B : Fin 6 → Set V := fun i => {e ⟨i.val, by omega⟩}
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨_, Set.mem_singleton _⟩
  · intro i j hij
    rw [Set.disjoint_singleton]
    intro heq
    apply hij
    have hfin := e.injective heq
    exact Fin.ext (by simpa using congrArg Fin.val hfin)
  · intro i
    refine { preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_, nonempty := ⟨⟨_, Set.mem_singleton _⟩⟩ }
    have hxy : x = y := (Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm
    subst hxy
    exact Reachable.refl _
  · intro i j hij
    refine ⟨e ⟨i.val, by omega⟩, Set.mem_singleton _, e ⟨j.val, by omega⟩, Set.mem_singleton _,
      hadj_all _ _ ?_⟩
    intro heq
    apply hij
    have hfin := e.injective heq
    exact Fin.ext (by simpa using congrArg Fin.val hfin)


lemma exists_pairing_covering_nonedges {V : Type} [DecidableEq V]
    (G : SimpleGraph V) (hmax1 : ∀ u v w : V, v ≠ u → w ≠ u → ¬ G.Adj u v → ¬ G.Adj u w → v = w) :
    ∀ (k : ℕ) (S : Finset V), S.card = 2 * k →
      ∃ f : Fin k → V × V,
        (∀ i, (f i).1 ∈ S ∧ (f i).2 ∈ S ∧ (f i).1 ≠ (f i).2) ∧
        (∀ i j, i ≠ j →
          (f i).1 ≠ (f j).1 ∧ (f i).1 ≠ (f j).2 ∧ (f i).2 ≠ (f j).1 ∧ (f i).2 ≠ (f j).2) ∧
        (∀ i j, i ≠ j →
          G.Adj (f i).1 (f j).1 ∧ G.Adj (f i).1 (f j).2 ∧
          G.Adj (f i).2 (f j).1 ∧ G.Adj (f i).2 (f j).2) := by
  intro k
  induction k with
  | zero =>
    intro S _
    exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    intro S hS
    have hex_pair : ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧
        (∀ w ∈ S, w ≠ u → w ≠ v → G.Adj u w ∧ G.Adj v w) := by
      by_cases hne : ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ¬ G.Adj u v
      · obtain ⟨u, hu, v, hv, huv, hna⟩ := hne
        refine ⟨u, hu, v, hv, huv, fun w _ hwu hwv => ⟨?_, ?_⟩⟩
        · by_contra hnuw
          exact hwv (hmax1 u w v hwu huv.symm hnuw hna)
        · by_contra hnvw
          exact hwu (hmax1 v w u hwv huv hnvw (fun h => hna h.symm))
      · push Not at hne
        have hpos : 0 < S.card := by omega
        obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
        have hpos' : 0 < (S.erase u).card := by
          rw [Finset.card_erase_of_mem hu]; omega
        obtain ⟨v, hv'⟩ := Finset.card_pos.mp hpos'
        obtain ⟨hvu, hv⟩ := Finset.mem_erase.mp hv'
        refine ⟨u, hu, v, hv, hvu.symm, fun w hw hwu hwv =>
          ⟨hne u hu w hw hwu.symm, hne v hv w hw hwv.symm⟩⟩
    obtain ⟨u, hu, v, hv, huv, hadj_rest⟩ := hex_pair
    let S' : Finset V := (S.erase u).erase v
    have hv_er : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
    have hS' : S'.card = 2 * k := by
      rw [Finset.card_erase_of_mem hv_er, Finset.card_erase_of_mem hu, hS]
      omega
    obtain ⟨f', hf'mem, hf'disj, hf'adj⟩ := ih S' hS'
    let f : Fin (k + 1) → V × V := Fin.cases (u, v) f'
    have hmem_S' : ∀ x ∈ S', x ∈ S ∧ x ≠ u ∧ x ≠ v := by
      intro x hx
      obtain ⟨hxv, hxu_mem⟩ := Finset.mem_erase.mp hx
      obtain ⟨hxu, hxS⟩ := Finset.mem_erase.mp hxu_mem
      exact ⟨hxS, hxu, hxv⟩
    refine ⟨f, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact ⟨hu, hv, huv⟩
      · intro j
        obtain ⟨h1, h2, h3⟩ := hf'mem j
        exact ⟨(hmem_S' _ h1).1, (hmem_S' _ h2).1, h3⟩
    · intro i j hij
      revert hij
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases (fun h => (h rfl).elim) ?_ j
        intro j' _
        obtain ⟨h1, h2, _⟩ := hf'mem j'
        obtain ⟨_, h1u, h1v⟩ := hmem_S' _ h1
        obtain ⟨_, h2u, h2v⟩ := hmem_S' _ h2
        exact ⟨h1u.symm, h2u.symm, h1v.symm, h2v.symm⟩
      · intro i'
        refine Fin.cases ?_ ?_ j
        · intro _
          obtain ⟨h1, h2, _⟩ := hf'mem i'
          obtain ⟨_, h1u, h1v⟩ := hmem_S' _ h1
          obtain ⟨_, h2u, h2v⟩ := hmem_S' _ h2
          exact ⟨h1u, h1v, h2u, h2v⟩
        · intro j' hij'
          exact hf'disj i' j' (fun h => hij' (congrArg Fin.succ h))
    · intro i j hij
      revert hij
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases (fun h => (h rfl).elim) ?_ j
        intro j' _
        obtain ⟨h1, h2, _⟩ := hf'mem j'
        obtain ⟨h1S, h1u, h1v⟩ := hmem_S' _ h1
        obtain ⟨h2S, h2u, h2v⟩ := hmem_S' _ h2
        exact ⟨(hadj_rest _ h1S h1u h1v).1, (hadj_rest _ h2S h2u h2v).1,
          (hadj_rest _ h1S h1u h1v).2, (hadj_rest _ h2S h2u h2v).2⟩
      · intro i'
        refine Fin.cases ?_ ?_ j
        · intro _
          obtain ⟨h1, h2, _⟩ := hf'mem i'
          obtain ⟨h1S, h1u, h1v⟩ := hmem_S' _ h1
          obtain ⟨h2S, h2u, h2v⟩ := hmem_S' _ h2
          exact ⟨(hadj_rest _ h1S h1u h1v).1.symm, (hadj_rest _ h1S h1u h1v).2.symm,
            (hadj_rest _ h2S h2u h2v).1.symm, (hadj_rest _ h2S h2u h2v).2.symm⟩
        · intro j' hij'
          exact hf'adj i' j' (fun h => hij' (congrArg Fin.succ h))


lemma connected_pair {V : Type} (G : SimpleGraph V) {x y : V} (hadj : G.Adj x y) :
    (G.induce ({x, y} : Set V)).Connected := by
  refine { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_, nonempty := ⟨⟨x, Set.mem_insert x _⟩⟩ }
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact Reachable.refl _
  · exact Adj.reachable hadj
  · exact Adj.reachable hadj.symm
  · exact Reachable.refl _

lemma connected_singleton {V : Type} (G : SimpleGraph V) (x : V) :
    (G.induce ({x} : Set V)).Connected := by
  refine { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_, nonempty := ⟨⟨x, Set.mem_singleton x⟩⟩ }
  have hab : a = b := (Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm
  subst hab
  exact Reachable.refl _

/-- The index sets of the six branch sets (three singletons and three pairs) are disjoint. -/
lemma idx_disjoint : ∀ i j : Fin 6, i ≠ j →
    Disjoint ((![{0}, {1}, {2}, {3, 4}, {5, 6}, {7, 8}] : Fin 6 → Finset (Fin 9)) i) ((![{0}, {1}, {2}, {3, 4}, {5, 6}, {7, 8}] : Fin 6 → Finset (Fin 9)) j) := by decide

/-- Three pairwise adjacent singletons and three connected pairs that pairwise touch give a
`K_6` minor. -/
lemma pat33 {V : Type} (G : SimpleGraph V) (x : Fin 9 → V) (hinj : Function.Injective x)
    (h01 : G.Adj (x 0) (x 1)) (h02 : G.Adj (x 0) (x 2)) (h12 : G.Adj (x 1) (x 2))
    (g34 : G.Adj (x 3) (x 4)) (g56 : G.Adj (x 5) (x 6)) (g78 : G.Adj (x 7) (x 8))
    (t03 : G.Adj (x 0) (x 3) ∨ G.Adj (x 0) (x 4)) (t13 : G.Adj (x 1) (x 3) ∨ G.Adj (x 1) (x 4))
    (t23 : G.Adj (x 2) (x 3) ∨ G.Adj (x 2) (x 4))
    (t05 : G.Adj (x 0) (x 5) ∨ G.Adj (x 0) (x 6)) (t15 : G.Adj (x 1) (x 5) ∨ G.Adj (x 1) (x 6))
    (t25 : G.Adj (x 2) (x 5) ∨ G.Adj (x 2) (x 6))
    (t07 : G.Adj (x 0) (x 7) ∨ G.Adj (x 0) (x 8)) (t17 : G.Adj (x 1) (x 7) ∨ G.Adj (x 1) (x 8))
    (t27 : G.Adj (x 2) (x 7) ∨ G.Adj (x 2) (x 8))
    (p35 : G.Adj (x 3) (x 5) ∨ G.Adj (x 3) (x 6) ∨ G.Adj (x 4) (x 5) ∨ G.Adj (x 4) (x 6))
    (p37 : G.Adj (x 3) (x 7) ∨ G.Adj (x 3) (x 8) ∨ G.Adj (x 4) (x 7) ∨ G.Adj (x 4) (x 8))
    (p57 : G.Adj (x 5) (x 7) ∨ G.Adj (x 5) (x 8) ∨ G.Adj (x 6) (x 7) ∨ G.Adj (x 6) (x 8)) :
    IsMinor (⊤ : SimpleGraph (Fin 6)) G := by
  let B : Fin 6 → Set V := fun i => x '' ((![{0}, {1}, {2}, {3, 4}, {5, 6}, {7, 8}] : Fin 6 → Finset (Fin 9)) i : Set (Fin 9))
  have mem : ∀ (i : Fin 6) (k : Fin 9), k ∈ (![{0}, {1}, {2}, {3, 4}, {5, 6}, {7, 8}] : Fin 6 → Finset (Fin 9)) i → x k ∈ B i :=
    fun i k hk => Set.mem_image_of_mem x (Finset.mem_coe.2 hk)
  have touch : ∀ (i j : Fin 6) (u w : Fin 9),
      u ∈ (![{0}, {1}, {2}, {3, 4}, {5, 6}, {7, 8}] : Fin 6 → Finset (Fin 9)) i → w ∈ (![{0}, {1}, {2}, {3, 4}, {5, 6}, {7, 8}] : Fin 6 → Finset (Fin 9)) j → G.Adj (x u) (x w) →
      ∃ a ∈ B i, ∃ b ∈ B j, G.Adj a b :=
    fun i j u w hu hw h => ⟨x u, mem i u hu, x w, mem j w hw, h⟩
  have T01 : ∃ a ∈ B 0, ∃ b ∈ B 1, G.Adj a b := touch 0 1 0 1 (by decide) (by decide) h01
  have T02 : ∃ a ∈ B 0, ∃ b ∈ B 2, G.Adj a b := touch 0 2 0 2 (by decide) (by decide) h02
  have T12 : ∃ a ∈ B 1, ∃ b ∈ B 2, G.Adj a b := touch 1 2 1 2 (by decide) (by decide) h12
  have T03 : ∃ a ∈ B 0, ∃ b ∈ B 3, G.Adj a b := by
    rcases t03 with h | h
    · exact touch 0 3 0 3 (by decide) (by decide) h
    · exact touch 0 3 0 4 (by decide) (by decide) h
  have T04 : ∃ a ∈ B 0, ∃ b ∈ B 4, G.Adj a b := by
    rcases t05 with h | h
    · exact touch 0 4 0 5 (by decide) (by decide) h
    · exact touch 0 4 0 6 (by decide) (by decide) h
  have T05 : ∃ a ∈ B 0, ∃ b ∈ B 5, G.Adj a b := by
    rcases t07 with h | h
    · exact touch 0 5 0 7 (by decide) (by decide) h
    · exact touch 0 5 0 8 (by decide) (by decide) h
  have T13 : ∃ a ∈ B 1, ∃ b ∈ B 3, G.Adj a b := by
    rcases t13 with h | h
    · exact touch 1 3 1 3 (by decide) (by decide) h
    · exact touch 1 3 1 4 (by decide) (by decide) h
  have T14 : ∃ a ∈ B 1, ∃ b ∈ B 4, G.Adj a b := by
    rcases t15 with h | h
    · exact touch 1 4 1 5 (by decide) (by decide) h
    · exact touch 1 4 1 6 (by decide) (by decide) h
  have T15 : ∃ a ∈ B 1, ∃ b ∈ B 5, G.Adj a b := by
    rcases t17 with h | h
    · exact touch 1 5 1 7 (by decide) (by decide) h
    · exact touch 1 5 1 8 (by decide) (by decide) h
  have T23 : ∃ a ∈ B 2, ∃ b ∈ B 3, G.Adj a b := by
    rcases t23 with h | h
    · exact touch 2 3 2 3 (by decide) (by decide) h
    · exact touch 2 3 2 4 (by decide) (by decide) h
  have T24 : ∃ a ∈ B 2, ∃ b ∈ B 4, G.Adj a b := by
    rcases t25 with h | h
    · exact touch 2 4 2 5 (by decide) (by decide) h
    · exact touch 2 4 2 6 (by decide) (by decide) h
  have T25 : ∃ a ∈ B 2, ∃ b ∈ B 5, G.Adj a b := by
    rcases t27 with h | h
    · exact touch 2 5 2 7 (by decide) (by decide) h
    · exact touch 2 5 2 8 (by decide) (by decide) h
  have T34 : ∃ a ∈ B 3, ∃ b ∈ B 4, G.Adj a b := by
    rcases p35 with h | h | h | h
    · exact touch 3 4 3 5 (by decide) (by decide) h
    · exact touch 3 4 3 6 (by decide) (by decide) h
    · exact touch 3 4 4 5 (by decide) (by decide) h
    · exact touch 3 4 4 6 (by decide) (by decide) h
  have T35 : ∃ a ∈ B 3, ∃ b ∈ B 5, G.Adj a b := by
    rcases p37 with h | h | h | h
    · exact touch 3 5 3 7 (by decide) (by decide) h
    · exact touch 3 5 3 8 (by decide) (by decide) h
    · exact touch 3 5 4 7 (by decide) (by decide) h
    · exact touch 3 5 4 8 (by decide) (by decide) h
  have T45 : ∃ a ∈ B 4, ∃ b ∈ B 5, G.Adj a b := by
    rcases p57 with h | h | h | h
    · exact touch 4 5 5 7 (by decide) (by decide) h
    · exact touch 4 5 5 8 (by decide) (by decide) h
    · exact touch 4 5 6 7 (by decide) (by decide) h
    · exact touch 4 5 6 8 (by decide) (by decide) h
  have T : ∀ i j : Fin 6, (∃ a ∈ B i, ∃ b ∈ B j, G.Adj a b) → ∃ a ∈ B j, ∃ b ∈ B i, G.Adj a b :=
    fun _ _ ⟨a, ha, b, hb, h⟩ => ⟨b, hb, a, ha, h.symm⟩
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨x 0, mem 0 0 (by decide)⟩
    · exact ⟨x 1, mem 1 1 (by decide)⟩
    · exact ⟨x 2, mem 2 2 (by decide)⟩
    · exact ⟨x 3, mem 3 3 (by decide)⟩
    · exact ⟨x 5, mem 4 5 (by decide)⟩
    · exact ⟨x 7, mem 5 7 (by decide)⟩
  · intro i j hij
    exact (Set.disjoint_image_iff hinj).2 (Finset.disjoint_coe.2 (idx_disjoint i j hij))
  · intro i
    fin_cases i
    · show (G.induce (B 0)).Connected
      have : B 0 = {x 0} := by simp [B]
      rw [this]; exact connected_singleton G _
    · show (G.induce (B 1)).Connected
      have : B 1 = {x 1} := by simp [B]
      rw [this]; exact connected_singleton G _
    · show (G.induce (B 2)).Connected
      have : B 2 = {x 2} := by simp [B]
      rw [this]; exact connected_singleton G _
    · show (G.induce (B 3)).Connected
      have : B 3 = {x 3, x 4} := by simp [B, Set.image_pair]
      rw [this]; exact connected_pair G g34
    · show (G.induce (B 4)).Connected
      have : B 4 = {x 5, x 6} := by simp [B, Set.image_pair]
      rw [this]; exact connected_pair G g56
    · show (G.induce (B 5)).Connected
      have : B 5 = {x 7, x 8} := by simp [B, Set.image_pair]
      rw [this]; exact connected_pair G g78
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact T01
      | exact T 0 1 T01
      | exact T02
      | exact T 0 2 T02
      | exact T03
      | exact T 0 3 T03
      | exact T04
      | exact T 0 4 T04
      | exact T05
      | exact T 0 5 T05
      | exact T12
      | exact T 1 2 T12
      | exact T13
      | exact T 1 3 T13
      | exact T14
      | exact T 1 4 T14
      | exact T15
      | exact T 1 5 T15
      | exact T23
      | exact T 2 3 T23
      | exact T24
      | exact T 2 4 T24
      | exact T25
      | exact T 2 5 T25
      | exact T34
      | exact T 3 4 T34
      | exact T35
      | exact T 3 5 T35
      | exact T45
      | exact T 4 5 T45

/-- A pair `{a, b}` of the six remaining vertices is bad if it is a non-edge, or if both
vertices miss the same `sᵢ`; badness is symmetric. -/
lemma bad_symm {V : Type} (G : SimpleGraph V) {s1 s2 s3 a b : V}
    (h : (¬ G.Adj a b ∨ (¬ G.Adj s1 a ∧ ¬ G.Adj s1 b) ∨ (¬ G.Adj s2 a ∧ ¬ G.Adj s2 b) ∨
      (¬ G.Adj s3 a ∧ ¬ G.Adj s3 b))) :
    (¬ G.Adj b a ∨ (¬ G.Adj s1 b ∧ ¬ G.Adj s1 a) ∨ (¬ G.Adj s2 b ∧ ¬ G.Adj s2 a) ∨
      (¬ G.Adj s3 b ∧ ¬ G.Adj s3 a)) := by
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl fun e => h e.symm
  · exact Or.inr (Or.inl ⟨h2, h1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))

lemma good {V : Type} (G : SimpleGraph V) {s1 s2 s3 a b : V}
    (h : ¬ (¬ G.Adj a b ∨ (¬ G.Adj s1 a ∧ ¬ G.Adj s1 b) ∨ (¬ G.Adj s2 a ∧ ¬ G.Adj s2 b) ∨
      (¬ G.Adj s3 a ∧ ¬ G.Adj s3 b))) :
    G.Adj a b ∧ (G.Adj s1 a ∨ G.Adj s1 b) ∧ (G.Adj s2 a ∨ G.Adj s2 b) ∧
      (G.Adj s3 a ∨ G.Adj s3 b) := by
  push Not at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨h0, ?_, ?_, ?_⟩
  · by_cases ha : G.Adj s1 a
    · exact Or.inl ha
    · exact Or.inr (h1 ha)
  · by_cases ha : G.Adj s2 a
    · exact Or.inl ha
    · exact Or.inr (h2 ha)
  · by_cases ha : G.Adj s3 a
    · exact Or.inl ha
    · exact Or.inr (h3 ha)

/-- Each vertex of `R` lies in at most two bad pairs, when every vertex has at most two
non-neighbours. -/
lemma bad_deg {V : Type} (G : SimpleGraph V)
    (D : ∀ v p q r : V, p ≠ v → q ≠ v → r ≠ v → p ≠ q → p ≠ r → q ≠ r →
      ¬ G.Adj v p → ¬ G.Adj v q → ¬ G.Adj v r → False)
    {s1 s2 s3 a b c d : V}
    (n12 : s1 ≠ s2) (n13 : s1 ≠ s3) (n23 : s2 ≠ s3)
    (nab : a ≠ b) (nac : a ≠ c) (nad : a ≠ d) (nbc : b ≠ c) (nbd : b ≠ d) (ncd : c ≠ d)
    (na1 : a ≠ s1) (na2 : a ≠ s2) (na3 : a ≠ s3) (nb1 : b ≠ s1) (nb2 : b ≠ s2) (nb3 : b ≠ s3)
    (nc1 : c ≠ s1) (nc2 : c ≠ s2) (nc3 : c ≠ s3) (nd1 : d ≠ s1) (nd2 : d ≠ s2) (nd3 : d ≠ s3)
    (hb : (¬ G.Adj a b ∨ (¬ G.Adj s1 a ∧ ¬ G.Adj s1 b) ∨ (¬ G.Adj s2 a ∧ ¬ G.Adj s2 b) ∨
      (¬ G.Adj s3 a ∧ ¬ G.Adj s3 b)))
    (hc : (¬ G.Adj a c ∨ (¬ G.Adj s1 a ∧ ¬ G.Adj s1 c) ∨ (¬ G.Adj s2 a ∧ ¬ G.Adj s2 c) ∨
      (¬ G.Adj s3 a ∧ ¬ G.Adj s3 c)))
    (hd : (¬ G.Adj a d ∨ (¬ G.Adj s1 a ∧ ¬ G.Adj s1 d) ∨ (¬ G.Adj s2 a ∧ ¬ G.Adj s2 d) ∨
      (¬ G.Adj s3 a ∧ ¬ G.Adj s3 d))) : False := by
  rcases hb with hb | ⟨hbs, hbx⟩ | ⟨hbs, hbx⟩ | ⟨hbs, hbx⟩ <;>
  rcases hc with hc | ⟨hcs, hcx⟩ | ⟨hcs, hcx⟩ | ⟨hcs, hcx⟩ <;>
  rcases hd with hd | ⟨hds, hdx⟩ | ⟨hds, hdx⟩ | ⟨hds, hdx⟩
  · exact D a b c d nab.symm nac.symm nad.symm nbc nbd ncd hb hc hd
  · exact D a b c s1 nab.symm nac.symm na1.symm nbc nb1 nc1 hb hc (fun e => hds e.symm)
  · exact D a b c s2 nab.symm nac.symm na2.symm nbc nb2 nc2 hb hc (fun e => hds e.symm)
  · exact D a b c s3 nab.symm nac.symm na3.symm nbc nb3 nc3 hb hc (fun e => hds e.symm)
  · exact D a b s1 d nab.symm na1.symm nad.symm nb1 nbd nd1.symm hb (fun e => hcs e.symm) hd
  · exact D s1 a c d na1 nc1 nd1 nac nad ncd hcs hcx hdx
  · exact D a b s1 s2 nab.symm na1.symm na2.symm nb1 nb2 n12 hb (fun e => hcs e.symm) (fun e => hds e.symm)
  · exact D a b s1 s3 nab.symm na1.symm na3.symm nb1 nb3 n13 hb (fun e => hcs e.symm) (fun e => hds e.symm)
  · exact D a b s2 d nab.symm na2.symm nad.symm nb2 nbd nd2.symm hb (fun e => hcs e.symm) hd
  · exact D a b s2 s1 nab.symm na2.symm na1.symm nb2 nb1 n12.symm hb (fun e => hcs e.symm) (fun e => hds e.symm)
  · exact D s2 a c d na2 nc2 nd2 nac nad ncd hcs hcx hdx
  · exact D a b s2 s3 nab.symm na2.symm na3.symm nb2 nb3 n23 hb (fun e => hcs e.symm) (fun e => hds e.symm)
  · exact D a b s3 d nab.symm na3.symm nad.symm nb3 nbd nd3.symm hb (fun e => hcs e.symm) hd
  · exact D a b s3 s1 nab.symm na3.symm na1.symm nb3 nb1 n13.symm hb (fun e => hcs e.symm) (fun e => hds e.symm)
  · exact D a b s3 s2 nab.symm na3.symm na2.symm nb3 nb2 n23.symm hb (fun e => hcs e.symm) (fun e => hds e.symm)
  · exact D s3 a c d na3 nc3 nd3 nac nad ncd hcs hcx hdx
  · exact D a s1 c d na1.symm nac.symm nad.symm nc1.symm nd1.symm ncd (fun e => hbs e.symm) hc hd
  · exact D s1 a b d na1 nb1 nd1 nab nad nbd hbs hbx hdx
  · exact D a s1 c s2 na1.symm nac.symm na2.symm nc1.symm n12 nc2 (fun e => hbs e.symm) hc (fun e => hds e.symm)
  · exact D a s1 c s3 na1.symm nac.symm na3.symm nc1.symm n13 nc3 (fun e => hbs e.symm) hc (fun e => hds e.symm)
  · exact D s1 a b c na1 nb1 nc1 nab nac nbc hbs hbx hcx
  · exact D s1 a c d na1 nc1 nd1 nac nad ncd hcs hcx hdx
  · exact D s1 a b c na1 nb1 nc1 nab nac nbc hbs hbx hcx
  · exact D s1 a b c na1 nb1 nc1 nab nac nbc hbs hbx hcx
  · exact D a s1 s2 d na1.symm na2.symm nad.symm n12 nd1.symm nd2.symm (fun e => hbs e.symm) (fun e => hcs e.symm) hd
  · exact D s1 a b d na1 nb1 nd1 nab nad nbd hbs hbx hdx
  · exact D s2 a c d na2 nc2 nd2 nac nad ncd hcs hcx hdx
  · exact D a s1 s2 s3 na1.symm na2.symm na3.symm n12 n13 n23 (fun e => hbs e.symm) (fun e => hcs e.symm) (fun e => hds e.symm)
  · exact D a s1 s3 d na1.symm na3.symm nad.symm n13 nd1.symm nd3.symm (fun e => hbs e.symm) (fun e => hcs e.symm) hd
  · exact D s1 a b d na1 nb1 nd1 nab nad nbd hbs hbx hdx
  · exact D a s1 s3 s2 na1.symm na3.symm na2.symm n13 n12 n23.symm (fun e => hbs e.symm) (fun e => hcs e.symm) (fun e => hds e.symm)
  · exact D s3 a c d na3 nc3 nd3 nac nad ncd hcs hcx hdx
  · exact D a s2 c d na2.symm nac.symm nad.symm nc2.symm nd2.symm ncd (fun e => hbs e.symm) hc hd
  · exact D a s2 c s1 na2.symm nac.symm na1.symm nc2.symm n12.symm nc1 (fun e => hbs e.symm) hc (fun e => hds e.symm)
  · exact D s2 a b d na2 nb2 nd2 nab nad nbd hbs hbx hdx
  · exact D a s2 c s3 na2.symm nac.symm na3.symm nc2.symm n23 nc3 (fun e => hbs e.symm) hc (fun e => hds e.symm)
  · exact D a s2 s1 d na2.symm na1.symm nad.symm n12.symm nd2.symm nd1.symm (fun e => hbs e.symm) (fun e => hcs e.symm) hd
  · exact D s1 a c d na1 nc1 nd1 nac nad ncd hcs hcx hdx
  · exact D s2 a b d na2 nb2 nd2 nab nad nbd hbs hbx hdx
  · exact D a s2 s1 s3 na2.symm na1.symm na3.symm n12.symm n23 n13 (fun e => hbs e.symm) (fun e => hcs e.symm) (fun e => hds e.symm)
  · exact D s2 a b c na2 nb2 nc2 nab nac nbc hbs hbx hcx
  · exact D s2 a b c na2 nb2 nc2 nab nac nbc hbs hbx hcx
  · exact D s2 a c d na2 nc2 nd2 nac nad ncd hcs hcx hdx
  · exact D s2 a b c na2 nb2 nc2 nab nac nbc hbs hbx hcx
  · exact D a s2 s3 d na2.symm na3.symm nad.symm n23 nd2.symm nd3.symm (fun e => hbs e.symm) (fun e => hcs e.symm) hd
  · exact D a s2 s3 s1 na2.symm na3.symm na1.symm n23 n12.symm n13.symm (fun e => hbs e.symm) (fun e => hcs e.symm) (fun e => hds e.symm)
  · exact D s2 a b d na2 nb2 nd2 nab nad nbd hbs hbx hdx
  · exact D s3 a c d na3 nc3 nd3 nac nad ncd hcs hcx hdx
  · exact D a s3 c d na3.symm nac.symm nad.symm nc3.symm nd3.symm ncd (fun e => hbs e.symm) hc hd
  · exact D a s3 c s1 na3.symm nac.symm na1.symm nc3.symm n13.symm nc1 (fun e => hbs e.symm) hc (fun e => hds e.symm)
  · exact D a s3 c s2 na3.symm nac.symm na2.symm nc3.symm n23.symm nc2 (fun e => hbs e.symm) hc (fun e => hds e.symm)
  · exact D s3 a b d na3 nb3 nd3 nab nad nbd hbs hbx hdx
  · exact D a s3 s1 d na3.symm na1.symm nad.symm n13.symm nd3.symm nd1.symm (fun e => hbs e.symm) (fun e => hcs e.symm) hd
  · exact D s1 a c d na1 nc1 nd1 nac nad ncd hcs hcx hdx
  · exact D a s3 s1 s2 na3.symm na1.symm na2.symm n13.symm n23.symm n12 (fun e => hbs e.symm) (fun e => hcs e.symm) (fun e => hds e.symm)
  · exact D s3 a b d na3 nb3 nd3 nab nad nbd hbs hbx hdx
  · exact D a s3 s2 d na3.symm na2.symm nad.symm n23.symm nd3.symm nd2.symm (fun e => hbs e.symm) (fun e => hcs e.symm) hd
  · exact D a s3 s2 s1 na3.symm na2.symm na1.symm n23.symm n13.symm n12.symm (fun e => hbs e.symm) (fun e => hcs e.symm) (fun e => hds e.symm)
  · exact D s2 a c d na2 nc2 nd2 nac nad ncd hcs hcx hdx
  · exact D s3 a b d na3 nb3 nd3 nab nad nbd hbs hbx hdx
  · exact D s3 a b c na3 nb3 nc3 nab nac nbc hbs hbx hcx
  · exact D s3 a b c na3 nb3 nc3 nab nac nbc hbs hbx hcx
  · exact D s3 a b c na3 nb3 nc3 nab nac nbc hbs hbx hcx
  · exact D s3 a c d na3 nc3 nd3 nac nad ncd hcs hcx hdx

/-- The six-vertex case analysis: some perfect matching of good pairs has every two matched
pairs joined by a good cross pair. -/
lemma six {V : Type} (G : SimpleGraph V) (s1 s2 s3 : V) (r : Fin 6 → V) (bad : V → V → Prop)
    (bsymm : ∀ a b, bad a b → bad b a)
    (good' : ∀ a b, ¬ bad a b → G.Adj a b ∧ (G.Adj s1 a ∨ G.Adj s1 b) ∧ (G.Adj s2 a ∨ G.Adj s2 b) ∧
      (G.Adj s3 a ∨ G.Adj s3 b))
    (hs12 : G.Adj s1 s2) (hs13 : G.Adj s1 s3) (hs23 : G.Adj s2 s3)
    (hx : ∀ σ : Fin 6 → Fin 6, Function.Injective σ →
      Function.Injective ![s1, s2, s3, r (σ 0), r (σ 1), r (σ 2), r (σ 3), r (σ 4), r (σ 5)])
    (hbd : ∀ i j k l : Fin 6, j ≠ i → k ≠ i → l ≠ i → j ≠ k → j ≠ l → k ≠ l →
      bad (r i) (r j) → bad (r i) (r k) → bad (r i) (r l) → False) :
    IsMinor (⊤ : SimpleGraph (Fin 6)) G := by
  by_cases h01 : bad (r 0) (r 1)
  ·
    by_cases h02 : bad (r 0) (r 2)
    ·
      by_cases h03 : bad (r 0) (r 3)
      ·
        exact (hbd 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01 h02 h03).elim
      ·
        by_cases h12 : bad (r 1) (r 2)
        ·
          by_cases h14 : bad (r 1) (r 4)
          ·
            exact (hbd 1 0 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h01) h12 h14).elim
          ·
            by_cases h25 : bad (r 2) (r 5)
            ·
              exact (hbd 2 0 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h02) (bsymm _ _ h12) h25).elim
            ·
              by_cases h04 : bad (r 0) (r 4)
              ·
                exact (hbd 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01 h02 h04).elim
              ·
                by_cases h05 : bad (r 0) (r 5)
                ·
                  exact (hbd 0 1 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01 h02 h05).elim
                ·
                  by_cases h15 : bad (r 1) (r 5)
                  ·
                    exact (hbd 1 0 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h01) h12 h15).elim
                  ·
                    exact pat33 G ![s1, s2, s3, r 0, r 3, r 1, r 4, r 2, r 5] (hx ![0, 3, 1, 4, 2, 5] (by decide))
                      hs12 hs13 hs23 (good' _ _ h03).1 (good' _ _ h14).1 (good' _ _ h25).1 (good' _ _ h03).2.1 (good' _ _ h03).2.2.1 (good' _ _ h03).2.2.2 (good' _ _ h14).2.1 (good' _ _ h14).2.2.1 (good' _ _ h14).2.2.2 (good' _ _ h25).2.1 (good' _ _ h25).2.2.1 (good' _ _ h25).2.2.2 ((fun h => Or.inr (Or.inl h)) (good' _ _ h04).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h05).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h15).1)
        ·
          by_cases h45 : bad (r 4) (r 5)
          ·
            by_cases h14 : bad (r 1) (r 4)
            ·
              by_cases h15 : bad (r 1) (r 5)
              ·
                exact (hbd 1 0 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h01) h14 h15).elim
              ·
                by_cases h24 : bad (r 2) (r 4)
                ·
                  exact (hbd 4 1 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h14) (bsymm _ _ h24) h45).elim
                ·
                  by_cases h05 : bad (r 0) (r 5)
                  ·
                    exact (hbd 0 1 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01 h02 h05).elim
                  ·
                    by_cases h04 : bad (r 0) (r 4)
                    ·
                      exact (hbd 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01 h02 h04).elim
                    ·
                      exact pat33 G ![s1, s2, s3, r 0, r 3, r 1, r 5, r 2, r 4] (hx ![0, 3, 1, 5, 2, 4] (by decide))
                        hs12 hs13 hs23 (good' _ _ h03).1 (good' _ _ h15).1 (good' _ _ h24).1 (good' _ _ h03).2.1 (good' _ _ h03).2.2.1 (good' _ _ h03).2.2.2 (good' _ _ h15).2.1 (good' _ _ h15).2.2.1 (good' _ _ h15).2.2.2 (good' _ _ h24).2.1 (good' _ _ h24).2.2.1 (good' _ _ h24).2.2.2 ((fun h => Or.inr (Or.inl h)) (good' _ _ h05).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h04).1) (Or.inl (good' _ _ h12).1)
            ·
              by_cases h25 : bad (r 2) (r 5)
              ·
                by_cases h04 : bad (r 0) (r 4)
                ·
                  exact (hbd 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01 h02 h04).elim
                ·
                  by_cases h35 : bad (r 3) (r 5)
                  ·
                    exact (hbd 5 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h25) (bsymm _ _ h35) (bsymm _ _ h45)).elim
                  ·
                    by_cases h13 : bad (r 1) (r 3)
                    ·
                      by_cases h15 : bad (r 1) (r 5)
                      ·
                        exact (hbd 1 0 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h01) h13 h15).elim
                      ·
                        exact pat33 G ![s1, s2, s3, r 0, r 4, r 1, r 2, r 3, r 5] (hx ![0, 4, 1, 2, 3, 5] (by decide))
                          hs12 hs13 hs23 (good' _ _ h04).1 (good' _ _ h12).1 (good' _ _ h35).1 (good' _ _ h04).2.1 (good' _ _ h04).2.2.1 (good' _ _ h04).2.2.2 (good' _ _ h12).2.1 (good' _ _ h12).2.2.1 (good' _ _ h12).2.2.2 (good' _ _ h35).2.1 (good' _ _ h35).2.2.1 (good' _ _ h35).2.2.2 ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h14).1.symm) (Or.inl (good' _ _ h03).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h15).1)
                    ·
                      exact pat33 G ![s1, s2, s3, r 0, r 4, r 1, r 2, r 3, r 5] (hx ![0, 4, 1, 2, 3, 5] (by decide))
                        hs12 hs13 hs23 (good' _ _ h04).1 (good' _ _ h12).1 (good' _ _ h35).1 (good' _ _ h04).2.1 (good' _ _ h04).2.2.1 (good' _ _ h04).2.2.2 (good' _ _ h12).2.1 (good' _ _ h12).2.2.1 (good' _ _ h12).2.2.2 (good' _ _ h35).2.1 (good' _ _ h35).2.2.1 (good' _ _ h35).2.2.2 ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h14).1.symm) (Or.inl (good' _ _ h03).1) (Or.inl (good' _ _ h13).1)
              ·
                by_cases h04 : bad (r 0) (r 4)
                ·
                  exact (hbd 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01 h02 h04).elim
                ·
                  by_cases h05 : bad (r 0) (r 5)
                  ·
                    exact (hbd 0 1 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01 h02 h05).elim
                  ·
                    exact pat33 G ![s1, s2, s3, r 0, r 3, r 1, r 4, r 2, r 5] (hx ![0, 3, 1, 4, 2, 5] (by decide))
                      hs12 hs13 hs23 (good' _ _ h03).1 (good' _ _ h14).1 (good' _ _ h25).1 (good' _ _ h03).2.1 (good' _ _ h03).2.2.1 (good' _ _ h03).2.2.2 (good' _ _ h14).2.1 (good' _ _ h14).2.2.1 (good' _ _ h14).2.2.2 (good' _ _ h25).2.1 (good' _ _ h25).2.2.1 (good' _ _ h25).2.2.2 ((fun h => Or.inr (Or.inl h)) (good' _ _ h04).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h05).1) (Or.inl (good' _ _ h12).1)
          ·
            by_cases h13 : bad (r 1) (r 3)
            ·
              by_cases h23 : bad (r 2) (r 3)
              ·
                by_cases h14 : bad (r 1) (r 4)
                ·
                  exact (hbd 1 0 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h01) h13 h14).elim
                ·
                  by_cases h25 : bad (r 2) (r 5)
                  ·
                    exact (hbd 2 0 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h02) h23 h25).elim
                  ·
                    by_cases h04 : bad (r 0) (r 4)
                    ·
                      exact (hbd 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01 h02 h04).elim
                    ·
                      by_cases h05 : bad (r 0) (r 5)
                      ·
                        exact (hbd 0 1 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01 h02 h05).elim
                      ·
                        exact pat33 G ![s1, s2, s3, r 0, r 3, r 1, r 4, r 2, r 5] (hx ![0, 3, 1, 4, 2, 5] (by decide))
                          hs12 hs13 hs23 (good' _ _ h03).1 (good' _ _ h14).1 (good' _ _ h25).1 (good' _ _ h03).2.1 (good' _ _ h03).2.2.1 (good' _ _ h03).2.2.2 (good' _ _ h14).2.1 (good' _ _ h14).2.2.1 (good' _ _ h14).2.2.2 (good' _ _ h25).2.1 (good' _ _ h25).2.2.1 (good' _ _ h25).2.2.2 ((fun h => Or.inr (Or.inl h)) (good' _ _ h04).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h05).1) (Or.inl (good' _ _ h12).1)
              ·
                by_cases h04 : bad (r 0) (r 4)
                ·
                  exact (hbd 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01 h02 h04).elim
                ·
                  by_cases h14 : bad (r 1) (r 4)
                  ·
                    exact (hbd 1 0 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h01) h13 h14).elim
                  ·
                    exact pat33 G ![s1, s2, s3, r 0, r 3, r 1, r 2, r 4, r 5] (hx ![0, 3, 1, 2, 4, 5] (by decide))
                      hs12 hs13 hs23 (good' _ _ h03).1 (good' _ _ h12).1 (good' _ _ h45).1 (good' _ _ h03).2.1 (good' _ _ h03).2.2.1 (good' _ _ h03).2.2.2 (good' _ _ h12).2.1 (good' _ _ h12).2.2.1 (good' _ _ h12).2.2.2 (good' _ _ h45).2.1 (good' _ _ h45).2.2.1 (good' _ _ h45).2.2.2 ((fun h => Or.inr (Or.inr (Or.inr h))) (good' _ _ h23).1.symm) (Or.inl (good' _ _ h04).1) (Or.inl (good' _ _ h14).1)
            ·
              by_cases h04 : bad (r 0) (r 4)
              ·
                exact (hbd 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01 h02 h04).elim
              ·
                by_cases h14 : bad (r 1) (r 4)
                ·
                  by_cases h15 : bad (r 1) (r 5)
                  ·
                    exact (hbd 1 0 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h01) h14 h15).elim
                  ·
                    exact pat33 G ![s1, s2, s3, r 0, r 3, r 1, r 2, r 4, r 5] (hx ![0, 3, 1, 2, 4, 5] (by decide))
                      hs12 hs13 hs23 (good' _ _ h03).1 (good' _ _ h12).1 (good' _ _ h45).1 (good' _ _ h03).2.1 (good' _ _ h03).2.2.1 (good' _ _ h03).2.2.2 (good' _ _ h12).2.1 (good' _ _ h12).2.2.1 (good' _ _ h12).2.2.2 (good' _ _ h45).2.1 (good' _ _ h45).2.2.1 (good' _ _ h45).2.2.2 ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h13).1.symm) (Or.inl (good' _ _ h04).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h15).1)
                ·
                  exact pat33 G ![s1, s2, s3, r 0, r 3, r 1, r 2, r 4, r 5] (hx ![0, 3, 1, 2, 4, 5] (by decide))
                    hs12 hs13 hs23 (good' _ _ h03).1 (good' _ _ h12).1 (good' _ _ h45).1 (good' _ _ h03).2.1 (good' _ _ h03).2.2.1 (good' _ _ h03).2.2.2 (good' _ _ h12).2.1 (good' _ _ h12).2.2.1 (good' _ _ h12).2.2.2 (good' _ _ h45).2.1 (good' _ _ h45).2.2.1 (good' _ _ h45).2.2.2 ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h13).1.symm) (Or.inl (good' _ _ h04).1) (Or.inl (good' _ _ h14).1)
    ·
      by_cases h13 : bad (r 1) (r 3)
      ·
        by_cases h14 : bad (r 1) (r 4)
        ·
          exact (hbd 1 0 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h01) h13 h14).elim
        ·
          by_cases h35 : bad (r 3) (r 5)
          ·
            by_cases h15 : bad (r 1) (r 5)
            ·
              exact (hbd 1 0 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h01) h13 h15).elim
            ·
              by_cases h34 : bad (r 3) (r 4)
              ·
                exact (hbd 3 1 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h13) h34 h35).elim
              ·
                by_cases h05 : bad (r 0) (r 5)
                ·
                  by_cases h12 : bad (r 1) (r 2)
                  ·
                    exact (hbd 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h01) h12 h13).elim
                  ·
                    by_cases h03 : bad (r 0) (r 3)
                    ·
                      exact (hbd 0 1 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01 h03 h05).elim
                    ·
                      exact pat33 G ![s1, s2, s3, r 0, r 2, r 1, r 5, r 3, r 4] (hx ![0, 2, 1, 5, 3, 4] (by decide))
                        hs12 hs13 hs23 (good' _ _ h02).1 (good' _ _ h15).1 (good' _ _ h34).1 (good' _ _ h02).2.1 (good' _ _ h02).2.2.1 (good' _ _ h02).2.2.2 (good' _ _ h15).2.1 (good' _ _ h15).2.2.1 (good' _ _ h15).2.2.2 (good' _ _ h34).2.1 (good' _ _ h34).2.2.1 (good' _ _ h34).2.2.2 ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h12).1.symm) (Or.inl (good' _ _ h03).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h14).1)
                ·
                  by_cases h03 : bad (r 0) (r 3)
                  ·
                    exact (hbd 3 0 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h03) (bsymm _ _ h13) h35).elim
                  ·
                    exact pat33 G ![s1, s2, s3, r 0, r 2, r 1, r 5, r 3, r 4] (hx ![0, 2, 1, 5, 3, 4] (by decide))
                      hs12 hs13 hs23 (good' _ _ h02).1 (good' _ _ h15).1 (good' _ _ h34).1 (good' _ _ h02).2.1 (good' _ _ h02).2.2.1 (good' _ _ h02).2.2.2 (good' _ _ h15).2.1 (good' _ _ h15).2.2.1 (good' _ _ h15).2.2.2 (good' _ _ h34).2.1 (good' _ _ h34).2.2.1 (good' _ _ h34).2.2.2 ((fun h => Or.inr (Or.inl h)) (good' _ _ h05).1) (Or.inl (good' _ _ h03).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h14).1)
          ·
            by_cases h04 : bad (r 0) (r 4)
            ·
              by_cases h12 : bad (r 1) (r 2)
              ·
                exact (hbd 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h01) h12 h13).elim
              ·
                by_cases h03 : bad (r 0) (r 3)
                ·
                  exact (hbd 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01 h03 h04).elim
                ·
                  by_cases h15 : bad (r 1) (r 5)
                  ·
                    exact (hbd 1 0 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h01) h13 h15).elim
                  ·
                    exact pat33 G ![s1, s2, s3, r 0, r 2, r 1, r 4, r 3, r 5] (hx ![0, 2, 1, 4, 3, 5] (by decide))
                      hs12 hs13 hs23 (good' _ _ h02).1 (good' _ _ h14).1 (good' _ _ h35).1 (good' _ _ h02).2.1 (good' _ _ h02).2.2.1 (good' _ _ h02).2.2.2 (good' _ _ h14).2.1 (good' _ _ h14).2.2.1 (good' _ _ h14).2.2.2 (good' _ _ h35).2.1 (good' _ _ h35).2.2.1 (good' _ _ h35).2.2.2 ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h12).1.symm) (Or.inl (good' _ _ h03).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h15).1)
            ·
              by_cases h03 : bad (r 0) (r 3)
              ·
                by_cases h05 : bad (r 0) (r 5)
                ·
                  exact (hbd 0 1 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01 h03 h05).elim
                ·
                  by_cases h15 : bad (r 1) (r 5)
                  ·
                    exact (hbd 1 0 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h01) h13 h15).elim
                  ·
                    exact pat33 G ![s1, s2, s3, r 0, r 2, r 1, r 4, r 3, r 5] (hx ![0, 2, 1, 4, 3, 5] (by decide))
                      hs12 hs13 hs23 (good' _ _ h02).1 (good' _ _ h14).1 (good' _ _ h35).1 (good' _ _ h02).2.1 (good' _ _ h02).2.2.1 (good' _ _ h02).2.2.2 (good' _ _ h14).2.1 (good' _ _ h14).2.2.1 (good' _ _ h14).2.2.2 (good' _ _ h35).2.1 (good' _ _ h35).2.2.1 (good' _ _ h35).2.2.2 ((fun h => Or.inr (Or.inl h)) (good' _ _ h04).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h05).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h15).1)
              ·
                by_cases h15 : bad (r 1) (r 5)
                ·
                  exact (hbd 1 0 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h01) h13 h15).elim
                ·
                  exact pat33 G ![s1, s2, s3, r 0, r 2, r 1, r 4, r 3, r 5] (hx ![0, 2, 1, 4, 3, 5] (by decide))
                    hs12 hs13 hs23 (good' _ _ h02).1 (good' _ _ h14).1 (good' _ _ h35).1 (good' _ _ h02).2.1 (good' _ _ h02).2.2.1 (good' _ _ h02).2.2.2 (good' _ _ h14).2.1 (good' _ _ h14).2.2.1 (good' _ _ h14).2.2.2 (good' _ _ h35).2.1 (good' _ _ h35).2.2.1 (good' _ _ h35).2.2.2 ((fun h => Or.inr (Or.inl h)) (good' _ _ h04).1) (Or.inl (good' _ _ h03).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h15).1)
      ·
        by_cases h45 : bad (r 4) (r 5)
        ·
          by_cases h14 : bad (r 1) (r 4)
          ·
            by_cases h15 : bad (r 1) (r 5)
            ·
              exact (hbd 1 0 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h01) h14 h15).elim
            ·
              by_cases h34 : bad (r 3) (r 4)
              ·
                exact (hbd 4 1 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h14) (bsymm _ _ h34) h45).elim
              ·
                by_cases h05 : bad (r 0) (r 5)
                ·
                  by_cases h12 : bad (r 1) (r 2)
                  ·
                    exact (hbd 1 0 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h01) h12 h14).elim
                  ·
                    by_cases h03 : bad (r 0) (r 3)
                    ·
                      exact (hbd 0 1 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01 h03 h05).elim
                    ·
                      exact pat33 G ![s1, s2, s3, r 0, r 2, r 1, r 5, r 3, r 4] (hx ![0, 2, 1, 5, 3, 4] (by decide))
                        hs12 hs13 hs23 (good' _ _ h02).1 (good' _ _ h15).1 (good' _ _ h34).1 (good' _ _ h02).2.1 (good' _ _ h02).2.2.1 (good' _ _ h02).2.2.2 (good' _ _ h15).2.1 (good' _ _ h15).2.2.1 (good' _ _ h15).2.2.2 (good' _ _ h34).2.1 (good' _ _ h34).2.2.1 (good' _ _ h34).2.2.2 ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h12).1.symm) (Or.inl (good' _ _ h03).1) (Or.inl (good' _ _ h13).1)
                ·
                  by_cases h03 : bad (r 0) (r 3)
                  ·
                    by_cases h04 : bad (r 0) (r 4)
                    ·
                      exact (hbd 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01 h03 h04).elim
                    ·
                      exact pat33 G ![s1, s2, s3, r 0, r 2, r 1, r 5, r 3, r 4] (hx ![0, 2, 1, 5, 3, 4] (by decide))
                        hs12 hs13 hs23 (good' _ _ h02).1 (good' _ _ h15).1 (good' _ _ h34).1 (good' _ _ h02).2.1 (good' _ _ h02).2.2.1 (good' _ _ h02).2.2.2 (good' _ _ h15).2.1 (good' _ _ h15).2.2.1 (good' _ _ h15).2.2.2 (good' _ _ h34).2.1 (good' _ _ h34).2.2.1 (good' _ _ h34).2.2.2 ((fun h => Or.inr (Or.inl h)) (good' _ _ h05).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h04).1) (Or.inl (good' _ _ h13).1)
                  ·
                    exact pat33 G ![s1, s2, s3, r 0, r 2, r 1, r 5, r 3, r 4] (hx ![0, 2, 1, 5, 3, 4] (by decide))
                      hs12 hs13 hs23 (good' _ _ h02).1 (good' _ _ h15).1 (good' _ _ h34).1 (good' _ _ h02).2.1 (good' _ _ h02).2.2.1 (good' _ _ h02).2.2.2 (good' _ _ h15).2.1 (good' _ _ h15).2.2.1 (good' _ _ h15).2.2.2 (good' _ _ h34).2.1 (good' _ _ h34).2.2.1 (good' _ _ h34).2.2.2 ((fun h => Or.inr (Or.inl h)) (good' _ _ h05).1) (Or.inl (good' _ _ h03).1) (Or.inl (good' _ _ h13).1)
          ·
            by_cases h35 : bad (r 3) (r 5)
            ·
              by_cases h03 : bad (r 0) (r 3)
              ·
                by_cases h04 : bad (r 0) (r 4)
                ·
                  exact (hbd 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01 h03 h04).elim
                ·
                  by_cases h25 : bad (r 2) (r 5)
                  ·
                    exact (hbd 5 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h25) (bsymm _ _ h35) (bsymm _ _ h45)).elim
                  ·
                    by_cases h12 : bad (r 1) (r 2)
                    ·
                      by_cases h15 : bad (r 1) (r 5)
                      ·
                        exact (hbd 1 0 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h01) h12 h15).elim
                      ·
                        exact pat33 G ![s1, s2, s3, r 0, r 4, r 1, r 3, r 2, r 5] (hx ![0, 4, 1, 3, 2, 5] (by decide))
                          hs12 hs13 hs23 (good' _ _ h04).1 (good' _ _ h13).1 (good' _ _ h25).1 (good' _ _ h04).2.1 (good' _ _ h04).2.2.1 (good' _ _ h04).2.2.2 (good' _ _ h13).2.1 (good' _ _ h13).2.2.1 (good' _ _ h13).2.2.2 (good' _ _ h25).2.1 (good' _ _ h25).2.2.1 (good' _ _ h25).2.2.2 ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h14).1.symm) (Or.inl (good' _ _ h02).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h15).1)
                    ·
                      exact pat33 G ![s1, s2, s3, r 0, r 4, r 1, r 3, r 2, r 5] (hx ![0, 4, 1, 3, 2, 5] (by decide))
                        hs12 hs13 hs23 (good' _ _ h04).1 (good' _ _ h13).1 (good' _ _ h25).1 (good' _ _ h04).2.1 (good' _ _ h04).2.2.1 (good' _ _ h04).2.2.2 (good' _ _ h13).2.1 (good' _ _ h13).2.2.1 (good' _ _ h13).2.2.2 (good' _ _ h25).2.1 (good' _ _ h25).2.2.1 (good' _ _ h25).2.2.2 ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h14).1.symm) (Or.inl (good' _ _ h02).1) (Or.inl (good' _ _ h12).1)
              ·
                by_cases h25 : bad (r 2) (r 5)
                ·
                  exact (hbd 5 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h25) (bsymm _ _ h35) (bsymm _ _ h45)).elim
                ·
                  by_cases h12 : bad (r 1) (r 2)
                  ·
                    by_cases h15 : bad (r 1) (r 5)
                    ·
                      exact (hbd 1 0 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h01) h12 h15).elim
                    ·
                      exact pat33 G ![s1, s2, s3, r 0, r 3, r 1, r 4, r 2, r 5] (hx ![0, 3, 1, 4, 2, 5] (by decide))
                        hs12 hs13 hs23 (good' _ _ h03).1 (good' _ _ h14).1 (good' _ _ h25).1 (good' _ _ h03).2.1 (good' _ _ h03).2.2.1 (good' _ _ h03).2.2.2 (good' _ _ h14).2.1 (good' _ _ h14).2.2.1 (good' _ _ h14).2.2.2 (good' _ _ h25).2.1 (good' _ _ h25).2.2.1 (good' _ _ h25).2.2.2 ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h13).1.symm) (Or.inl (good' _ _ h02).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h15).1)
                  ·
                    exact pat33 G ![s1, s2, s3, r 0, r 3, r 1, r 4, r 2, r 5] (hx ![0, 3, 1, 4, 2, 5] (by decide))
                      hs12 hs13 hs23 (good' _ _ h03).1 (good' _ _ h14).1 (good' _ _ h25).1 (good' _ _ h03).2.1 (good' _ _ h03).2.2.1 (good' _ _ h03).2.2.2 (good' _ _ h14).2.1 (good' _ _ h14).2.2.1 (good' _ _ h14).2.2.2 (good' _ _ h25).2.1 (good' _ _ h25).2.2.1 (good' _ _ h25).2.2.2 ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h13).1.symm) (Or.inl (good' _ _ h02).1) (Or.inl (good' _ _ h12).1)
            ·
              by_cases h04 : bad (r 0) (r 4)
              ·
                by_cases h12 : bad (r 1) (r 2)
                ·
                  by_cases h24 : bad (r 2) (r 4)
                  ·
                    exact (hbd 4 0 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h04) (bsymm _ _ h24) h45).elim
                  ·
                    by_cases h03 : bad (r 0) (r 3)
                    ·
                      exact (hbd 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01 h03 h04).elim
                    ·
                      exact pat33 G ![s1, s2, s3, r 0, r 2, r 1, r 4, r 3, r 5] (hx ![0, 2, 1, 4, 3, 5] (by decide))
                        hs12 hs13 hs23 (good' _ _ h02).1 (good' _ _ h14).1 (good' _ _ h35).1 (good' _ _ h02).2.1 (good' _ _ h02).2.2.1 (good' _ _ h02).2.2.2 (good' _ _ h14).2.1 (good' _ _ h14).2.2.1 (good' _ _ h14).2.2.2 (good' _ _ h35).2.1 (good' _ _ h35).2.2.1 (good' _ _ h35).2.2.2 ((fun h => Or.inr (Or.inr (Or.inr h))) (good' _ _ h24).1) (Or.inl (good' _ _ h03).1) (Or.inl (good' _ _ h13).1)
                ·
                  by_cases h03 : bad (r 0) (r 3)
                  ·
                    exact (hbd 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01 h03 h04).elim
                  ·
                    exact pat33 G ![s1, s2, s3, r 0, r 2, r 1, r 4, r 3, r 5] (hx ![0, 2, 1, 4, 3, 5] (by decide))
                      hs12 hs13 hs23 (good' _ _ h02).1 (good' _ _ h14).1 (good' _ _ h35).1 (good' _ _ h02).2.1 (good' _ _ h02).2.2.1 (good' _ _ h02).2.2.2 (good' _ _ h14).2.1 (good' _ _ h14).2.2.1 (good' _ _ h14).2.2.2 (good' _ _ h35).2.1 (good' _ _ h35).2.2.1 (good' _ _ h35).2.2.2 ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h12).1.symm) (Or.inl (good' _ _ h03).1) (Or.inl (good' _ _ h13).1)
              ·
                by_cases h03 : bad (r 0) (r 3)
                ·
                  by_cases h05 : bad (r 0) (r 5)
                  ·
                    exact (hbd 0 1 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01 h03 h05).elim
                  ·
                    exact pat33 G ![s1, s2, s3, r 0, r 2, r 1, r 4, r 3, r 5] (hx ![0, 2, 1, 4, 3, 5] (by decide))
                      hs12 hs13 hs23 (good' _ _ h02).1 (good' _ _ h14).1 (good' _ _ h35).1 (good' _ _ h02).2.1 (good' _ _ h02).2.2.1 (good' _ _ h02).2.2.2 (good' _ _ h14).2.1 (good' _ _ h14).2.2.1 (good' _ _ h14).2.2.2 (good' _ _ h35).2.1 (good' _ _ h35).2.2.1 (good' _ _ h35).2.2.2 ((fun h => Or.inr (Or.inl h)) (good' _ _ h04).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h05).1) (Or.inl (good' _ _ h13).1)
                ·
                  exact pat33 G ![s1, s2, s3, r 0, r 2, r 1, r 4, r 3, r 5] (hx ![0, 2, 1, 4, 3, 5] (by decide))
                    hs12 hs13 hs23 (good' _ _ h02).1 (good' _ _ h14).1 (good' _ _ h35).1 (good' _ _ h02).2.1 (good' _ _ h02).2.2.1 (good' _ _ h02).2.2.2 (good' _ _ h14).2.1 (good' _ _ h14).2.2.1 (good' _ _ h14).2.2.2 (good' _ _ h35).2.1 (good' _ _ h35).2.2.1 (good' _ _ h35).2.2.2 ((fun h => Or.inr (Or.inl h)) (good' _ _ h04).1) (Or.inl (good' _ _ h03).1) (Or.inl (good' _ _ h13).1)
        ·
          by_cases h03 : bad (r 0) (r 3)
          ·
            by_cases h12 : bad (r 1) (r 2)
            ·
              by_cases h23 : bad (r 2) (r 3)
              ·
                by_cases h14 : bad (r 1) (r 4)
                ·
                  exact (hbd 1 0 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h01) h12 h14).elim
                ·
                  by_cases h35 : bad (r 3) (r 5)
                  ·
                    exact (hbd 3 0 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h03) (bsymm _ _ h23) h35).elim
                  ·
                    by_cases h04 : bad (r 0) (r 4)
                    ·
                      exact (hbd 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01 h03 h04).elim
                    ·
                      by_cases h05 : bad (r 0) (r 5)
                      ·
                        exact (hbd 0 1 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01 h03 h05).elim
                      ·
                        exact pat33 G ![s1, s2, s3, r 0, r 2, r 1, r 4, r 3, r 5] (hx ![0, 2, 1, 4, 3, 5] (by decide))
                          hs12 hs13 hs23 (good' _ _ h02).1 (good' _ _ h14).1 (good' _ _ h35).1 (good' _ _ h02).2.1 (good' _ _ h02).2.2.1 (good' _ _ h02).2.2.2 (good' _ _ h14).2.1 (good' _ _ h14).2.2.1 (good' _ _ h14).2.2.2 (good' _ _ h35).2.1 (good' _ _ h35).2.2.1 (good' _ _ h35).2.2.2 ((fun h => Or.inr (Or.inl h)) (good' _ _ h04).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h05).1) (Or.inl (good' _ _ h13).1)
              ·
                by_cases h04 : bad (r 0) (r 4)
                ·
                  exact (hbd 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01 h03 h04).elim
                ·
                  by_cases h14 : bad (r 1) (r 4)
                  ·
                    exact (hbd 1 0 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h01) h12 h14).elim
                  ·
                    exact pat33 G ![s1, s2, s3, r 0, r 2, r 1, r 3, r 4, r 5] (hx ![0, 2, 1, 3, 4, 5] (by decide))
                      hs12 hs13 hs23 (good' _ _ h02).1 (good' _ _ h13).1 (good' _ _ h45).1 (good' _ _ h02).2.1 (good' _ _ h02).2.2.1 (good' _ _ h02).2.2.2 (good' _ _ h13).2.1 (good' _ _ h13).2.2.1 (good' _ _ h13).2.2.2 (good' _ _ h45).2.1 (good' _ _ h45).2.2.1 (good' _ _ h45).2.2.2 ((fun h => Or.inr (Or.inr (Or.inr h))) (good' _ _ h23).1) (Or.inl (good' _ _ h04).1) (Or.inl (good' _ _ h14).1)
            ·
              by_cases h04 : bad (r 0) (r 4)
              ·
                exact (hbd 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01 h03 h04).elim
              ·
                by_cases h14 : bad (r 1) (r 4)
                ·
                  by_cases h15 : bad (r 1) (r 5)
                  ·
                    exact (hbd 1 0 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h01) h14 h15).elim
                  ·
                    exact pat33 G ![s1, s2, s3, r 0, r 2, r 1, r 3, r 4, r 5] (hx ![0, 2, 1, 3, 4, 5] (by decide))
                      hs12 hs13 hs23 (good' _ _ h02).1 (good' _ _ h13).1 (good' _ _ h45).1 (good' _ _ h02).2.1 (good' _ _ h02).2.2.1 (good' _ _ h02).2.2.2 (good' _ _ h13).2.1 (good' _ _ h13).2.2.1 (good' _ _ h13).2.2.2 (good' _ _ h45).2.1 (good' _ _ h45).2.2.1 (good' _ _ h45).2.2.2 ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h12).1.symm) (Or.inl (good' _ _ h04).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h15).1)
                ·
                  exact pat33 G ![s1, s2, s3, r 0, r 2, r 1, r 3, r 4, r 5] (hx ![0, 2, 1, 3, 4, 5] (by decide))
                    hs12 hs13 hs23 (good' _ _ h02).1 (good' _ _ h13).1 (good' _ _ h45).1 (good' _ _ h02).2.1 (good' _ _ h02).2.2.1 (good' _ _ h02).2.2.2 (good' _ _ h13).2.1 (good' _ _ h13).2.2.1 (good' _ _ h13).2.2.2 (good' _ _ h45).2.1 (good' _ _ h45).2.2.1 (good' _ _ h45).2.2.2 ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h12).1.symm) (Or.inl (good' _ _ h04).1) (Or.inl (good' _ _ h14).1)
          ·
            by_cases h04 : bad (r 0) (r 4)
            ·
              by_cases h05 : bad (r 0) (r 5)
              ·
                exact (hbd 0 1 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01 h04 h05).elim
              ·
                by_cases h14 : bad (r 1) (r 4)
                ·
                  by_cases h15 : bad (r 1) (r 5)
                  ·
                    exact (hbd 1 0 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h01) h14 h15).elim
                  ·
                    exact pat33 G ![s1, s2, s3, r 0, r 2, r 1, r 3, r 4, r 5] (hx ![0, 2, 1, 3, 4, 5] (by decide))
                      hs12 hs13 hs23 (good' _ _ h02).1 (good' _ _ h13).1 (good' _ _ h45).1 (good' _ _ h02).2.1 (good' _ _ h02).2.2.1 (good' _ _ h02).2.2.2 (good' _ _ h13).2.1 (good' _ _ h13).2.2.1 (good' _ _ h13).2.2.2 (good' _ _ h45).2.1 (good' _ _ h45).2.2.1 (good' _ _ h45).2.2.2 ((fun h => Or.inr (Or.inl h)) (good' _ _ h03).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h05).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h15).1)
                ·
                  exact pat33 G ![s1, s2, s3, r 0, r 2, r 1, r 3, r 4, r 5] (hx ![0, 2, 1, 3, 4, 5] (by decide))
                    hs12 hs13 hs23 (good' _ _ h02).1 (good' _ _ h13).1 (good' _ _ h45).1 (good' _ _ h02).2.1 (good' _ _ h02).2.2.1 (good' _ _ h02).2.2.2 (good' _ _ h13).2.1 (good' _ _ h13).2.2.1 (good' _ _ h13).2.2.2 (good' _ _ h45).2.1 (good' _ _ h45).2.2.1 (good' _ _ h45).2.2.2 ((fun h => Or.inr (Or.inl h)) (good' _ _ h03).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h05).1) (Or.inl (good' _ _ h14).1)
            ·
              by_cases h14 : bad (r 1) (r 4)
              ·
                by_cases h15 : bad (r 1) (r 5)
                ·
                  exact (hbd 1 0 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h01) h14 h15).elim
                ·
                  exact pat33 G ![s1, s2, s3, r 0, r 2, r 1, r 3, r 4, r 5] (hx ![0, 2, 1, 3, 4, 5] (by decide))
                    hs12 hs13 hs23 (good' _ _ h02).1 (good' _ _ h13).1 (good' _ _ h45).1 (good' _ _ h02).2.1 (good' _ _ h02).2.2.1 (good' _ _ h02).2.2.2 (good' _ _ h13).2.1 (good' _ _ h13).2.2.1 (good' _ _ h13).2.2.2 (good' _ _ h45).2.1 (good' _ _ h45).2.2.1 (good' _ _ h45).2.2.2 ((fun h => Or.inr (Or.inl h)) (good' _ _ h03).1) (Or.inl (good' _ _ h04).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h15).1)
              ·
                exact pat33 G ![s1, s2, s3, r 0, r 2, r 1, r 3, r 4, r 5] (hx ![0, 2, 1, 3, 4, 5] (by decide))
                  hs12 hs13 hs23 (good' _ _ h02).1 (good' _ _ h13).1 (good' _ _ h45).1 (good' _ _ h02).2.1 (good' _ _ h02).2.2.1 (good' _ _ h02).2.2.2 (good' _ _ h13).2.1 (good' _ _ h13).2.2.1 (good' _ _ h13).2.2.2 (good' _ _ h45).2.1 (good' _ _ h45).2.2.1 (good' _ _ h45).2.2.2 ((fun h => Or.inr (Or.inl h)) (good' _ _ h03).1) (Or.inl (good' _ _ h04).1) (Or.inl (good' _ _ h14).1)
  ·
    by_cases h23 : bad (r 2) (r 3)
    ·
      by_cases h24 : bad (r 2) (r 4)
      ·
        by_cases h25 : bad (r 2) (r 5)
        ·
          exact (hbd 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h23 h24 h25).elim
        ·
          by_cases h34 : bad (r 3) (r 4)
          ·
            by_cases h02 : bad (r 0) (r 2)
            ·
              exact (hbd 2 0 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h02) h23 h24).elim
            ·
              by_cases h13 : bad (r 1) (r 3)
              ·
                exact (hbd 3 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h13) (bsymm _ _ h23) h34).elim
              ·
                by_cases h45 : bad (r 4) (r 5)
                ·
                  exact (hbd 4 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h24) (bsymm _ _ h34) h45).elim
                ·
                  by_cases h14 : bad (r 1) (r 4)
                  ·
                    exact (hbd 4 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h14) (bsymm _ _ h24) (bsymm _ _ h34)).elim
                  ·
                    exact pat33 G ![s1, s2, s3, r 0, r 2, r 1, r 3, r 4, r 5] (hx ![0, 2, 1, 3, 4, 5] (by decide))
                      hs12 hs13 hs23 (good' _ _ h02).1 (good' _ _ h13).1 (good' _ _ h45).1 (good' _ _ h02).2.1 (good' _ _ h02).2.2.1 (good' _ _ h02).2.2.2 (good' _ _ h13).2.1 (good' _ _ h13).2.2.1 (good' _ _ h13).2.2.2 (good' _ _ h45).2.1 (good' _ _ h45).2.2.1 (good' _ _ h45).2.2.2 (Or.inl (good' _ _ h01).1) ((fun h => Or.inr (Or.inr (Or.inr h))) (good' _ _ h25).1) (Or.inl (good' _ _ h14).1)
          ·
            by_cases h02 : bad (r 0) (r 2)
            ·
              exact (hbd 2 0 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h02) h23 h24).elim
            ·
              by_cases h03 : bad (r 0) (r 3)
              ·
                by_cases h04 : bad (r 0) (r 4)
                ·
                  by_cases h13 : bad (r 1) (r 3)
                  ·
                    exact (hbd 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h03) (bsymm _ _ h13) (bsymm _ _ h23)).elim
                  ·
                    by_cases h35 : bad (r 3) (r 5)
                    ·
                      exact (hbd 3 0 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h03) (bsymm _ _ h23) h35).elim
                    ·
                      exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 5, r 3, r 4] (hx ![0, 1, 2, 5, 3, 4] (by decide))
                        hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h25).1 (good' _ _ h34).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h25).2.1 (good' _ _ h25).2.2.1 (good' _ _ h25).2.2.2 (good' _ _ h34).2.1 (good' _ _ h34).2.2.1 (good' _ _ h34).2.2.2 (Or.inl (good' _ _ h02).1) ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h13).1) ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h35).1.symm)
                ·
                  by_cases h35 : bad (r 3) (r 5)
                  ·
                    exact (hbd 3 0 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h03) (bsymm _ _ h23) h35).elim
                  ·
                    exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 5, r 3, r 4] (hx ![0, 1, 2, 5, 3, 4] (by decide))
                      hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h25).1 (good' _ _ h34).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h25).2.1 (good' _ _ h25).2.2.1 (good' _ _ h25).2.2.2 (good' _ _ h34).2.1 (good' _ _ h34).2.2.1 (good' _ _ h34).2.2.2 (Or.inl (good' _ _ h02).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h04).1) ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h35).1.symm)
              ·
                by_cases h35 : bad (r 3) (r 5)
                ·
                  by_cases h45 : bad (r 4) (r 5)
                  ·
                    by_cases h15 : bad (r 1) (r 5)
                    ·
                      exact (hbd 5 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h15) (bsymm _ _ h35) (bsymm _ _ h45)).elim
                    ·
                      by_cases h13 : bad (r 1) (r 3)
                      ·
                        exact (hbd 3 1 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h13) (bsymm _ _ h23) h35).elim
                      ·
                        exact pat33 G ![s1, s2, s3, r 0, r 2, r 1, r 5, r 3, r 4] (hx ![0, 2, 1, 5, 3, 4] (by decide))
                          hs12 hs13 hs23 (good' _ _ h02).1 (good' _ _ h15).1 (good' _ _ h34).1 (good' _ _ h02).2.1 (good' _ _ h02).2.2.1 (good' _ _ h02).2.2.2 (good' _ _ h15).2.1 (good' _ _ h15).2.2.1 (good' _ _ h15).2.2.2 (good' _ _ h34).2.1 (good' _ _ h34).2.2.1 (good' _ _ h34).2.2.2 (Or.inl (good' _ _ h01).1) (Or.inl (good' _ _ h03).1) (Or.inl (good' _ _ h13).1)
                  ·
                    exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 5, r 3, r 4] (hx ![0, 1, 2, 5, 3, 4] (by decide))
                      hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h25).1 (good' _ _ h34).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h25).2.1 (good' _ _ h25).2.2.1 (good' _ _ h25).2.2.2 (good' _ _ h34).2.1 (good' _ _ h34).2.2.1 (good' _ _ h34).2.2.2 (Or.inl (good' _ _ h02).1) (Or.inl (good' _ _ h03).1) ((fun h => Or.inr (Or.inr (Or.inr h))) (good' _ _ h45).1.symm)
                ·
                  exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 5, r 3, r 4] (hx ![0, 1, 2, 5, 3, 4] (by decide))
                    hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h25).1 (good' _ _ h34).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h25).2.1 (good' _ _ h25).2.2.1 (good' _ _ h25).2.2.2 (good' _ _ h34).2.1 (good' _ _ h34).2.2.1 (good' _ _ h34).2.2.2 (Or.inl (good' _ _ h02).1) (Or.inl (good' _ _ h03).1) ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h35).1.symm)
      ·
        by_cases h35 : bad (r 3) (r 5)
        ·
          by_cases h25 : bad (r 2) (r 5)
          ·
            by_cases h02 : bad (r 0) (r 2)
            ·
              exact (hbd 2 0 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h02) h23 h25).elim
            ·
              by_cases h13 : bad (r 1) (r 3)
              ·
                exact (hbd 3 1 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h13) (bsymm _ _ h23) h35).elim
              ·
                by_cases h45 : bad (r 4) (r 5)
                ·
                  exact (hbd 5 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h25) (bsymm _ _ h35) (bsymm _ _ h45)).elim
                ·
                  by_cases h14 : bad (r 1) (r 4)
                  ·
                    by_cases h15 : bad (r 1) (r 5)
                    ·
                      exact (hbd 5 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h15) (bsymm _ _ h25) (bsymm _ _ h35)).elim
                    ·
                      exact pat33 G ![s1, s2, s3, r 0, r 2, r 1, r 3, r 4, r 5] (hx ![0, 2, 1, 3, 4, 5] (by decide))
                        hs12 hs13 hs23 (good' _ _ h02).1 (good' _ _ h13).1 (good' _ _ h45).1 (good' _ _ h02).2.1 (good' _ _ h02).2.2.1 (good' _ _ h02).2.2.2 (good' _ _ h13).2.1 (good' _ _ h13).2.2.1 (good' _ _ h13).2.2.2 (good' _ _ h45).2.1 (good' _ _ h45).2.2.1 (good' _ _ h45).2.2.2 (Or.inl (good' _ _ h01).1) ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h24).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h15).1)
                  ·
                    exact pat33 G ![s1, s2, s3, r 0, r 2, r 1, r 3, r 4, r 5] (hx ![0, 2, 1, 3, 4, 5] (by decide))
                      hs12 hs13 hs23 (good' _ _ h02).1 (good' _ _ h13).1 (good' _ _ h45).1 (good' _ _ h02).2.1 (good' _ _ h02).2.2.1 (good' _ _ h02).2.2.2 (good' _ _ h13).2.1 (good' _ _ h13).2.2.1 (good' _ _ h13).2.2.2 (good' _ _ h45).2.1 (good' _ _ h45).2.2.1 (good' _ _ h45).2.2.2 (Or.inl (good' _ _ h01).1) ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h24).1) (Or.inl (good' _ _ h14).1)
          ·
            by_cases h34 : bad (r 3) (r 4)
            ·
              exact (hbd 3 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h23) h34 h35).elim
            ·
              by_cases h02 : bad (r 0) (r 2)
              ·
                by_cases h05 : bad (r 0) (r 5)
                ·
                  by_cases h12 : bad (r 1) (r 2)
                  ·
                    exact (hbd 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h02) (bsymm _ _ h12) h23).elim
                  ·
                    by_cases h03 : bad (r 0) (r 3)
                    ·
                      exact (hbd 0 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h02 h03 h05).elim
                    ·
                      exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 5, r 3, r 4] (hx ![0, 1, 2, 5, 3, 4] (by decide))
                        hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h25).1 (good' _ _ h34).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h25).2.1 (good' _ _ h25).2.2.1 (good' _ _ h25).2.2.2 (good' _ _ h34).2.1 (good' _ _ h34).2.2.1 (good' _ _ h34).2.2.2 ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h12).1) (Or.inl (good' _ _ h03).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h24).1)
                ·
                  by_cases h03 : bad (r 0) (r 3)
                  ·
                    exact (hbd 3 0 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h03) (bsymm _ _ h23) h35).elim
                  ·
                    exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 5, r 3, r 4] (hx ![0, 1, 2, 5, 3, 4] (by decide))
                      hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h25).1 (good' _ _ h34).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h25).2.1 (good' _ _ h25).2.2.1 (good' _ _ h25).2.2.2 (good' _ _ h34).2.1 (good' _ _ h34).2.2.1 (good' _ _ h34).2.2.2 ((fun h => Or.inr (Or.inl h)) (good' _ _ h05).1) (Or.inl (good' _ _ h03).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h24).1)
              ·
                by_cases h03 : bad (r 0) (r 3)
                ·
                  exact (hbd 3 0 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h03) (bsymm _ _ h23) h35).elim
                ·
                  exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 5, r 3, r 4] (hx ![0, 1, 2, 5, 3, 4] (by decide))
                    hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h25).1 (good' _ _ h34).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h25).2.1 (good' _ _ h25).2.2.1 (good' _ _ h25).2.2.2 (good' _ _ h34).2.1 (good' _ _ h34).2.2.1 (good' _ _ h34).2.2.2 (Or.inl (good' _ _ h02).1) (Or.inl (good' _ _ h03).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h24).1)
        ·
          by_cases h02 : bad (r 0) (r 2)
          ·
            by_cases h04 : bad (r 0) (r 4)
            ·
              by_cases h12 : bad (r 1) (r 2)
              ·
                exact (hbd 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h02) (bsymm _ _ h12) h23).elim
              ·
                by_cases h03 : bad (r 0) (r 3)
                ·
                  exact (hbd 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h02 h03 h04).elim
                ·
                  by_cases h25 : bad (r 2) (r 5)
                  ·
                    exact (hbd 2 0 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h02) h23 h25).elim
                  ·
                    exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 4, r 3, r 5] (hx ![0, 1, 2, 4, 3, 5] (by decide))
                      hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h24).1 (good' _ _ h35).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h24).2.1 (good' _ _ h24).2.2.1 (good' _ _ h24).2.2.2 (good' _ _ h35).2.1 (good' _ _ h35).2.2.1 (good' _ _ h35).2.2.2 ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h12).1) (Or.inl (good' _ _ h03).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h25).1)
            ·
              by_cases h03 : bad (r 0) (r 3)
              ·
                by_cases h05 : bad (r 0) (r 5)
                ·
                  exact (hbd 0 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h02 h03 h05).elim
                ·
                  by_cases h25 : bad (r 2) (r 5)
                  ·
                    exact (hbd 2 0 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h02) h23 h25).elim
                  ·
                    exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 4, r 3, r 5] (hx ![0, 1, 2, 4, 3, 5] (by decide))
                      hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h24).1 (good' _ _ h35).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h24).2.1 (good' _ _ h24).2.2.1 (good' _ _ h24).2.2.2 (good' _ _ h35).2.1 (good' _ _ h35).2.2.1 (good' _ _ h35).2.2.2 ((fun h => Or.inr (Or.inl h)) (good' _ _ h04).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h05).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h25).1)
              ·
                by_cases h25 : bad (r 2) (r 5)
                ·
                  exact (hbd 2 0 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h02) h23 h25).elim
                ·
                  exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 4, r 3, r 5] (hx ![0, 1, 2, 4, 3, 5] (by decide))
                    hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h24).1 (good' _ _ h35).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h24).2.1 (good' _ _ h24).2.2.1 (good' _ _ h24).2.2.2 (good' _ _ h35).2.1 (good' _ _ h35).2.2.1 (good' _ _ h35).2.2.2 ((fun h => Or.inr (Or.inl h)) (good' _ _ h04).1) (Or.inl (good' _ _ h03).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h25).1)
          ·
            by_cases h03 : bad (r 0) (r 3)
            ·
              by_cases h05 : bad (r 0) (r 5)
              ·
                by_cases h13 : bad (r 1) (r 3)
                ·
                  exact (hbd 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h03) (bsymm _ _ h13) (bsymm _ _ h23)).elim
                ·
                  by_cases h25 : bad (r 2) (r 5)
                  ·
                    by_cases h34 : bad (r 3) (r 4)
                    ·
                      exact (hbd 3 0 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h03) (bsymm _ _ h23) h34).elim
                    ·
                      exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 4, r 3, r 5] (hx ![0, 1, 2, 4, 3, 5] (by decide))
                        hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h24).1 (good' _ _ h35).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h24).2.1 (good' _ _ h24).2.2.1 (good' _ _ h24).2.2.2 (good' _ _ h35).2.1 (good' _ _ h35).2.2.1 (good' _ _ h35).2.2.2 (Or.inl (good' _ _ h02).1) ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h13).1) ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h34).1.symm)
                  ·
                    exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 4, r 3, r 5] (hx ![0, 1, 2, 4, 3, 5] (by decide))
                      hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h24).1 (good' _ _ h35).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h24).2.1 (good' _ _ h24).2.2.1 (good' _ _ h24).2.2.2 (good' _ _ h35).2.1 (good' _ _ h35).2.2.1 (good' _ _ h35).2.2.2 (Or.inl (good' _ _ h02).1) ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h13).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h25).1)
              ·
                by_cases h25 : bad (r 2) (r 5)
                ·
                  by_cases h34 : bad (r 3) (r 4)
                  ·
                    exact (hbd 3 0 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h03) (bsymm _ _ h23) h34).elim
                  ·
                    exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 4, r 3, r 5] (hx ![0, 1, 2, 4, 3, 5] (by decide))
                      hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h24).1 (good' _ _ h35).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h24).2.1 (good' _ _ h24).2.2.1 (good' _ _ h24).2.2.2 (good' _ _ h35).2.1 (good' _ _ h35).2.2.1 (good' _ _ h35).2.2.2 (Or.inl (good' _ _ h02).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h05).1) ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h34).1.symm)
                ·
                  exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 4, r 3, r 5] (hx ![0, 1, 2, 4, 3, 5] (by decide))
                    hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h24).1 (good' _ _ h35).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h24).2.1 (good' _ _ h24).2.2.1 (good' _ _ h24).2.2.2 (good' _ _ h35).2.1 (good' _ _ h35).2.2.1 (good' _ _ h35).2.2.2 (Or.inl (good' _ _ h02).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h05).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h25).1)
            ·
              by_cases h25 : bad (r 2) (r 5)
              ·
                by_cases h34 : bad (r 3) (r 4)
                ·
                  by_cases h45 : bad (r 4) (r 5)
                  ·
                    by_cases h14 : bad (r 1) (r 4)
                    ·
                      exact (hbd 4 1 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h14) (bsymm _ _ h34) h45).elim
                    ·
                      by_cases h13 : bad (r 1) (r 3)
                      ·
                        exact (hbd 3 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h13) (bsymm _ _ h23) h34).elim
                      ·
                        exact pat33 G ![s1, s2, s3, r 0, r 2, r 1, r 4, r 3, r 5] (hx ![0, 2, 1, 4, 3, 5] (by decide))
                          hs12 hs13 hs23 (good' _ _ h02).1 (good' _ _ h14).1 (good' _ _ h35).1 (good' _ _ h02).2.1 (good' _ _ h02).2.2.1 (good' _ _ h02).2.2.2 (good' _ _ h14).2.1 (good' _ _ h14).2.2.1 (good' _ _ h14).2.2.2 (good' _ _ h35).2.1 (good' _ _ h35).2.2.1 (good' _ _ h35).2.2.2 (Or.inl (good' _ _ h01).1) (Or.inl (good' _ _ h03).1) (Or.inl (good' _ _ h13).1)
                  ·
                    exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 4, r 3, r 5] (hx ![0, 1, 2, 4, 3, 5] (by decide))
                      hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h24).1 (good' _ _ h35).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h24).2.1 (good' _ _ h24).2.2.1 (good' _ _ h24).2.2.2 (good' _ _ h35).2.1 (good' _ _ h35).2.2.1 (good' _ _ h35).2.2.2 (Or.inl (good' _ _ h02).1) (Or.inl (good' _ _ h03).1) ((fun h => Or.inr (Or.inr (Or.inr h))) (good' _ _ h45).1)
                ·
                  exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 4, r 3, r 5] (hx ![0, 1, 2, 4, 3, 5] (by decide))
                    hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h24).1 (good' _ _ h35).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h24).2.1 (good' _ _ h24).2.2.1 (good' _ _ h24).2.2.2 (good' _ _ h35).2.1 (good' _ _ h35).2.2.1 (good' _ _ h35).2.2.2 (Or.inl (good' _ _ h02).1) (Or.inl (good' _ _ h03).1) ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h34).1.symm)
              ·
                exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 4, r 3, r 5] (hx ![0, 1, 2, 4, 3, 5] (by decide))
                  hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h24).1 (good' _ _ h35).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h24).2.1 (good' _ _ h24).2.2.1 (good' _ _ h24).2.2.2 (good' _ _ h35).2.1 (good' _ _ h35).2.2.1 (good' _ _ h35).2.2.2 (Or.inl (good' _ _ h02).1) (Or.inl (good' _ _ h03).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h25).1)
    ·
      by_cases h45 : bad (r 4) (r 5)
      ·
        by_cases h24 : bad (r 2) (r 4)
        ·
          by_cases h25 : bad (r 2) (r 5)
          ·
            by_cases h02 : bad (r 0) (r 2)
            ·
              exact (hbd 2 0 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h02) h24 h25).elim
            ·
              by_cases h14 : bad (r 1) (r 4)
              ·
                exact (hbd 4 1 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h14) (bsymm _ _ h24) h45).elim
              ·
                by_cases h35 : bad (r 3) (r 5)
                ·
                  exact (hbd 5 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h25) (bsymm _ _ h35) (bsymm _ _ h45)).elim
                ·
                  by_cases h13 : bad (r 1) (r 3)
                  ·
                    by_cases h15 : bad (r 1) (r 5)
                    ·
                      exact (hbd 5 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h15) (bsymm _ _ h25) (bsymm _ _ h45)).elim
                    ·
                      exact pat33 G ![s1, s2, s3, r 0, r 2, r 1, r 4, r 3, r 5] (hx ![0, 2, 1, 4, 3, 5] (by decide))
                        hs12 hs13 hs23 (good' _ _ h02).1 (good' _ _ h14).1 (good' _ _ h35).1 (good' _ _ h02).2.1 (good' _ _ h02).2.2.1 (good' _ _ h02).2.2.2 (good' _ _ h14).2.1 (good' _ _ h14).2.2.1 (good' _ _ h14).2.2.2 (good' _ _ h35).2.1 (good' _ _ h35).2.2.1 (good' _ _ h35).2.2.2 (Or.inl (good' _ _ h01).1) ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h23).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h15).1)
                  ·
                    exact pat33 G ![s1, s2, s3, r 0, r 2, r 1, r 4, r 3, r 5] (hx ![0, 2, 1, 4, 3, 5] (by decide))
                      hs12 hs13 hs23 (good' _ _ h02).1 (good' _ _ h14).1 (good' _ _ h35).1 (good' _ _ h02).2.1 (good' _ _ h02).2.2.1 (good' _ _ h02).2.2.2 (good' _ _ h14).2.1 (good' _ _ h14).2.2.1 (good' _ _ h14).2.2.2 (good' _ _ h35).2.1 (good' _ _ h35).2.2.1 (good' _ _ h35).2.2.2 (Or.inl (good' _ _ h01).1) ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h23).1) (Or.inl (good' _ _ h13).1)
          ·
            by_cases h34 : bad (r 3) (r 4)
            ·
              exact (hbd 4 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h24) (bsymm _ _ h34) h45).elim
            ·
              by_cases h02 : bad (r 0) (r 2)
              ·
                by_cases h05 : bad (r 0) (r 5)
                ·
                  by_cases h12 : bad (r 1) (r 2)
                  ·
                    exact (hbd 2 0 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h02) (bsymm _ _ h12) h24).elim
                  ·
                    by_cases h03 : bad (r 0) (r 3)
                    ·
                      exact (hbd 0 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h02 h03 h05).elim
                    ·
                      exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 5, r 3, r 4] (hx ![0, 1, 2, 5, 3, 4] (by decide))
                        hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h25).1 (good' _ _ h34).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h25).2.1 (good' _ _ h25).2.2.1 (good' _ _ h25).2.2.2 (good' _ _ h34).2.1 (good' _ _ h34).2.2.1 (good' _ _ h34).2.2.2 ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h12).1) (Or.inl (good' _ _ h03).1) (Or.inl (good' _ _ h23).1)
                ·
                  by_cases h03 : bad (r 0) (r 3)
                  ·
                    by_cases h04 : bad (r 0) (r 4)
                    ·
                      exact (hbd 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h02 h03 h04).elim
                    ·
                      exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 5, r 3, r 4] (hx ![0, 1, 2, 5, 3, 4] (by decide))
                        hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h25).1 (good' _ _ h34).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h25).2.1 (good' _ _ h25).2.2.1 (good' _ _ h25).2.2.2 (good' _ _ h34).2.1 (good' _ _ h34).2.2.1 (good' _ _ h34).2.2.2 ((fun h => Or.inr (Or.inl h)) (good' _ _ h05).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h04).1) (Or.inl (good' _ _ h23).1)
                  ·
                    exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 5, r 3, r 4] (hx ![0, 1, 2, 5, 3, 4] (by decide))
                      hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h25).1 (good' _ _ h34).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h25).2.1 (good' _ _ h25).2.2.1 (good' _ _ h25).2.2.2 (good' _ _ h34).2.1 (good' _ _ h34).2.2.1 (good' _ _ h34).2.2.2 ((fun h => Or.inr (Or.inl h)) (good' _ _ h05).1) (Or.inl (good' _ _ h03).1) (Or.inl (good' _ _ h23).1)
              ·
                by_cases h03 : bad (r 0) (r 3)
                ·
                  by_cases h04 : bad (r 0) (r 4)
                  ·
                    exact (hbd 4 0 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h04) (bsymm _ _ h24) h45).elim
                  ·
                    exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 5, r 3, r 4] (hx ![0, 1, 2, 5, 3, 4] (by decide))
                      hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h25).1 (good' _ _ h34).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h25).2.1 (good' _ _ h25).2.2.1 (good' _ _ h25).2.2.2 (good' _ _ h34).2.1 (good' _ _ h34).2.2.1 (good' _ _ h34).2.2.2 (Or.inl (good' _ _ h02).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h04).1) (Or.inl (good' _ _ h23).1)
                ·
                  exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 5, r 3, r 4] (hx ![0, 1, 2, 5, 3, 4] (by decide))
                    hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h25).1 (good' _ _ h34).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h25).2.1 (good' _ _ h25).2.2.1 (good' _ _ h25).2.2.2 (good' _ _ h34).2.1 (good' _ _ h34).2.2.1 (good' _ _ h34).2.2.2 (Or.inl (good' _ _ h02).1) (Or.inl (good' _ _ h03).1) (Or.inl (good' _ _ h23).1)
        ·
          by_cases h35 : bad (r 3) (r 5)
          ·
            by_cases h03 : bad (r 0) (r 3)
            ·
              by_cases h04 : bad (r 0) (r 4)
              ·
                by_cases h05 : bad (r 0) (r 5)
                ·
                  exact (hbd 0 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h03 h04 h05).elim
                ·
                  by_cases h13 : bad (r 1) (r 3)
                  ·
                    exact (hbd 3 0 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h03) (bsymm _ _ h13) h35).elim
                  ·
                    by_cases h02 : bad (r 0) (r 2)
                    ·
                      exact (hbd 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h02 h03 h04).elim
                    ·
                      exact pat33 G ![s1, s2, s3, r 0, r 5, r 1, r 3, r 2, r 4] (hx ![0, 5, 1, 3, 2, 4] (by decide))
                        hs12 hs13 hs23 (good' _ _ h05).1 (good' _ _ h13).1 (good' _ _ h24).1 (good' _ _ h05).2.1 (good' _ _ h05).2.2.1 (good' _ _ h05).2.2.2 (good' _ _ h13).2.1 (good' _ _ h13).2.2.1 (good' _ _ h13).2.2.2 (good' _ _ h24).2.1 (good' _ _ h24).2.2.1 (good' _ _ h24).2.2.2 (Or.inl (good' _ _ h01).1) (Or.inl (good' _ _ h02).1) ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h23).1.symm)
              ·
                by_cases h13 : bad (r 1) (r 3)
                ·
                  exact (hbd 3 0 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h03) (bsymm _ _ h13) h35).elim
                ·
                  by_cases h25 : bad (r 2) (r 5)
                  ·
                    exact (hbd 5 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h25) (bsymm _ _ h35) (bsymm _ _ h45)).elim
                  ·
                    exact pat33 G ![s1, s2, s3, r 0, r 4, r 1, r 3, r 2, r 5] (hx ![0, 4, 1, 3, 2, 5] (by decide))
                      hs12 hs13 hs23 (good' _ _ h04).1 (good' _ _ h13).1 (good' _ _ h25).1 (good' _ _ h04).2.1 (good' _ _ h04).2.2.1 (good' _ _ h04).2.2.2 (good' _ _ h13).2.1 (good' _ _ h13).2.2.1 (good' _ _ h13).2.2.2 (good' _ _ h25).2.1 (good' _ _ h25).2.2.1 (good' _ _ h25).2.2.2 (Or.inl (good' _ _ h01).1) ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h24).1.symm) ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h23).1.symm)
            ·
              by_cases h14 : bad (r 1) (r 4)
              ·
                by_cases h15 : bad (r 1) (r 5)
                ·
                  exact (hbd 5 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h15) (bsymm _ _ h35) (bsymm _ _ h45)).elim
                ·
                  by_cases h12 : bad (r 1) (r 2)
                  ·
                    by_cases h25 : bad (r 2) (r 5)
                    ·
                      exact (hbd 5 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h25) (bsymm _ _ h35) (bsymm _ _ h45)).elim
                    ·
                      exact pat33 G ![s1, s2, s3, r 0, r 3, r 1, r 5, r 2, r 4] (hx ![0, 3, 1, 5, 2, 4] (by decide))
                        hs12 hs13 hs23 (good' _ _ h03).1 (good' _ _ h15).1 (good' _ _ h24).1 (good' _ _ h03).2.1 (good' _ _ h03).2.2.1 (good' _ _ h03).2.2.2 (good' _ _ h15).2.1 (good' _ _ h15).2.2.1 (good' _ _ h15).2.2.2 (good' _ _ h24).2.1 (good' _ _ h24).2.2.1 (good' _ _ h24).2.2.2 (Or.inl (good' _ _ h01).1) ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h23).1.symm) ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h25).1.symm)
                  ·
                    exact pat33 G ![s1, s2, s3, r 0, r 3, r 1, r 5, r 2, r 4] (hx ![0, 3, 1, 5, 2, 4] (by decide))
                      hs12 hs13 hs23 (good' _ _ h03).1 (good' _ _ h15).1 (good' _ _ h24).1 (good' _ _ h03).2.1 (good' _ _ h03).2.2.1 (good' _ _ h03).2.2.2 (good' _ _ h15).2.1 (good' _ _ h15).2.2.1 (good' _ _ h15).2.2.2 (good' _ _ h24).2.1 (good' _ _ h24).2.2.1 (good' _ _ h24).2.2.2 (Or.inl (good' _ _ h01).1) ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h23).1.symm) (Or.inl (good' _ _ h12).1)
              ·
                by_cases h25 : bad (r 2) (r 5)
                ·
                  exact (hbd 5 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h25) (bsymm _ _ h35) (bsymm _ _ h45)).elim
                ·
                  exact pat33 G ![s1, s2, s3, r 0, r 3, r 1, r 4, r 2, r 5] (hx ![0, 3, 1, 4, 2, 5] (by decide))
                    hs12 hs13 hs23 (good' _ _ h03).1 (good' _ _ h14).1 (good' _ _ h25).1 (good' _ _ h03).2.1 (good' _ _ h03).2.2.1 (good' _ _ h03).2.2.2 (good' _ _ h14).2.1 (good' _ _ h14).2.2.1 (good' _ _ h14).2.2.2 (good' _ _ h25).2.1 (good' _ _ h25).2.2.1 (good' _ _ h25).2.2.2 (Or.inl (good' _ _ h01).1) ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h23).1.symm) ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h24).1.symm)
          ·
            by_cases h02 : bad (r 0) (r 2)
            ·
              by_cases h04 : bad (r 0) (r 4)
              ·
                by_cases h12 : bad (r 1) (r 2)
                ·
                  by_cases h14 : bad (r 1) (r 4)
                  ·
                    exact (hbd 4 0 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h04) (bsymm _ _ h14) h45).elim
                  ·
                    by_cases h03 : bad (r 0) (r 3)
                    ·
                      exact (hbd 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h02 h03 h04).elim
                    ·
                      exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 4, r 3, r 5] (hx ![0, 1, 2, 4, 3, 5] (by decide))
                        hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h24).1 (good' _ _ h35).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h24).2.1 (good' _ _ h24).2.2.1 (good' _ _ h24).2.2.2 (good' _ _ h35).2.1 (good' _ _ h35).2.2.1 (good' _ _ h35).2.2.2 ((fun h => Or.inr (Or.inr (Or.inr h))) (good' _ _ h14).1) (Or.inl (good' _ _ h03).1) (Or.inl (good' _ _ h23).1)
                ·
                  by_cases h03 : bad (r 0) (r 3)
                  ·
                    exact (hbd 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h02 h03 h04).elim
                  ·
                    exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 4, r 3, r 5] (hx ![0, 1, 2, 4, 3, 5] (by decide))
                      hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h24).1 (good' _ _ h35).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h24).2.1 (good' _ _ h24).2.2.1 (good' _ _ h24).2.2.2 (good' _ _ h35).2.1 (good' _ _ h35).2.2.1 (good' _ _ h35).2.2.2 ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h12).1) (Or.inl (good' _ _ h03).1) (Or.inl (good' _ _ h23).1)
              ·
                by_cases h03 : bad (r 0) (r 3)
                ·
                  by_cases h05 : bad (r 0) (r 5)
                  ·
                    exact (hbd 0 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h02 h03 h05).elim
                  ·
                    exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 4, r 3, r 5] (hx ![0, 1, 2, 4, 3, 5] (by decide))
                      hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h24).1 (good' _ _ h35).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h24).2.1 (good' _ _ h24).2.2.1 (good' _ _ h24).2.2.2 (good' _ _ h35).2.1 (good' _ _ h35).2.2.1 (good' _ _ h35).2.2.2 ((fun h => Or.inr (Or.inl h)) (good' _ _ h04).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h05).1) (Or.inl (good' _ _ h23).1)
                ·
                  exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 4, r 3, r 5] (hx ![0, 1, 2, 4, 3, 5] (by decide))
                    hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h24).1 (good' _ _ h35).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h24).2.1 (good' _ _ h24).2.2.1 (good' _ _ h24).2.2.2 (good' _ _ h35).2.1 (good' _ _ h35).2.2.1 (good' _ _ h35).2.2.2 ((fun h => Or.inr (Or.inl h)) (good' _ _ h04).1) (Or.inl (good' _ _ h03).1) (Or.inl (good' _ _ h23).1)
            ·
              by_cases h03 : bad (r 0) (r 3)
              ·
                by_cases h05 : bad (r 0) (r 5)
                ·
                  by_cases h13 : bad (r 1) (r 3)
                  ·
                    by_cases h15 : bad (r 1) (r 5)
                    ·
                      exact (hbd 5 0 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h05) (bsymm _ _ h15) (bsymm _ _ h45)).elim
                    ·
                      exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 4, r 3, r 5] (hx ![0, 1, 2, 4, 3, 5] (by decide))
                        hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h24).1 (good' _ _ h35).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h24).2.1 (good' _ _ h24).2.2.1 (good' _ _ h24).2.2.2 (good' _ _ h35).2.1 (good' _ _ h35).2.2.1 (good' _ _ h35).2.2.2 (Or.inl (good' _ _ h02).1) ((fun h => Or.inr (Or.inr (Or.inr h))) (good' _ _ h15).1) (Or.inl (good' _ _ h23).1)
                  ·
                    exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 4, r 3, r 5] (hx ![0, 1, 2, 4, 3, 5] (by decide))
                      hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h24).1 (good' _ _ h35).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h24).2.1 (good' _ _ h24).2.2.1 (good' _ _ h24).2.2.2 (good' _ _ h35).2.1 (good' _ _ h35).2.2.1 (good' _ _ h35).2.2.2 (Or.inl (good' _ _ h02).1) ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h13).1) (Or.inl (good' _ _ h23).1)
                ·
                  exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 4, r 3, r 5] (hx ![0, 1, 2, 4, 3, 5] (by decide))
                    hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h24).1 (good' _ _ h35).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h24).2.1 (good' _ _ h24).2.2.1 (good' _ _ h24).2.2.2 (good' _ _ h35).2.1 (good' _ _ h35).2.2.1 (good' _ _ h35).2.2.2 (Or.inl (good' _ _ h02).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h05).1) (Or.inl (good' _ _ h23).1)
              ·
                exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 4, r 3, r 5] (hx ![0, 1, 2, 4, 3, 5] (by decide))
                  hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h24).1 (good' _ _ h35).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h24).2.1 (good' _ _ h24).2.2.1 (good' _ _ h24).2.2.2 (good' _ _ h35).2.1 (good' _ _ h35).2.2.1 (good' _ _ h35).2.2.2 (Or.inl (good' _ _ h02).1) (Or.inl (good' _ _ h03).1) (Or.inl (good' _ _ h23).1)
      ·
        by_cases h02 : bad (r 0) (r 2)
        ·
          by_cases h03 : bad (r 0) (r 3)
          ·
            by_cases h12 : bad (r 1) (r 2)
            ·
              by_cases h13 : bad (r 1) (r 3)
              ·
                by_cases h24 : bad (r 2) (r 4)
                ·
                  exact (hbd 2 0 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h02) (bsymm _ _ h12) h24).elim
                ·
                  by_cases h35 : bad (r 3) (r 5)
                  ·
                    exact (hbd 3 0 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h03) (bsymm _ _ h13) h35).elim
                  ·
                    by_cases h04 : bad (r 0) (r 4)
                    ·
                      exact (hbd 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h02 h03 h04).elim
                    ·
                      by_cases h05 : bad (r 0) (r 5)
                      ·
                        exact (hbd 0 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h02 h03 h05).elim
                      ·
                        exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 4, r 3, r 5] (hx ![0, 1, 2, 4, 3, 5] (by decide))
                          hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h24).1 (good' _ _ h35).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h24).2.1 (good' _ _ h24).2.2.1 (good' _ _ h24).2.2.2 (good' _ _ h35).2.1 (good' _ _ h35).2.2.1 (good' _ _ h35).2.2.2 ((fun h => Or.inr (Or.inl h)) (good' _ _ h04).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h05).1) (Or.inl (good' _ _ h23).1)
              ·
                by_cases h04 : bad (r 0) (r 4)
                ·
                  exact (hbd 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h02 h03 h04).elim
                ·
                  by_cases h24 : bad (r 2) (r 4)
                  ·
                    exact (hbd 2 0 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h02) (bsymm _ _ h12) h24).elim
                  ·
                    exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 3, r 4, r 5] (hx ![0, 1, 2, 3, 4, 5] (by decide))
                      hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h23).1 (good' _ _ h45).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h23).2.1 (good' _ _ h23).2.2.1 (good' _ _ h23).2.2.2 (good' _ _ h45).2.1 (good' _ _ h45).2.2.1 (good' _ _ h45).2.2.2 ((fun h => Or.inr (Or.inr (Or.inr h))) (good' _ _ h13).1) (Or.inl (good' _ _ h04).1) (Or.inl (good' _ _ h24).1)
            ·
              by_cases h04 : bad (r 0) (r 4)
              ·
                exact (hbd 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h02 h03 h04).elim
              ·
                by_cases h24 : bad (r 2) (r 4)
                ·
                  by_cases h25 : bad (r 2) (r 5)
                  ·
                    exact (hbd 2 0 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h02) h24 h25).elim
                  ·
                    exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 3, r 4, r 5] (hx ![0, 1, 2, 3, 4, 5] (by decide))
                      hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h23).1 (good' _ _ h45).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h23).2.1 (good' _ _ h23).2.2.1 (good' _ _ h23).2.2.2 (good' _ _ h45).2.1 (good' _ _ h45).2.2.1 (good' _ _ h45).2.2.2 ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h12).1) (Or.inl (good' _ _ h04).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h25).1)
                ·
                  exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 3, r 4, r 5] (hx ![0, 1, 2, 3, 4, 5] (by decide))
                    hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h23).1 (good' _ _ h45).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h23).2.1 (good' _ _ h23).2.2.1 (good' _ _ h23).2.2.2 (good' _ _ h45).2.1 (good' _ _ h45).2.2.1 (good' _ _ h45).2.2.2 ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h12).1) (Or.inl (good' _ _ h04).1) (Or.inl (good' _ _ h24).1)
          ·
            by_cases h04 : bad (r 0) (r 4)
            ·
              by_cases h05 : bad (r 0) (r 5)
              ·
                exact (hbd 0 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h02 h04 h05).elim
              ·
                by_cases h24 : bad (r 2) (r 4)
                ·
                  by_cases h25 : bad (r 2) (r 5)
                  ·
                    exact (hbd 2 0 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h02) h24 h25).elim
                  ·
                    exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 3, r 4, r 5] (hx ![0, 1, 2, 3, 4, 5] (by decide))
                      hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h23).1 (good' _ _ h45).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h23).2.1 (good' _ _ h23).2.2.1 (good' _ _ h23).2.2.2 (good' _ _ h45).2.1 (good' _ _ h45).2.2.1 (good' _ _ h45).2.2.2 ((fun h => Or.inr (Or.inl h)) (good' _ _ h03).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h05).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h25).1)
                ·
                  exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 3, r 4, r 5] (hx ![0, 1, 2, 3, 4, 5] (by decide))
                    hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h23).1 (good' _ _ h45).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h23).2.1 (good' _ _ h23).2.2.1 (good' _ _ h23).2.2.2 (good' _ _ h45).2.1 (good' _ _ h45).2.2.1 (good' _ _ h45).2.2.2 ((fun h => Or.inr (Or.inl h)) (good' _ _ h03).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h05).1) (Or.inl (good' _ _ h24).1)
            ·
              by_cases h24 : bad (r 2) (r 4)
              ·
                by_cases h25 : bad (r 2) (r 5)
                ·
                  exact (hbd 2 0 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h02) h24 h25).elim
                ·
                  exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 3, r 4, r 5] (hx ![0, 1, 2, 3, 4, 5] (by decide))
                    hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h23).1 (good' _ _ h45).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h23).2.1 (good' _ _ h23).2.2.1 (good' _ _ h23).2.2.2 (good' _ _ h45).2.1 (good' _ _ h45).2.2.1 (good' _ _ h45).2.2.2 ((fun h => Or.inr (Or.inl h)) (good' _ _ h03).1) (Or.inl (good' _ _ h04).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h25).1)
              ·
                exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 3, r 4, r 5] (hx ![0, 1, 2, 3, 4, 5] (by decide))
                  hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h23).1 (good' _ _ h45).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h23).2.1 (good' _ _ h23).2.2.1 (good' _ _ h23).2.2.2 (good' _ _ h45).2.1 (good' _ _ h45).2.2.1 (good' _ _ h45).2.2.2 ((fun h => Or.inr (Or.inl h)) (good' _ _ h03).1) (Or.inl (good' _ _ h04).1) (Or.inl (good' _ _ h24).1)
        ·
          by_cases h04 : bad (r 0) (r 4)
          ·
            by_cases h05 : bad (r 0) (r 5)
            ·
              by_cases h14 : bad (r 1) (r 4)
              ·
                by_cases h15 : bad (r 1) (r 5)
                ·
                  by_cases h24 : bad (r 2) (r 4)
                  ·
                    exact (hbd 4 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h04) (bsymm _ _ h14) (bsymm _ _ h24)).elim
                  ·
                    by_cases h35 : bad (r 3) (r 5)
                    ·
                      exact (hbd 5 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h05) (bsymm _ _ h15) (bsymm _ _ h35)).elim
                    ·
                      by_cases h03 : bad (r 0) (r 3)
                      ·
                        exact (hbd 0 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h03 h04 h05).elim
                      ·
                        exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 4, r 3, r 5] (hx ![0, 1, 2, 4, 3, 5] (by decide))
                          hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h24).1 (good' _ _ h35).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h24).2.1 (good' _ _ h24).2.2.1 (good' _ _ h24).2.2.2 (good' _ _ h35).2.1 (good' _ _ h35).2.2.1 (good' _ _ h35).2.2.2 (Or.inl (good' _ _ h02).1) (Or.inl (good' _ _ h03).1) (Or.inl (good' _ _ h23).1)
                ·
                  by_cases h24 : bad (r 2) (r 4)
                  ·
                    exact (hbd 4 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h04) (bsymm _ _ h14) (bsymm _ _ h24)).elim
                  ·
                    exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 3, r 4, r 5] (hx ![0, 1, 2, 3, 4, 5] (by decide))
                      hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h23).1 (good' _ _ h45).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h23).2.1 (good' _ _ h23).2.2.1 (good' _ _ h23).2.2.2 (good' _ _ h45).2.1 (good' _ _ h45).2.2.1 (good' _ _ h45).2.2.2 (Or.inl (good' _ _ h02).1) ((fun h => Or.inr (Or.inr (Or.inr h))) (good' _ _ h15).1) (Or.inl (good' _ _ h24).1)
              ·
                by_cases h24 : bad (r 2) (r 4)
                ·
                  by_cases h25 : bad (r 2) (r 5)
                  ·
                    by_cases h34 : bad (r 3) (r 4)
                    ·
                      exact (hbd 4 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h04) (bsymm _ _ h24) (bsymm _ _ h34)).elim
                    ·
                      exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 3, r 4, r 5] (hx ![0, 1, 2, 3, 4, 5] (by decide))
                        hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h23).1 (good' _ _ h45).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h23).2.1 (good' _ _ h23).2.2.1 (good' _ _ h23).2.2.2 (good' _ _ h45).2.1 (good' _ _ h45).2.2.1 (good' _ _ h45).2.2.2 (Or.inl (good' _ _ h02).1) ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h14).1) ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h34).1)
                  ·
                    exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 3, r 4, r 5] (hx ![0, 1, 2, 3, 4, 5] (by decide))
                      hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h23).1 (good' _ _ h45).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h23).2.1 (good' _ _ h23).2.2.1 (good' _ _ h23).2.2.2 (good' _ _ h45).2.1 (good' _ _ h45).2.2.1 (good' _ _ h45).2.2.2 (Or.inl (good' _ _ h02).1) ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h14).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h25).1)
                ·
                  exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 3, r 4, r 5] (hx ![0, 1, 2, 3, 4, 5] (by decide))
                    hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h23).1 (good' _ _ h45).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h23).2.1 (good' _ _ h23).2.2.1 (good' _ _ h23).2.2.2 (good' _ _ h45).2.1 (good' _ _ h45).2.2.1 (good' _ _ h45).2.2.2 (Or.inl (good' _ _ h02).1) ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h14).1) (Or.inl (good' _ _ h24).1)
            ·
              by_cases h24 : bad (r 2) (r 4)
              ·
                by_cases h25 : bad (r 2) (r 5)
                ·
                  by_cases h34 : bad (r 3) (r 4)
                  ·
                    exact (hbd 4 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h04) (bsymm _ _ h24) (bsymm _ _ h34)).elim
                  ·
                    exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 3, r 4, r 5] (hx ![0, 1, 2, 3, 4, 5] (by decide))
                      hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h23).1 (good' _ _ h45).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h23).2.1 (good' _ _ h23).2.2.1 (good' _ _ h23).2.2.2 (good' _ _ h45).2.1 (good' _ _ h45).2.2.1 (good' _ _ h45).2.2.2 (Or.inl (good' _ _ h02).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h05).1) ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h34).1)
                ·
                  exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 3, r 4, r 5] (hx ![0, 1, 2, 3, 4, 5] (by decide))
                    hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h23).1 (good' _ _ h45).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h23).2.1 (good' _ _ h23).2.2.1 (good' _ _ h23).2.2.2 (good' _ _ h45).2.1 (good' _ _ h45).2.2.1 (good' _ _ h45).2.2.2 (Or.inl (good' _ _ h02).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h05).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h25).1)
              ·
                exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 3, r 4, r 5] (hx ![0, 1, 2, 3, 4, 5] (by decide))
                  hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h23).1 (good' _ _ h45).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h23).2.1 (good' _ _ h23).2.2.1 (good' _ _ h23).2.2.2 (good' _ _ h45).2.1 (good' _ _ h45).2.2.1 (good' _ _ h45).2.2.2 (Or.inl (good' _ _ h02).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h05).1) (Or.inl (good' _ _ h24).1)
          ·
            by_cases h24 : bad (r 2) (r 4)
            ·
              by_cases h25 : bad (r 2) (r 5)
              ·
                by_cases h34 : bad (r 3) (r 4)
                ·
                  by_cases h35 : bad (r 3) (r 5)
                  ·
                    by_cases h13 : bad (r 1) (r 3)
                    ·
                      exact (hbd 3 1 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h13) h34 h35).elim
                    ·
                      by_cases h14 : bad (r 1) (r 4)
                      ·
                        exact (hbd 4 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (bsymm _ _ h14) (bsymm _ _ h24) (bsymm _ _ h34)).elim
                      ·
                        exact pat33 G ![s1, s2, s3, r 0, r 2, r 1, r 3, r 4, r 5] (hx ![0, 2, 1, 3, 4, 5] (by decide))
                          hs12 hs13 hs23 (good' _ _ h02).1 (good' _ _ h13).1 (good' _ _ h45).1 (good' _ _ h02).2.1 (good' _ _ h02).2.2.1 (good' _ _ h02).2.2.2 (good' _ _ h13).2.1 (good' _ _ h13).2.2.1 (good' _ _ h13).2.2.2 (good' _ _ h45).2.1 (good' _ _ h45).2.2.1 (good' _ _ h45).2.2.2 (Or.inl (good' _ _ h01).1) (Or.inl (good' _ _ h04).1) (Or.inl (good' _ _ h14).1)
                  ·
                    exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 3, r 4, r 5] (hx ![0, 1, 2, 3, 4, 5] (by decide))
                      hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h23).1 (good' _ _ h45).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h23).2.1 (good' _ _ h23).2.2.1 (good' _ _ h23).2.2.2 (good' _ _ h45).2.1 (good' _ _ h45).2.2.1 (good' _ _ h45).2.2.2 (Or.inl (good' _ _ h02).1) (Or.inl (good' _ _ h04).1) ((fun h => Or.inr (Or.inr (Or.inr h))) (good' _ _ h35).1)
                ·
                  exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 3, r 4, r 5] (hx ![0, 1, 2, 3, 4, 5] (by decide))
                    hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h23).1 (good' _ _ h45).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h23).2.1 (good' _ _ h23).2.2.1 (good' _ _ h23).2.2.2 (good' _ _ h45).2.1 (good' _ _ h45).2.2.1 (good' _ _ h45).2.2.2 (Or.inl (good' _ _ h02).1) (Or.inl (good' _ _ h04).1) ((fun h => Or.inr (Or.inr (Or.inl h))) (good' _ _ h34).1)
              ·
                exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 3, r 4, r 5] (hx ![0, 1, 2, 3, 4, 5] (by decide))
                  hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h23).1 (good' _ _ h45).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h23).2.1 (good' _ _ h23).2.2.1 (good' _ _ h23).2.2.2 (good' _ _ h45).2.1 (good' _ _ h45).2.2.1 (good' _ _ h45).2.2.2 (Or.inl (good' _ _ h02).1) (Or.inl (good' _ _ h04).1) ((fun h => Or.inr (Or.inl h)) (good' _ _ h25).1)
            ·
              exact pat33 G ![s1, s2, s3, r 0, r 1, r 2, r 3, r 4, r 5] (hx ![0, 1, 2, 3, 4, 5] (by decide))
                hs12 hs13 hs23 (good' _ _ h01).1 (good' _ _ h23).1 (good' _ _ h45).1 (good' _ _ h01).2.1 (good' _ _ h01).2.2.1 (good' _ _ h01).2.2.2 (good' _ _ h23).2.1 (good' _ _ h23).2.2.1 (good' _ _ h23).2.2.2 (good' _ _ h45).2.1 (good' _ _ h45).2.2.1 (good' _ _ h45).2.2.2 (Or.inl (good' _ _ h02).1) (Or.inl (good' _ _ h04).1) (Or.inl (good' _ _ h24).1)

theorem card_nine_hasK6Minor {V : Type} [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V = 9) (h6 : IsKVertexConnected G 6) : IsMinor (⊤ : SimpleGraph (Fin 6)) G := by
  classical
  have hdeg : ∀ v : V, 6 ≤ (G.neighborFinset v).card := fun v => by
    rw [G.card_neighborFinset_eq_degree]; exact isKVertexConnected_le_degree G h6 v
  have D : ∀ v p q r : V, p ≠ v → q ≠ v → r ≠ v → p ≠ q → p ≠ r → q ≠ r →
      ¬ G.Adj v p → ¬ G.Adj v q → ¬ G.Adj v r → False := by
    intro v p q r hpv hqv hrv hpq hpr hqr hp hq hr
    have hsub : G.neighborFinset v ⊆ (((Finset.univ.erase v).erase p).erase q).erase r := by
      intro y hy
      have hvy : G.Adj v y := (G.mem_neighborFinset v y).mp hy
      refine Finset.mem_erase.mpr ⟨fun h => hr (h ▸ hvy), Finset.mem_erase.mpr
        ⟨fun h => hq (h ▸ hvy), Finset.mem_erase.mpr ⟨fun h => hp (h ▸ hvy),
          Finset.mem_erase.mpr ⟨(G.ne_of_adj hvy).symm, Finset.mem_univ y⟩⟩⟩⟩
    have h1 : p ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hpv, Finset.mem_univ p⟩
    have h2 : q ∈ (Finset.univ.erase v).erase p :=
      Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_erase.mpr ⟨hqv, Finset.mem_univ q⟩⟩
    have h3 : r ∈ ((Finset.univ.erase v).erase p).erase q :=
      Finset.mem_erase.mpr ⟨hqr.symm, Finset.mem_erase.mpr ⟨hpr.symm,
        Finset.mem_erase.mpr ⟨hrv, Finset.mem_univ r⟩⟩⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem h3, Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard] at hle
    have := hdeg v
    omega
  -- three pairwise adjacent vertices
  obtain ⟨s1⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨s2, hs2⟩ : (G.neighborFinset s1).Nonempty :=
    Finset.card_pos.mp (by have := hdeg s1; omega)
  have hs12 : G.Adj s1 s2 := (G.mem_neighborFinset s1 s2).mp hs2
  obtain ⟨s3, hs3⟩ : (G.neighborFinset s1 ∩ G.neighborFinset s2).Nonempty := by
    apply Finset.card_pos.mp
    have hu := Finset.card_union_add_card_inter (G.neighborFinset s1) (G.neighborFinset s2)
    have hle : (G.neighborFinset s1 ∪ G.neighborFinset s2).card ≤ 9 := by
      rw [← hcard]; exact Finset.card_le_univ _
    have := hdeg s1
    have := hdeg s2
    omega
  rw [Finset.mem_inter, G.mem_neighborFinset, G.mem_neighborFinset] at hs3
  obtain ⟨hs13, hs23⟩ := hs3
  have n12 : s1 ≠ s2 := G.ne_of_adj hs12
  have n13 : s1 ≠ s3 := G.ne_of_adj hs13
  have n23 : s2 ≠ s3 := G.ne_of_adj hs23
  -- the six other vertices
  let S : Finset V := {s1, s2, s3}
  have hS : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [n12, n13]),
      Finset.card_insert_of_notMem (by simp [n23]), Finset.card_singleton]
  let T : Finset V := Finset.univ \ S
  have hT : T.card = 6 := by
    rw [Finset.card_univ_sdiff, hS, hcard]
  obtain ⟨r, hr, hrS⟩ : ∃ r : Fin 6 → V, Function.Injective r ∧
      ∀ k, r k ≠ s1 ∧ r k ≠ s2 ∧ r k ≠ s3 := by
    refine ⟨fun k => (T.equivFin.symm (Fin.cast hT.symm k)).1,
      Subtype.val_injective.comp (T.equivFin.symm.injective.comp (Fin.cast_injective _)), ?_⟩
    intro k
    have hk := (T.equivFin.symm (Fin.cast hT.symm k)).2
    simp only [T, S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, true_and, not_or] at hk
    exact hk
  have hx : ∀ σ : Fin 6 → Fin 6, Function.Injective σ →
      Function.Injective ![s1, s2, s3, r (σ 0), r (σ 1), r (σ 2), r (σ 3), r (σ 4), r (σ 5)] := by
    intro σ hσ i j hij
    have hrr : ∀ a b : Fin 6, r (σ a) = r (σ b) → a = b := fun a b h => hσ (hr h)
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact absurd hij n12 | exact absurd hij.symm n12
      | exact absurd hij n13 | exact absurd hij.symm n13
      | exact absurd hij n23 | exact absurd hij.symm n23
      | exact absurd hij.symm (hrS _).1 | exact absurd hij (hrS _).1
      | exact absurd hij.symm (hrS _).2.1 | exact absurd hij (hrS _).2.1
      | exact absurd hij.symm (hrS _).2.2 | exact absurd hij (hrS _).2.2
      | exact absurd (hrr _ _ hij) (by decide)
  let bad : V → V → Prop := fun a b => (¬ G.Adj a b ∨ (¬ G.Adj s1 a ∧ ¬ G.Adj s1 b) ∨ (¬ G.Adj s2 a ∧ ¬ G.Adj s2 b) ∨
      (¬ G.Adj s3 a ∧ ¬ G.Adj s3 b))
  have hbd : ∀ i j k l : Fin 6, j ≠ i → k ≠ i → l ≠ i → j ≠ k → j ≠ l → k ≠ l →
      bad (r i) (r j) → bad (r i) (r k) → bad (r i) (r l) → False := by
    intro i j k l hji hki hli hjk hjl hkl hb hc hd
    exact bad_deg G D n12 n13 n23 (hr.ne hji.symm) (hr.ne hki.symm) (hr.ne hli.symm)
      (hr.ne hjk) (hr.ne hjl) (hr.ne hkl) (hrS i).1 (hrS i).2.1 (hrS i).2.2
      (hrS j).1 (hrS j).2.1 (hrS j).2.2 (hrS k).1 (hrS k).2.1 (hrS k).2.2
      (hrS l).1 (hrS l).2.1 (hrS l).2.2 hb hc hd
  exact six G s1 s2 s3 r bad (fun _ _ h => bad_symm G h) (fun _ _ h => good G h)
    hs12 hs13 hs23 hx hbd


/-- Every `6`-connected graph on `8` vertices has a `K_6` minor. -/
theorem card_eight_hasK6Minor {V : Type} [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V = 8) (h6 : IsKVertexConnected G 6) :
    IsMinor (⊤ : SimpleGraph (Fin 6)) G := by
  classical
  have hmax1 : ∀ u v w : V, v ≠ u → w ≠ u → ¬ G.Adj u v → ¬ G.Adj u w → v = w := by
    intro u v w hvu hwu hnuv hnuw
    by_contra hvw
    have hdeg : 6 ≤ (G.neighborFinset u).card := by
      rw [G.card_neighborFinset_eq_degree]
      exact isKVertexConnected_le_degree G h6 u
    have hsub : G.neighborFinset u ⊆ ((Finset.univ.erase u).erase v).erase w := by
      intro x hx
      have hxu : G.Adj u x := (G.mem_neighborFinset u x).mp hx
      refine Finset.mem_erase.mpr ⟨fun h => hnuw (h ▸ hxu),
        Finset.mem_erase.mpr ⟨fun h => hnuv (h ▸ hxu),
          Finset.mem_erase.mpr ⟨(G.ne_of_adj hxu).symm, Finset.mem_univ x⟩⟩⟩
    have hv_in : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩
    have hw_in : w ∈ (Finset.univ.erase u).erase v :=
      Finset.mem_erase.mpr ⟨Ne.symm hvw, Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hw_in, Finset.card_erase_of_mem hv_in,
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard] at hle
    omega
  obtain ⟨f, hfmem, hfdisj, hfadj⟩ :=
    exists_pairing_covering_nonedges G hmax1 4 Finset.univ (by rw [Finset.card_univ, hcard])
  let a1 := (f 0).1; let a2 := (f 0).2
  let b1 := (f 1).1; let b2 := (f 1).2
  let c1 := (f 2).1; let c2 := (f 2).2
  let d1 := (f 3).1; let d2 := (f 3).2
  let B : Fin 6 → Set V := fun i =>
    match i with
    | 0 => {a1, b1}
    | 1 => {c1, d1}
    | 2 => {a2}
    | 3 => {b2}
    | 4 => {c2}
    | 5 => {d2}
  have h01 := hfadj 0 1 (by decide)
  have h02 := hfadj 0 2 (by decide)
  have h03 := hfadj 0 3 (by decide)
  have h12 := hfadj 1 2 (by decide)
  have h13 := hfadj 1 3 (by decide)
  have h23 := hfadj 2 3 (by decide)
  have d01 := hfdisj 0 1 (by decide)
  have d02 := hfdisj 0 2 (by decide)
  have d03 := hfdisj 0 3 (by decide)
  have d12 := hfdisj 1 2 (by decide)
  have d13 := hfdisj 1 3 (by decide)
  have d23 := hfdisj 2 3 (by decide)
  have m0 := (hfmem 0).2.2
  have m1 := (hfmem 1).2.2
  have m2 := (hfmem 2).2.2
  have m3 := (hfmem 3).2.2
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨a1, Set.mem_insert _ _⟩
    · exact ⟨c1, Set.mem_insert _ _⟩
    · exact ⟨a2, Set.mem_singleton _⟩
    · exact ⟨b2, Set.mem_singleton _⟩
    · exact ⟨c2, Set.mem_singleton _⟩
    · exact ⟨d2, Set.mem_singleton _⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    all_goals
      rw [Set.disjoint_left]
      intro x hx hy
      simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl
      all_goals (first | (rcases hy with hy | hy) | skip)
      all_goals
        first | exact m0 hy | exact m0 hy.symm | exact m1 hy | exact m1 hy.symm
              | exact m2 hy | exact m2 hy.symm | exact m3 hy | exact m3 hy.symm
              | exact d01.1 hy | exact d01.1 hy.symm | exact d01.2.1 hy | exact d01.2.1 hy.symm
              | exact d01.2.2.1 hy | exact d01.2.2.1 hy.symm | exact d01.2.2.2 hy | exact d01.2.2.2 hy.symm
              | exact d02.1 hy | exact d02.1 hy.symm | exact d02.2.1 hy | exact d02.2.1 hy.symm
              | exact d02.2.2.1 hy | exact d02.2.2.1 hy.symm | exact d02.2.2.2 hy | exact d02.2.2.2 hy.symm
              | exact d03.1 hy | exact d03.1 hy.symm | exact d03.2.1 hy | exact d03.2.1 hy.symm
              | exact d03.2.2.1 hy | exact d03.2.2.1 hy.symm | exact d03.2.2.2 hy | exact d03.2.2.2 hy.symm
              | exact d12.1 hy | exact d12.1 hy.symm | exact d12.2.1 hy | exact d12.2.1 hy.symm
              | exact d12.2.2.1 hy | exact d12.2.2.1 hy.symm | exact d12.2.2.2 hy | exact d12.2.2.2 hy.symm
              | exact d13.1 hy | exact d13.1 hy.symm | exact d13.2.1 hy | exact d13.2.1 hy.symm
              | exact d13.2.2.1 hy | exact d13.2.2.1 hy.symm | exact d13.2.2.2 hy | exact d13.2.2.2 hy.symm
              | exact d23.1 hy | exact d23.1 hy.symm | exact d23.2.1 hy | exact d23.2.1 hy.symm
              | exact d23.2.2.1 hy | exact d23.2.2.1 hy.symm | exact d23.2.2.2 hy | exact d23.2.2.2 hy.symm
  · intro i
    fin_cases i
    · exact connected_pair G h01.1
    · exact connected_pair G h23.1
    · exact connected_singleton G a2
    · exact connected_singleton G b2
    · exact connected_singleton G c2
    · exact connected_singleton G d2
  · intro i j hij
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    · exact ⟨a1, Set.mem_insert _ _, c1, Set.mem_insert _ _, h02.1⟩
    · exact ⟨b1, Or.inr rfl, a2, rfl, h01.2.2.1.symm⟩
    · exact ⟨a1, Set.mem_insert _ _, b2, rfl, h01.2.1⟩
    · exact ⟨a1, Set.mem_insert _ _, c2, rfl, h02.2.1⟩
    · exact ⟨a1, Set.mem_insert _ _, d2, rfl, h03.2.1⟩
    · exact ⟨c1, Set.mem_insert _ _, a1, Set.mem_insert _ _, h02.1.symm⟩
    · exact ⟨c1, Set.mem_insert _ _, a2, rfl, h02.2.2.1.symm⟩
    · exact ⟨c1, Set.mem_insert _ _, b2, rfl, h12.2.2.1.symm⟩
    · exact ⟨d1, Or.inr rfl, c2, rfl, h23.2.2.1.symm⟩
    · exact ⟨c1, Set.mem_insert _ _, d2, rfl, h23.2.1⟩
    · exact ⟨a2, rfl, b1, Or.inr rfl, h01.2.2.1⟩
    · exact ⟨a2, rfl, c1, Set.mem_insert _ _, h02.2.2.1⟩
    · exact ⟨a2, rfl, b2, rfl, h01.2.2.2⟩
    · exact ⟨a2, rfl, c2, rfl, h02.2.2.2⟩
    · exact ⟨a2, rfl, d2, rfl, h03.2.2.2⟩
    · exact ⟨b2, rfl, a1, Set.mem_insert _ _, h01.2.1.symm⟩
    · exact ⟨b2, rfl, c1, Set.mem_insert _ _, h12.2.2.1⟩
    · exact ⟨b2, rfl, a2, rfl, h01.2.2.2.symm⟩
    · exact ⟨b2, rfl, c2, rfl, h12.2.2.2⟩
    · exact ⟨b2, rfl, d2, rfl, h13.2.2.2⟩
    · exact ⟨c2, rfl, a1, Set.mem_insert _ _, h02.2.1.symm⟩
    · exact ⟨c2, rfl, d1, Or.inr rfl, h23.2.2.1⟩
    · exact ⟨c2, rfl, a2, rfl, h02.2.2.2.symm⟩
    · exact ⟨c2, rfl, b2, rfl, h12.2.2.2.symm⟩
    · exact ⟨c2, rfl, d2, rfl, h23.2.2.2⟩
    · exact ⟨d2, rfl, a1, Set.mem_insert _ _, h03.2.1.symm⟩
    · exact ⟨d2, rfl, c1, Set.mem_insert _ _, h23.2.1.symm⟩
    · exact ⟨d2, rfl, a2, rfl, h03.2.2.2.symm⟩
    · exact ⟨d2, rfl, b2, rfl, h13.2.2.2.symm⟩
    · exact ⟨d2, rfl, c2, rfl, h23.2.2.2.symm⟩

theorem main : H1 → H2 → OMA.R_wp_apex_graph_R1.H3 := by
  classical
  intro h1 h2 V _ G hgrow h6 hnoK6
  have hgt6 : 6 < Fintype.card V := h6.1
  rcases Nat.lt_or_ge (Fintype.card V) 10 with hlt | hge
  · exfalso
    apply hnoK6
    rcases (by omega : Fintype.card V = 7 ∨ Fintype.card V = 8 ∨ Fintype.card V = 9) with
      h | h | h
    · exact card_seven_hasK6Minor G h h6
    · exact card_eight_hasK6Minor G h h6
    · exact card_nine_hasK6Minor G h h6
  · rcases Nat.lt_or_ge (Fintype.card V) 11 with hlt' | hge'
    · exact h1 V G (by omega) hgrow h6 hnoK6
    · exact h2 V G hge' hgrow h6 hnoK6

end OMA.R_wp_apex_graph_R1_H3_R1
