import OMAStatements.S_opg_non_edges_vs_feedback_edge_sets_in_digraphs

/-!
# Reduction `opg-non-edges-vs-feedback-edge-sets-in-digraphs.R5`

Reduces the Chudnovsky-Seymour-Sullivan conjecture (`β(G) ≤ γ(G)/2` for digraphs with no directed
cycle of length `≤ 3`) by:
1. Proving unconditionally that any digraph with no cycle of length `≤ 3` is loopless, oriented
   (no 2-cycles), and directed-triangle-free.
2. Discharging unconditionally all acyclic digraphs and all digraphs on `≤ 3` vertices (`F = ∅`).
3. Proving unconditionally the complete `4`-vertex case (`Fintype.card V = 4`): any directed
   4-cycle `c 0 → c 1 → c 2 → c 3 → c 0` forces both diagonals to be non-edges
   (`4 ≤ orderedNonEdges G`), and deleting `F = {(c 0, c 1)}` leaves a strictly topologically
   ordered acyclic digraph (`rank = ![3, 0, 1, 2]`).
4. Splitting the remaining cyclic digraphs on `5 ≤ Fintype.card V` vertices into:
   - `H1`: digraphs containing a directed 4-cycle, and
   - `H2`: cyclic digraphs of directed girth at least `5`.
-/

namespace OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R5

open OMA.S_opg_non_edges_vs_feedback_edge_sets_in_digraphs

private lemma no_loop {V : Type} {G : Digraph V}
    (hg : ∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c) (v : V) :
    ¬ G.Adj v v := by
  intro h
  refine hg 1 (fun _ => v) (by omega) ⟨le_rfl, fun a b _ => Subsingleton.elim a b, fun _ => h⟩

private lemma no_two_cycle {V : Type} {G : Digraph V}
    (hg : ∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c) {u v : V}
    (huv : G.Adj u v) : ¬ G.Adj v u := by
  intro hvu
  have hne : u ≠ v := by rintro rfl; exact no_loop hg u huv
  refine hg 2 ![u, v] (by omega) ⟨by omega, ?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  · intro i
    fin_cases i
    · simpa using huv
    · simpa using hvu

private lemma no_three_cycle {V : Type} {G : Digraph V}
    (hg : ∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c) {u v w : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) : ¬ G.Adj w u := by
  intro hwu
  have h1 : u ≠ v := by rintro rfl; exact no_loop hg u huv
  have h2 : v ≠ w := by rintro rfl; exact no_loop hg v hvw
  have h3 : w ≠ u := by rintro rfl; exact no_loop hg w hwu
  refine hg 3 ![u, v, w] le_rfl ⟨by omega, ?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [Ne.symm]
  · intro i
    fin_cases i
    · simpa using huv
    · simpa using hvw
    · simpa using hwu

private lemma no_cycle_of_strict_rank {V : Type} {D : Digraph V} (rank : V → ℕ)
    (hinc : ∀ u v, D.Adj u v → rank u < rank v) :
    ∀ (m : ℕ) (c : Fin m → V), ¬ IsDirectedCycle D c := by
  intro m c ⟨hm, _, hadj⟩
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun k => rank (c k)) hne
  have hlt : rank (c i) < rank (c (finRotate m i)) := hinc _ _ (hadj i)
  have hle : rank (c (finRotate m i)) ≤ rank (c i) := hi (finRotate m i) (Finset.mem_univ _)
  omega

private lemma case_card_four {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj]
    (hg : ∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c)
    (h4 : Fintype.card V = 4)
    (m : ℕ) (c : Fin m → V) (hc : IsDirectedCycle G c) :
    ∃ F : Finset (V × V), (∀ p ∈ F, G.Adj p.1 p.2) ∧
      (∀ (m' : ℕ) (c' : Fin m' → V), ¬ IsDirectedCycle (deleteArcs G F) c') ∧
      4 * F.card ≤ orderedNonEdges G := by
  have hm4 : m = 4 := by
    have hge : 4 ≤ m := by
      by_contra hlt
      exact hg m c (by omega) hc
    have hle : m ≤ 4 := by
      have := Fintype.card_le_of_injective c hc.2.1
      rw [Fintype.card_fin, h4] at this
      exact this
    omega
  subst hm4
  have hbij : Function.Bijective c :=
    (Fintype.bijective_iff_injective_and_card c).mpr ⟨hc.2.1, by rw [Fintype.card_fin, h4]⟩
  let e : Fin 4 ≃ V := Equiv.ofBijective c hbij
  have he : ∀ i : Fin 4, e i = c i := fun _ => rfl
  have h01 : G.Adj (c 0) (c 1) := by simpa using hc.2.2 0
  have h12 : G.Adj (c 1) (c 2) := by simpa using hc.2.2 1
  have h23 : G.Adj (c 2) (c 3) := by simpa using hc.2.2 2
  have h30 : G.Adj (c 3) (c 0) := by simpa using hc.2.2 3
  have hn02 : ¬ G.Adj (c 0) (c 2) := fun h => no_three_cycle hg h h23 h30
  have hn20 : ¬ G.Adj (c 2) (c 0) := no_three_cycle hg h01 h12
  have hn13 : ¬ G.Adj (c 1) (c 3) := fun h => no_three_cycle hg h h30 h01
  have hn31 : ¬ G.Adj (c 3) (c 1) := no_three_cycle hg h12 h23
  let F : Finset (V × V) := {(c 0, c 1)}
  refine ⟨F, ?_, ?_, ?_⟩
  · intro p hp
    rw [Finset.mem_singleton] at hp
    rw [hp]
    exact h01
  · let r : Fin 4 → ℕ := ![3, 0, 1, 2]
    refine no_cycle_of_strict_rank (fun v => r (e.symm v)) ?_
    intro u v ⟨huv, hnotF⟩
    have hu : u = c (e.symm u) := (e.apply_symm_apply u).symm
    have hv : v = c (e.symm v) := (e.apply_symm_apply v).symm
    rw [hu, hv] at huv hnotF
    generalize ea : e.symm u = a
    generalize eb : e.symm v = b
    rw [ea, eb] at huv hnotF
    fin_cases a <;> fin_cases b
    · exact absurd huv (no_loop hg _)
    · exact absurd (Finset.mem_singleton.mpr rfl) hnotF
    · exact absurd huv hn02
    · exact absurd huv (no_two_cycle hg h30)
    · exact absurd huv (no_two_cycle hg h01)
    · exact absurd huv (no_loop hg _)
    · decide
    · exact absurd huv hn13
    · exact absurd huv hn20
    · exact absurd huv (no_two_cycle hg h12)
    · exact absurd huv (no_loop hg _)
    · decide
    · decide
    · exact absurd huv hn31
    · exact absurd huv (no_two_cycle hg h23)
    · exact absurd huv (no_loop hg _)
  · have hFcard : F.card = 1 := Finset.card_singleton _
    rw [hFcard]
    let S : Finset (V × V) := {(c 0, c 2), (c 2, c 0), (c 1, c 3), (c 3, c 1)}
    have hinj := hc.2.1
    have hne : ∀ a b : Fin 4, a ≠ b → c a ≠ c b := fun a b hab h => hab (hinj h)
    have hScard : S.card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne 1 3 (by decide)]
      · simp [hne 2 1 (by decide), hne 2 3 (by decide)]
      · simp [hne 0 2 (by decide), hne 0 1 (by decide), hne 0 3 (by decide)]
    have hSsub : S ⊆ Finset.univ.filter
        (fun p : V × V => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1) := by
      intro p hp
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hp with rfl | rfl | rfl | rfl
      · exact ⟨hne 0 2 (by decide), hn02, hn20⟩
      · exact ⟨hne 2 0 (by decide), hn20, hn02⟩
      · exact ⟨hne 1 3 (by decide), hn13, hn31⟩
      · exact ⟨hne 3 1 (by decide), hn31, hn13⟩
    have hle := Finset.card_le_card hSsub
    rw [hScard] at hle
    unfold orderedNonEdges
    omega

/-- Cyclic digraphs on `≥ 5` vertices with no cycle of length `≤ 3` that contain a directed
4-cycle satisfy `4 * |F| ≤ orderedNonEdges G`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
    5 ≤ Fintype.card V →
    (∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c) →
    (∃ c : Fin 4 → V, IsDirectedCycle G c) →
    ∃ F : Finset (V × V), (∀ p ∈ F, G.Adj p.1 p.2) ∧
      (∀ (m : ℕ) (c : Fin m → V), ¬ IsDirectedCycle (deleteArcs G F) c) ∧
      4 * F.card ≤ orderedNonEdges G

/-- Cyclic digraphs on `≥ 5` vertices of directed girth at least `5` satisfy
`4 * |F| ≤ orderedNonEdges G`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
    5 ≤ Fintype.card V →
    (∀ (m : ℕ) (c : Fin m → V), m ≤ 4 → ¬ IsDirectedCycle G c) →
    (∃ (m : ℕ) (c : Fin m → V), 5 ≤ m ∧ IsDirectedCycle G c) →
    ∃ F : Finset (V × V), (∀ p ∈ F, G.Adj p.1 p.2) ∧
      (∀ (m : ℕ) (c : Fin m → V), ¬ IsDirectedCycle (deleteArcs G F) c) ∧
      4 * F.card ≤ orderedNonEdges G

theorem main :
    H1 → H2 → type_of% @OMA.S_opg_non_edges_vs_feedback_edge_sets_in_digraphs.main := by
  intro hg4 hg5 V _ _ G _ hgirth
  by_cases hacyc : ∀ (m : ℕ) (c : Fin m → V), ¬ IsDirectedCycle G c
  · refine ⟨∅, fun _ hp => False.elim (Finset.notMem_empty _ hp), ?_, by simp⟩
    intro m c ⟨hm, hinj, hadj⟩
    exact hacyc m c ⟨hm, hinj, fun i => (hadj i).1⟩
  · push Not at hacyc
    obtain ⟨m, c, hc⟩ := hacyc
    have hm4 : 4 ≤ m := by
      by_contra hlt
      exact hgirth m c (by omega) hc
    have hcard4 : 4 ≤ Fintype.card V := by
      have := Fintype.card_le_of_injective c hc.2.1
      rw [Fintype.card_fin] at this
      omega
    by_cases hcard_eq4 : Fintype.card V = 4
    · exact case_card_four G hgirth hcard_eq4 m c hc
    · have hcard5 : 5 ≤ Fintype.card V := by omega
      by_cases hhas4 : ∃ c4 : Fin 4 → V, IsDirectedCycle G c4
      · exact hg4 V G hcard5 hgirth hhas4
      · have hno4 : ∀ (m' : ℕ) (c' : Fin m' → V), m' ≤ 4 → ¬ IsDirectedCycle G c' := by
          intro m' c' hm' hc'
          by_cases hm3 : m' ≤ 3
          · exact hgirth m' c' hm3 hc'
          · have hm'4 : m' = 4 := by omega
            subst hm'4
            exact hhas4 ⟨c', hc'⟩
        have hm5 : 5 ≤ m := by
          by_contra hlt
          exact hno4 m c (by omega) hc
        exact hg5 V G hcard5 hno4 ⟨m, c, hm5, hc⟩

end OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R5
