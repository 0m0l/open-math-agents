import FormalConjectures.ErdosProblems.«74»

/-!
# Universe Lift (`Type 0 → Type u`) and `Nat.sqrt` Edge-Deletion Reduction for Erdős 74 (`R2`)

Unconditionally proves that `ULift.{u}` preserves `G.chromaticNumber = ⊤` and satisfies
`maxSubgraphEdgeDistToBipartite (G.comap ULift.down) n ≤ maxSubgraphEdgeDistToBipartite G n` for
all `n : ℕ`.

Reduces `Erdos74.erdos_74.variants.sqrt` in arbitrary universe `Type u` to two `Type 0` obligations:
- `H1`: Bridge from per-subgraph `Nat.sqrt n` edge-deletion bounds to
  `G.maxSubgraphEdgeDistToBipartite n ≤ (n : ℝ).sqrt`.
- `H2`: Existence of a `Type 0` graph `G` with `G.chromaticNumber = ⊤` whose every finite
  `n`-vertex subgraph can be made bipartite by deleting at most `Nat.sqrt n` edges.
-/

namespace OMA.R_Erdos74_erdos_74_variants_sqrt_R2

open SimpleGraph Erdos74

private lemma minEdgeDist_comap_ulift_le.{u} {V : Type} (G : SimpleGraph V)
    (A' : (G.comap (ULift.down : ULift.{u} V → V)).Subgraph) :
    let iso : G.comap (ULift.down : ULift.{u} V → V) ≃g G :=
      { toEquiv := Equiv.ulift, map_rel_iff' := Iff.rfl }
    SimpleGraph.minEdgeDistToBipartite A' ≤
      SimpleGraph.minEdgeDistToBipartite (A'.map iso.toHom) := by
  intro iso
  let A : G.Subgraph := A'.map iso.toHom
  have hmem : SimpleGraph.minEdgeDistToBipartite A ∈ SimpleGraph.edgeDistancesToBipartite A :=
    Nat.sInf_mem (SimpleGraph.edgeDistancesToBipartite_nonempty A)
  rcases hmem with ⟨E, hEsub, hEbip, hEcard⟩
  let E' : Set (Sym2 (ULift.{u} V)) := Sym2.map ULift.up '' E
  have hE'card : E'.ncard = E.ncard :=
    Set.ncard_image_of_injective E (Sym2.map.injective ULift.up_injective)
  have hE'sub : E' ⊆ A'.edgeSet := by
    intro e' he'
    rcases he' with ⟨e, he, rfl⟩
    have heA : e ∈ A.edgeSet := hEsub he
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : A.Adj x y := heA
      rcases hadj with ⟨x', y', hxy', rfl, rfl⟩
      simpa [Sym2.map_mk, iso] using hxy'
  have hE'bip : IsBipartite (A'.deleteEdges E').coe := by
    rcases hEbip with ⟨f⟩
    refine ⟨SimpleGraph.Coloring.mk
      (fun x => f ⟨ULift.down x.1, ⟨x.1, x.2, rfl⟩⟩) ?_⟩
    intro x y hxy
    have hxyA' : A'.Adj x.1 y.1 := hxy.1
    have hnotE' : s(x.1, y.1) ∉ E' := hxy.2
    have hxyA : A.Adj (ULift.down x.1) (ULift.down y.1) :=
      ⟨x.1, y.1, hxyA', rfl, rfl⟩
    have hnotE : s(ULift.down x.1, ULift.down y.1) ∉ E := by
      intro hmemE
      apply hnotE'
      refine ⟨s(ULift.down x.1, ULift.down y.1), hmemE, ?_⟩
      simp
    exact f.valid ⟨hxyA, hnotE⟩
  rw [← hEcard, ← hE'card]
  exact Nat.sInf_le ⟨E', hE'sub, hE'bip, rfl⟩

private lemma maxEdgeDist_comap_ulift_le.{u} {V : Type} (G : SimpleGraph V) (n : ℕ) :
    (G.comap (ULift.down : ULift.{u} V → V)).maxSubgraphEdgeDistToBipartite n ≤
      G.maxSubgraphEdgeDistToBipartite n := by
  let G' := G.comap (ULift.down : ULift.{u} V → V)
  let iso : G' ≃g G := { toEquiv := Equiv.ulift, map_rel_iff' := Iff.rfl }
  unfold SimpleGraph.maxSubgraphEdgeDistToBipartite
  by_cases hne : (SimpleGraph.subgraphEdgeDistsToBipartite G' n).Nonempty
  · refine csSup_le hne ?_
    rintro m ⟨A', hcard, hfin, rfl⟩
    let A : G.Subgraph := A'.map iso.toHom
    have hAverts : A.verts = ULift.down '' A'.verts := rfl
    have hAcard : A.verts.ncard = n := by
      rw [hAverts, Set.ncard_image_of_injective _ ULift.down_injective, hcard]
    have hAfin : A.verts.Finite := hfin.image _
    have hmem : SimpleGraph.minEdgeDistToBipartite A ∈ SimpleGraph.subgraphEdgeDistsToBipartite G n :=
      ⟨A, hAcard, hAfin, rfl⟩
    exact le_trans (minEdgeDist_comap_ulift_le G A')
      (le_csSup (SimpleGraph.subgraphEdgeDistsToBipartite_bddAbove G n) hmem)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le _

/-- Bridge from per-subgraph `Nat.sqrt n` deletion bounds to `maxSubgraphEdgeDistToBipartite ≤ √n`. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V),
    (∀ (n : ℕ) (A : G.Subgraph), A.verts.ncard = n → A.verts.Finite →
      ∃ E ⊆ A.edgeSet, E.ncard ≤ Nat.sqrt n ∧ IsBipartite (A.deleteEdges E).coe) →
    ∀ n : ℕ, (G.maxSubgraphEdgeDistToBipartite n : ℝ) ≤ (n : ℝ).sqrt

/-- `Type 0` existence of an infinite-chromatic graph with `Nat.sqrt n` bipartite edge-deletion bound. -/
def H2 : Prop :=
  ∃ (V : Type) (G : SimpleGraph V), G.chromaticNumber = ⊤ ∧
    ∀ (n : ℕ) (A : G.Subgraph), A.verts.ncard = n → A.verts.Finite →
      ∃ E ⊆ A.edgeSet, E.ncard ≤ Nat.sqrt n ∧ IsBipartite (A.deleteEdges E).coe

theorem main : H1 → H2 → type_of% @Erdos74.erdos_74.variants.sqrt := by
  intro h1 h2
  rcases h2 with ⟨V, G, hchi, hdel⟩
  let G' : SimpleGraph (ULift V) := G.comap ULift.down
  let iso : G' ≃g G := { toEquiv := Equiv.ulift, map_rel_iff' := Iff.rfl }
  refine ⟨ULift V, G', ?_, ?_⟩
  · by_contra htop
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
    have hcol' : G'.Colorable k :=
      SimpleGraph.chromaticNumber_le_iff_colorable.mp (by rw [← hk])
    rcases hcol' with ⟨c⟩
    have hcolG : G.Colorable k := ⟨c.comp iso.symm.toHom⟩
    have hle : G.chromaticNumber ≤ (k : ℕ∞) :=
      SimpleGraph.chromaticNumber_le_iff_colorable.mpr hcolG
    rw [hchi] at hle
    exact (ENat.natCast_ne_top k) (top_unique hle)
  · intro n
    have hleN : (G'.maxSubgraphEdgeDistToBipartite n : ℝ) ≤
        (G.maxSubgraphEdgeDistToBipartite n : ℝ) := by
      exact_mod_cast maxEdgeDist_comap_ulift_le G n
    exact le_trans hleN (h1 V G hdel n)

end OMA.R_Erdos74_erdos_74_variants_sqrt_R2
