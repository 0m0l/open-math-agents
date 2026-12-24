import OMAReductions.R_ReconstructionConjecture_edge_reconstruction_conjecture_R1

/-! An edge whose two endpoint degrees have no predecessors in the degree
spectrum is recoverable from its card. Thus vertices with predecessor
degrees must cover every edge in a surviving counterexample. -/

open SimpleGraph ReconstructionConjecture

namespace OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R1_H3_R1

variable {V : Type} [Fintype V]

private lemma endpoint {G H : SimpleGraph V} {x y a b : V}
    (h : G.Adj x y) (hx : (∀ z, (G.neighborSet x).ncard ≠ (G.neighborSet z).ncard + 1))
    (hs : ∀ w, ∃ z, (H.neighborSet w).ncard = (G.neighborSet z).ncard)
    (f : G.deleteEdges {s(x,y)} ≃g H.deleteEdges {s(a,b)}) :
    f x = a ∨ f x = b := by
  by_contra! hn
  have eq : (G.deleteEdges {s(x,y)}).neighborSet x = G.neighborSet x \ {y} := by
    ext z
    simp [deleteEdges_adj, h.ne]
  have eq' : (H.deleteEdges {s(a,b)}).neighborSet (f x) = H.neighborSet (f x) := by
    ext z
    simp [deleteEdges_adj, hn.1, hn.2]
  have hc : ((G.deleteEdges {s(x,y)}).neighborSet x).ncard =
      ((H.deleteEdges {s(a,b)}).neighborSet (f x)).ncard := by
    refine Set.ncard_congr (fun z _ => f z) (fun z hz => f.map_rel_iff.mpr hz)
      (fun _ _ _ _ he => f.injective he) ?_
    intro w hw
    obtain ⟨z, rfl⟩ := f.surjective w
    exact ⟨z, f.map_rel_iff.mp hw, rfl⟩
  obtain ⟨z, hz⟩ := hs (f x)
  rw [eq, eq', hz] at hc
  apply hx z
  rw [← hc]
  exact (Set.ncard_sdiff_singleton_add_one (show y ∈ G.neighborSet x from h)).symm

def H1 : Prop :=
  ∀ {U : Type} [Fintype U] (G H : SimpleGraph U), 3 ≤ Fintype.card U →
    Hypomorphic G H → ∀ y, ∃ z, (H.neighborSet y).ncard = (G.neighborSet z).ncard

def H2 : Prop :=
  ∀ {U : Type} [Fintype U] (G H : SimpleGraph U),
    4 ≤ Fintype.card U → 4 ≤ G.edgeSet.ncard →
    1000 * Fintype.card U ≤ G.edgeSet.ncard →
    2 ^ (G.edgeSet.ncard - 1) ≤ Nat.factorial (Fintype.card U) →
    G.Connected → (∀ v : U, ∃ w : U, G.Adj v w) →
    (∃ u v : U, (G.neighborSet u).ncard ≠ (G.neighborSet v).ncard) →
    (∀ u v, G.Adj u v → ¬ ((∀ z, (G.neighborSet u).ncard ≠ (G.neighborSet z).ncard + 1) ∧
      (∀ z, (G.neighborSet v).ncard ≠ (G.neighborSet z).ncard + 1))) →
    EdgeHypomorphic G H → Hypomorphic G H → Nonempty (G ≃g H)

theorem main : H1 → H2 → OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R1.H3 := by
  intro spec rest U _ G H hn hm hd hf hc hi hr he hv
  by_cases cover : ∀ u v, G.Adj u v → ¬ ((∀ z, (G.neighborSet u).ncard ≠ (G.neighborSet z).ncard + 1) ∧
      (∀ z, (G.neighborSet v).ncard ≠ (G.neighborSet z).ncard + 1))
  · exact rest G H hn hm hd hf hc hi hr cover he hv
  push Not at cover
  obtain ⟨x,y,h,hx,hy⟩ := cover
  obtain ⟨σ, cards⟩ := he
  let e : G.edgeSet := ⟨s(x,y), h⟩
  obtain ⟨f⟩ := cards e
  have hmem := (σ e).property
  obtain ⟨a,b,hab⟩ : ∃ a b, (σ e).val = s(a,b) :=
    Sym2.ind (fun a b => ⟨a,b,rfl⟩) (σ e).val
  rw [hab] at hmem f
  change G.deleteEdges {s(x,y)} ≃g H.deleteEdges {s(a,b)} at f
  have hs := spec G H (by omega) hv
  have fx := endpoint h hx hs f
  have fy : f y = a ∨ f y = b := by
    have rev : s(y,x) = s(x,y) := Sym2.eq_swap
    have aux := endpoint (a := a) (b := b) h.symm hy hs
    rw [rev] at aux
    exact aux f
  have ne := f.injective.ne h.ne
  have pair : s(f x,f y) = s(a,b) := by
    rw [Sym2.eq_iff]
    grind
  refine ⟨⟨f.toEquiv, ?_⟩⟩
  intro u v
  change H.Adj (f u) (f v) ↔ G.Adj u v
  have aux := f.map_rel_iff (a := u) (b := v)
  simp only [deleteEdges_adj, ← pair] at aux
  have ab : H.Adj (f x) (f y) := H.mem_edgeSet.mp (pair.symm ▸ hmem)
  simp only [Set.mem_singleton_iff, Sym2.eq_iff, f.injective.eq_iff] at aux
  by_cases hp : u = x ∧ v = y ∨ u = y ∧ v = x
  · rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact iff_of_true ab h
    · exact iff_of_true ab.symm h.symm
  simpa [hp] using aux

end OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R1_H3_R1
