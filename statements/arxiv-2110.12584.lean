import Mathlib

/-!
# Two prescribed edges in a cycle of a 2-factor

Source: Ajit A. Diwan, *Chords of 2-factors in planar cubic bridgeless graphs*,
Section 5, https://arxiv.org/abs/2110.12584.

The paper allows parallel edges, including the cubic graph with two vertices
and three edges. Edge indices keep parallel copies distinct when deleting
an edge, counting the degree, and selecting the edges of a 2-factor.
-/

namespace OMA.S_arxiv_2110_12584

abbrev Endpoints (V E : Type) := E → V × V

/-- Forget multiplicities after restricting to the chosen edges. This
preserves reachability in the restricted multigraph. -/
def underlying {V E : Type} (ends : Endpoints V E) (S : Set E) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e ∈ S, ends e = (u, v) ∨ ends e = (v, u)
  symm := ⟨by
    intro u v h
    obtain ⟨hne, e, he, hend⟩ := h
    exact ⟨hne.symm, e, he, hend.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- In a loopless multigraph each incident edge contributes one to the degree. -/
noncomputable def degreeIn {V E : Type} (ends : Endpoints V E) (S : Set E) (v : V) : ℕ :=
  {e ∈ S | (ends e).1 = v ∨ (ends e).2 = v}.ncard

/-- A planar drawing assigns a separate simple arc to every edge. The open
arcs are pairwise disjoint and avoid every vertex. -/
def IsPlanar {V E : Type} (ends : Endpoints V E) : Prop :=
  ∃ (pos : V ↪ ℝ × ℝ) (arc : E → C(unitInterval, ℝ × ℝ)),
    (∀ e, Function.Injective (arc e)) ∧
    (∀ e, arc e 0 = pos (ends e).1 ∧ arc e 1 = pos (ends e).2) ∧
    (∀ e (t : unitInterval), (t : ℝ) ∈ Set.Ioo 0 1 → ∀ v, arc e t ≠ pos v) ∧
    (∀ e f, e ≠ f → ∀ s t : unitInterval,
      (s : ℝ) ∈ Set.Ioo 0 1 → (t : ℝ) ∈ Set.Ioo 0 1 → arc e s ≠ arc f t)

/-- Every two edges of a 2-edge-connected planar cubic graph belong to
the same cycle in some 2-factor. The components of the chosen spanning
2-regular multigraph are cycles, including a pair of parallel edges. -/
theorem main :
    ∀ (V E : Type) [Fintype V] [Fintype E] (ends : Endpoints V E),
      (∀ e, (ends e).1 ≠ (ends e).2) →
      (∀ v, degreeIn ends Set.univ v = 3) →
      (underlying ends Set.univ).Connected →
      (∀ e : E, (underlying ends {f | f ≠ e}).Connected) →
      IsPlanar ends →
      ∀ e f : E, ∃ S : Set E, e ∈ S ∧ f ∈ S ∧
        (∀ v, degreeIn ends S v = 2) ∧
        (underlying ends S).Reachable (ends e).1 (ends f).1 := by
  sorry

end OMA.S_arxiv_2110_12584
