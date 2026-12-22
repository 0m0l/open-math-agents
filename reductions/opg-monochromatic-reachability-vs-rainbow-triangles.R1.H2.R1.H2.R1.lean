import OMAReductions.R_opg_monochromatic_reachability_vs_rainbow_triangles_R1_H2_R1

-- Reduction opg-monochromatic-reachability-vs-rainbow-triangles.R1.H2.R1.H2.R1 of step opg-monochromatic-reachability-vs-rainbow-triangles.R1.H2.R1.H2
-- Credit: @EN1AK

/-!
# A special directed cycle, and the remaining colour argument

If no vertex reaches every other vertex monochromatically, a directed cycle can be chosen so
that no vertex on it reaches its predecessor monochromatically.  `H1` isolates this purely
reachability-theoretic step.  The cycle is encoded by an injective `f : Fin n → V`, with the
arc from the last vertex to the first supplied by addition modulo `n` in `Fin n`.
`H2` is the remaining colour argument around such a cycle.
-/

namespace OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R1_H2_R1_H2_R1

open OMA.S_opg_monochromatic_reachability_vs_rainbow_triangles

/-- There is a directed cycle on which no vertex monochromatically reaches its predecessor. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) (col : V → V → Fin 3),
    IsTournament G →
    (∀ v : V, ∃ w : V, w ≠ v ∧ ∀ k : Fin 3,
      ¬ Relation.TransGen (fun x y => G.Adj x y ∧ col x y = k) v w) →
    ∃ (n : ℕ), 2 ≤ n ∧ ∃ f : Fin (n + 1) → V, Function.Injective f ∧
      (∀ i : Fin n, G.Adj (f i.castSucc) (f i.succ)) ∧
      G.Adj (f (Fin.last n)) (f 0) ∧
      (∀ i : Fin n, ¬ ∃ k : Fin 3,
        Relation.TransGen (fun x y => G.Adj x y ∧ col x y = k) (f i.succ) (f i.castSucc)) ∧
      ¬ ∃ k : Fin 3,
        Relation.TransGen (fun x y => G.Adj x y ∧ col x y = k) (f 0) (f (Fin.last n))

/-- The colour argument in the presence of the special directed cycle from `H1`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) (col : V → V → Fin 3),
    IsTournament G →
    (∃ v : V, ∀ k : Fin 3, ∃ w : V,
      (G.Adj v w ∧ col v w = k) ∨ (G.Adj w v ∧ col w v = k)) →
    (∃ (n : ℕ), 2 ≤ n ∧ ∃ f : Fin (n + 1) → V, Function.Injective f ∧
      (∀ i : Fin n, G.Adj (f i.castSucc) (f i.succ)) ∧
      G.Adj (f (Fin.last n)) (f 0) ∧
      (∀ i : Fin n, ¬ ∃ k : Fin 3,
        Relation.TransGen (fun x y => G.Adj x y ∧ col x y = k) (f i.succ) (f i.castSucc)) ∧
      ¬ ∃ k : Fin 3,
        Relation.TransGen (fun x y => G.Adj x y ∧ col x y = k) (f 0) (f (Fin.last n))) →
    (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
        col a b ≠ col b c ∧ col b c ≠ col c a ∧ col a b ≠ col c a) ∨
    (∃ v : V, ∀ w : V, w ≠ v → ∃ k : Fin 3,
        Relation.TransGen (fun x y => G.Adj x y ∧ col x y = k) v w)

theorem main : H1 → H2 → OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R1_H2_R1.H2 := by
  intro h1 h2 V _ _ G col hT hv _htriangle
  by_cases hroot : ∃ v : V, ∀ w : V, w ≠ v → ∃ k : Fin 3,
      Relation.TransGen (fun x y => G.Adj x y ∧ col x y = k) v w
  · exact Or.inr hroot
  · apply h2 V G col hT hv
    apply h1 V G col hT
    push_neg at hroot
    exact hroot

end OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R1_H2_R1_H2_R1
