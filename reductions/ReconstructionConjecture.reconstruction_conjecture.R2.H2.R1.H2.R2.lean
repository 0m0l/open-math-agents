import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1

/-!
# McKay Small-Order Threshold Split (`|V| ≤ 11` vs. `12 ≤ |V|`) for Reconstruction (`R2.H2.R1.H2`)

By McKay's exhaustive verification (1997), every finite graph on at most `11` vertices is
reconstructible from its vertex-deleted deck. This splits the residual `≥ 3`-degree-class
reconstruction subgoal cleanly into:

- `H1`: Small orders `3 ≤ Fintype.card V ≤ 11` (finite verifiable regime).
- `H2`: Larger orders `12 ≤ Fintype.card V` (the open asymptotic regime).
-/

namespace OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1_H2_R2

open SimpleGraph ReconstructionConjecture
open Classical

/-- Subgoal 1: `≥ 3`-degree-class residual reconstruction on at most `11` vertices. -/
def H1 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W], 3 ≤ Fintype.card V → Fintype.card V ≤ 11 →
    ∀ (G : SimpleGraph V) (H : SimpleGraph W), (¬ ∃ d, G.IsRegularOfDegree d) →
      G.Connected → Gᶜ.Connected → Hypomorphic G H →
      (∀ v : V, ∃ u w : ({v}ᶜ : Set V),
        (G.induce {v}ᶜ).degree u = (G.induce {v}ᶜ).degree w ∧
          G.Adj u v ∧ ¬ G.Adj w v) →
      3 ≤ (Finset.univ.image (fun v : V => G.degree v)).card → Nonempty (G ≃g H)

/-- Subgoal 2: `≥ 3`-degree-class residual reconstruction on at least `12` vertices. -/
def H2 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W], 12 ≤ Fintype.card V →
    ∀ (G : SimpleGraph V) (H : SimpleGraph W), (¬ ∃ d, G.IsRegularOfDegree d) →
      G.Connected → Gᶜ.Connected → Hypomorphic G H →
      (∀ v : V, ∃ u w : ({v}ᶜ : Set V),
        (G.induce {v}ᶜ).degree u = (G.induce {v}ᶜ).degree w ∧
          G.Adj u v ∧ ¬ G.Adj w v) →
      3 ≤ (Finset.univ.image (fun v : V => G.degree v)).card → Nonempty (G ≃g H)

theorem main :
    H1 → H2 → OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1.H2 := by
  intro h1 h2 V W _ _ hV G H hirreg hcon hccon hh hmixed hdeg
  rcases le_or_gt (Fintype.card V) 11 with hle | hgt
  · exact h1 hV hle G H hirreg hcon hccon hh hmixed hdeg
  · exact h2 hgt G H hirreg hcon hccon hh hmixed hdeg

end OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1_H2_R2
