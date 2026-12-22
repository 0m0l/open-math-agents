import Mathlib

/-!
# Cycle types of all 2-factors of a 3-connected cubic graph

Source: https://mathoverflow.net/questions/180299

The first question asks whether a 3-vertex-connected cubic graph can have every
2-factor of the same type, belonging to at least one of the three listed families.
A 2-factor is given as a spanning graph on the same vertices with degree two everywhere.
-/

namespace OMA.S_mo_180299

noncomputable def degree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ := by
  classical exact (Finset.univ.filter (G.Adj v)).card

def vertexThreeConnected {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  4 ≤ n ∧ ∀ a b : Fin n, (G.induce {v | v ≠ a ∧ v ≠ b}).Connected

def cycle {n : ℕ} (G : SimpleGraph (Fin n)) : List (Fin n) → Prop
  | [] => False
  | a :: l => (a :: l).IsChain G.Adj ∧ G.Adj (l.getLastD a) a

def cycleType {n : ℕ} (G : SimpleGraph (Fin n)) (lengths : List ℕ) : Prop :=
  ∃ cycles : List (List (Fin n)), cycles.map List.length = lengths ∧
    cycles.flatten.Nodup ∧ cycles.flatten.length = n ∧ ∀ l ∈ cycles, 3 ≤ l.length ∧ cycle G l

def allowed : List ℕ → Prop
  | [p, q] => (p % 4 = 0 ∧ q % 4 = 0) ∨ (p % 4 = 3 ∧ q % 4 = 3)
  | [p, q, r] => p % 2 = 0 ∧ q % 2 = 0 ∧ r % 2 = 0
  | _ => False

theorem main : ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (lengths : List ℕ),
    vertexThreeConnected G ∧ (∀ v, degree G v = 3) ∧ allowed lengths ∧
    (∃ F ≤ G, ∀ v, degree F v = 2) ∧
    ∀ F ≤ G, (∀ v, degree F v = 2) → cycleType F lengths := by
  sorry

end OMA.S_mo_180299
