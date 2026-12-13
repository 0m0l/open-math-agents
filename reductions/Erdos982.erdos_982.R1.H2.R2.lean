import OMAReductions.R_Erdos982_erdos_982_R1
import Mathlib

/-! A diameter-side incidence forest and the residual comparison-table obstruction. -/

open private E982C.genA E982C.asg from OMAReductions.R_Erdos982_erdos_982_R1

namespace OMA.R_Erdos982_erdos_982_R1_H2_R2

open EuclideanGeometry Std.Sat
open scoped Classical

-- On either open side of a diameter chord, record the two endpoint
-- radii of each point as an edge in a bipartite graph. Every nonempty
-- subgraph has fewer edges than its number of incident radius labels.
def H1 : Prop :=
  ∀ (n : ℕ) [NeZero n] (p : Fin n → ℝ²), Function.Injective p → IsCcwConvexPolygon p →
    ∀ a b : Fin n, a ≠ b → (∀ i j, dist (p i) (p j) ≤ dist (p a) (p b)) →
    ∀ (w : ℝ²) (C : Finset (Fin n)), inner ℝ w (p b - p a) = 0 →
    C.Nonempty → (∀ j ∈ C, 0 < inner ℝ w (p j - p a)) →
    C.card < (C.image (fun j => dist (p a) (p j))).card +
      (C.image (fun j => dist (p b) (p j))).card

-- Seek an excess of edges over available radius labels in a realizable
-- table satisfying all the finite distance-comparison clauses.
def H2 : Prop :=
  ∀ m : ℕ, 6 ≤ m → ∀ [NeZero (2*m)] (p : Fin (2*m) → ℝ²),
    Function.Injective p → IsCcwConvexPolygon p → p 0 = 0 →
    (∀ v, ∃ r : ℝ, 2 < ((Finset.univ.erase v).filter (fun j => dist (p v) (p j) = r)).card) →
    (E982C.genA (2*m) (m-1)).eval (E982C.asg p) = true →
    ∃ a b : Fin (2*m), a ≠ b ∧ (∀ i j, dist (p i) (p j) ≤ dist (p a) (p b)) ∧
      ∃ (w : ℝ²) (C : Finset (Fin (2*m))), inner ℝ w (p b - p a) = 0 ∧ C.Nonempty ∧
        (∀ j ∈ C, 0 < inner ℝ w (p j - p a)) ∧
        (C.image (fun j => dist (p a) (p j))).card +
          (C.image (fun j => dist (p b) (p j))).card ≤ C.card

theorem main : H1 → H2 → OMA.R_Erdos982_erdos_982_R1.H2 := by
  intro forest excess m hm _ p inj ccw orig repeated
  cases he : (E982C.genA (2*m) (m-1)).eval (E982C.asg p) with
  | false => rfl
  | true =>
    obtain ⟨a,b,hab,diam,w,C,perp,ne,side,tooMany⟩ :=
      excess m hm p inj ccw orig repeated he
    exact False.elim ((forest (2*m) p inj ccw a b hab diam w C perp ne side).not_ge tooMany)

end OMA.R_Erdos982_erdos_982_R1_H2_R2
