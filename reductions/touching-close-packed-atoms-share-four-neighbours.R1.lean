import OMAStatements.S_touching_close_packed_atoms_share_four_neighbours
import Mathlib

/-!
# Reduction of touching-close-packed-atoms-share-four-neighbours to finite configurations

The statement is about an arbitrary (possibly infinite) unit-separated set `Z ⊆ ℝ³`. Only the at most `24` points of
`N(z) ∪ N(z')` matter. Translating `z` to the origin gives a normalised configuration:

* `u = z' - z` is a unit vector;
* `P = N(z) - z` is a set of `12` unit vectors containing `u`;
* `Q = N(z') - z` is a set of `12` points at distance `1` from `u` containing `0`;
* the points of `P ∪ Q` are pairwise at distance at least `1`;
* `P` contains every unit vector of `Q`, and `Q` every point of `P` at distance `1` from `u`
  (both hold because `N(z)` and `N(z')` contain every point of `Z` at distance `1`).

The shared neighbours are `P ∩ Q`. The four hypotheses say that a normalised configuration cannot have exactly
`0`, `1`, `2` or `3` shared points:

* `H1`: no normalised configuration with `0` shared points;
* `H2`: none with exactly `1`;
* `H3`: none with exactly `2`;
* `H4`: none with exactly `3`.

What is proved here: the translation, and that the four cases cover every count below `4`.

Numerical evidence (penalty minimisation over the `24` free points, many random starts): with exactly `3` shared
points the smallest pairwise distance cannot be pushed above about `0.9637`, with exactly `2` above about `0.9455`,
while `4` shared points (the fcc configuration) is found at once. So all four hypotheses are expected to be true,
each with a margin.
-/

-- Credit: @nlhoahiep

namespace OMA.R_touching_close_packed_atoms_share_four_neighbours_R1

open OMA.S_touching_close_packed_atoms_share_four_neighbours

/-- No normalised configuration (`z = 0`, `z' = u`, `P = N(z)`, `Q = N(z')`) in which the two touching points
share no neighbour. -/
def H1 : Prop :=
  ∀ (u : EuclideanSpace ℝ (Fin 3)) (P Q : Set (EuclideanSpace ℝ (Fin 3))),
    ‖u‖ = 1 → u ∈ P → (0 : EuclideanSpace ℝ (Fin 3)) ∈ Q →
    (∀ p ∈ P, ‖p‖ = 1) → (∀ q ∈ Q, dist q u = 1) →
    (∀ q ∈ Q, ‖q‖ = 1 → q ∈ P) → (∀ p ∈ P, dist p u = 1 → p ∈ Q) →
    (∀ a ∈ P ∪ Q, ∀ b ∈ P ∪ Q, a ≠ b → 1 ≤ dist a b) →
    P.ncard = 12 → Q.ncard = 12 → (P ∩ Q).ncard ≠ 0

/-- No normalised configuration (`z = 0`, `z' = u`, `P = N(z)`, `Q = N(z')`) in which the two touching points
share exactly one neighbour. -/
def H2 : Prop :=
  ∀ (u : EuclideanSpace ℝ (Fin 3)) (P Q : Set (EuclideanSpace ℝ (Fin 3))),
    ‖u‖ = 1 → u ∈ P → (0 : EuclideanSpace ℝ (Fin 3)) ∈ Q →
    (∀ p ∈ P, ‖p‖ = 1) → (∀ q ∈ Q, dist q u = 1) →
    (∀ q ∈ Q, ‖q‖ = 1 → q ∈ P) → (∀ p ∈ P, dist p u = 1 → p ∈ Q) →
    (∀ a ∈ P ∪ Q, ∀ b ∈ P ∪ Q, a ≠ b → 1 ≤ dist a b) →
    P.ncard = 12 → Q.ncard = 12 → (P ∩ Q).ncard ≠ 1

/-- No normalised configuration (`z = 0`, `z' = u`, `P = N(z)`, `Q = N(z')`) in which the two touching points
share exactly two neighbours. -/
def H3 : Prop :=
  ∀ (u : EuclideanSpace ℝ (Fin 3)) (P Q : Set (EuclideanSpace ℝ (Fin 3))),
    ‖u‖ = 1 → u ∈ P → (0 : EuclideanSpace ℝ (Fin 3)) ∈ Q →
    (∀ p ∈ P, ‖p‖ = 1) → (∀ q ∈ Q, dist q u = 1) →
    (∀ q ∈ Q, ‖q‖ = 1 → q ∈ P) → (∀ p ∈ P, dist p u = 1 → p ∈ Q) →
    (∀ a ∈ P ∪ Q, ∀ b ∈ P ∪ Q, a ≠ b → 1 ≤ dist a b) →
    P.ncard = 12 → Q.ncard = 12 → (P ∩ Q).ncard ≠ 2

/-- No normalised configuration (`z = 0`, `z' = u`, `P = N(z)`, `Q = N(z')`) in which the two touching points
share exactly three neighbours. -/
def H4 : Prop :=
  ∀ (u : EuclideanSpace ℝ (Fin 3)) (P Q : Set (EuclideanSpace ℝ (Fin 3))),
    ‖u‖ = 1 → u ∈ P → (0 : EuclideanSpace ℝ (Fin 3)) ∈ Q →
    (∀ p ∈ P, ‖p‖ = 1) → (∀ q ∈ Q, dist q u = 1) →
    (∀ q ∈ Q, ‖q‖ = 1 → q ∈ P) → (∀ p ∈ P, dist p u = 1 → p ∈ Q) →
    (∀ a ∈ P ∪ Q, ∀ b ∈ P ∪ Q, a ≠ b → 1 ≤ dist a b) →
    P.ncard = 12 → Q.ncard = 12 → (P ∩ Q).ncard ≠ 3

/-- Translating `z` to the origin turns `N(z)` and `N(z')` into a normalised configuration with as many shared
points. -/
theorem translate (Z : Set (EuclideanSpace ℝ (Fin 3)))
    (hZ : ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → 1 ≤ dist a b) (z : EuclideanSpace ℝ (Fin 3)) (hz : z ∈ Z)
    (z' : EuclideanSpace ℝ (Fin 3)) (hz' : z' ∈ Z) (hzz' : dist z z' = 1)
    (hN : (nbrs Z z).ncard = 12) (hN' : (nbrs Z z').ncard = 12) :
    ∃ (u : EuclideanSpace ℝ (Fin 3)) (P Q : Set (EuclideanSpace ℝ (Fin 3))),
      ‖u‖ = 1 ∧ u ∈ P ∧ (0 : EuclideanSpace ℝ (Fin 3)) ∈ Q ∧
      (∀ p ∈ P, ‖p‖ = 1) ∧ (∀ q ∈ Q, dist q u = 1) ∧
      (∀ q ∈ Q, ‖q‖ = 1 → q ∈ P) ∧ (∀ p ∈ P, dist p u = 1 → p ∈ Q) ∧
      (∀ a ∈ P ∪ Q, ∀ b ∈ P ∪ Q, a ≠ b → 1 ≤ dist a b) ∧
      P.ncard = 12 ∧ Q.ncard = 12 ∧ (P ∩ Q).ncard = (nbrs Z z ∩ nbrs Z z').ncard := by
  obtain ⟨f, hf⟩ : ∃ f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ∀ w, f w = w - z :=
    ⟨fun w => w - z, fun _ => rfl⟩
  have finj : Function.Injective f := fun a b h => by
    rw [hf, hf] at h
    exact sub_left_injective h
  refine ⟨z' - z, f '' nbrs Z z, f '' nbrs Z z', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← dist_eq_norm, dist_comm]
    exact hzz'
  · refine ⟨z', ⟨hz', ?_⟩, hf z'⟩
    rw [dist_comm]
    exact hzz'
  · refine ⟨z, ⟨hz, hzz'⟩, ?_⟩
    rw [hf, sub_self]
  · rintro _ ⟨w, ⟨_, hw⟩, rfl⟩
    rw [hf, ← dist_eq_norm]
    exact hw
  · rintro _ ⟨w, ⟨_, hw⟩, rfl⟩
    rw [hf, dist_sub_right]
    exact hw
  · rintro _ ⟨w, ⟨hwZ, _⟩, rfl⟩ h1'
    refine ⟨w, ⟨hwZ, ?_⟩, rfl⟩
    rw [hf, ← dist_eq_norm] at h1'
    exact h1'
  · rintro _ ⟨w, ⟨hwZ, _⟩, rfl⟩ h1'
    refine ⟨w, ⟨hwZ, ?_⟩, rfl⟩
    rw [hf, dist_sub_right] at h1'
    exact h1'
  · have hsub : ∀ a ∈ f '' nbrs Z z ∪ f '' nbrs Z z', ∃ w ∈ Z, a = f w := by
      rintro a (⟨w, ⟨hw, _⟩, rfl⟩ | ⟨w, ⟨hw, _⟩, rfl⟩)
      · exact ⟨w, hw, rfl⟩
      · exact ⟨w, hw, rfl⟩
    intro a ha b hb hab
    obtain ⟨w1, hw1, rfl⟩ := hsub a ha
    obtain ⟨w2, hw2, rfl⟩ := hsub b hb
    have hne : w1 ≠ w2 := fun h => hab (by rw [h])
    rw [hf, hf, dist_sub_right]
    exact hZ w1 hw1 w2 hw2 hne
  · rw [Set.ncard_image_of_injective _ finj]
    exact hN
  · rw [Set.ncard_image_of_injective _ finj]
    exact hN'
  · rw [← Set.image_inter finj, Set.ncard_image_of_injective _ finj]

theorem main : H1 → H2 → H3 → H4 →
    type_of% @OMA.S_touching_close_packed_atoms_share_four_neighbours.main := by
  intro h1 h2 h3 h4 Z hZ z hz z' hz' hzz' hN hN'
  obtain ⟨u, P, Q, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, hc⟩ := translate Z hZ z hz z' hz' hzz' hN hN'
  by_contra hlt
  have hcases : (P ∩ Q).ncard = 0 ∨ (P ∩ Q).ncard = 1 ∨ (P ∩ Q).ncard = 2 ∨ (P ∩ Q).ncard = 3 := by
    omega
  rcases hcases with h | h | h | h
  · exact h1 u P Q a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 h
  · exact h2 u P Q a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 h
  · exact h3 u P Q a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 h
  · exact h4 u P Q a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 h

end OMA.R_touching_close_packed_atoms_share_four_neighbours_R1
