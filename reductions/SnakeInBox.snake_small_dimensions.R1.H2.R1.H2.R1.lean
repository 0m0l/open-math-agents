import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1
import Mathlib

/-!
# Prefix splits for every-axis-≥2 induced paths in Q₇

Reduction of `SnakeInBox.snake_small_dimensions.R1.H2.R1.H2`. Credit: @bigfish170.

A length-51 induced path that crosses every axis at least twice has a transition word
`t : Fin 51 → Fin 7`. Among the first eight transitions some axis repeats (pigeonhole),
so the first-repeat index `r` satisfies `r ≤ 7`. Partitioning on `r` yields three leaves
via distinct-axis counts in early prefixes (automorphism-invariant, so the
`S₇ ⋉ ℤ₂⁷` factor is available WLOG inside each leaf via first-appearance
canonicity and bitmask transition words `< 128`; discharge with a proved
`Bool` checker + kernel `decide`, never `native_decide`):

* `H1`: ≥ 4 distinct axes in the first 4 steps (rules out `r ≤ 3`);
* `H2`: 4 distinct in the first 4 forces ≥ 6 in the first 6 (rules out `r ∈ {4,5}`);
* `H3`: ≤ 5 distinct axes in the first 6 steps (rules out `r ∈ {6,7}`).
-/

-- Credit: @bigfish170
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R1

open SimpleGraph Finset SnakeInBox symmDiff

theorem cube_adj (x y : Finset (Fin 7)) :
    (Hypercube 7).Adj x y ↔ (x ∆ y).card = 1 := by
  rw [Hypercube, fromRel_adj, symmDiff_comm y x, or_self]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rintro rfl
  simp at h

theorem exists_step_axis {a b : Finset (Fin 7)} (p : (Hypercube 7).Walk a b)
    {j : ℕ} (hj : j < p.length) :
    ∃ i : Fin 7, p.getVert j ∆ p.getVert (j + 1) = {i} :=
  card_eq_one.mp ((cube_adj _ _).mp (p.adj_getVert_succ hj))

theorem exists_transition_word {a b : Finset (Fin 7)} (p : (Hypercube 7).Walk a b)
    (hlen : p.length = 51) :
    ∃ t : Fin 51 → Fin 7, ∀ j : Fin 51, p.getVert j.val ∆ p.getVert (j.val + 1) = {t j} :=
  ⟨fun j => Classical.choose (exists_step_axis p (lt_of_lt_of_eq j.isLt hlen.symm)),
    fun j => Classical.choose_spec (exists_step_axis p (lt_of_lt_of_eq j.isLt hlen.symm))⟩

/-- Early first-repeat leaf: the first four transitions use four distinct axes. -/
def H1 : Prop :=
  ∀ {a b : Finset (Fin 7)} (p : (Hypercube 7).Walk a b),
    p.IsPath → p.toSubgraph.IsInduced → p.length = 51 →
      (∀ i : Fin 7, ∃ j k : ℕ, j ≠ k ∧
        (j < p.length ∧ decide (i ∈ p.getVert j) ≠ decide (i ∈ p.getVert (j + 1))) ∧
        (k < p.length ∧ decide (i ∈ p.getVert k) ≠ decide (i ∈ p.getVert (k + 1)))) →
      ∀ t : Fin 51 → Fin 7,
        (∀ j : Fin 51, p.getVert j.val ∆ p.getVert (j.val + 1) = {t j}) →
          4 ≤ (image (fun j : Fin 4 => t ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩) univ).card

/-- Mid first-repeat leaf: four distinct axes in the first four transitions force six
distinct axes in the first six. -/
def H2 : Prop :=
  ∀ {a b : Finset (Fin 7)} (p : (Hypercube 7).Walk a b),
    p.IsPath → p.toSubgraph.IsInduced → p.length = 51 →
      (∀ i : Fin 7, ∃ j k : ℕ, j ≠ k ∧
        (j < p.length ∧ decide (i ∈ p.getVert j) ≠ decide (i ∈ p.getVert (j + 1))) ∧
        (k < p.length ∧ decide (i ∈ p.getVert k) ≠ decide (i ∈ p.getVert (k + 1)))) →
      ∀ t : Fin 51 → Fin 7,
        (∀ j : Fin 51, p.getVert j.val ∆ p.getVert (j.val + 1) = {t j}) →
          (image (fun j : Fin 4 => t ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩) univ).card = 4 →
            6 ≤ (image (fun j : Fin 6 => t ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩) univ).card

/-- Late first-repeat leaf: the first six transitions repeat some axis. -/
def H3 : Prop :=
  ∀ {a b : Finset (Fin 7)} (p : (Hypercube 7).Walk a b),
    p.IsPath → p.toSubgraph.IsInduced → p.length = 51 →
      (∀ i : Fin 7, ∃ j k : ℕ, j ≠ k ∧
        (j < p.length ∧ decide (i ∈ p.getVert j) ≠ decide (i ∈ p.getVert (j + 1))) ∧
        (k < p.length ∧ decide (i ∈ p.getVert k) ≠ decide (i ∈ p.getVert (k + 1)))) →
      ∀ t : Fin 51 → Fin 7,
        (∀ j : Fin 51, p.getVert j.val ∆ p.getVert (j.val + 1) = {t j}) →
          (image (fun j : Fin 6 => t ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩) univ).card ≤ 5

theorem main : H1 → H2 → H3 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1.H2 := by
  intro h1 h2 h3 a b p hp hi hlen hcross
  obtain ⟨t, ht⟩ := exists_transition_word p hlen
  have c4le : (image (fun j : Fin 4 => t ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩) univ).card
      ≤ 4 := by
    simpa using card_image_le (s := (univ : Finset (Fin 4)))
      (f := fun j : Fin 4 => t ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩)
  have c4 := le_antisymm c4le (h1 p hp hi hlen hcross t ht)
  have c6 := h2 p hp hi hlen hcross t ht c4
  have c6' := h3 p hp hi hlen hcross t ht
  omega

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R1
