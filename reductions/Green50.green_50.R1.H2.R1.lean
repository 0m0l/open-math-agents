import OMAReductions.R_Green50_green_50_R1

import Mathlib

/-!
# A centered-slice reduction of Green's problem 50

The first step reduces to sets containing zero and spanning the ambient space.
The second is the centered problem with a more-than-half-dense slice of `5A`.
Such a slice gives a subspace of `10A` by intersecting it with a translate.
Normalization and half-density ideas are due to @pRizz, notes 1100377--1100405.
-/

open scoped Pointwise
open Finset

namespace OMA.R_Green50_green_50_R1_H2_R1

/-- It suffices to treat centered sets spanning the ambient space, with the same constant. -/
def H1 : Prop :=
  ∀ C : ℕ, 0 < C →
    (∀ n : ℕ, ∀ A : Finset (𝔽₂ n), 0 ∈ A →
      Submodule.span (ZMod 2) (A : Set (𝔽₂ n)) = ⊤ →
      ∃ (W : Submodule (ZMod 2) (𝔽₂ n)) (v : 𝔽₂ n),
        v +ᵥ (W : Set (𝔽₂ n)) ⊆ ↑(10 • A) ∧
        2 ^ n * A.card ^ C ≤ 2 ^ (Module.finrank (ZMod 2) W + C * n)) →
    ∀ n : ℕ, ∀ A : Finset (𝔽₂ n), A.Nonempty →
      ∃ (W : Submodule (ZMod 2) (𝔽₂ n)) (v : 𝔽₂ n),
        v +ᵥ (W : Set (𝔽₂ n)) ⊆ ↑(10 • A) ∧
        2 ^ n * A.card ^ C ≤ 2 ^ (Module.finrank (ZMod 2) W + C * n)

/-- The centered spanning problem, strengthened to a majority slice of the fivefold sumset. -/
def H2 : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, ∀ A : Finset (𝔽₂ n), 0 ∈ A →
    Submodule.span (ZMod 2) (A : Set (𝔽₂ n)) = ⊤ →
    ∃ (W : Submodule (ZMod 2) (𝔽₂ n)) (v : 𝔽₂ n) (B : Finset W),
      Nat.card W < 2 * B.card ∧
      (∀ w ∈ B, v + (w : 𝔽₂ n) ∈ (5 : ℕ) • A) ∧
      2 ^ n * A.card ^ C ≤ 2 ^ (Module.finrank (ZMod 2) W + C * n)

theorem cube_add_self (n : ℕ) (x : 𝔽₂ n) : x + x = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero (x i)

/-- A majority slice of `5A` in a coset gives its direction inside `10A`. -/
theorem half_dense_slice {n : ℕ} (A : Finset (𝔽₂ n))
    (W : Submodule (ZMod 2) (𝔽₂ n)) (v : 𝔽₂ n) (B : Finset W)
    (hSize : Nat.card W < 2 * B.card)
    (hB : ∀ w ∈ B, v + (w : 𝔽₂ n) ∈ (5 : ℕ) • A) :
    (W : Set (𝔽₂ n)) ⊆ ↑((10 : ℕ) • A) := by
  classical
  intro x hx
  let _ : Fintype W := Fintype.ofFinite W
  rw [Nat.card_eq_fintype_card] at hSize
  let r : W := ⟨x, hx⟩
  let T := B.image (fun z => r + z)
  have hT : T.card = B.card := card_image_of_injective B (fun _ _ => add_left_cancel)
  have hInter : ¬ Disjoint B T := by
    intro hDisj
    have hu := card_le_univ (B ∪ T)
    rw [card_union_of_disjoint hDisj, hT] at hu
    omega
  obtain ⟨p, hp, hpT⟩ := Finset.not_disjoint_iff.mp hInter
  obtain ⟨q, hq, hEq⟩ := Finset.mem_image.mp hpT
  have he : (p : 𝔽₂ n) = x + (q : 𝔽₂ n) :=
    congrArg (fun w : W => (w : 𝔽₂ n)) hEq.symm
  have hc : (v + (p : 𝔽₂ n)) + (v + (q : 𝔽₂ n)) = x := calc
    _ = x + (v + v) + ((q : 𝔽₂ n) + (q : 𝔽₂ n)) := by rw [he]; abel
    _ = x := by rw [cube_add_self, cube_add_self, add_zero, add_zero]
  change x ∈ (10 : ℕ) • A
  rw [show (10 : ℕ) = 5 + 5 by decide, add_nsmul, ← hc]
  exact mem_add.mpr ⟨_, hB p hp, _, hB q hq, rfl⟩

theorem main : H1 → H2 → OMA.R_Green50_green_50_R1.H2 := by
  intro hNormalize hCentered
  obtain ⟨C, hC, hSlices⟩ := hCentered
  refine ⟨C, hC, hNormalize C hC ?_⟩
  intro n A hA hSpan
  obtain ⟨W, v, B, hSize, hB, hBound⟩ := hSlices n A hA hSpan
  refine ⟨W, 0, ?_, hBound⟩
  simpa only [zero_vadd] using half_dense_slice A W v B hSize hB

end OMA.R_Green50_green_50_R1_H2_R1
