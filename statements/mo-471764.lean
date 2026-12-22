import Mathlib

/-!
# An element with trivial right annihilator inside its right ideal
Source: https://mathoverflow.net/questions/471764

The asker wants to show that if a ring is semiprime, right nonsingular, and of
finite right uniform dimension, every nonzero right ideal `I` contains `y` with
`I ∩ rann(y) = {0}`. This is true. The interpretation of `ran_R` as right
annihilator comes from the comments, which give no proof.
This is a classical lemma in the proof of Goldie's theorem. See Lam,
Lectures on Modules and Rings, §11, for the surrounding theory.

Right ideals are submodules of the right regular module, expressed as left modules
over the opposite ring. The semiprime condition uses the equivalent elementwise
criterion `yRy = 0 → y = 0`. Right nonsingularity says that an element whose
right annihilator meets every nonzero right ideal nontrivially is zero.
Finite right uniform dimension is a finite bound on the size of a family of
nonzero right ideals whose sum is internal direct. The conclusion uses the
intersection and zero submodule of the lattice of right ideals.
-/

namespace OMA.S_mo_471764

abbrev RightIdeal (R : Type*) [Ring R] := Submodule Rᵐᵒᵖ R

def rightAnnihilator {R : Type*} [Ring R] (y : R) : RightIdeal R where
  carrier := {x | y * x = 0}
  zero_mem' := mul_zero y
  add_mem' := by
    intro x z hx hz
    change y * x = 0 at hx
    change y * z = 0 at hz
    change y * (x + z) = 0
    rw [mul_add, hx, hz, add_zero]
  smul_mem' := by
    intro r x hx
    change y * x = 0 at hx
    change y * (x * r.unop) = 0
    rw [← mul_assoc, hx, zero_mul]

def RightNonsingular (R : Type*) [Ring R] : Prop :=
  ∀ y : R, (∀ J : RightIdeal R, J ≠ ⊥ → rightAnnihilator y ⊓ J ≠ ⊥) → y = 0

def FiniteRightUniformDimension (R : Type*) [Ring R] : Prop :=
  ∃ N : ℕ, ∀ s : Finset (RightIdeal R),
    s.SupIndep id → (∀ J ∈ s, J ≠ ⊥) → s.card ≤ N

theorem main :
    ∀ (R : Type*) [Ring R],
      (∀ y : R, (∀ r : R, y * r * y = 0) → y = 0) →
      RightNonsingular R → FiniteRightUniformDimension R →
      ∀ I : RightIdeal R, I ≠ ⊥ → ∃ y ∈ I, I ⊓ rightAnnihilator y = ⊥ := by
  sorry

end OMA.S_mo_471764
