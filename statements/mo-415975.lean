import Mathlib

/-!
# Lifting discriminant isometries of a lattice split by a hyperbolic plane

Source: https://mathoverflow.net/questions/415975
Reference: V. V. Nikulin, Integral symmetric bilinear forms and some of
their applications, Theorem 1.14.2.

A unimodular hyperbolic summand leaves the discriminant form unchanged.
The remaining rank bounds the number of generators of the discriminant
group, so the indefinite lattice meets Nikulin's surjectivity criterion.
We express discriminant isometries on rational dual representatives,
using coordinate congruence modulo the integer lattice and norm
congruence modulo twice the integers.
-/

namespace OMA.S_mo_415975

abbrev Index (n : ℕ) := Fin 2 ⊕ Fin n

def gram {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Index n) (Index n) ℤ :=
  Matrix.fromBlocks !![0, 1; 1, 0] 0 0 B

def integral {ι : Type} (x : ι → ℚ) : Prop :=
  ∀ i, ∃ z : ℤ, x i = (z : ℚ)

def isDual {ι : Type} [Fintype ι] (A : Matrix ι ι ℤ) (x : ι → ℚ) : Prop :=
  integral ((A.map (fun z : ℤ => (z : ℚ))).mulVec x)

def norm {ι : Type} [Fintype ι] (A : Matrix ι ι ℤ) (x : ι → ℚ) : ℚ :=
  ∑ i, ∑ j, x i * (A i j : ℚ) * x j

def IsDiscriminantIsometry {ι : Type} [Fintype ι] (A : Matrix ι ι ℤ)
    (f : (ι → ℚ) → (ι → ℚ)) : Prop :=
  (∀ x, isDual A x → isDual A (f x)) ∧
  (∀ x y, isDual A x → isDual A y →
    (integral (f x - f y) ↔ integral (x - y))) ∧
  (∀ x y, isDual A x → isDual A y → integral (f (x + y) - (f x + f y))) ∧
  (∀ y, isDual A y → ∃ x, isDual A x ∧ integral (f x - y)) ∧
  ∀ x, isDual A x → ∃ z : ℤ, norm A (f x) - norm A x = 2 * (z : ℚ)

theorem main :
    ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℤ),
      B.transpose = B → B.det ≠ 0 → (∀ i, Even (B i i)) →
      ∀ f : (Index n → ℚ) → (Index n → ℚ), IsDiscriminantIsometry (gram B) f →
        ∃ W : Matrix (Index n) (Index n) ℤ,
          (W.det = 1 ∨ W.det = -1) ∧ W.transpose * gram B * W = gram B ∧
          ∀ x, isDual (gram B) x →
            integral ((W.map (fun z : ℤ => (z : ℚ))).mulVec x - f x) := by
  sorry

end OMA.S_mo_415975
