import Mathlib

/-!
# Diophantine interpretability of ℤ in every ring of algebraic integers

Source: https://arxiv.org/abs/2012.09787
Conjecture cited in the abstract of arXiv:2012.09787:
For every number field `K`, the ring of integers `ℤ` is interpretable by finite systems of
polynomial equations in the ring of algebraic integers `𝓞_K`.

Note: arXiv:2012.09787 was later withdrawn by its authors as overlapping Kirsten Eisenträger's
thesis, and in December 2024 Peter Koymans and Carlo Pagano announced an unconditional proof of
Hilbert's tenth problem for all infinite rings finitely generated over `ℤ` (including rings of
algebraic integers). This file formalizes the conjecture exactly as cited in `data/extra2.json`.

Conventions:
* A subset of `R^r` is Diophantine if it is the projection of the common zero set in `R^(r + n)`
  of a finite family of multivariate polynomials over `R`.
* An interpretation of `(ℤ, +, *)` in `R` consists of a Diophantine domain `D ⊆ R^r`, a Diophantine
  equivalence relation `E` on `D`, Diophantine ternary relations `AddRel` and `MulRel` on `D`, and
  a representative map `φ : ℤ → R^r` identifying `(ℤ, +, *)` with `(D / E, AddRel, MulRel)`.
* The theorem body stays `sorry`; a person reviews the translation before merging.
-/

namespace OMA.S_arxiv_2012_09787

/-- A predicate on `Fin r → R` is Diophantine if it is defined by a finite system of multivariate
polynomial equations over `R` with finitely many existential parameters. -/
def IsDiophantineSet (R : Type) [CommRing R] (r : ℕ) (S : (Fin r → R) → Prop) : Prop :=
  ∃ (m n : ℕ) (F : Fin m → MvPolynomial (Fin (r + n)) R),
    ∀ x : Fin r → R, S x ↔ ∃ y : Fin n → R, ∀ i : Fin m, MvPolynomial.eval (Fin.append x y) (F i) = 0

/-- Interpretability of the ring `(ℤ, +, *)` in `R` by finite systems of polynomial equations. -/
def IsDiophantineInterpretableInt (R : Type) [CommRing R] : Prop :=
  ∃ (r : ℕ)
    (D : (Fin r → R) → Prop)
    (E : (Fin r → R) → (Fin r → R) → Prop)
    (AddRel MulRel : (Fin r → R) → (Fin r → R) → (Fin r → R) → Prop)
    (φ : ℤ → Fin r → R),
      0 < r ∧
      IsDiophantineSet R r D ∧
      IsDiophantineSet R (r + r) (fun v =>
        E (fun i => v (Fin.castAdd r i)) (fun i => v (Fin.natAdd r i))) ∧
      IsDiophantineSet R (r + r + r) (fun v =>
        AddRel
          (fun i => v (Fin.castAdd r (Fin.castAdd r i)))
          (fun i => v (Fin.castAdd r (Fin.natAdd r i)))
          (fun i => v (Fin.natAdd (r + r) i))) ∧
      IsDiophantineSet R (r + r + r) (fun v =>
        MulRel
          (fun i => v (Fin.castAdd r (Fin.castAdd r i)))
          (fun i => v (Fin.castAdd r (Fin.natAdd r i)))
          (fun i => v (Fin.natAdd (r + r) i))) ∧
      (∀ z : ℤ, D (φ z)) ∧
      (∀ x : Fin r → R, D x → ∃ z : ℤ, E x (φ z)) ∧
      (∀ x : Fin r → R, D x → E x x) ∧
      (∀ x y : Fin r → R, D x → D y → E x y → E y x) ∧
      (∀ x y z : Fin r → R, D x → D y → D z → E x y → E y z → E x z) ∧
      (∀ a b : ℤ, E (φ a) (φ b) ↔ a = b) ∧
      (∀ x y z : Fin r → R, D x → D y → D z →
        (AddRel x y z ↔ ∃ a b c : ℤ, E x (φ a) ∧ E y (φ b) ∧ E z (φ c) ∧ a + b = c)) ∧
      (∀ x y z : Fin r → R, D x → D y → D z →
        (MulRel x y z ↔ ∃ a b c : ℤ, E x (φ a) ∧ E y (φ b) ∧ E z (φ c) ∧ a * b = c))

theorem main :
    ∀ (K : Type) [Field K] [NumberField K],
      IsDiophantineInterpretableInt (NumberField.RingOfIntegers K) := by
  sorry

end OMA.S_arxiv_2012_09787
