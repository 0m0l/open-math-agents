import Mathlib

namespace OMA.S_mo_325384

universe u

abbrev Generator (n : ℕ) := Sum (Fin n) (Fin n)

abbrev Free (n : ℕ) := FreeAlgebra ℂ (Generator n)

def x (n : ℕ) (i : Fin n) : Free n :=
  FreeAlgebra.ι ℂ (Sum.inl i)

def d (n : ℕ) (i : Fin n) : Free n :=
  FreeAlgebra.ι ℂ (Sum.inr i)

def relations (n : ℕ) : Set (Free n) :=
  {r | ∃ i j : Fin n,
    r = x n i * x n j - x n j * x n i ∨
    r = d n i * d n j - d n j * d n i ∨
    r = d n i * x n j - x n j * d n i - (if i = j then 1 else 0)}

abbrev relationIdeal (n : ℕ) : Ideal (Free n) :=
  (TwoSidedIdeal.span (relations n)).asIdeal

abbrev WeylAlgebra (n : ℕ) := Free n ⧸ relationIdeal n

def generator (n : ℕ) (g : Generator n) : WeylAlgebra n :=
  Ideal.Quotient.mk (relationIdeal n) (FreeAlgebra.ι ℂ g)

def bernsteinPiece {n : ℕ} {M : Type u}
    [AddCommGroup M] [Module (WeylAlgebra n) M] [Module ℂ M]
    (s : Finset M) (k : ℕ) : Submodule ℂ M :=
  Submodule.span ℂ {m | ∃ (g : M) (w : List (Generator n)),
    g ∈ s ∧ w.length ≤ k ∧ m = (w.map (generator n)).prod • g}

def Holonomic (n : ℕ) (M : Type u)
    [AddCommGroup M] [Module (WeylAlgebra n) M] [Module ℂ M]
    [IsScalarTower ℂ (WeylAlgebra n) M] : Prop :=
  Subsingleton M ∨
    ∃ (s : Finset M) (C : ℕ),
      Submodule.span (WeylAlgebra n) (s : Set M) = ⊤ ∧
      ∀ k : ℕ,
        (k + 1) ^ n ≤ C * Module.finrank ℂ (bernsteinPiece (n := n) s k) ∧
        Module.finrank ℂ (bernsteinPiece (n := n) s k) ≤ C * (k + 1) ^ n

/--
https://mathoverflow.net/questions/325384, asked by user2520938.

Every endomorphism of a holonomic left module over the complex Weyl algebra
of affine n-space has a minimal polynomial over ℂ.

The sentence “Let M be a holonomic Dₙ module ... so we work in affine space”
uses the affine Weyl algebra. The xᵢ commute with each other, the ∂ᵢ commute
with each other, and [∂ᵢ, xⱼ] is the Kronecker delta. The module is a left
module, with its complex scalars given by restriction along ℂ → Dₙ.
Holonomic means the zero module or a finitely generated module of Bernstein
dimension n. For a finite generating set, the filtration uses total word
length in the xᵢ and ∂ᵢ. Its pieces are finite dimensional, and growth of
order (k + 1)ⁿ expresses Bernstein dimension n. The same sentence leaves
n unrestricted among dimensions, including n = 0.

The question “any endomorphism of M has a minimal polynomial” uses Dₙ-linear
endomorphisms. A monic annihilating polynomial over ℂ exists exactly when
the monic polynomial of least degree annihilating the endomorphism exists.
Restriction of scalars to ℂ leaves the evaluation on M unchanged.

Exact integer calculations on polynomial modules in dimensions 1 and 2
checked the commutator relations on monomials with exponents from 0 to 4
and matched the filtration ranks for k = 0 through 5 to the binomial
coefficient (k + n choose n). In dimension 0 a size-two Jordan block at 2
gave a nonzero value for T − 2 and zero for (T − 2)².

Not stated here: the request for an easy algebraic proof and the suggested
route via Bernstein–Sato polynomials concern how to prove the central claim.
-/
theorem main :
    ∀ (n : ℕ) (M : Type u),
      ∀ [AddCommGroup M] [Module (WeylAlgebra n) M] [Module ℂ M]
        [IsScalarTower ℂ (WeylAlgebra n) M],
        Holonomic n M → ∀ f : M →ₗ[WeylAlgebra n] M,
          IsIntegral ℂ (f.restrictScalars ℂ) := by
  sorry

end OMA.S_mo_325384
