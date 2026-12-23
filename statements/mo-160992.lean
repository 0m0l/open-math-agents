import Mathlib

/-!
# Endomorphism Ring of Indecomposable MCM Modules
Source: https://mathoverflow.net/questions/160992

The asker requests explicit endomorphism rings for the two nonideal indecomposable
maximal Cohen–Macaulay modules on the curve `x^3 + y^4 = 0`. Both rings are subrings
of two-by-two matrices of power series. Their coefficients of degree at least three
are arbitrary, and the first three coefficient matrices are specified below.

The first conjunct identifies the parameter-ring model with the given hypersurface.
The two lattices are finite rank-two modules, with no nontrivial endomorphism
idempotents, and are mutually nonisomorphic. On this one-dimensional domain their
torsion-freeness makes them maximal Cohen–Macaulay. Their rank excludes ideals.
The post gives the number of nonideal indecomposables as two. The page answer suggests
an Auslander-algebra method but does not compute either ring. The final conjunct
gives injective ring maps with explicitly described images, including their ring
operations as ordinary matrix addition and multiplication. The motivating K-theory
and automorphism group computations are separate from the requested ring computation.
-/

namespace OMA.S_mo_160992

noncomputable section

abbrev ParamRing (k : Type*) [Field k] : Subalgebra k (PowerSeries k) :=
  Algebra.adjoin k
    ({PowerSeries.X ^ 3, PowerSeries.X ^ 4} ∪
      Set.range fun f : PowerSeries k => PowerSeries.X ^ 6 * f)

def equation (k : Type*) [Field k] : MvPowerSeries (Fin 2) k :=
  MvPowerSeries.X 0 ^ 3 + MvPowerSeries.X 1 ^ 4

def lattice (k : Type*) [Field k] (larger : Bool) :
    Submodule (ParamRing k) (Fin 2 → PowerSeries k) :=
  Submodule.span (ParamRing k)
    ({![1, 0], ![0, 1], ![PowerSeries.X, PowerSeries.X ^ 2]} ∪
      (if larger then {![PowerSeries.X ^ 2, 0]} else ∅) ∪
      Set.range fun v : Fin 2 → PowerSeries k => fun i => PowerSeries.X ^ 3 * v i)

def block {k : Type*} [Field k] (n : ℕ) (A : Matrix (Fin 2) (Fin 2) (PowerSeries k)) :
    Matrix (Fin 2) (Fin 2) k := fun i j => PowerSeries.coeff n (A i j)

def coefficientOrder {k : Type*} [Field k] (larger : Bool)
    (A : Matrix (Fin 2) (Fin 2) (PowerSeries k)) : Prop :=
  if larger then
    ∃ a b c d e f : k,
      block 0 A = !![a, b; 0, a] ∧ block 1 A = !![c, d; 0, 0] ∧
      block 2 A = !![e, f; c, d]
  else
    ∃ a b c : k,
      block 0 A = !![a, b; 0, a] ∧ block 1 A = !![-b, c; 0, 0] ∧
      block 2 A = !![0, 0; -b, c]

theorem main :
    ∀ (k : Type*) [Field k] [IsAlgClosed k] [CharZero k],
      Nonempty ((MvPowerSeries (Fin 2) k ⧸ Ideal.span {equation k}) ≃ₐ[k] ParamRing k) ∧
      (¬ Nonempty (lattice k false ≃ₗ[ParamRing k] lattice k true)) ∧
      ∀ larger : Bool,
        Module.Finite (ParamRing k) (lattice k larger) ∧
        Module.rank (ParamRing k) (lattice k larger) = 2 ∧
        (∀ e : Module.End (ParamRing k) (lattice k larger), e * e = e → e = 0 ∨ e = 1) ∧
        ∃ φ : Module.End (ParamRing k) (lattice k larger) →+*
          Matrix (Fin 2) (Fin 2) (PowerSeries k),
          Function.Injective φ ∧ ∀ A, A ∈ Set.range φ ↔ coefficientOrder larger A := by
  sorry

end

end OMA.S_mo_160992
