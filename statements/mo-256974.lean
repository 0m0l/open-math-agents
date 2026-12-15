import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.EReal.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Gelfand Kirillov dimension and associated graded algebras

Source: https://mathoverflow.net/questions/256974

For a Lie module, use the action of the degree-one generators of its universal enveloping
algebra to define growth. For its associated graded module, use the degree-one symbols of
the same generators, corresponding to the standard PBW filtration. The filtration on the
module is an arbitrary exhaustive increasing filtration indexed by the natural numbers,
with zero below degree zero. Translating degrees accommodates any bounded-below filtration.

GK dimension is the infimum of the real polynomial growth exponents that work for all finite
choices of operators and starting vectors. The multiplicative constant can depend on each
choice. The infimum is taken in the extended reals, so it also covers zero modules and
unbounded growth.

The general relationship is an upper bound for the graded module. There is equality when
finitely many starting vectors generate the graded module using finitely many degree-one
operators. For finite-dimensional Lie algebras this is the usual good-filtration condition.
Strict inequality can occur even with finite-dimensional filtration pieces. A one-dimensional
abelian Lie algebra acts on the polynomial module by multiplication by the variable, and
the filtration groups consecutive pairs of polynomial degrees.
-/

namespace OMA.S_mo_256974

open scoped DirectSum

section Growth

variable {k L M : Type*} [Field k] [AddCommGroup M] [Module k M]

/-- The span obtained by applying words of length at most n to the starting vectors. -/
noncomputable def growth (a : L → Module.End k M) (S : Finset L) (T : Finset M) :
    ℕ → Submodule k M
  | 0 => Submodule.span k (T : Set M)
  | n + 1 => growth a S T n ⊔ ⨆ x : S, (growth a S T n).map (a x)

noncomputable def gkDimension (a : L → Module.End k M) : EReal :=
  sInf {r : EReal | ∃ e : ℝ, r = e ∧
    ∀ (S : Finset L) (T : Finset M), ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, (Module.finrank k (growth a S T n) : ℝ) ≤ C * ((n : ℝ) + 1) ^ e}

end Growth

section Filtration

variable {k L M : Type*} [Field k] [AddCommGroup M] [Module k M]
variable (a : L → Module.End k M)

/-- An exhaustive module filtration compatible with the degree-one operator action. -/
structure Filtration where
  piece : ℕ → Submodule k M
  mono : Monotone piece
  exhaustive : ∀ m : M, ∃ n, m ∈ piece n
  step : ∀ (x : L) (n : ℕ) {m : M}, m ∈ piece n → a x m ∈ piece (n + 1)

namespace Filtration

variable {a} (F : Filtration a)

def before : ℕ → Submodule k M
  | 0 => ⊥
  | n + 1 => F.piece n

def previous (n : ℕ) : Submodule k (F.piece n) :=
  (F.before n).comap (F.piece n).subtype

abbrev Grade (n : ℕ) := (F.piece n) ⧸ F.previous n

abbrev Gr := ⨁ n, F.Grade n

noncomputable def symbol (n : ℕ) : F.piece n →ₗ[k] F.Grade n :=
  (F.previous n).mkQ

noncomputable def ofGrade (n : ℕ) : F.Grade n →ₗ[k] F.Gr :=
  DirectSum.lof k ℕ F.Grade n

noncomputable def raise (x : L) (n : ℕ) : F.Grade n →ₗ[k] F.Grade (n + 1) :=
  (F.previous n).mapQ (F.previous (n + 1)) (LinearMap.codRestrict (F.piece (n + 1))
    ((a x).comp (F.piece n).subtype) (fun m => F.step x n m.property)) (by
      intro m hm
      change a x (m : M) ∈ F.before (n + 1)
      cases n with
      | zero =>
        have hz : (m : M) = 0 := by simpa [previous, before] using hm
        simp [hz, before]
      | succ n => exact F.step x n hm)

noncomputable def gradedAction (x : L) : Module.End k F.Gr :=
  DirectSum.toModule k ℕ F.Gr (fun n => (F.ofGrade (n + 1)).comp (F.raise x n))

/-- Finite generation of the graded module by a finite set of degree-one operators. -/
def Good : Prop :=
  ∃ (S : Finset L) (T : Finset F.Gr), (⨆ n, growth F.gradedAction S T n) = ⊤

end Filtration

end Filtration

/-- The abelian Lie algebra of dimension one acts by scalar multiples of multiplication by X. -/
private noncomputable def polynomialLieAction :
    letI : LieRing ℚ := LieRing.ofAssociativeRing
    letI : LieRing (Module.End ℚ (Polynomial ℚ)) := LieRing.ofAssociativeRing
    ℚ →ₗ⁅ℚ⁆ Module.End ℚ (Polynomial ℚ) := by
  letI : LieRing ℚ := LieRing.ofAssociativeRing
  letI : LieRing (Module.End ℚ (Polynomial ℚ)) := LieRing.ofAssociativeRing
  let linear := (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight
    (LinearMap.mulLeft ℚ (Polynomial.X : Polynomial ℚ))
  refine { toLinearMap := linear, map_lie' := ?_ }
  intro x y
  apply LinearMap.ext
  intro p
  change (x * y - y * x) • (Polynomial.X * p) =
    x • (Polynomial.X * (y • (Polynomial.X * p))) -
      y • (Polynomial.X * (x • (Polynomial.X * p)))
  have h : x * y - y * x = 0 := sub_eq_zero.mpr (mul_comm x y)
  rw [h, zero_smul, mul_smul_comm, mul_smul_comm, smul_smul, smul_smul, mul_comm x y, sub_self]

noncomputable def polynomialAction (q : ℚ) : Module.End ℚ (Polynomial ℚ) := by
  letI : LieRing ℚ := LieRing.ofAssociativeRing
  letI : LieRing (Module.End ℚ (Polynomial ℚ)) := LieRing.ofAssociativeRing
  exact polynomialLieAction.toLinearMap q

/-- Multiplication by X maps the polynomials of degree less than d to those of degree less
than d + 1. -/
noncomputable def polynomialActionOnDegree (q : ℚ) (d : ℕ) :
    Polynomial.degreeLT ℚ d →ₗ[ℚ] Polynomial.degreeLT ℚ (d + 1) :=
  LinearMap.codRestrict _ ((polynomialAction q).comp (Polynomial.degreeLT ℚ d).subtype) (by
    intro p
    have hp := p.property
    by_cases h0 : (p : Polynomial ℚ) = 0
    · simp [h0]
    rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree h0, Nat.cast_lt] at hp
    rw [Polynomial.mem_degreeLT]
    change (q • (Polynomial.X * (p : Polynomial ℚ))).degree < _
    apply (Polynomial.degree_smul_le q _).trans_lt
    rw [Polynomial.degree_eq_natDegree (mul_ne_zero Polynomial.X_ne_zero h0),
      Polynomial.natDegree_X_mul h0, Nat.cast_lt]
    omega)

/-- The degree bounds for successive pieces grow by two while X raises degree by one. -/
noncomputable def coarsePolynomialFiltration : Filtration polynomialAction where
  piece n := Polynomial.degreeLT ℚ (2 * (n + 1))
  mono := fun _ _ hij => Polynomial.degreeLT_mono (by omega)
  exhaustive := fun p => ⟨p.natDegree, Polynomial.mem_degreeLT.mpr
    ((Polynomial.degree_le_natDegree (p := p)).trans_lt (Nat.cast_lt.mpr (by omega)))⟩
  step := fun q n _ hp =>
    Polynomial.degreeLT_mono (by omega : 2 * (n + 1) + 1 ≤ 2 * (n + 2))
      (polynomialActionOnDegree q _ ⟨_, hp⟩).property

universe u v w

theorem main :
    (∀ (k : Type u) (L : Type v) (M : Type w) [Field k] [LieRing L] [LieAlgebra k L]
      [AddCommGroup M] [Module k M] [LieRingModule L M] [LieModule k L M]
      (F : Filtration (fun x => LieModule.toEnd k L M x)),
      gkDimension (k := k) (M := F.Gr) F.gradedAction ≤ gkDimension (fun x => LieModule.toEnd k L M x) ∧
        (F.Good → gkDimension (k := k) (M := F.Gr) F.gradedAction =
          gkDimension (fun x => LieModule.toEnd k L M x))) ∧
      (∀ n, Module.Finite ℚ (coarsePolynomialFiltration.piece n)) ∧
      gkDimension (k := ℚ) (M := coarsePolynomialFiltration.Gr)
          coarsePolynomialFiltration.gradedAction <
        gkDimension (k := ℚ) polynomialAction := by
  sorry

end OMA.S_mo_256974
