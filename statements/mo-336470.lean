import Mathlib

/-!
# Is there a weak homotopy equivalence between Sp(2n,ℂ)/U(n) and SU(n)?

Impossibear, https://mathoverflow.net/questions/336470

For each positive integer n, does the complex symplectic homogeneous
space Sp(2n,ℂ)/U(n) admit a weak homotopy equivalence to SU(n)?

The title uses the usual positive integer rank n of the classical groups.
In its quotient Sp(2n,ℂ)/U(n), Sp(2n,ℂ) preserves Mathlib's standard
symplectic form J on two n-dimensional blocks. The copy of U(n) acts by U
and its entrywise conjugate on the two blocks. This is the complexified
real unitary action in a symplectic basis and agrees with Venkataramana's
description of U(n) as the compact subgroup used in Sp(2n,ℝ)/U(n).
The groups have their matrix subspace topologies and the left cosets
have the quotient topology. In the title, weak homotopy equivalence is
read as a continuous map inducing bijections on path components and on
each positive-degree homotopy group at every source basepoint.

For n = 1, 2, 3, numerical checks with nonreal unitary matrices verified
both U times its adjoint and the block matrix's preservation of J. The
compact quotient and SU(n) dimensions from YCor's comment were checked
at these ranks, yielding respectively (2, 0), (6, 3), and (12, 8).
-/

namespace OMA.S_mo_336470

open Matrix
open scoped Matrix

abbrev ComplexSymplectic (n : ℕ) := Matrix.symplecticGroup (Fin n) ℂ

abbrev UnitaryGroup (n : ℕ) := Matrix.unitaryGroup (Fin n) ℂ

abbrev SpecialUnitary (n : ℕ) := Matrix.specialUnitaryGroup (Fin n) ℂ

def unitaryToSymplectic (n : ℕ) : UnitaryGroup n →* ComplexSymplectic n where
  toFun U :=
    let A : Matrix (Fin n) (Fin n) ℂ := U.val
    ⟨fromBlocks A 0 0 (A.map (starRingEnd ℂ)), by
      have h := congrArg Matrix.transpose (Unitary.coe_star_mul_self U)
      rw [star_eq_conjTranspose, transpose_mul, conjTranspose_transpose, transpose_one] at h
      exact SymplecticGroup.fromBlocks_mem_iff.mpr (by simpa using h)⟩
  map_one' := by
    apply Subtype.ext
    change fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 0
      ((1 : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ)) = 1
    rw [Matrix.map_one _ (map_zero _) (map_one _), fromBlocks_one]
  map_mul' U V := by
    apply Subtype.ext
    change fromBlocks (U.val * V.val) 0 0 ((U.val * V.val).map (starRingEnd ℂ)) =
      fromBlocks U.val 0 0 (U.val.map (starRingEnd ℂ)) *
        fromBlocks V.val 0 0 (V.val.map (starRingEnd ℂ))
    simp [fromBlocks_multiply, Matrix.map_mul]

abbrev SymplecticQuotient (n : ℕ) :=
  ComplexSymplectic n ⧸ (unitaryToSymplectic n).range

section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def mapPathComponents (f : C(X, Y)) : ZerothHomotopy X → ZerothHomotopy Y :=
  ZerothHomotopy.lift (fun x => ZerothHomotopy.mk (f x))
    (fun {_ _} p => ZerothHomotopy.sound (p.map f.continuous))

def mapGenLoop (f : C(X, Y)) {k : ℕ} {x : X} (p : GenLoop (Fin k) X x) :
    GenLoop (Fin k) Y (f x) :=
  ⟨f.comp p.val, fun t ht => congrArg f (GenLoop.boundary p t ht)⟩

def mapHomotopyGroup (f : C(X, Y)) (k : ℕ) (x : X) :
    HomotopyGroup (Fin k) X x → HomotopyGroup (Fin k) Y (f x) :=
  Quotient.map (mapGenLoop f) (by
    intro p q hpq
    change GenLoop.Homotopic p q at hpq
    change GenLoop.Homotopic (mapGenLoop f p) (mapGenLoop f q)
    rcases hpq with ⟨H⟩
    exact ⟨H.compContinuousMap f⟩)

def IsWeakHomotopyEquivalence (f : C(X, Y)) : Prop :=
  Function.Bijective (mapPathComponents f) ∧
    ∀ (x : X) (k : ℕ), 0 < k → Function.Bijective (mapHomotopyGroup f k x)

end

theorem main : ∀ (n : ℕ), 0 < n →
    ∃ f : C(SymplecticQuotient n, SpecialUnitary n), IsWeakHomotopyEquivalence f := by
  sorry

end OMA.S_mo_336470
