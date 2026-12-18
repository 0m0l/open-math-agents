import Mathlib

/-!
# Completion of a local ring of an arithmetic surface

Source: https://mathoverflow.net/questions/319169

Let R be a discrete valuation ring with algebraically closed residue field.
Let X be a normal integral arithmetic surface over R with semistable
reduction: the special fiber is reduced and its singularities are nodes.
At every closed point x of the special fiber at which X is regular, is the
maximal-ideal completion of the local ring isomorphic over R to R[[T]]
or to R[[S,T]]/(ST - π) for a uniformizer π of R?

We use affine coordinates for the surface, since the hypotheses and the
local ring can be read on an affine neighborhood of x. On the special fiber,
regularity agrees with smoothness over the algebraically closed residue field.
A node has completed local ring k[[S,T]]/(ST). The base DVR need not be complete.
-/

namespace OMA.S_mo_319169

open IsLocalRing
open scoped TensorProduct

/-- The completion of the local ring at a prime ideal. -/
abbrev CompletedAt {A : Type} [CommRing A] (p : Ideal A) [p.IsPrime] :=
  AdicCompletion (maximalIdeal (Localization.AtPrime p)) (Localization.AtPrime p)

/-- The two-variable power series model with equation ST = c. -/
abbrev NodeModel (R : Type) [CommRing R] (c : R) :=
  MvPowerSeries (Fin 2) R ⧸
    Ideal.span {MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2) -
      algebraMap R (MvPowerSeries (Fin 2) R) c}

/-- The special fiber of an affine scheme over a local base. -/
abbrev SpecialFiber (R A : Type) [CommRing R] [IsLocalRing R] [CommRing A] [Algebra R A] :=
  ResidueField R ⊗[R] A

/-- Over an algebraically closed field, each closed point is smooth or an ordinary node. -/
def SemistableFiber (k B : Type) [Field k] [CommRing B] [Algebra k B] : Prop :=
  IsReduced B ∧ ringKrullDim B = 1 ∧
    ∀ (q : Ideal B) [q.IsMaximal],
      IsRegularLocalRing (Localization.AtPrime q) ∨
        Nonempty (CompletedAt q ≃ₐ[k] NodeModel k 0)

theorem main : ∀ (R A : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAlgClosed (ResidueField R)] [CommRing A] [Algebra R A] [IsDomain A]
    [IsIntegrallyClosed A] [Algebra.FiniteType R A] [Module.Flat R A]
    (hdim : ringKrullDim A = 2)
    (hsemi : SemistableFiber (ResidueField R) (SpecialFiber R A))
    (p : Ideal A) [p.IsMaximal]
    (hspecial : p.comap (algebraMap R A) = maximalIdeal R)
    (hregular : IsRegularLocalRing (Localization.AtPrime p)),
    Nonempty (CompletedAt p ≃ₐ[R] PowerSeries R) ∨
      ∃ π : R, Ideal.span {π} = maximalIdeal R ∧
        Nonempty (CompletedAt p ≃ₐ[R] NodeModel R π) := by
  sorry

end OMA.S_mo_319169
