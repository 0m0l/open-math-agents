import Mathlib

/-!
# Property of a derivative in global field

Source: https://mathoverflow.net/questions/234352
Credit: @asieke

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.

## Formalization notes

* A global field `K` of characteristic `p` is a finite extension of a rational function field
  `Fq(X)` over a finite field `Fq` (`[FiniteDimensional (RatFunc Fq) K]`); every global function
  field has this form (for instance with `Fq = 𝔽_p`).
* The constant field `F` of `K` is the set of elements of `K` algebraic over `Fq` (equivalently,
  over the prime field): `algebraicClosure Fq K`.
* `t` is a separating element: `K / F(t)` is separable (`Algebra.IsSeparable`, which in Mathlib
  also makes `K / F(t)` algebraic, so `t` is transcendental over `F`).
* The places `P` of `K` are its valuation subrings `P ≠ ⊤` (for a global function field these are
  the discrete valuation rings of all places, finite and infinite); a prime `t_P` of `P` is an
  element generating the maximal ideal of `P`. We allow every prime `t_P` of `P` lying in `K`
  (`K` is dense in `K_P`, and `v_P(dt/dt_P)` does not depend on the chosen prime).
* `dt/dt_P` is the unique `f` with `dt = f • dt_P` in the module of Kähler differentials
  `Ω[K⁄F]`, i.e. the derivative of `t` with respect to `t_P` (the formal derivative of the
  expansion `t = ∑ aᵢ t_Pⁱ` in `K_P`). If no unique such `f` existed the junk value would be `0`,
  which has valuation `0`, so the junk value can only make the claim harder.
* `v_P(f) = 0` means `P.valuation f = 1`, and *for almost all `P`* means for all but finitely many.
-/

namespace OMA.S_mo_234352

/-- The constant field `F` of a function field `K` over a finite field `Fq`: the elements of `K`
algebraic over `Fq` (equivalently, over the prime field). -/
abbrev constantField (Fq K : Type) [Field Fq] [Field K] [Algebra Fq K] :
    IntermediateField Fq K :=
  algebraicClosure Fq K

/-- `t` is a separating element of `K`: `K / F(t)` is a separable (algebraic) extension, where `F`
is the constant field of `K`. -/
def IsSeparatingElement (Fq K : Type) [Field Fq] [Field K] [Algebra Fq K] (t : K) : Prop :=
  Algebra.IsSeparable (IntermediateField.adjoin (constantField Fq K) {t}) K

/-- The derivative `dx/dy`: the unique `f : K` with `dx = f • dy` in the module of Kähler
differentials `Ω[K⁄F]` (`F` the constant field), and the junk value `0` if there is no unique
such `f`. -/
noncomputable def diffQuot (Fq K : Type) [Field Fq] [Field K] [Algebra Fq K] (x y : K) : K :=
  haveI := Classical.propDecidable
  if h : ∃! f : K, KaehlerDifferential.D (constantField Fq K) K x =
      f • KaehlerDifferential.D (constantField Fq K) K y then h.exists.choose else 0

/-- The places `P` of `K` (valuation subrings `P ≠ ⊤`) having a prime `t_P` (a generator of the
maximal ideal of `P`) with `v_P(dt/dt_P) ≠ 0`. -/
def badPlaces (Fq K : Type) [Field Fq] [Field K] [Algebra Fq K] (t : K) :
    Set (ValuationSubring K) :=
  {P | P ≠ ⊤ ∧ ∃ tP : P, IsLocalRing.maximalIdeal P = Ideal.span {tP} ∧
    P.valuation (diffQuot Fq K t (tP : K)) ≠ 1}

/-- For a global field `K` of characteristic `p` and a separating element `t` of `K`, for almost
all places `P` of `K` (and every prime `t_P` of `P`) we have `v_P(dt/dt_P) = 0`. -/
theorem main : ∀ (Fq K : Type) [Field Fq] [Fintype Fq] [Field K] [Algebra Fq K]
    [Algebra (RatFunc Fq) K] [IsScalarTower Fq (RatFunc Fq) K]
    [FiniteDimensional (RatFunc Fq) K] (t : K),
    IsSeparatingElement Fq K t → (badPlaces Fq K t).Finite := by
  sorry

end OMA.S_mo_234352
