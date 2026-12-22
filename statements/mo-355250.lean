import Mathlib

/-!
# A characterisation of weakly symmetric algebras

Source: https://mathoverflow.net/questions/355250
Credit: @xor2k

The question (MathOverflow 355250) defines:
  A finite dimensional algebra A over a field K is called a Frobenius algebra in case there exists
  a K-linear map f: A -> K such that ker(f) contains no non-zero right ideal of A (such an f is
  called trace of A). A is called symmetric in case additionally f(xy)=f(yx) for all x,y in A.
  A is called weakly-symmetric in case every indecomposable projective module P has the property
  that top(P)=soc(P).
and asks:
  Some experiments suggest that maybe in case A is weakly-symmetric we have that
  f(xy)=s_{x,y} f(yx) for some non-zero s_{x,y} in K for all x,y. Is this true?

What is stated: the claim of that sentence, as `main`: every finite dimensional weakly symmetric
Frobenius algebra over a field has a trace f such that for all x, y there is a non-zero scalar s
with f(xy) = s f(yx). The open-ended first question (is there a characterisation using the trace
map) asks for a characterisation without a stated candidate and is not stated; the remarks on
quiver algebras and on the field with two elements are not stated.

Reading choices:
* Modules are right modules, as in the question (e_i A, right ideals): a right A-module is a
  module over the opposite ring `Aᵐᵒᵖ`; A acts on itself from the right through
  `Semiring.toOppositeModule` (op r • a = a * r).
* Trace: `IsTrace f` says that every right ideal of A (an `Aᵐᵒᵖ`-submodule of A) on which f
  vanishes is zero, which is the definition of the question.
* top(P) = soc(P) is read as an isomorphism of right A-modules between top(P) = P / rad(P),
  where rad(P) is `Module.jacobson` (the intersection of the maximal submodules), and soc(P),
  the sum of all simple submodules of P.
* The indecomposable projective (right) modules of a finite dimensional algebra are, up to
  isomorphism, the right ideals e A for primitive idempotents e (e non-zero idempotent with no
  idempotent of e A e other than 0 and e); weakly symmetric is stated for these modules e A.
* f is the trace of the question; it is read existentially (some trace of A has the property),
  which is the weakest reading; the property for x, y is literally that f(xy) = s f(yx) for a
  non-zero s in K.
* K and A live in `Type`.

The page had no answers in the data dump of April 2024 (later answers and edits were not seen).
-/

namespace OMA.S_mo_355250

/-- The socle of a module: the sum of all its simple submodules. -/
def socle (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] : Submodule R M :=
  sSup {N : Submodule R M | IsSimpleModule R N}

/-- The right ideal `e A`, as a right `A`-module (a submodule of `A` over `Aᵐᵒᵖ`). -/
abbrev rightIdeal {A : Type*} [Ring A] (e : A) : Submodule Aᵐᵒᵖ A :=
  Submodule.span Aᵐᵒᵖ {e}

/-- A primitive idempotent: a non-zero idempotent `e` such that the only idempotents of
`e A e` are `0` and `e`. -/
def IsPrimitiveIdempotent {A : Type*} [Ring A] (e : A) : Prop :=
  IsIdempotentElem e ∧ e ≠ 0 ∧
    ∀ e' : A, IsIdempotentElem e' → e * e' = e' → e' * e = e' → e' = 0 ∨ e' = e

/-- Weakly symmetric: for every indecomposable projective right module `P = e A`, the top
`P / rad P` is isomorphic to the socle `soc P` as right `A`-modules. -/
def IsWeaklySymmetric (A : Type*) [Ring A] : Prop :=
  ∀ e : A, IsPrimitiveIdempotent e →
    Nonempty ((rightIdeal e ⧸ Module.jacobson Aᵐᵒᵖ (rightIdeal e)) ≃ₗ[Aᵐᵒᵖ]
      socle Aᵐᵒᵖ (rightIdeal e))

/-- A trace of `A`: a `K`-linear form whose kernel contains no non-zero right ideal. -/
def IsTrace {K A : Type*} [Field K] [Ring A] [Algebra K A] (f : A →ₗ[K] K) : Prop :=
  ∀ I : Submodule Aᵐᵒᵖ A, (∀ a ∈ I, f a = 0) → I = ⊥

/-- The claim of the question: a weakly symmetric (Frobenius) algebra has a trace `f` with
`f(xy) = s_{x,y} f(yx)` for some non-zero `s_{x,y}`, for all `x, y`. -/
theorem main : ∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A],
    (∃ f : A →ₗ[K] K, IsTrace f) → IsWeaklySymmetric A →
    ∃ f : A →ₗ[K] K, IsTrace f ∧ ∀ x y : A, ∃ s : K, s ≠ 0 ∧ f (x * y) = s * f (y * x) := by
  sorry

end OMA.S_mo_355250
