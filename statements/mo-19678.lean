import Mathlib

/-!
# Regular functions on affine schemes

Source: https://mathoverflow.net/questions/19678
Credit: @<your GitHub handle>

The question: for a commutative ring `R` and an ideal `I` of `R`, let `U(I)` be the open
subset of `Spec R` made of the primes `p` that do not contain `I`. Is the ring of regular
functions on `U(I)` simply `R_I`, the localization of `R` with respect to `I`? The asker
expects the natural injection `R_I → O(U(I))` not to be surjective in general. We state
that guess.

How we read the source:
* `R_I` is taken to be `S⁻¹R`, where `S` is the set of elements of `R` that are invertible
  on all of `U(I)`, i.e. `s ∉ p` for every `p ∈ U(I)`. This is the only localization of `R`
  that maps naturally to `O(U(I))`, as the source needs. When `I = (f)` it gives `R_f`,
  which is the result from Hartshorne that the source mentions.
* A regular function on an open set `W ⊆ Spec R` is a section of the structure sheaf: a
  choice of germs `σ p ∈ R_p` that is locally a fraction `a / f` (the usual definition,
  as in Hartshorne II.2). The values of `σ` outside `W` play no role.
* The image of `a / s ∈ S⁻¹R` in `O(U(I))` is the family `p ↦ a / s ∈ R_p`. So the natural
  map is surjective exactly when every regular function on `U(I)` has this form. We write
  `σ p = a / s` without division, as `s * σ p = a` in `R_p`.
  Because surjectivity of a ring map is just surjectivity of the underlying function, we
  do not need the ring structure on `O(U(I))`.

`main` says the answer is no: the natural map is not surjective for every `R` and `I`.
-/

namespace OMA.S_mo_19678

/-- `U(I)`: the open subset of `Spec R` of primes `p` that do not contain `I`. -/
def U {R : Type*} [CommRing R] (I : Ideal R) : Set (PrimeSpectrum R) :=
  {p | ¬ I ≤ p.asIdeal}

/-- `σ` is a regular function on `W` (a section of the structure sheaf of `Spec R` over `W`):
around every point of `W` there is an open neighbourhood inside `W` on which `σ` equals
one fraction `a / f`, with `f` invertible at every point of that neighbourhood. -/
def IsRegularOn {R : Type*} [CommRing R] (W : Set (PrimeSpectrum R))
    (σ : ∀ p : PrimeSpectrum R, Localization.AtPrime p.asIdeal) : Prop :=
  ∀ p ∈ W, ∃ V : Set (PrimeSpectrum R), IsOpen V ∧ p ∈ V ∧ V ⊆ W ∧
    ∃ a f : R, ∀ q ∈ V, f ∉ q.asIdeal ∧
      algebraMap R (Localization.AtPrime q.asIdeal) f * σ q =
        algebraMap R (Localization.AtPrime q.asIdeal) a

/-- The multiplicative set inverted in `R_I`: elements of `R` that are invertible on all
of `U(I)`. -/
def invertibleOn {R : Type*} [CommRing R] (I : Ideal R) : Set R :=
  {s | ∀ p ∈ U I, s ∉ p.asIdeal}

/-- The answer to the question is no: the natural map `R_I → O(U(I))` is not always
surjective. Some commutative ring `R` and ideal `I` have a regular function on `U(I)`
that is not of the form `a / s` with `s` invertible on `U(I)`. -/
theorem main : ¬ ∀ (R : Type) [CommRing R] (I : Ideal R)
    (σ : ∀ p : PrimeSpectrum R, Localization.AtPrime p.asIdeal),
    IsRegularOn (U I) σ →
      ∃ a s : R, s ∈ invertibleOn I ∧ ∀ p ∈ U I,
        algebraMap R (Localization.AtPrime p.asIdeal) s * σ p =
          algebraMap R (Localization.AtPrime p.asIdeal) a := by
  sorry

end OMA.S_mo_19678