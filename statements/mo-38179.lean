import Mathlib

/-!
# Generic rank of `R^{1/p}`

Source: https://mathoverflow.net/questions/38179
Credit: @markbentzjr

Suppose `R` is a local Noetherian domain of Krull dimension `d` in characteristic `p > 0`,
suppose `R^{1/p}` is a finitely generated `R`-module, and let `k` be the residue field of
`R`. The question asks whether the generic (torsion-free) rank of `R^{1/p}`, i.e. the rank
of this module after tensoring up to the fraction field, is always equal to
`[k : k^p] · p^d` — a formula known to hold at least when `R` is complete. The statement
below is the affirmative answer, stated universally over all such data.

## Conventions

* Since `R` is a domain of characteristic `p`, the Frobenius endomorphism `x ↦ x ^ p` is
  injective, and the ring `R^{1/p}` is an `R`-algebra `S` characterized up to canonical
  isomorphism by: the structure map `R → S` is injective, the `p`-th power of every
  element of `S` lies in the image of `R`, and every element of `R` has a `p`-th root in
  `S`. This is the predicate `IsFirstRootExtension R S p`; the `p`-th power map then
  identifies `S` with `R` and the inclusion `R ↪ S` with the Frobenius endomorphism of
  `R`, which is exactly the structure of `R^{1/p}` as an `R`-algebra.
* "`R^{1/p}` is a finitely generated `R`-module" is the instance hypothesis
  `Module.Finite R S`.
* The generic rank is `Module.finrank K (K ⊗[R] S)` where `K` is the fraction field of
  `R` (`IsFractionRing R K`), the dimension of the base change of `S` to `K` as a
  `K`-vector space.
* `k^p` is the image of the Frobenius endomorphism of the residue field `k`, written as
  the subfield `(frobenius k p).fieldRange`, and `[k : k^p]` is the dimension of `k` as
  a vector space over that subfield. Whenever the hypotheses are satisfied this degree is
  finite, so no information is lost by using the `ℕ`-valued `Module.finrank`.
* The dimension hypothesis is `ringKrullDim R = d` with `d : ℕ` coerced to
  `WithBot ℕ∞`. The characteristic `p` is a prime, as is customary in this context.
* The residue field of a local ring of characteristic `p` again has characteristic `p`;
  this is recorded as an explicit instance hypothesis, which is mathematically redundant.
-/

namespace OMA.S_mo_38179

universe u

/-- The subfield `k^p` of a field `k` of exponential characteristic `p`: the image of the
Frobenius endomorphism `x ↦ x ^ p`, viewed as a subfield of `k`. -/
def frobeniusPowerSubfield (F : Type u) [Field F] (p : ℕ) [ExpChar F p] : Subfield F :=
  (frobenius F p).fieldRange

/-- An `R`-algebra `S` is a "first `p`-th root extension" of `R` — an incarnation of
`R^{1/p}` — when `R` embeds in `S`, every element of `S` has its `p`-th power in the
image of `R`, and every element of `R` is the `p`-th power of some element of `S`. For
`R` a domain of characteristic `p` and `S` a domain, this characterizes `R^{1/p}` up to
canonical isomorphism. -/
structure IsFirstRootExtension (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (p : ℕ) : Prop where
  /-- the structure map is injective -/
  injective_algebraMap : Function.Injective (algebraMap R S)
  /-- the `p`-th power of every element of `S` lies in the image of `R` -/
  pow_mem_range : ∀ x : S, ∃ r : R, algebraMap R S r = x ^ p
  /-- every element of `R` has a `p`-th root in `S` -/
  exists_pow_eq_algebraMap : ∀ r : R, ∃ x : S, x ^ p = algebraMap R S r

/-- The affirmative answer to the question: for every local Noetherian domain `R` of
dimension `d` in prime characteristic `p` whose first `p`-th root extension `S` is finite
as an `R`-module, the generic rank of `S` equals `[k : k^p] · p ^ d`, where `k` is the
residue field of `R` and `K` its fraction field. -/
def GenericRankFormulaHolds : Prop :=
  ∀ (R S K : Type u) [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (p d : ℕ) [Fact p.Prime] [CharP R p] [CharP (IsLocalRing.ResidueField R) p],
    ringKrullDim R = (d : WithBot ℕ∞) → IsFirstRootExtension R S p →
      Module.finrank K (TensorProduct R K S) =
        Module.finrank (frobeniusPowerSubfield (IsLocalRing.ResidueField R) p)
          (IsLocalRing.ResidueField R) * p ^ d

/-- Is the generic rank of `R^{1/p}` always equal to `[k : k^p] · p^d`? -/
theorem main : GenericRankFormulaHolds.{u} := by
  sorry

end OMA.S_mo_38179
