import Mathlib

/-!
# Affine fpqc descent of Noetherianness, non-ascent, and non-openness

Source: https://mathoverflow.net/questions/29268 (first comment on the question,
by Thomas, noting that Noetherianness descends from an fpqc cover, is not
inherited upstairs from the base, and that general fpqc maps are not open in
the Zariski topology).

We formalize these three facts in commutative algebra (corresponding to affine
schemes via `PrimeSpectrum`):
1. (Descent, EGA IV 2.2.14 for affine fpqc covers) If `{S i}` is a finite
   family of flat commutative `R`-algebras whose induced maps
   `PrimeSpectrum.comap (algebraMap R (S i))` are jointly surjective onto
   `PrimeSpectrum R`, and each `S i` is Noetherian, then `R` is Noetherian.
2. (Non-ascent) For every nontrivial commutative Noetherian ring `R`, the
   polynomial ring `MvPolynomial ℕ R` is a faithfully flat `R`-algebra that is
   not Noetherian.
3. (Non-openness) For any prime `p` and `hP : (Ideal.span {(p : ℤ)}).IsPrime`,
   the product ring `S := Localization.Away (p : ℤ) ×
   Localization.AtPrime (Ideal.span {(p : ℤ)})` is a faithfully flat
   `ℤ`-algebra (so `PrimeSpectrum.comap (algebraMap ℤ S)` is a surjective
   flat affine morphism, i.e. an affine fpqc cover), yet
   `PrimeSpectrum.comap (algebraMap ℤ S)` is not an open map.

What is not stated: the general non-affine scheme/stack formulation and the
assertion that fpqc maps are topologically quotient maps.

Credit: @yhay81
-/

namespace OMA.S_mo_29268

universe u

theorem main :
    (∀ {R : Type u} [CommRing R] {ι : Type u} [Finite ι]
        (S : ι → Type u) [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)],
        (∀ i, Module.Flat R (S i)) →
        (∀ x : PrimeSpectrum R, ∃ i, x ∈ Set.range (PrimeSpectrum.comap (algebraMap R (S i)))) →
        (∀ i, IsNoetherianRing (S i)) →
        IsNoetherianRing R) ∧
    (∀ {R : Type u} [CommRing R] [IsNoetherianRing R] [Nontrivial R],
        Module.FaithfullyFlat R (MvPolynomial ℕ R) ∧
        ¬ IsNoetherianRing (MvPolynomial ℕ R)) ∧
    (∀ (p : ℕ), p.Prime → ∀ [hP : (Ideal.span {(p : ℤ)}).IsPrime],
        let S := Localization.Away (p : ℤ) × Localization.AtPrime (Ideal.span {(p : ℤ)})
        Module.FaithfullyFlat ℤ S ∧
        ¬ IsOpenMap (PrimeSpectrum.comap (algebraMap ℤ S))) := by
  sorry

end OMA.S_mo_29268
