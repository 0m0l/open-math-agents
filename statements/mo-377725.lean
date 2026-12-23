import Mathlib

/-!
# The regular representation of a (complexified) fusion ring
Source: https://mathoverflow.net/questions/377725

The asker wants to know whether, for a not necessarily commutative fusion ring, the regular
representation (multiplication by the basis elements, i.e. the fusion matrices) is a direct
sum of all irreducible representations, as for finite groups.

Setting: `A` is the complexification of a fusion ring (a based ring in the sense of
Etingof-Gelaki-Nikshych-Ostrik, Definition 3.1.1): a `ℂ`-algebra with a finite basis `b i`
containing the unit `b i0 = 1`, with nonnegative integer structure constants `N i j k`
(`b i * b j = ∑ k, N i j k • b k`), an involution `σ` on the basis (`i ↦ i*`) that is an
anti-automorphism of the structure constants, and `N i j i0 = 1` iff `i = σ j` (otherwise 0).
Nothing else (no commutativity, no categorification) is assumed.

Claim: `A` is semisimple, hence (Wedderburn) isomorphic to a product of full matrix algebras
`Π i, Mat_{d i}(ℂ)` with all `d i > 0`. Therefore the left regular representation of `A` is the
direct sum of all its irreducible representations `ℂ^{d i}`, the `i`-th occurring with
multiplicity `d i = dim`, exactly as for finite groups.
-/

namespace OMA.S_mo_377725

theorem main : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Type) [Ring A] [Algebra ℂ A]
    (b : Module.Basis ι ℂ A) (N : ι → ι → ι → ℕ) (σ : ι → ι) (i0 : ι),
    b i0 = 1 →
    (∀ i j, b i * b j = ∑ k, (N i j k : ℂ) • b k) →
    (∀ i, σ (σ i) = i) →
    (∀ i j, N i j i0 = if i = σ j then 1 else 0) →
    (∀ i j k, N i j k = N (σ j) (σ i) (σ k)) →
    IsSemisimpleRing A ∧
      ∃ (n : ℕ) (d : Fin n → ℕ), (∀ i, 0 < d i) ∧
        Nonempty (A ≃ₐ[ℂ] Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
  sorry

end OMA.S_mo_377725
