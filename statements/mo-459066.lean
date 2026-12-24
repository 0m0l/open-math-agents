import Mathlib

/-!
# A normal extension of a number field of given degree that does not split over a given set of finite places

Source: https://mathoverflow.net/questions/459066
Credit: @TannerHurst

The question (MathOverflow 459066, asked in 2023) fixes a number field `K`, a finite set `S` of
non-archimedean places of `K` and a natural number `n > 1`, and asks whether there is a normal
extension `L / K` of degree `n` such that `L ⊗_K K_v` is a field for every `v ∈ S`, where `K_v` is
the completion of `K` at `v`.

What is stated: the existence claim as asked, for every number field `K`, every finite set `S` of
finite places and every `n > 1`. The asker also describes a construction of a not necessarily
normal such extension (approximating local polynomials by a global one) and asks whether it can be
modified, or whether class field theory gives an abelian such extension; those are requests for
methods and are not stated separately (an abelian extension is in particular normal). Remark, not
part of the statement: when `L / K` is Galois, `L ⊗_K K_v` is the product of the completions of `L`
at the places above `v`, so the condition says that `v` has a single place above it in `L`, with
local degree `n`.

Conventions:
* The non-archimedean places of `K` are the nonzero prime ideals of its ring of integers `𝓞 K`,
  that is `IsDedekindDomain.HeightOneSpectrum (𝓞 K)`; `S` is a `Finset` of them, and `K_v` is the
  `v`-adic completion `v.adicCompletion K`, a field containing `K`.
* Extensions of `K` are taken inside a fixed algebraic closure, as intermediate fields of
  `AlgebraicClosure K`; every finite extension of `K` embeds there, so nothing is lost. Degree means
  `Module.finrank K L`, and normal is `Normal K L` (separability is automatic in characteristic 0).
* `L ⊗_K K_v` is the tensor product of `K`-algebras `L ⊗[K] K_v`, and being a field is `IsField`.
-/

namespace OMA.S_mo_459066

open NumberField IsDedekindDomain
open scoped TensorProduct

/-- For every number field `K`, every finite set `S` of finite places of `K` and every `n > 1`,
there is a normal extension `L / K` of degree `n` such that `L ⊗_K K_v` is a field for each
`v ∈ S`. -/
theorem main : ∀ (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (n : ℕ), 1 < n →
    ∃ L : IntermediateField K (AlgebraicClosure K),
      Module.finrank K L = n ∧ Normal K L ∧
      ∀ v ∈ S, IsField (L ⊗[K] v.adicCompletion K) := by
  sorry

end OMA.S_mo_459066
