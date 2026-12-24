import Mathlib

/-!
# On the complexity of global fields isomorphism

Source: https://mathoverflow.net/questions/466761 (comment on the question).
Credit: @yhay81

The question asks for the complexity of finding an isomorphism between two isomorphic global
fields. A comment on the question notes two equivalent characterizations for field extensions
presented as `k[x]/(P)` and `k[y]/(Q)` (with `P, Q` irreducible over `k`):

1. An isomorphism `k[y]/(Q) ≃ₐ[k] k[x]/(P)` exists if and only if there is a Tschirnhaus
   transformation from `P` to `Q`, i.e., a polynomial `R ∈ k[x]` with `deg R < deg P` such
   that `P ∣ Q(R(x))` (together with `deg Q = deg P`).
2. In any finite Galois extension `L / k` containing roots `α, β ∈ L` of `P, Q` (so `L / k`
   is normal and splits both `P` and `Q`), such an isomorphism exists if and only if the
   fixing subgroups `Gal(L / k(α))` and `Gal(L / k(β))` are conjugate in `Gal(L / k)`.

Not stated here: the computational complexity question (existence of a polynomial-time
algorithm) and the specialization to global fields.
-/

namespace OMA.S_mo_466761

open Polynomial

theorem main :
    ∀ {k : Type*} [Field k] {P Q : k[X]},
      Irreducible P → Irreducible Q →
      (Nonempty ((k[X] ⧸ Ideal.span {Q}) ≃ₐ[k] (k[X] ⧸ Ideal.span {P})) ↔
        Q.natDegree = P.natDegree ∧
          ∃ R : k[X], R.natDegree < P.natDegree ∧ P ∣ Q.comp R) ∧
      ∀ {L : Type*} [Field L] [Algebra k L] [FiniteDimensional k L] [IsGalois k L]
        {α β : L}, aeval α P = 0 → aeval β Q = 0 →
        (Nonempty ((k[X] ⧸ Ideal.span {Q}) ≃ₐ[k] (k[X] ⧸ Ideal.span {P})) ↔
          ∃ σ : L ≃ₐ[k] L,
            Subgroup.map (MulAut.conj σ).toMonoidHom
              (IntermediateField.adjoin k ({β} : Set L)).fixingSubgroup =
            (IntermediateField.adjoin k ({α} : Set L)).fixingSubgroup) := by
  sorry

end OMA.S_mo_466761
