import Mathlib

namespace OMA.S_mo_249512

/-- The function field of the projective plane `P^2` over `k`. -/
abbrev P2FunctionField (k : Type*) [Field k] : Type _ :=
  FractionRing (MvPolynomial (Fin 2) k)

/-- A field extension `K / k` represents the function field of an absolutely irreducible
surface over `k`: it is finitely generated over `k`, has transcendence degree `2` over `k`,
and `k` is algebraically closed in `K` (which over a perfect field `k` means `K ⊗_k k̄` is
a domain). -/
structure IsAbsIrredSurfaceFuncField (k K : Type*) [Field k] [Field K] [Algebra k K] : Prop where
  fg : ∃ S : Finset K, IntermediateField.adjoin k (S : Set K) = ⊤
  trdeg_two : ∃ t : Fin 2 → K,
    AlgebraicIndependent k t ∧
    Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range t)) K
  rel_alg_closed : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x

/-- A purely inseparable `k`-rational dominant map from the variety with function field `A`
to the variety with function field `B`, represented contravariantly by a `k`-algebra embedding
`B →ₐ[k] A` making `A / B` finite and purely inseparable. -/
structure PurelyInsepDomMap (k A B : Type*) [Field k] [Field A] [Field B]
    [Algebra k A] [Algebra k B] where
  comap : B →ₐ[k] A
  finite : letI := comap.toRingHom.toAlgebra; Module.Finite B A
  purelyInsep : letI := comap.toRingHom.toAlgebra; IsPurelyInseparable B A

/-- The degree of a purely inseparable `k`-rational dominant map `A ⤏ B`, defined as the
field extension degree `[A : B]`. -/
noncomputable def PurelyInsepDomMap.deg {k A B : Type*} [Field k] [Field A] [Field B]
    [Algebra k A] [Algebra k B] (f : PurelyInsepDomMap k A B) : ℕ :=
  letI := f.comap.toRingHom.toAlgebra
  Module.finrank B A

/-- For any absolutely irreducible surface `X` over a finite or algebraically closed field `k`
of prime characteristic `p`:
(1) Existence of a purely inseparable `k`-rational dominant map `X ⤏ P^2` is equivalent to
    existence of a purely inseparable `k`-rational dominant map `P^2 ⤏ X`;
(2) More precisely, for every `d : ℕ`, there exists `φ : X ⤏ P^2` of degree `d` iff there
    exists `ψ : P^2 ⤏ X` of degree `d` (so the realized degrees and minimal degrees coincide);
(3) However, arbitrary pairs `(φ, ψ)` do not necessarily have equal degree (even for `X = P^2`). -/
theorem main :
    (∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
      (_hk : Finite k ∨ IsAlgClosed k)
      (K : Type) [Field K] [Algebra k K] (_hK : IsAbsIrredSurfaceFuncField k K),
        ((Nonempty (PurelyInsepDomMap k K (P2FunctionField k)) ↔
            Nonempty (PurelyInsepDomMap k (P2FunctionField k) K)) ∧
          (∀ d : ℕ,
            (∃ φ : PurelyInsepDomMap k K (P2FunctionField k), φ.deg = d) ↔
              (∃ ψ : PurelyInsepDomMap k (P2FunctionField k) K, ψ.deg = d)))) ∧
    (∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p],
      ∃ (φ : PurelyInsepDomMap k (P2FunctionField k) (P2FunctionField k))
        (ψ : PurelyInsepDomMap k (P2FunctionField k) (P2FunctionField k)),
        φ.deg ≠ ψ.deg) := by
  sorry

end OMA.S_mo_249512
