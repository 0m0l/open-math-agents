import Mathlib

/-!
# Indecomposable representations of the n-Kronecker quiver over a finite field: dimension vector (1, m)
Source: https://mathoverflow.net/questions/288838

The asker wants to know whether the number a of indecomposable representations of the n-Kronecker
quiver (two vertices, n parallel arrows) over a finite field with q elements is known, at least for
special values of the dimension.

Here a representation of dimension vector `(d0, d1)` is an `n`-tuple of linear maps
`K^d0 -> K^d1`; an isomorphism is a pair of linear automorphisms of `K^d0` and `K^d1`
intertwining the arrows; a representation is indecomposable when it is nonzero and admits no
decomposition `V0 = W0 + W0'`, `V1 = W1 + W1'` (internal direct sums) into two nonzero
subrepresentations.

Claim: for every finite field `K` with `q` elements and all `n, m`, the number `N` of isomorphism
classes of indecomposable representations of dimension vector `(1, m)` satisfies
`N * prod_{i<m} (q^(i+1) - 1) = prod_{i<m} (q^(n-i) - 1)`, i.e. `N` is the Gaussian binomial
coefficient `[n choose m]_q` (it is `0` for `m > n`).
-/

namespace OMA.S_mo_288838

/-- Representations of the `n`-Kronecker quiver of dimension vector `(d0, d1)` over `K`. -/
abbrev KronRep (K : Type) [Field K] (n d0 d1 : ℕ) : Type :=
  Fin n → ((Fin d0 → K) →ₗ[K] (Fin d1 → K))

/-- Isomorphism of representations: automorphisms of both vertex spaces intertwining all arrows. -/
def IsoRel (K : Type) [Field K] {n d0 d1 : ℕ} (A B : KronRep K n d0 d1) : Prop :=
  ∃ (e0 : (Fin d0 → K) ≃ₗ[K] (Fin d0 → K)) (e1 : (Fin d1 → K) ≃ₗ[K] (Fin d1 → K)),
    ∀ i, (e1 : (Fin d1 → K) →ₗ[K] (Fin d1 → K)) ∘ₗ A i
      = B i ∘ₗ (e0 : (Fin d0 → K) →ₗ[K] (Fin d0 → K))

/-- Isomorphism of representations is an equivalence relation. -/
def isoSetoid (K : Type) [Field K] (n d0 d1 : ℕ) : Setoid (KronRep K n d0 d1) where
  r := IsoRel K
  iseqv :=
    { refl := fun _ => ⟨LinearEquiv.refl K _, LinearEquiv.refl K _, fun _ => rfl⟩
      symm := by
        rintro A B ⟨e0, e1, h⟩
        refine ⟨e0.symm, e1.symm, fun i => LinearMap.ext fun x => ?_⟩
        have hx := LinearMap.congr_fun (h i) (e0.symm x)
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
          at hx ⊢
        rw [LinearEquiv.symm_apply_eq]
        exact hx.symm
      trans := by
        rintro A B C ⟨e0, e1, h⟩ ⟨f0, f1, g⟩
        refine ⟨e0.trans f0, e1.trans f1, fun i => LinearMap.ext fun x => ?_⟩
        have hx := LinearMap.congr_fun (h i) x
        have gx := LinearMap.congr_fun (g i) (e0 x)
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply] at hx gx ⊢
        rw [hx, gx] }

/-- Indecomposable representation: nonzero, and any decomposition of both vertex spaces into
complementary subspaces compatible with all arrows has one of its two parts equal to zero. -/
def Indecomposable (K : Type) [Field K] {n d0 d1 : ℕ} (A : KronRep K n d0 d1) : Prop :=
  0 < d0 + d1 ∧
    ∀ (W0 W0' : Submodule K (Fin d0 → K)) (W1 W1' : Submodule K (Fin d1 → K)),
      IsCompl W0 W0' → IsCompl W1 W1' →
      (∀ i, ∀ x ∈ W0, A i x ∈ W1) → (∀ i, ∀ x ∈ W0', A i x ∈ W1') →
      (W0 = ⊥ ∧ W1 = ⊥) ∨ (W0' = ⊥ ∧ W1' = ⊥)

theorem main : ∀ (K : Type) [Field K] [Fintype K] (n m : ℕ),
    Nat.card (Quotient (Setoid.comap
        (Subtype.val : {A : KronRep K n 1 m // Indecomposable K A} → KronRep K n 1 m)
        (isoSetoid K n 1 m)))
      * ∏ i ∈ Finset.range m, (Fintype.card K ^ (i + 1) - 1)
    = ∏ i ∈ Finset.range m, (Fintype.card K ^ (n - i) - 1) := by
  sorry

end OMA.S_mo_288838
