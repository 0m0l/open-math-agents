import Mathlib

/-!
# Degeneration of Rank-2 Extensions, Shatz Stratification, and `dim End(V)` Semicontinuity

Source: https://mathoverflow.net/questions/487379 (question body on rank-2
unstable vector bundles `0 → L₁ → V → L₂ → 0` degenerating to
`0 → L₁' → V' → L₂' → 0` with `L₁' ≅ L₁(D), L₂' ≅ L₂(-D)`; comment `[3]`
showing a split extension `V = L₁ ⊕ L₂` with `dim End(V) = 2` cannot
specialize to a non-split extension `V'` with `dim End(V') = 1`).

This statement formalizes four exact algebraic pillars directly from the
question and comment `[3]`:

1. **Harder-Narasimhan determinant & degree jump identities:**
   if `d₁' = d₁ + k` and `d₂' = d₂ - k` with `k > 0` (`deg D = k`) and `d₁ > d₂`,
   then `d₁' + d₂' = d₁ + d₂` (same determinant degree!), `d₁' > d₂'` (still
   unstable!), and the slope gap strictly widens: `d₁' - d₂' = (d₁ - d₂) + 2 k > d₁ - d₂`.
2. **Exact `End(V)` dimension of a split extension `L₁ ⊕ L₂` (`comment [3]`):**
   for a block endomorphism `[[a, b], [c, d]]` with `a, d ∈ K` and `b ∈ Hom(L₂, L₁) = 0`,
   `c ∈ Hom(L₁, L₂) = 0`, the endomorphism algebra equals the diagonal subalgebra
   `{diag(a, d) | a, d ∈ K}` of exact `K`-dimension **`2`**.
3. **Exact `End(V')` dimension of a non-split extension (`comment [3]`):**
   if `V'` sits in a non-split short exact sequence `0 → L₁' → V' → L₂' → 0`
   with `Hom(L₁', L₂') = 0` and `Hom(L₂', L₁') = 0`, then every endomorphism
   `φ ∈ End(V')` preserves `L₁'`, induces scalars `a ∈ K` on `L₁'` and `d ∈ K`
   on `L₂'`, and `(φ - a · id)` descends to a map `L₂' → V'` whose composition
   to `L₂'` is `(d - a) · id`; if `a ≠ d`, `(d - a)⁻¹ (φ - a · id)` splits the
   sequence — contradiction! Therefore `a = d` and `φ - a · id ∈ Hom(L₂', L₁') = 0`,
   so **`End(V') = K · id` has exact dimension `1 < 2 = dim End(V)`** (proving
   via upper semicontinuity that `V` cannot specialize to `V'`!).
4. **Riemann-Roch existence of a non-split extension for large genus `g` (`comment [3]`):**
   for `deg L₁' = 1 + k` and `deg L₂' = -k` (`k = deg D = 1`),
   `deg(L₁' ⊗ L₂'∨) = 1 + 2 k = 3`, so `χ(L₁' ⊗ L₂'∨) = 3 + 1 - g = 4 - g`,
   forcing `h¹(L₁' ⊗ L₂'∨) ≥ g - 4 ≥ 1` (hence `Ext¹(L₂', L₁') ≠ 0`!) for ALL `g ≥ 5`!

What is not formalized: families of coherent sheaves over curves, upper
semicontinuity of `h⁰`, or the Shatz stratification of `Bun_2`.

Credit: @yhay81
-/

namespace OMA.S_mo_487379

theorem main :
    (∀ d₁ d₂ k : ℤ, d₂ < d₁ → 0 < k →
      (d₁ + k) + (d₂ - k) = d₁ + d₂ ∧
      d₂ - k < d₁ + k ∧
      d₁ - d₂ < (d₁ + k) - (d₂ - k)) ∧
    (∀ (K : Type) [Field K],
      let D : Submodule K (Matrix (Fin 2) (Fin 2) K) :=
        { carrier := {M | M 0 1 = 0 ∧ M 1 0 = 0}
          add_mem' := fun {A B} hA hB ↦ ⟨by simp [hA.1, hB.1], by simp [hA.2, hB.2]⟩
          zero_mem' := ⟨rfl, rfl⟩
          smul_mem' := fun c {A} hA ↦ ⟨by simp [hA.1], by simp [hA.2]⟩ }
      Module.finrank K D = 2) ∧
    (∀ (K V L1 L2 : Type) [Field K] [AddCommGroup V] [Module K V]
        [AddCommGroup L1] [Module K L1] [AddCommGroup L2] [Module K L2]
        (i : L1 →ₗ[K] V) (p : V →ₗ[K] L2),
      Function.Injective i → Function.Surjective p →
      (∀ v : V, p v = 0 ↔ ∃ x : L1, i x = v) →
      (¬ ∃ s : L2 →ₗ[K] V, p.comp s = LinearMap.id) →
      (∀ ψ : L1 →ₗ[K] L2, ψ = 0) →
      (∀ η : L2 →ₗ[K] L1, η = 0) →
      ∀ (φ : V →ₗ[K] V) (a d : K),
        (∀ x : L1, φ (i x) = i (a • x)) →
        (∀ v : V, p (φ v) = d • p v) →
        φ = a • LinearMap.id) ∧
    (∀ g : ℕ, 5 ≤ g →
      let χ : ℤ := (1 + 2 * (1 : ℤ)) + (1 - (g : ℤ))
      χ ≤ -1 ∧ 1 ≤ -χ) := by
  sorry

end OMA.S_mo_487379
