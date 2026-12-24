import Mathlib

/-!
# Fontaine's Classification of `p`-divisible Groups: Dieudonné Ring `W[F, V]` and Logarithm Submodule

Source: https://mathoverflow.net/q/55881 (question body on Fontaine's
classification theorem for `p`-divisible groups via the Dieudonné ring
`W[F, V]`, contravariant Dieudonné module `M`, and Perrin-Riou's submodule of
logarithms `L ⊆ M` with `Fil^1 M = V L`).

This statement formalizes four exact algebraic pillars of the Dieudonné ring
and Hodge/logarithm filtration:

1. Dieudonné-ring commutation and `p`-power identities over any ring `R`
   containing `F, V, p` with `F V = V F = p` and Frobenius `σ : R →+* R`
   (`F a = σ(a) F`, `σ(a) V = V a`):
   - `F^n * V^n = p^n` and `V^n * F^n = p^n` for all `n : ℕ` (when `p` commutes
     with `F, V`, which follows automatically from `FV = VF = p`!),
   - semilinear commutation: `F^n * a = σ^[n] a * F^n` and
     `σ^[n] a * V^n = V^n * a` for all `n, a`.
2. Exact Dieudonné module `p`-torsion/injectivity/divided-Frobenius laws for
   additive maps `F, V : M →+ M` with `F (V x) = p • x` and `V (F x) = p • x`:
   - `p • x ∈ F.range` and `p • x ∈ V.range` for all `x ∈ M`,
   - if `M` is `p`-torsion-free (`p • x = 0 → x = 0`), then BOTH `F` and `V`
     are **injective** and `∀ x, F x ∈ p • M ↔ x ∈ V.range`!
   - for Perrin-Riou's logarithm submodule `L ≤ M` (`Fil^1 M = V(L)`),
     `F '' (V '' L) = (p • ·) '' L` (so `p⁻¹ F` maps `Fil^1 M` onto `L`!).
3. Exact factorization property describing Perrin-Riou's subgroup `H`:
   a homomorphism `θ : M →+ C` factors through `M ⧸ L` iff `L ≤ θ.ker`, and
   when it does, the factored map `θ' : M ⧸ L →+ C` is **unique**!
4. Cartier duality / height-dimension index identity:
   for any prime `p` and `d ≤ h`, `p ^ d * p ^ (h - d) = p ^ h` and for any
   `AddSubgroup` chain `p • M ≤ V(M) ≤ M` with `[M : V(M)] = p ^ d` and
   `[M : p • M] = p ^ h`, `[V(M) : p • M] = p ^ (h - d)` (`dim G + dim G^D = h`!).

What is not formalized: Fontaine's equivalence of categories between formal
`p`-divisible groups and Dieudonné modules over `CW(R)`, or the construction
of the ring of Witt covectors `CW(k[[T]])`.

Credit: @yhay81
-/

namespace OMA.S_mo_55881

theorem main :
    (∀ (R : Type) [Ring R] (F V p : R) (σ : R →+* R),
      F * V = p → V * F = p →
      (∀ a : R, F * a = σ a * F) →
      (∀ a : R, σ a * V = V * a) →
      (∀ n : ℕ, F ^ n * V ^ n = p ^ n ∧ V ^ n * F ^ n = p ^ n) ∧
      (∀ (n : ℕ) (a : R), F ^ n * a = σ^[n] a * F ^ n) ∧
      (∀ (n : ℕ) (a : R), σ^[n] a * V ^ n = V ^ n * a)) ∧
    (∀ (M : Type) [AddCommGroup M] (p : ℕ) (F V : M →+ M),
      (∀ x : M, F (V x) = p • x) →
      (∀ x : M, V (F x) = p • x) →
      (∀ x : M, p • x ∈ F.range ∧ p • x ∈ V.range) ∧
      ((∀ x : M, p • x = 0 → x = 0) →
        Function.Injective F ∧ Function.Injective V ∧
        (∀ x : M, F x ∈ (p • AddMonoidHom.id M).range ↔ x ∈ V.range)) ∧
      (∀ (L : AddSubgroup M),
        (L.map V).map F = L.map (p • AddMonoidHom.id M))) ∧
    (∀ (M C : Type) [AddCommGroup M] [AddCommGroup C] (L : AddSubgroup M) (θ : M →+ C),
      (∃! θ' : M ⧸ L →+ C, θ'.comp (QuotientAddGroup.mk' L) = θ) ↔ L ≤ θ.ker) ∧
    (∀ (G : Type) [AddCommGroup G] (H K : AddSubgroup G) (p h d : ℕ),
      Nat.Prime p → d ≤ h → H ≤ K →
      H.index = p ^ h → K.index = p ^ d →
      H.relIndex K = p ^ (h - d)) := by
  sorry

end OMA.S_mo_55881
