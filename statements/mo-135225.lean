import Mathlib

/-!
# Unramified Local Components of Hecke Characters and Factorization Through Valuation

Source: https://mathoverflow.net/questions/135225 (question body on Hecke
characters `ψ_{E/L}` attached to a CM elliptic curve; answer recalling the
finite-place unit group inside the idèle group `𝔸_L^*` and defining
`ψ_{E/L}` to be unramified at a finite place `v` iff `ψ_{E/L}(R_v^*) = 1`).

This statement formalizes four exact algebraic pillars directly from the
answer and question:

1. **Valuation-factorization criterion for unramified local characters:**
   for any discrete valuation `v : Kˣ →* Multiplicative ℤ` (equivalently
   `v : Kˣ →+ ℤ` as a group homomorphism `Kˣ →* Multiplicative ℤ`) with unit
   kernel `Oˣ = v.ker` and surjective `v`, a local character `χ : Kˣ →* T` is
   unramified (`∀ u ∈ v.ker, χ u = 1`) **iff** it factors uniquely through the
   valuation map `v` (`∃! f : Multiplicative ℤ →* T, ∀ x, χ x = f (v x)`) — and
   hence is uniquely determined by its single value `χ(π)` on any uniformizer `π`
   with `v π = Multiplicative.ofAdd 1`!
2. **Restricted direct product (idèle-like subgroup) closure:**
   given a family of groups `G : ι → Type` and subgroups `U i ≤ G i` (modeling
   `R_v^* ≤ L_v^*`), the restricted direct product
   `{x : ∀ i, G i | {i | x i ∉ U i}.Finite}` is a **subgroup** of `∀ i, G i`
   (closed under `1`, `*`, `⁻¹`).
3. **Product of unramified local characters on the restricted product:**
   if `χ i : G i →* T` is trivial on `U i` (`∀ i, ∀ u ∈ U i, χ i u = 1`), then
   for every idèle `x` in the restricted direct product, the support
   `{i | χ i (x i) ≠ 1}` is **finite**, so `∏ᶠ i, χ i (x i)` is well-defined
   and defines a group homomorphism into any commutative group `T`!
4. **Unramifiedness preserved by products and inverses:**
   the set of characters `χ : G →* T` trivial on `U ≤ G` is closed under `1`,
   pointwise multiplication, and pointwise inversion.

What is not formalized: idelic topology, class field theory, or Silverman's
Theorem II.9.2 associating a Hecke character to a CM elliptic curve.

Credit: @yhay81
-/

namespace OMA.S_mo_135225

theorem main :
    (∀ (K T : Type) [CommGroup K] [CommGroup T] (v : K →* Multiplicative ℤ)
        (χ : K →* T) (π : K),
      v π = Multiplicative.ofAdd 1 →
      ((∀ u ∈ v.ker, χ u = 1) ↔
        ∃! f : Multiplicative ℤ →* T, ∀ x : K, χ x = f (v x))) ∧
    (∀ (ι : Type) (G : ι → Type) [∀ i, Group (G i)] (U : ∀ i, Subgroup (G i)),
      let I : Set (∀ i, G i) := {x | {i | x i ∉ U i}.Finite}
      (1 : ∀ i, G i) ∈ I ∧
      (∀ x ∈ I, ∀ y ∈ I, x * y ∈ I) ∧
      (∀ x ∈ I, x⁻¹ ∈ I)) ∧
    (∀ (ι T : Type) (G : ι → Type) [∀ i, Group (G i)] [CommGroup T]
        (U : ∀ i, Subgroup (G i)) (χ : ∀ i, G i →* T),
      (∀ i, ∀ u ∈ U i, χ i u = 1) →
      ∀ x : ∀ i, G i, {i | x i ∉ U i}.Finite →
        (Function.mulSupport (fun i ↦ χ i (x i))).Finite) ∧
    (∀ (G T : Type) [Group G] [CommGroup T] (U : Subgroup G),
      let S : Set (G →* T) := {χ | ∀ u ∈ U, χ u = 1}
      (1 : G →* T) ∈ S ∧
      (∀ χ₁ ∈ S, ∀ χ₂ ∈ S, χ₁ * χ₂ ∈ S) ∧
      (∀ χ ∈ S, χ⁻¹ ∈ S)) := by
  sorry

end OMA.S_mo_135225
