import Mathlib

/-!
# Reductivity of the Automorphism Group of K-Polystable Fano Varieties: Iwahori and Local-Ring Matrix Lemmas

Source: https://arxiv.org/abs/1906.03122
(Jarod Alper, Harold Blum, Daniel Halpern-Leistner, and Chenyang Xu, "Reductivity of the
automorphism group of K-polystable Fano varieties": Proposition `l-iwahori` and Lemma
`l-artin-approx`.)

Conventions mapped to Mathlib:
- Proposition `l-iwahori` is formalized for an arbitrary group `G` with Levi decomposition
  `Gu, Gs ≤ G` (`Gu.Normal`, `Gu ⊓ Gs = ⊥`) and integral subgroup `Gr ≤ G` satisfying the
  semidirect-product splitting `Gr = GuR * GsR = GsR * GuR`, plus `ΛG ⊆ Gr * ΛGs * Gr` and
  the Iwahori decomposition `Gs = GsR * ΛGs * GsR`. The deduction `K^n = R^n → n = 0` is proved
  for any proper subring `R < K`, and an explicit non-reductive Borel counterexample in
  `GL₂(ℚ)` over `ℤ` is included.
- Lemma `l-artin-approx` is formalized for `GL (Fin m) K` over any commutative local ring `R`
  with an injective homomorphism `ι : R →+* K` and non-unit `π : R`: if `π^N g⁻¹ ∈ M_m(R)` and
  `g - g₀ ∈ π^(N+1) M_m(R)`, then `g * g₀⁻¹` lies in the image of `GL (Fin m) R` (using
  `IsLocalRing.residue` to show `det(1 - π D B)` is a unit, avoiding the need for `π`-adic
  completeness or infinite series).

Not stated:
- Algebraic stacks, S-completeness, `Θ`-reductivity, good moduli spaces, K-semistability,
  Artin approximation itself (the existence of `g₀` with `g - g₀ ∈ π^(N+1) M_m(R)` is an explicit
  hypothesis), and the isomorphism of a connected unipotent group with `𝔸^n` (modeled via a
  bijection `(Fin n → K) ≃ Gu` matching `R`-points).

Credit: @yhay81
-/

namespace OMA.S_arxiv_1906_03122

open Matrix

def setMul {G : Type} [Group G] (A B : Set G) : Set G :=
  {x | ∃ a ∈ A, ∃ b ∈ B, x = a * b}

def MainClaim : Prop :=
  (∀ (G : Type) [Group G] (Gu Gs Gr : Subgroup G) (ΛG ΛGs : Set G),
    Gu.Normal →
    Gu ⊓ Gs = ⊥ →
    (∀ x ∈ Gr, ∃ u ∈ (Gu ⊓ Gr : Subgroup G), ∃ s ∈ (Gs ⊓ Gr : Subgroup G), x = u * s) →
    (∀ x ∈ Gr, ∃ s ∈ (Gs ⊓ Gr : Subgroup G), ∃ u ∈ (Gu ⊓ Gr : Subgroup G), x = s * u) →
    ΛG ⊆ setMul (setMul (Gr : Set G) ΛGs) (Gr : Set G) →
    (Gs : Set G) = setMul (setMul ((Gs ⊓ Gr : Subgroup G) : Set G) ΛGs)
      ((Gs ⊓ Gr : Subgroup G) : Set G) →
    setMul (setMul (Gr : Set G) ΛG) (Gr : Set G) ⊆
      setMul (setMul ((Gu ⊓ Gr : Subgroup G) : Set G) (Gs : Set G))
        ((Gu ⊓ Gr : Subgroup G) : Set G) ∧
    (setMul (setMul (Gr : Set G) ΛG) (Gr : Set G) = Set.univ → Gu ≤ Gr)) ∧
  (∀ (K : Type) [CommRing K] (R : Subring K) (n : ℕ),
    (∃ x : K, x ∉ R) →
    (∀ f : Fin n → K, ∀ i : Fin n, f i ∈ R) → n = 0) ∧
  (let borel : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1/2; 0, 1]
   ∀ (a b : ℤ) (d₁ d₂ : ℚ),
     !![1, (a : ℚ); 0, 1] * !![d₁, 0; 0, d₂] * !![1, (b : ℚ); 0, 1] ≠ borel) ∧
  (∀ (G : Type) [Group G] (Gu Gs Gr : Subgroup G) (ΛG ΛGs : Set G)
    (K : Type) [CommRing K] (R : Subring K) (n : ℕ) (e : (Fin n → K) ≃ Gu),
    Gu.Normal →
    Gu ⊓ Gs = ⊥ →
    (∀ x ∈ Gr, ∃ u ∈ (Gu ⊓ Gr : Subgroup G), ∃ s ∈ (Gs ⊓ Gr : Subgroup G), x = u * s) →
    (∀ x ∈ Gr, ∃ s ∈ (Gs ⊓ Gr : Subgroup G), ∃ u ∈ (Gu ⊓ Gr : Subgroup G), x = s * u) →
    ΛG ⊆ setMul (setMul (Gr : Set G) ΛGs) (Gr : Set G) →
    (Gs : Set G) = setMul (setMul ((Gs ⊓ Gr : Subgroup G) : Set G) ΛGs)
      ((Gs ⊓ Gr : Subgroup G) : Set G) →
    setMul (setMul (Gr : Set G) ΛG) (Gr : Set G) = Set.univ →
    (∃ x : K, x ∉ R) →
    (∀ v : Fin n → K, (e v : G) ∈ Gr ↔ ∀ i : Fin n, v i ∈ R) →
    n = 0) ∧
  (∀ (R K : Type) [CommRing R] [IsLocalRing R] [CommRing K] (ι : R →+* K)
    (m N : ℕ) (π : R) (g g₀ : GL (Fin m) K) (B D : Matrix (Fin m) (Fin m) R),
    Function.Injective ι →
    ¬ IsUnit π →
    B.map ι = (ι π) ^ N • (g⁻¹ : GL (Fin m) K).val →
    (ι π) ^ (N + 1) • D.map ι = g.val - g₀.val →
    ∃ w : GL (Fin m) R, w.val.map ι = (g * g₀⁻¹ : GL (Fin m) K).val)

theorem main : MainClaim := by sorry

end OMA.S_arxiv_1906_03122
