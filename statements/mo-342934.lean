import Mathlib

/-!
# Isogeny Equivalence Relation and Torsion Bounds for Abelian Varieties

Source: https://mathoverflow.net/questions/342934 (question body on simple
abelian varieties appearing as isogeny components of Jacobians of étale covers
`Y → X` of a curve `X` of genus `≥ 2`).

This statement formalizes four exact algebraic pillars of isogenies between
abelian groups modeling abelian varieties (`d`-isogeny: dual map with
`ψ ∘ φ = d • id` and `φ ∘ ψ = d • id`):

1. **Isogeny is an equivalence relation (`Refl, Symm, Trans`):**
   reflexive (`d = 1`), symmetric (`d`), and transitive (`d₁ * d₂`).
2. **Kernel of a `d`-isogeny lies in the `d`-torsion subgroup `A[d]`:**
   `φ x = 0 → d • x = 0`.
3. **Isogeny preserves exact `n`-torsion-freeness for `gcd(n, d) = 1`.**
4. **Riemann-Hurwitz genus of an étale cover `Y → X` of degree `d`:**
   `g(Y) = d * (g - 1) + 1 ≥ g`, `g(Y) - g = (d - 1) * (g - 1)`, and `g < g(Y)` for `d ≥ 2`.

What is not formalized: étale fundamental groups, moduli spaces `ℳ_g`, or the
Bogomolov-Tschinkel conjecture for hyperelliptic covers.

Credit: @yhay81
-/

namespace OMA.S_mo_342934

/-- Algebraic `d`-isogeny between abelian groups: dual map with `ψ∘φ = d•id`, `φ∘ψ = d•id`. -/
def IsDegIsog {A B : Type} [AddCommGroup A] [AddCommGroup B] (d : ℕ) : Prop :=
  1 ≤ d ∧ ∃ (φ : A →+ B) (ψ : B →+ A),
    (∀ a : A, ψ (φ a) = d • a) ∧ (∀ b : B, φ (ψ b) = d • b)

theorem main :
    ((∀ (A : Type) [AddCommGroup A], IsDegIsog (A := A) (B := A) 1) ∧
     (∀ (A B : Type) [AddCommGroup A] [AddCommGroup B] (d : ℕ),
       IsDegIsog (A := A) (B := B) d → IsDegIsog (A := B) (B := A) d) ∧
     (∀ (A B C : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (d₁ d₂ : ℕ),
       IsDegIsog (A := A) (B := B) d₁ → IsDegIsog (A := B) (B := C) d₂ →
       IsDegIsog (A := A) (B := C) (d₁ * d₂))) ∧
    (∀ (A B : Type) [AddCommGroup A] [AddCommGroup B] (d : ℕ)
        (φ : A →+ B) (ψ : B →+ A),
      (∀ a : A, ψ (φ a) = d • a) →
      ∀ x : A, φ x = 0 → d • x = 0) ∧
    (∀ (A B : Type) [AddCommGroup A] [AddCommGroup B] (d n : ℕ),
      Nat.Coprime n d → IsDegIsog (A := A) (B := B) d →
      ((∀ a : A, n • a = 0 → a = 0) ↔ (∀ b : B, n • b = 0 → b = 0))) ∧
    (∀ g d : ℕ, 2 ≤ g → 1 ≤ d →
      let gY : ℕ := d * (g - 1) + 1
      g ≤ gY ∧ gY - g = (d - 1) * (g - 1) ∧ (2 ≤ d → g < gY)) := by
  sorry

end OMA.S_mo_342934
