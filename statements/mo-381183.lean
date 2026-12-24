import Mathlib

/-!
# DGLA Structure on Graded Derivations of a CDGA and Non-Descent Along Quotients

Source: https://mathoverflow.net/q/381183 (question body and comments `[1]`/`[0]`
noting that for any commutative differential graded algebra `(A, d)`, the complex
of graded derivations `Der•(A)` is automatically a differential graded Lie algebra
(DGLA) under the graded commutator `[D₁, D₂] = D₁ ∘ D₂ - (-1)^{|D₁||D₂|} D₂ ∘ D₁`
and differential `∂D = [d, D]`, while the Lie bracket does not in general descend
along a quotient `A → A/I` unless derivations preserve `I`).

Statement: Let `k` be a commutative ring.
1. For any `ℤ`-graded algebra `A` (with homogeneous subspaces `G : ℤ → Submodule k A`,
   multiplication adding degrees, and differential `d : A →ₗ[k] A` of degree `+1`
   with `d ∘ d = 0` that is a graded derivation of degree `1`), define a graded
   derivation of degree `p : ℤ` to be a `k`-linear map `D : A →ₗ[k] A` shifting
   degree by `p` and satisfying `D (a * b) = D a * b + (-1)^{p * |a|} a * D b` on
   homogeneous `a` of degree `|a|`. Then:
   - The graded commutator `[D₁, D₂] = D₁ ∘ D₂ - (-1)^{p₁ p₂} D₂ ∘ D₁` of
     derivations of degrees `p₁, p₂` is again a graded derivation of degree
     `p₁ + p₂`.
   - It is graded skew-symmetric: `[D₂, D₁] = -(-1)^{p₁ p₂} [D₁, D₂]`.
   - It satisfies the graded Jacobi identity:
     `[D₁, [D₂, D₃]] = [[D₁, D₂], D₃] + (-1)^{p₁ p₂} [D₂, [D₁, D₃]]`.
   - The differential `∂D := [d, D] = d ∘ D - (-1)^p D ∘ d` maps degree-`p`
     derivations to degree-`(p + 1)` derivations, satisfies `∂ (∂ D) = 0`, and
     satisfies the graded Leibniz rule over the bracket:
     `∂ [D₁, D₂] = [∂ D₁, D₂] + (-1)^{p₁} [D₁, ∂ D₂]`.
   (Together these state that `Der•(A)` is a differential graded Lie algebra.)
2. **Non-descent along a quotient:** On the smooth cdga `A = k[x]` (concentrated
   in degree `0`, `d = 0`), for any nontrivial `k`, consider the quotient map
   `π : k[x] → k[x]/(x) ≅ k`. The standard degree-`0` derivation `∂_x ∈ Der₀(k[x])`
   does NOT preserve `ker π = (x)` and does NOT descend to any map on `k[x]/(x)`.
   Moreover, even restricting to the Lie subalgebra `Der₀(A, I)` of derivations
   preserving `I = (x²)`, the induced bracket on `k[x]/(x²)` is nontrivial:
   `D₁ = x ∂_x` and `D₂ = x² ∂_x` satisfy `D₁ ∈ Der₀(A, I)` and `D₂` vanishes on
   `A/I`, while `[D₁, D₂] = x² ∂_x`; whereas for `A = k[x, y]` and `I = (x)` with
   `D₁ = ∂_x` and `D₂ = x ∂_y`, `D₂` vanishes modulo `I` (`D₂(A) ⊆ I`) yet
   `[D₁, D₂] = ∂_y` does NOT vanish modulo `I` — proving that the Lie bracket
   on `Der₀(k[x, y])` does NOT descend to the quotient module
   `Der₀(k[x, y]) / {D | D(A) ⊆ I}`!

Conventions:
- `signInt n := if Even n then (1 : ℤ) else -1` models `(-1)^n`.
- `IsGradedDer G p D` requires `∀ d a, G d a → G (p + d) (D a)` and
  `∀ d a b, G d a → D (a * b) = D a * b + signInt (p * d) • (a * D b)`.
- `gComm p₁ p₂ D₁ D₂ := D₁.comp D₂ - signInt (p₁ * p₂) • (D₂.comp D₁)`.
- Not formalized: derived DM/Artin stack resolutions in `mo-381183`.

Credit: @yhay81
-/

namespace OMA.S_mo_381183

/-- Sign `(-1)^n ∈ ℤ`. -/
def signInt (n : ℤ) : ℤ :=
  if Even n then 1 else -1

section

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- A `k`-linear graded derivation of degree `p` on a `ℤ`-graded `k`-algebra. -/
def IsGradedDer (G : ℤ → A → Prop) (p : ℤ) (D : A →ₗ[k] A) : Prop :=
  (∀ d : ℤ, ∀ a : A, G d a → G (p + d) (D a)) ∧
  (∀ d : ℤ, ∀ a b : A, G d a → D (a * b) = D a * b + signInt (p * d) • (a * D b))

/-- The graded commutator `[D₁, D₂] = D₁ ∘ D₂ - (-1)^{p₁ p₂} D₂ ∘ D₁`. -/
def gComm (p₁ p₂ : ℤ) (D₁ D₂ : A →ₗ[k] A) : A →ₗ[k] A :=
  D₁.comp D₂ - signInt (p₁ * p₂) • (D₂.comp D₁)

/-- A `ℤ`-graded `k`-algebra equipped with a square-zero degree-`+1` derivation `d`. -/
def IsDGAlg (G : ℤ → A → Prop) (d : A →ₗ[k] A) : Prop :=
  (∀ r : ℤ, ∀ a b : A, G r a → G r b → G r (a + b)) ∧
  (∀ r : ℤ, ∀ c : ℤ, ∀ a : A, G r a → G r (c • a)) ∧
  (∀ r₁ r₂ : ℤ, ∀ a b : A, G r₁ a → G r₂ b → G (r₁ + r₂) (a * b)) ∧
  IsGradedDer G 1 d ∧
  (∀ a : A, d (d a) = 0)

end

theorem main : ∀ (k : Type*) [CommRing k] [Nontrivial k],
    -- (1) Graded derivations of ANY Z-graded dg-algebra form a DGLA
    (∀ (A : Type*) [Ring A] [Algebra k A] (G : ℤ → A → Prop) (d : A →ₗ[k] A),
      IsDGAlg G d →
      (∀ (p₁ p₂ : ℤ) (D₁ D₂ : A →ₗ[k] A),
        IsGradedDer G p₁ D₁ → IsGradedDer G p₂ D₂ →
        IsGradedDer G (p₁ + p₂) (gComm p₁ p₂ D₁ D₂)) ∧
      (∀ (p₁ p₂ : ℤ) (D₁ D₂ : A →ₗ[k] A),
        gComm p₂ p₁ D₂ D₁ = -(signInt (p₁ * p₂) • gComm p₁ p₂ D₁ D₂)) ∧
      (∀ (p₁ p₂ p₃ : ℤ) (D₁ D₂ D₃ : A →ₗ[k] A),
        gComm p₁ (p₂ + p₃) D₁ (gComm p₂ p₃ D₂ D₃) =
          gComm (p₁ + p₂) p₃ (gComm p₁ p₂ D₁ D₂) D₃ +
          signInt (p₁ * p₂) • gComm p₂ (p₁ + p₃) D₂ (gComm p₁ p₃ D₁ D₃)) ∧
      (∀ (p : ℤ) (D : A →ₗ[k] A),
        IsGradedDer G p D → IsGradedDer G (1 + p) (gComm 1 p d D)) ∧
      (∀ (p : ℤ) (D : A →ₗ[k] A),
        gComm 1 (1 + p) d (gComm 1 p d D) = 0) ∧
      (∀ (p₁ p₂ : ℤ) (D₁ D₂ : A →ₗ[k] A),
        gComm 1 (p₁ + p₂) d (gComm p₁ p₂ D₁ D₂) =
          gComm (1 + p₁) p₂ (gComm 1 p₁ d D₁) D₂ +
          signInt p₁ • gComm p₁ (1 + p₂) D₁ (gComm 1 p₂ d D₂))) ∧
    -- (2) Non-descent witness on k[x] / (x): ∂_x does not preserve (x) and does not descend
    (∃ (D : Polynomial k →ₗ[k] Polynomial k),
      IsGradedDer (fun r _ => r = 0) 0 D ∧
      ¬ (∀ f : Polynomial k, Polynomial.X ∣ f → Polynomial.X ∣ D f) ∧
      ¬ ∃ Dbar : k →ₗ[k] k, ∀ f : Polynomial k, Dbar (f.eval 0) = (D f).eval 0) ∧
    -- (3) Bracket non-descent on k[x, y] mod I = (x): D₂ maps into I yet [∂_x, D₂] does not!
    (∃ (D₁ D₂ : MvPolynomial (Fin 2) k →ₗ[k] MvPolynomial (Fin 2) k),
      IsGradedDer (fun r _ => r = 0) 0 D₁ ∧
      IsGradedDer (fun r _ => r = 0) 0 D₂ ∧
      (∀ f : MvPolynomial (Fin 2) k, MvPolynomial.X 0 ∣ D₂ f) ∧
      ¬ (∀ f : MvPolynomial (Fin 2) k, MvPolynomial.X 0 ∣ gComm 0 0 D₁ D₂ f)) := by
  sorry

end OMA.S_mo_381183
