import Mathlib

/-!
# Distribution of binary quadratic forms in the principal genus

Source: https://mathoverflow.net/questions/313834

Consider integral binary quadratic forms `ρ(a, b, c)(x, y) = a x² + b x y + c y²` with
discriminant `d = b² - 4 a c`. A form is in the principal genus of discriminant `d` if it is
`GL₂(ℝ)`-equivalent to the principal form of discriminant `d` and `GL₂(ℤ_p)`-equivalent to the
principal form of discriminant `d` for every prime `p`.

The question asks for the asymptotic size of
* `S(X) = {(a, b, c) ∈ ℤ³ : ρ(a, b, c) is in the principal genus, max{|a|, |b|, |c|} ≤ X}`,
* `S_a(X) = {(b, c) ∈ ℤ² : ρ(a, b, c) is in the principal genus, max{|b|, |c|} ≤ X}`.

Formalization notes:
* For any `(a, b, c) ∈ ℤ³`, the discriminant `d = b² - 4ac` satisfies `d ≡ 0` or `1 (mod 4)`.
  The principal form of discriminant `d` is `(1, 0, -d/4)` when `d ≡ 0 (mod 4)` and
  `(1, 1, (1 - d)/4)` when `d ≡ 1 (mod 4)`.
* Equivalence over a commutative ring `R` is stated via an invertible `2 × 2` matrix
  `g ∈ GL(2, R)` transforming the quadratic form `a₁ x² + b₁ xy + c₁ y²` into
  `a₂ x² + b₂ xy + c₂ y²` identically on `R × R`.
* We state the existence of leading polynomial-logarithmic asymptotics `c X^α (log X)^β` (`c > 0`)
  for both `|S(X)|` and `|S_a(X)|` (for every `a : ℤ`).
-/

namespace OMA.S_mo_313834

open Filter
open scoped Topology

noncomputable section

/-- Evaluation of the binary quadratic form `a x² + b x y + c y²` over a commutative ring `R`. -/
def formEval {R : Type*} [CommRing R] (a b c : ℤ) (x y : R) : R :=
  (a : R) * x ^ 2 + (b : R) * x * y + (c : R) * y ^ 2

/-- Two integral binary quadratic forms are `GL₂(R)`-equivalent over `R`. -/
def FormEquiv (R : Type*) [CommRing R] (f₁ f₂ : ℤ × ℤ × ℤ) : Prop :=
  ∃ g : Matrix.GeneralLinearGroup (Fin 2) R,
    ∀ x y : R,
      formEval f₁.1 f₁.2.1 f₁.2.2
        ((g : Matrix (Fin 2) (Fin 2) R) 0 0 * x + (g : Matrix (Fin 2) (Fin 2) R) 0 1 * y)
        ((g : Matrix (Fin 2) (Fin 2) R) 1 0 * x + (g : Matrix (Fin 2) (Fin 2) R) 1 1 * y) =
      formEval f₂.1 f₂.2.1 f₂.2.2 x y

/-- Discriminant `b² - 4 a c` of an integral binary quadratic form `(a, b, c)`. -/
def formDisc (f : ℤ × ℤ × ℤ) : ℤ :=
  f.2.1 ^ 2 - 4 * f.1 * f.2.2

/-- The principal integral binary quadratic form of discriminant `d` (`d ≡ 0, 1 mod 4`). -/
def principalForm (d : ℤ) : ℤ × ℤ × ℤ :=
  if d % 4 = 0 then (1, 0, -(d / 4)) else (1, 1, (1 - d) / 4)

/-- A form belongs to the principal genus of its discriminant `d` if it is equivalent to the
principal form of discriminant `d` over `ℝ` and over `ℤ_p` for every prime `p`. -/
def InPrincipalGenus (f : ℤ × ℤ × ℤ) : Prop :=
  let pf := principalForm (formDisc f)
  FormEquiv ℝ f pf ∧
    ∀ (p : ℕ), ∀ [Fact p.Prime], FormEquiv ℤ_[p] f pf

/-- The finite box `S(X) = {(a, b, c) ∈ ℤ³ : |a|, |b|, |c| ≤ X, (a, b, c) in principal genus}`. -/
noncomputable def principalGenusBox (X : ℕ) : Finset (ℤ × ℤ × ℤ) := by
  classical
  exact ((Finset.Icc (-(X : ℤ)) X) ×ˢ (Finset.Icc (-(X : ℤ)) X) ×ˢ
    (Finset.Icc (-(X : ℤ)) X)).filter InPrincipalGenus

/-- The slice `S_a(X) = {(b, c) ∈ ℤ² : |b|, |c| ≤ X, (a, b, c) in principal genus}`. -/
noncomputable def principalGenusSlice (a : ℤ) (X : ℕ) : Finset (ℤ × ℤ) := by
  classical
  exact ((Finset.Icc (-(X : ℤ)) X) ×ˢ (Finset.Icc (-(X : ℤ)) X)).filter
    (fun bc => InPrincipalGenus (a, bc.1, bc.2))

theorem main :
    (∃ c α β : ℝ, 0 < c ∧
      Tendsto
        (fun X : ℕ =>
          ((principalGenusBox X).card : ℝ) / ((X : ℝ) ^ α * (Real.log (X : ℝ)) ^ β))
        atTop (𝓝 c)) ∧
    ∀ a : ℤ,
      ∃ c α β : ℝ, 0 < c ∧
        Tendsto
          (fun X : ℕ =>
            ((principalGenusSlice a X).card : ℝ) / ((X : ℝ) ^ α * (Real.log (X : ℝ)) ^ β))
          atTop (𝓝 c) := by
  sorry

end

end OMA.S_mo_313834
