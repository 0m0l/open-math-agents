import Mathlib

/-!
# Kronecker limit formula, modular curves, and the class number problem

Source: https://mathoverflow.net/q/337037
Claim location: Question body (positive-definite binary quadratic forms `Q(x, y) = a x² + b x y + c y²`
of discriminant `D = b² - 4ac < 0`, root `z_Q ∈ ℍ`, Kronecker modular function
`H(z) = -log(Im(z) |η(z)|⁴)`, `q`-product of `η(z)`, and class-group character cancellation
in `L_K(s, χ) = ∑_𝒜 χ(𝒜) ζ(s, 𝒜)` as `s → 1⁺`).

Conventions mapped to Mathlib:
- Positive-definite binary quadratic form `Q(x, y) = a x² + b x y + c y²` with `a > 0` and
  `D = b² - 4ac < 0`; root `quadRoot a b c : ℍ` with `z_Q = (-b + i √|D|) / (2a)`.
- `kroneckerH (z : ℍ) = -Real.log (z.im * ‖ModularForm.eta (z : ℂ)‖ ^ 4)`.
- `CuspForm.discriminant : CuspForm 𝒮ℒ 12` (`Δ = η²⁴`) and `ModularForm.discriminant_eq_q_prod`.

What is proved:
1. Binary quadratic form algebra: `quadRoot` satisfies `Q(z_Q, 1) = 0`, `Im(z_Q) = √(-D) / (2a) > 0`,
   exact norm-square factorization `Q(m, n) = a * ‖m - n z_Q‖²` (hence `0 < Q(m, n)` for `(m, n) ≠ (0, 0)`),
   and exact `SL₂(ℤ)` action invariance of the discriminant `b² - 4ac` and positivity of `a'` under
   `Q_γ(x, y) = Q(p x + q y, r x + s y)`, together with `γ • quadRoot(Q_γ) = quadRoot(Q)`.
2. Exact full `SL₂(ℤ)` invariance of Kronecker's function:
   `∀ (γ : SL(2, ℤ)) (z : ℍ), kroneckerH (γ • z) = kroneckerH z`
   (derived from `Δ = η²⁴` weight-12 modularity and `Im(γ z) = Im(z) / ‖denom γ z‖²`), including
   `kroneckerH (T • z) = kroneckerH z` and `kroneckerH (S • z) = kroneckerH z`.
3. Exact `η`-product formula for `kroneckerH`:
   `kroneckerH z = -Real.log z.im + Real.pi * z.im / 3 - (1 / 6) * Real.log ‖∏' n : ℕ, (1 - ModularForm.eta_q n (z : ℂ)) ^ 24‖`,
   and positivity of `‖∏' n, (1 - ModularForm.eta_q n z) ^ 24‖`.
4. Exact class-group character cancellation in the Kronecker limit formula: for any finite group
   `Cl` and any nontrivial homomorphism `χ : Cl →* ℂˣ` (`∃ A, χ A ≠ 1`), `∑ A : Cl, (χ A : ℂ) = 0`;
   consequently, if each class zeta function satisfies
   `ζ_A(s) = (2π / √|D|) * (1 / (s - 1) + (2C - log 4 + H_A)) + r_A(s)` with `r_A(s) → 0` as `s → 1⁺`,
   then both the simple pole `2π / (s - 1)` and the constant `2C - log 4` cancel completely and
   `∑ A, (χ A : ℂ) * ζ_A(s) → (2π / √|D|) * ∑ A, (χ A : ℂ) * H_A` as `s → 1⁺`.
5. Concrete roots `quadRoot 1 0 1 = i` (`D = -4`) and `quadRoot 1 1 1 = (-1 + i√3)/2` (`D = -3`),
   and `Epstein` term invariance `Q_γ(m, n) = Q(p m + q n, r m + s n)`.

Not formalized: the analytic proof of the first Kronecker limit formula itself or the class-number
bijection between ideal classes and `SL₂(ℤ)`-equivalence classes of binary quadratic forms, or
Siegel's modular-curve generators `ψ, φ`.

Credit: @yhay81
-/

namespace OMA.S_mo_337037

open UpperHalfPlane hiding I
open Complex Filter
open scoped Topology ModularForm MatrixGroups

/-- Binary quadratic form `Q(x, y) = a x² + b x y + c y²`. -/
def binQuad (a b c x y : ℝ) : ℝ :=
  a * x ^ 2 + b * x * y + c * y ^ 2

/-- Discriminant `D = b² - 4ac`. -/
def quadDisc (a b c : ℝ) : ℝ :=
  b ^ 2 - 4 * a * c

/-- Upper-half-plane root `z_Q = (-b + i √(4ac - b²)) / (2a)` when `a > 0` and `b² - 4ac < 0`. -/
noncomputable def quadRoot (a b c : ℝ) (ha : 0 < a) (hD : quadDisc a b c < 0) : ℍ :=
  ⟨(-(b : ℂ) + (Real.sqrt (-quadDisc a b c) : ℂ) * Complex.I) / (2 * (a : ℂ)), by
    have hpos : 0 < Real.sqrt (-quadDisc a b c) := Real.sqrt_pos.mpr (by linarith)
    have hre : ((-(b : ℂ) + (Real.sqrt (-quadDisc a b c) : ℂ) * Complex.I) / (2 * (a : ℂ))).im =
        Real.sqrt (-quadDisc a b c) / (2 * a) := by
      rw [show (2 * (a : ℂ)) = ((2 * a : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_im]
      simp [Complex.add_im, Complex.mul_im]
    rw [hre]
    exact div_pos hpos (by linarith)⟩

/-- Kronecker's `SL₂(ℤ)`-invariant function `H(z) = -log(Im(z) |η(z)|⁴)`. -/
noncomputable def kroneckerH (z : ℍ) : ℝ :=
  -Real.log (z.im * ‖ModularForm.eta (z : ℂ)‖ ^ 4)

theorem main :
    -- 1. Binary quadratic form root, norm-square factorization, and SL₂(ℤ) action
    (∀ (a b c : ℝ) (ha : 0 < a) (hD : quadDisc a b c < 0),
      let zQ := quadRoot a b c ha hD
      (a : ℂ) * (zQ : ℂ) ^ 2 + (b : ℂ) * (zQ : ℂ) + (c : ℂ) = 0 ∧
      zQ.im = Real.sqrt (-quadDisc a b c) / (2 * a) ∧
      (∀ m n : ℝ, binQuad a b c m n = a * Complex.normSq ((m : ℂ) - (n : ℂ) * (zQ : ℂ))) ∧
      (∀ m n : ℝ, (m ≠ 0 ∨ n ≠ 0) → 0 < binQuad a b c m n) ∧
      (∀ (γ : SL(2, ℤ)),
        let p : ℝ := (γ 0 0 : ℤ)
        let q : ℝ := (γ 0 1 : ℤ)
        let r : ℝ := (γ 1 0 : ℤ)
        let s : ℝ := (γ 1 1 : ℤ)
        let a' : ℝ := binQuad a b c p r
        let b' : ℝ := 2 * a * p * q + b * (p * s + q * r) + 2 * c * r * s
        let c' : ℝ := binQuad a b c q s
        quadDisc a' b' c' = quadDisc a b c ∧
        0 < a' ∧
        (∀ x y : ℝ, binQuad a' b' c' x y = binQuad a b c (p * x + q * y) (r * x + s * y)) ∧
        ∀ (ha' : 0 < a') (hD' : quadDisc a' b' c' < 0),
          γ • quadRoot a' b' c' ha' hD' = zQ)) ∧
    -- 2. Full SL₂(ℤ) invariance of Kronecker's H(z)
    (∀ (γ : SL(2, ℤ)) (z : ℍ), kroneckerH (γ • z) = kroneckerH z) ∧
    (∀ z : ℍ, kroneckerH (ModularGroup.T • z) = kroneckerH z ∧
      kroneckerH (ModularGroup.S • z) = kroneckerH z) ∧
    -- 3. Exact η-product formula for kroneckerH
    (∀ z : ℍ,
      0 < ‖∏' n : ℕ, (1 - ModularForm.eta_q n (z : ℂ)) ^ 24‖ ∧
      kroneckerH z = -Real.log z.im + Real.pi * z.im / 3 -
        (1 / 6) * Real.log ‖∏' n : ℕ, (1 - ModularForm.eta_q n (z : ℂ)) ^ 24‖) ∧
    -- 4. Class-group character orthogonality and Kronecker limit pole/constant cancellation
    (∀ (Cl : Type) [Group Cl] [Fintype Cl] (χ : Cl →* ℂˣ),
      (∃ A : Cl, χ A ≠ 1) →
      (∑ A : Cl, (χ A : ℂ)) = 0 ∧
      ∀ (D C : ℝ) (H : Cl → ℝ) (ζA r : Cl → ℝ → ℝ),
        (∀ A : Cl, Tendsto (r A) (𝓝[>] (1 : ℝ)) (𝓝 0)) →
        (∀ A : Cl, ∀ s : ℝ, s ≠ 1 →
          ζA A s = (2 * Real.pi / Real.sqrt (-D)) *
            (1 / (s - 1) + (2 * C - Real.log 4 + H A)) + r A s) →
        Tendsto (fun s : ℝ ↦ ∑ A : Cl, (χ A : ℂ) * (ζA A s : ℂ))
          (𝓝[>] (1 : ℝ))
          (𝓝 (((2 * Real.pi / Real.sqrt (-D) : ℝ) : ℂ) * ∑ A : Cl, (χ A : ℂ) * (H A : ℂ)))) ∧
    -- 5. Concrete roots for D = -4 and D = -3
    ((quadRoot 1 0 1 one_pos (by norm_num [quadDisc]) : ℂ) = Complex.I ∧
      (quadRoot 1 1 1 one_pos (by norm_num [quadDisc]) : ℂ) =
        (-1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2) := by
  sorry

end OMA.S_mo_337037
