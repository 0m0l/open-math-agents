import Mathlib

/-!
# Yang-Mills Instantons: Self-Dual / Anti-Self-Dual Decomposition and BPS Bound

Source: https://mathoverflow.net/q/303503 (question body).

The question states the Yang-Mills action `S_YM[A] = ∫_M Tr_g(F ∧ ⋆F)` with equations of motion
`dF = 0, d⋆F = 0` (in the abelian/pointwise form), notes that self-dual and anti-self-dual
2-forms `⋆F_± = ±F_±` solve the equations of motion and are orthogonal under
`(f₁, f₂) = ∫ f₁ ∧ ⋆f₂`, giving `S_YM[A] = ‖F⁺‖² + ‖F⁻‖²`, and recalls the second Chern
class `C₂(A) = (1 / 8π²) ∫ Tr_g(F ∧ F)`.

This statement formalizes the exact 4-dimensional Euclidean algebraic and flat-space differential
facts for `Mat_N(ℝ)`-valued 2-forms (represented in the oriented orthonormal basis
`dx⁰∧dx¹, dx⁰∧dx², dx⁰∧dx³, dx²∧dx³, dx³∧dx¹, dx¹∧dx²`, where the Hodge star swaps
`i ↔ i + 3` mod 6 and `⟨A, B⟩ = Tr(A Bᵀ)`, which equals `-Tr(A B)` on `so(N)`):
1. `⋆` is a self-adjoint involution (`⋆² = id`, `⟨⋆F, G⟩ = ⟨F, ⋆G⟩`), giving the unique
   decomposition `F = F⁺ + F⁻` into self-dual (`⋆F⁺ = F⁺`) and anti-self-dual (`⋆F⁻ = -F⁻`) parts.
2. Orthogonality `⟨F⁺, F⁻⟩ = 0`, inner-product splitting `⟨F, G⟩ = ⟨F⁺, G⁺⟩ + ⟨F⁻, G⁻⟩`,
   Yang-Mills action splitting `S_YM(F) = S_YM(F⁺) + S_YM(F⁻)`, and wedge-square (Chern) density
   splitting `C(F) := ⟨F, ⋆F⟩ = S_YM(F⁺) - S_YM(F⁻)`.
3. BPS (Bogomolny) inequality `|C(F)| ≤ S_YM(F)` with exact equality characterizations:
   `S_YM(F) = C(F) ↔ ⋆F = F` and `S_YM(F) = -C(F) ↔ ⋆F = -F`. In particular, for any sum
   `F = F₁ + F₂` of a nonzero self-dual 2-form and a nonzero anti-self-dual 2-form, the actions
   add (`S_YM(F₁ + F₂) = S_YM(F₁) + S_YM(F₂)`), the Chern densities subtract, and the BPS bound
   is strict (`|C(F₁ + F₂)| < S_YM(F₁ + F₂)`).
4. Integrated BPS bound over any finite weighted collection (e.g. a partition/quadrature on a
   4-manifold) with `|8π² C₂| ≤ S_YM`, where `C₂ = (1 / 8π²) ∑ w_k C(F_k)`, and equality iff every
   positively weighted term is purely self-dual (resp. purely anti-self-dual).
5. On `ℝ⁴`, for the exterior derivative `d` from 2-forms to 3-forms, any closed self-dual or
   anti-self-dual 2-form satisfies `d(⋆F) = 0`; moreover, there exists a non-constant smooth
   self-dual 2-form `F` on `ℝ⁴` with `dF = 0`, `d(⋆F) = 0`, and `S_YM(F(x)) = C(F(x)) = 2 e^{2 x₁} > 0`.

Non-abelian covariant exterior derivatives `D_A` on curved principal `G`-bundles, global
de Rham cohomology, and integrality of `C₂` are not formalized here.
Credit: @yhay81.
-/

namespace OMA.S_mo_303503

abbrev Form2 (N : ℕ) := Fin 6 → Matrix (Fin N) (Fin N) ℝ

def hodgeDualIdx : Fin 6 → Fin 6
  | ⟨0, _⟩ => ⟨3, by decide⟩
  | ⟨1, _⟩ => ⟨4, by decide⟩
  | ⟨2, _⟩ => ⟨5, by decide⟩
  | ⟨3, _⟩ => ⟨0, by decide⟩
  | ⟨4, _⟩ => ⟨1, by decide⟩
  | ⟨5, _⟩ => ⟨2, by decide⟩

def hodgeStar {N : ℕ} (F : Form2 N) : Form2 N :=
  fun i => F (hodgeDualIdx i)

noncomputable def selfDualPart {N : ℕ} (F : Form2 N) : Form2 N :=
  fun i => (1 / 2 : ℝ) • (F i + hodgeStar F i)

noncomputable def antiSelfDualPart {N : ℕ} (F : Form2 N) : Form2 N :=
  fun i => (1 / 2 : ℝ) • (F i - hodgeStar F i)

def inner2 {N : ℕ} (F G : Form2 N) : ℝ :=
  ∑ i : Fin 6, (F i * (G i).transpose).trace

def ymAction {N : ℕ} (F : Form2 N) : ℝ :=
  inner2 F F

def chernDensity {N : ℕ} (F : Form2 N) : ℝ :=
  inner2 F (hodgeStar F)

-- Exterior derivative of a scalar 2-form on `ℝ⁴` in basis `(e₀₁, e₀₂, e₀₃, e₂₃, e₃₁, e₁₂)`,
-- returning the 4 components `(dF)₀₁₂, (dF)₀₁₃, (dF)₀₂₃, (dF)₁₂₃`.
noncomputable def extDeriv2 (F : (Fin 4 → ℝ) → Fin 6 → ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let pd (j : Fin 4) (k : Fin 6) : ℝ :=
    deriv (fun s : ℝ => F (Function.update x j s) k) (x j)
  ![pd 0 5 - pd 1 1 + pd 2 0,
    -pd 0 4 - pd 1 2 + pd 3 0,
    pd 0 3 - pd 2 2 + pd 3 1,
    pd 1 3 + pd 2 4 + pd 3 5]

def hodgeStarScalar (F : Fin 6 → ℝ) : Fin 6 → ℝ :=
  fun i => F (hodgeDualIdx i)

theorem main :
    (∀ (N : ℕ) (F G : Form2 N),
      hodgeStar (hodgeStar F) = F ∧
      inner2 (hodgeStar F) G = inner2 F (hodgeStar G) ∧
      (∀ i, F i = selfDualPart F i + antiSelfDualPart F i) ∧
      hodgeStar (selfDualPart F) = selfDualPart F ∧
      hodgeStar (antiSelfDualPart F) = -antiSelfDualPart F ∧
      (∀ (Fp Fm : Form2 N),
        (∀ i, F i = Fp i + Fm i) →
        hodgeStar Fp = Fp → hodgeStar Fm = -Fm →
        Fp = selfDualPart F ∧ Fm = antiSelfDualPart F) ∧
      inner2 (selfDualPart F) (antiSelfDualPart G) = 0 ∧
      inner2 F G =
        inner2 (selfDualPart F) (selfDualPart G) +
        inner2 (antiSelfDualPart F) (antiSelfDualPart G) ∧
      ymAction F = ymAction (selfDualPart F) + ymAction (antiSelfDualPart F) ∧
      chernDensity F = ymAction (selfDualPart F) - ymAction (antiSelfDualPart F) ∧
      |chernDensity F| ≤ ymAction F ∧
      (ymAction F = chernDensity F ↔ hodgeStar F = F) ∧
      (ymAction F = -chernDensity F ↔ hodgeStar F = -F)) ∧
    (∀ (N : ℕ) (F₁ F₂ : Form2 N),
      hodgeStar F₁ = F₁ → hodgeStar F₂ = -F₂ →
      inner2 F₁ F₂ = 0 ∧
      ymAction (F₁ + F₂) = ymAction F₁ + ymAction F₂ ∧
      chernDensity (F₁ + F₂) = ymAction F₁ - ymAction F₂ ∧
      (F₁ ≠ 0 → F₂ ≠ 0 → |chernDensity (F₁ + F₂)| < ymAction (F₁ + F₂))) ∧
    (∀ (N M : ℕ) (w : Fin M → ℝ) (F : Fin M → Form2 N),
      (∀ k, 0 ≤ w k) →
      let S := ∑ k, w k * ymAction (F k)
      let C2 := (1 / (8 * Real.pi ^ 2)) * ∑ k, w k * chernDensity (F k)
      |8 * Real.pi ^ 2 * C2| ≤ S ∧
      (S = 8 * Real.pi ^ 2 * C2 ↔ ∀ k, 0 < w k → hodgeStar (F k) = F k) ∧
      (S = -(8 * Real.pi ^ 2 * C2) ↔ ∀ k, 0 < w k → hodgeStar (F k) = -F k)) ∧
    (∀ (N : ℕ) (A B : Matrix (Fin N) (Fin N) ℝ),
      A.transpose = -A → B.transpose = -B →
      (A * B.transpose).trace = -(A * B).trace) ∧
    (∀ (F : (Fin 4 → ℝ) → Fin 6 → ℝ) (x : Fin 4 → ℝ),
      (∀ y, extDeriv2 F y = 0) →
      ((∀ y, hodgeStarScalar (F y) = F y) ∨ (∀ y, hodgeStarScalar (F y) = -F y)) →
      extDeriv2 (fun y => hodgeStarScalar (F y)) x = 0) ∧
    (∃ F : (Fin 4 → ℝ) → Fin 6 → ℝ,
      (∀ x, hodgeStarScalar (F x) = F x) ∧
      (∀ x, extDeriv2 F x = 0) ∧
      (∀ x, extDeriv2 (fun y => hodgeStarScalar (F y)) x = 0) ∧
      (∀ x, ∑ i : Fin 6, (F x i) ^ 2 = 2 * Real.exp (2 * x 1)) ∧
      (∀ x, ∑ i : Fin 6, F x i * hodgeStarScalar (F x) i = 2 * Real.exp (2 * x 1)) ∧
      (∃ x y, F x ≠ F y)) := by
  sorry

end OMA.S_mo_303503
