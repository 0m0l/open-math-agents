import Mathlib

/-!
# Yang-Mills self-dual splitting, Bogomolny bound, and BPST instanton bubble

Source: https://mathoverflow.net/q/440749 (question body: Yang-Mills connections
on an `SU(2)`-bundle over a compact simply connected 4-manifold with `L^2`
curvature bound `‖F_∇‖_2 ≤ M`, Uhlenbeck bubbling concentration, self-dual
instantons, and Taubes' existence bound `-c₂ ≥ max((4/3) b_-, 1)`).

Formalized results:
1. Exact orthogonal self-dual / anti-self-dual curvature decomposition on
   `Λ^2(ℝ^4) ⊗ ℝ^r`: writing `F = F⁺ + F⁻` with `F⁺ = (F + ★F)/2` and
   `F⁻ = (F - ★F)/2` where `★` is the involutive Hodge star on `Fin 6`
   (`(a, b, c, d, e, f) ↦ (f, -e, d, c, -b, a)` satisfying `★^2 = I` and
   `★ᵀ = ★`), we have `‖F‖^2 = ‖F⁺‖^2 + ‖F⁻‖^2`, topological instanton
   charge `κ(F) = ⟪F, ★F⟫ = ‖F⁺‖^2 - ‖F⁻‖^2`, and the exact Bogomolny energy
   inequality `|κ(F)| ≤ ‖F‖^2`, with equality `‖F‖^2 = κ(F)` iff `F⁻ = 0`
   (self-dual!) and `‖F‖^2 = -κ(F)` iff `F⁺ = 0` (anti-self-dual!).
2. Exact conformal scale invariance of the 4D BPST `SU(2)` instanton curvature-squared
   density `λ^4 / (λ^2 + r^2)^4` (`λ > 0`): exact radial action integral
   `∫_0^R 2 π^2 r^3 (λ^4 / (λ^2 + r^2)^4) dr = (π^2 / 6) * (R^4 (R^2 + 3 λ^2) / (λ^2 + R^2)^3)`,
   strictly bounded by the scale-independent instanton quantum `π^2 / 6` for ALL
   `R > 0` and ALL `λ > 0`.
3. Exact `su(2)` Lie-algebra Jacobi identity and adjoint invariance of the
   Killing-type inner product `⟪ξ, η⟫ = ∑ ξ_i η_i` for the cross-product bracket
   on `ℝ^3`.
4. Arithmetic verification of Taubes' gluing threshold `-c₂ ≥ max((4/3) b_-, 1)`:
   for any `b_- ∈ ℕ` and `k ∈ ℤ` satisfying `(k : ℝ) ≥ max ((4/3) * b_-) 1`,
   `1 ≤ k` and `4 * b_- ≤ 3 * k`.

Not formalized: Uhlenbeck compactness or Taubes' gluing theorem on smooth
4-manifolds.

Credit: @yhay81
-/

namespace OMA.S_mo_440749

/-- Hodge star involution on `Λ^2(ℝ^4) ≅ ℝ^6` (`01, 02, 03, 12, 13, 23`). -/
def hodge4 (F : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![F 5, -F 4, F 3, F 2, -F 1, F 0]

/-- Squared norm on `Λ^2(ℝ^4) ≅ ℝ^6`. -/
noncomputable def normSq6 (F : Fin 6 → ℝ) : ℝ :=
  ∑ i : Fin 6, (F i) ^ 2

/-- Instanton charge density `⟨F, ★F⟩` on `Λ^2(ℝ^4)`. -/
noncomputable def instCharge (F : Fin 6 → ℝ) : ℝ :=
  ∑ i : Fin 6, F i * hodge4 F i

/-- Exact BPST radial curvature-squared density integral on `B_R ⊂ ℝ^4`. -/
noncomputable def bpstAntideriv (lam r : ℝ) : ℝ :=
  Real.pi ^ 2 * r ^ 4 * (r ^ 2 + 3 * lam ^ 2) / (6 * (lam ^ 2 + r ^ 2) ^ 3)

/-- Hodge-star Bogomolny splitting, BPST instanton scale-invariant energy,
`su(2)` adjoint invariance, and Taubes' threshold arithmetic. -/
theorem main : (∀ F : Fin 6 → ℝ, let Fp := fun i : Fin 6 => (F i + hodge4 F i) / 2; let Fm := fun i : Fin 6 => (F i - hodge4 F i) / 2; hodge4 (hodge4 F) = F ∧ hodge4 Fp = Fp ∧ hodge4 Fm = -Fm ∧ normSq6 F = normSq6 Fp + normSq6 Fm ∧ instCharge F = normSq6 Fp - normSq6 Fm ∧ |instCharge F| ≤ normSq6 F ∧ (normSq6 F = instCharge F ↔ Fm = 0) ∧ (normSq6 F = -instCharge F ↔ Fp = 0)) ∧ (∀ (lam R : ℝ), 0 < lam → 0 < R → HasDerivAt (bpstAntideriv lam) (2 * Real.pi ^ 2 * R ^ 3 * (lam ^ 4 / (lam ^ 2 + R ^ 2) ^ 4)) R ∧ (∫ r in (0 : ℝ)..R, 2 * Real.pi ^ 2 * r ^ 3 * (lam ^ 4 / (lam ^ 2 + r ^ 2) ^ 4)) = bpstAntideriv lam R ∧ bpstAntideriv lam R < Real.pi ^ 2 / 6) ∧ (∀ (a b c : Fin 3 → ℝ), let cr := fun u v : Fin 3 → ℝ => ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]; cr a (cr b c) + cr b (cr c a) + cr c (cr a b) = 0 ∧ dotProduct (cr a b) c + dotProduct b (cr a c) = 0) ∧ (∀ (bm : ℕ) (k : ℤ), max ((4 / 3 : ℝ) * (bm : ℝ)) 1 ≤ (k : ℝ) → 1 ≤ k ∧ 4 * (bm : ℤ) ≤ 3 * k) := by sorry

end OMA.S_mo_440749
