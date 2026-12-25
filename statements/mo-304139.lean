import Mathlib

/-!
# Instanton-number comparison between `U(1)`, `SU(2)`, `SU(N)`, and `SO(3)` gauge groups

Source: https://mathoverflow.net/q/304139 (question body: comparing `U(1)`,
`SU(N)`, and `SO(N)` instantons in 4D gauge theory via `c_1^2`,
`c_2(SU(N)) = (1/(8π^2)) ∫ tr(F ∧ F)`, and `p_1(SO(N))`, including the factor
of `1/4` on non-spin vs `1/2` on spin 4-manifolds under `SO(3) → SU(2)`).

Formalized results:
1. `U(1) ⊂ SU(2)` embedding `F_E = diag(i F, -i F)` (representing `E = L ⊕ L^{-1}`):
   `tr(F_E) = 0`, `F_Eᴴ = -F_E`, `tr(F_E^2) = -2 F^2`, so the Chern-Weil density
   satisfies `(1/(8π^2)) tr(F_E^2) = -(1/(4π^2)) F^2 = -c_1^2` (matching the
   Whitney sum formula `c_2(L ⊕ L^{-1}) = -c_1(L)^2`).
2. `SO(3) → SU(2)` vs complexification `SO(3) → SU(3)` trace ratios:
   for the Cartan generator `B = diag(i θ / 2, -i θ / 2) ∈ su(2)` and its
   adjoint `so(3)` image `A = [[0, -θ, 0], [θ, 0, 0], [0, 0, 0]]`, we have
   `tr(A^2) = -2 θ^2 = 4 · tr(B^2)` (exact factor of `4` relating `p_1(SO(3))`
   and `-4 c_2(SU(2))`!), whereas complexifying `A` into `su(3)` keeps `tr(A^2)`
   unchanged (Dynkin index `1`).
3. Spin vs non-spin fractional instanton-number quantization arithmetic:
   - Every integer square satisfies `x^2 ≡ 0` or `1 (mod 4)` (non-spin
     fractional charge `1/4` when `w_2^2 ≡ 1 mod 4`).
   - Every even symmetric integral bilinear form on `ℤ^2`
     (`Q(x) = a x_0^2 + 2 b x_0 x_1 + c x_1^2` with `2 ∣ a` and `2 ∣ c`) yields
     even values `2 ∣ Q(x)`, so `-Q(x) / 4 ∈ (1/2) ℤ` (spin half-integer
     quantization `1/2`, with `Q(1, 1) = 2` on `S^2 × S^2` realizing `c_2 = -1/2`
     and `Q(1, 0) = 1` on `ℂP^2` realizing `c_2 = -1/4`).
4. `su(2)` skew-Hermitian negative-definiteness: for every `M ∈ M_2(ℂ)` with
   `Mᴴ = -M`, `Re tr(M^2) ≤ 0`, with `Re tr(M^2) = 0 ↔ M = 0`.

Not formalized: global bundle classification via Čech cohomology or Pontryagin
square `P(w_2)` on arbitrary closed 4-manifolds.

Credit: @yhay81
-/

namespace OMA.S_mo_304139

/-- Diagonal `U(1) ⊂ SU(2)` curvature embedding `diag(i f, -i f)`. -/
noncomputable def u1InSu2 (f : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![Complex.I * (f : ℂ), 0], ![0, -Complex.I * (f : ℂ)]]

/-- Cartan generator `diag(i θ / 2, -i θ / 2)` of `su(2)`. -/
noncomputable def su2Cartan (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![Complex.I * ((θ / 2 : ℝ) : ℂ), 0], ![0, -Complex.I * ((θ / 2 : ℝ) : ℂ)]]

/-- Adjoint `so(3)` image `[[0, -θ, 0], [θ, 0, 0], [0, 0, 0]]` of `su2Cartan θ`. -/
noncomputable def so3Adjoint (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, -θ, 0], ![θ, 0, 0], ![0, 0, 0]]

/-- Chern-Weil trace ratios for `U(1) ⊂ SU(2)` and `SO(3) → SU(2)`, spin vs non-spin fractional quantization arithmetic (`1/2` vs `1/4`), and `su(2)` trace-square negativity. -/
theorem main : (∀ f : ℝ, (u1InSu2 f).trace = 0 ∧ (u1InSu2 f).conjTranspose = -u1InSu2 f ∧ (u1InSu2 f * u1InSu2 f).trace = ((-2 * f ^ 2 : ℝ) : ℂ) ∧ (u1InSu2 f * u1InSu2 f).trace.re / (8 * Real.pi ^ 2) = -(f ^ 2 / (4 * Real.pi ^ 2))) ∧ (∀ θ : ℝ, (so3Adjoint θ).transpose = -so3Adjoint θ ∧ (so3Adjoint θ * so3Adjoint θ).trace = -2 * θ ^ 2 ∧ (su2Cartan θ * su2Cartan θ).trace.re = -(θ ^ 2 / 2) ∧ (so3Adjoint θ * so3Adjoint θ).trace = 4 * (su2Cartan θ * su2Cartan θ).trace.re ∧ ((so3Adjoint θ).map (fun x : ℝ => (x : ℂ)) * (so3Adjoint θ).map (fun x : ℝ => (x : ℂ))).trace.re = (so3Adjoint θ * so3Adjoint θ).trace) ∧ (∀ x : ℤ, x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1) ∧ (∀ (a b c x₀ x₁ : ℤ), 2 ∣ a → 2 ∣ c → ∃ k : ℤ, ((a * x₀ ^ 2 + 2 * b * x₀ * x₁ + c * x₁ ^ 2 : ℤ) : ℝ) / 4 = (k : ℝ) / 2) ∧ (∀ M : Matrix (Fin 2) (Fin 2) ℂ, M.conjTranspose = -M → (M * M).trace.re ≤ 0 ∧ ((M * M).trace.re = 0 ↔ M = 0)) := by sorry

end OMA.S_mo_304139
