import OMAReductions.R_mo_336973_R1
import Mathlib

/-!
Use the parametrization from @evnsnclr's root proof (#269804).
For this step we can test the last coordinate directly. If it were
constant, clearing its denominator and setting the parameter to zero
would force 2^6 = 0 in the base field.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/dd7c0d0453f0a398ca3f7129edd4f71425b7d967/proofs/mo-336973.lean#L12-L19 (via LTS Wiki)
private theorem kummer_param_identity {K : Type*} [Field K] (b t u : K)
    (h₂ : (2 : K) ≠ 0) (h₃ : (3 : K) ≠ 0) (ht : t ^ 3 = b * u)
    (hu : u ≠ 0) (hu₁ : u + 1 ≠ 0) (hu₈ : u - 8 ≠ 0) :
    ((t * (-(5 * u + 32)) / (2 ^ 4 * (u + 1))) ^ 3 + b) *
      (2 ^ 6 * (u + 1) ^ 2 / (3 ^ 3 * u * (u - 8))) ^ 2 +
      (t * (5 * u - 4) / (3 ^ 2 * u)) ^ 3 + b = 0 := by
  simp only [div_pow, mul_pow, ht]
  field_simp [h₂, h₃, hu, hu₁, hu₈]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/dd7c0d0453f0a398ca3f7129edd4f71425b7d967/proofs/mo-336973.lean#L21-L27 (via LTS Wiki)
private theorem aeval_X_ne_zero_of_eval_zero {K : Type*} [Field K] (P : Polynomial K)
    (hP : Polynomial.eval 0 P ≠ 0) :
    Polynomial.aeval (RatFunc.X : RatFunc K) P ≠ 0 := by
  rw [RatFunc.aeval_X_left_eq_algebraMap]
  intro h
  have hzero : P = 0 := (RatFunc.algebraMap_injective K) (by simpa using h)
  exact hP (by simp [hzero])

theorem OMA.solution : OMA.R_mo_336973_R1.H2 := by
  intro p _ hp₃ hp₄ b hb _ _
  have hsmall (n : ℕ) (hn : 0 < n) (hnp : n < p) : (n : ZMod p) ≠ 0 := by
    intro hz
    exact (not_le_of_gt hnp) (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff n p).mp hz))
  have h₂K : (2 : ZMod p) ≠ 0 := hsmall 2 (by decide) (by omega)
  have h₃K : (3 : ZMod p) ≠ 0 := hsmall 3 (by decide) (by omega)
  have hcast (n : ℕ) (hn : (n : ZMod p) ≠ 0) : (n : RatFunc (ZMod p)) ≠ 0 := by
    intro hz
    exact hn ((algebraMap (ZMod p) (RatFunc (ZMod p))).injective (by simpa using hz))
  have h₂ : (2 : RatFunc (ZMod p)) ≠ 0 := hcast 2 h₂K
  have h₃ : (3 : RatFunc (ZMod p)) ≠ 0 := hcast 3 h₃K
  let t : RatFunc (ZMod p) := RatFunc.X
  let B := algebraMap (ZMod p) (RatFunc (ZMod p)) b
  let u := t ^ 3 / B
  have hB : B ≠ 0 := by
    intro h
    exact hb ((algebraMap (ZMod p) (RatFunc (ZMod p))).injective (by simpa [B] using h))
  have ht : t ^ 3 = B * u := by
    dsimp only [u]
    field_simp [hB]
  have ht₀ : t ≠ 0 := by
    change (RatFunc.X : RatFunc (ZMod p)) ≠ 0
    rw [← RatFunc.algebraMap_X]
    intro h
    exact Polynomial.X_ne_zero ((RatFunc.algebraMap_injective (ZMod p)) (by simpa using h))
  have hu : u ≠ 0 := div_ne_zero (pow_ne_zero 3 ht₀) hB

  let U : Polynomial (ZMod p) := Polynomial.X ^ 3 * Polynomial.C b⁻¹
  let φ : Polynomial (ZMod p) →ₐ[ZMod p] RatFunc (ZMod p) := Polynomial.aeval t
  have hφ (P : Polynomial (ZMod p)) (hP : Polynomial.eval 0 P ≠ 0) : φ P ≠ 0 :=
    aeval_X_ne_zero_of_eval_zero P hP
  have hU : φ U = u := by
    simp [φ, U, u, t, B, div_eq_mul_inv]; ring
  have hU₀ : Polynomial.eval 0 U = 0 := by simp [U]
  have h₈K : (8 : ZMod p) ≠ 0 := by
    convert pow_ne_zero 3 h₂K using 1; norm_num
  have hu₁ : u + 1 ≠ 0 := by
    simpa only [map_add, map_one, hU] using
      hφ (U + 1) (by simp [hU₀])
  have hu₈ : u - 8 ≠ 0 := by
    simpa only [map_sub, map_ofNat, hU] using hφ (U - 8) (by simp [hU₀, h₈K])

  let x₁ := t * (-(5 * u + 32)) / (2 ^ 4 * (u + 1))
  let x₂ := t * (5 * u - 4) / (3 ^ 2 * u)
  let y := 2 ^ 6 * (u + 1) ^ 2 / (3 ^ 3 * u * (u - 8))
  refine ⟨x₁, x₂, y, kummer_param_identity B t u h₂ h₃ ht hu hu₁ hu₈, ?_⟩

  refine ⟨y, by simp, ?_⟩
  rintro ⟨c, hc⟩
  have hden : 3 ^ 3 * u * (u - 8) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 3 h₃) hu) hu₈
  have hC : φ (Polynomial.C c) = algebraMap (ZMod p) (RatFunc (ZMod p)) c := by
    simp [φ]
  have ne := hφ (2^6 * (U + 1)^2 - Polynomial.C c * (3^3 * U * (U - 8)))
    (by simp [hU₀, h₂K])
  simp only [map_sub, map_mul, hC, map_pow, map_add, map_one,
    hU, map_ofNat] at ne
  exact ne (sub_eq_zero.mpr (by rw [hc]; exact (div_mul_cancel₀ _ hden).symm))
