import OMAStatements.S_oeis_a129683
import Mathlib

-- A shorter proof, written independently of the proof that was merged first.

namespace A129683Proof

open PowerSeries

lemma two_eq : (2 : PowerSeries ℚ) = C (2 : ℚ) := (map_ofNat C 2).symm

lemma four_eq : (4 : PowerSeries ℚ) = C (4 : ℚ) := (map_ofNat C 4).symm

lemma d_two_X : derivative ℚ ((2 : PowerSeries ℚ) * X) = 2 := by
  rw [two_eq, Derivation.leibniz, derivative_X, derivative_C]
  simp

lemma d_u : derivative ℚ ((1 : PowerSeries ℚ) - 2 * X) = -2 := by
  rw [map_sub, d_two_X, Derivation.map_one_eq_zero, zero_sub]

lemma coeff_theta (F : PowerSeries ℚ) (k : ℕ) :
    coeff k (X * derivative ℚ F) = (k : ℚ) * coeff k F := by
  cases k with
  | zero => simp
  | succ j =>
    rw [coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

lemma main_proof : type_of% @OMA.S_oeis_a129683.main := by
  intro R F hR hF n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [one_mul] at hF
  have hR0 : constantCoeff R = 0 := by
    have h : constantCoeff (R * (1 - 2 * X)) = constantCoeff (2 * X) := by rw [hR]
    simpa using h
  have hs : HasSubst R := HasSubst.of_constantCoeff_zero' hR0
  have dR : derivative ℚ R * (1 - 2 * X) = 2 + 2 * R := by
    have h : derivative ℚ (R * (1 - 2 * X)) = derivative ℚ (2 * X) := by rw [hR]
    rw [Derivation.leibniz, d_u, d_two_X] at h
    simp only [smul_eq_mul] at h
    linear_combination h
  have dR2 : derivative ℚ R * (1 - 2 * X) ^ 2 = 2 := by
    linear_combination (1 - 2 * X) * dR + 2 * hR
  have dG : derivative ℚ ((exp ℚ).subst R) = (exp ℚ).subst R * derivative ℚ R := by
    rw [derivative_subst hs, derivative_exp]
  have dF : derivative ℚ F * (1 - 2 * X) - 2 * F = F * (1 - 2 * X) * derivative ℚ R := by
    have h : derivative ℚ (F * (1 - 2 * X)) = derivative ℚ ((exp ℚ).subst R) := by rw [hF]
    rw [Derivation.leibniz, d_u, dG, ← hF] at h
    simp only [smul_eq_mul] at h
    linear_combination h
  have ode : (1 - 2 * X) ^ 2 * derivative ℚ F = 4 * (1 - X) * F := by
    linear_combination (1 - 2 * X) * dF + F * dR2
  obtain ⟨θ, hθ⟩ : ∃ θ : PowerSeries ℚ, θ = X * derivative ℚ F := ⟨_, rfl⟩
  have hθc : ∀ k : ℕ, coeff k θ = (k : ℚ) * coeff k F := by
    intro k
    rw [hθ]
    exact coeff_theta F k
  have odeX : θ - C (4 : ℚ) * (X * θ) + C (4 : ℚ) * (X * (X * θ))
      = C (4 : ℚ) * (X * F) - C (4 : ℚ) * (X * (X * F)) := by
    rw [hθ, ← four_eq]
    linear_combination X * ode
  have K := congrArg (fun s => coeff (m + 2) s) odeX
  simp only [map_sub, map_add, coeff_C_mul, coeff_succ_X_mul, hθc] at K
  have e1 : m + 2 - 1 = m + 1 := by omega
  have e2 : m + 2 - 2 = m := by omega
  have f1 : ((m + 1).factorial : ℚ) = ((m : ℚ) + 1) * ((m.factorial : ℚ)) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have f2 : ((m + 2).factorial : ℚ) = ((m : ℚ) + 2) * (((m : ℚ) + 1) * ((m.factorial : ℚ))) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  rw [e1, e2]
  unfold OMA.S_oeis_a129683.a
  rw [f2, f1]
  push_cast at K ⊢
  linear_combination ((m.factorial : ℚ) * ((m : ℚ) + 1)) * K

end A129683Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a129683.main :=
  A129683Proof.main_proof
