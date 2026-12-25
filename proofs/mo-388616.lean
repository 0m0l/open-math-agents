import OMAStatements.S_mo_388616
import Mathlib

open OMA.S_mo_388616

theorem OMA.solution : type_of% @OMA.S_mo_388616.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Hamiltonian vector field and flow
    intro x y t v
    unfold symp2 hFlow
    refine ⟨by ring, ?_, hasDerivAt_const t y, rfl, by ring⟩
    have h := (((hasDerivAt_id' t).mul_const (2 * y)).const_add x)
    have hfn : (fun s => x + 2 * s * y) = fun s => x + s * (2 * y) := funext fun s => by ring
    rw [hfn]; simpa using h
  · -- (2) Classification of 1-periodic orbits: y₀ = k / 2
    intro x₀ y₀
    unfold hFlow
    constructor
    · rintro ⟨k, hk, _⟩; exact ⟨k, by linarith⟩
    · rintro ⟨k, rfl⟩; exact ⟨k, by ring, rfl⟩
  · -- (3) Exact action k² / 4 on winding-k orbit
    intro x₀ k
    have hd : ∀ t : ℝ, deriv (fun s => x₀ + (k : ℝ) * s) t = (k : ℝ) := fun t => by
      have h := ((hasDerivAt_id' t).const_mul (k : ℝ)).const_add x₀
      simp [h.deriv]
    have hact : floerAct (fun t => x₀ + (k : ℝ) * t) (fun _ => (k : ℝ) / 2) = (k : ℝ) ^ 2 / 4 := by
      unfold floerAct
      simp_rw [hd]
      have hc : (k : ℝ) / 2 * (k : ℝ) - ((k : ℝ) / 2) ^ 2 = (k : ℝ) ^ 2 / 4 := by ring
      simp_rw [hc]; simp
    exact ⟨hact, by positivity⟩
  · -- (4) Pointwise Floer energy-dissipation identity
    intro xs xt ys yt xst yts y hx hy
    linear_combination xs * hx + ys * hy
  · -- (5) Nonpositivity of action derivative integral
    intro xs ys hc
    rw [intervalIntegral.integral_neg]
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, (xs t ^ 2 + ys t ^ 2) :=
      intervalIntegral.integral_nonneg (by norm_num) fun t _ => by positivity
    linarith
