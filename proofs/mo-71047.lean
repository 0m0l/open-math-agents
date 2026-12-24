import OMAStatements.S_mo_71047
import Mathlib

namespace OMA_H_S

lemma fe (f : ℝ → ℝ) (s₀ ε : ℝ) (h : ∀ x : ℝ, f (2 * s₀ - x) = ε * f x) (n : ℕ) (x : ℝ) :
    iteratedDeriv n f (2 * s₀ - x) = (-1 : ℝ) ^ n * ε * iteratedDeriv n f x := by
  have h1 := congrFun (iteratedDeriv_comp_const_sub n f (2 * s₀)) x
  have h2 : (fun y => f (2 * s₀ - y)) = fun y => ε * f y := funext h
  rw [h2, iteratedDeriv_const_mul_field] at h1
  simp only [smul_eq_mul] at h1
  have h3 : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by
    rw [← mul_pow]; simp
  calc iteratedDeriv n f (2 * s₀ - x)
      = ((-1 : ℝ) ^ n * (-1) ^ n) * iteratedDeriv n f (2 * s₀ - x) := by rw [h3, one_mul]
    _ = (-1 : ℝ) ^ n * ((-1) ^ n * iteratedDeriv n f (2 * s₀ - x)) := by ring
    _ = _ := by rw [← h1]; ring

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_71047.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ h2 f s₀ h
    have h1 := h s₀
    have : 2 * s₀ - s₀ = s₀ := by ring
    rw [this] at h1
    have h3 : (2 : K) * f s₀ = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h3).resolve_left h2
  · intro f s₀ ε h n x
    exact OMA_H_S.fe f s₀ ε h n x
  · intro f s₀
    have e : 2 * s₀ - s₀ = s₀ := by ring
    constructor
    · intro h m
      have := OMA_H_S.fe f s₀ (-1) (fun x => by rw [h x]; ring) (2 * m) s₀
      rw [e, pow_mul] at this
      norm_num at this
      linarith
    · intro h m
      have := OMA_H_S.fe f s₀ 1 (fun x => by rw [h x]; ring) (2 * m + 1) s₀
      rw [e, pow_succ, pow_mul] at this
      norm_num at this
      linarith
  · intro n s h
    have : ∀ i, s i = if s i = -1 then (-1 : ℤ) else 1 := by
      intro i
      rcases h i with h1 | h1 <;> simp [h1]
    rw [Finset.prod_congr rfl (fun i _ => this i), Finset.prod_ite]
    simp only [Finset.prod_const, one_pow, mul_one]
