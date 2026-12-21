import OMAStatements.S_mo_216289
import Mathlib

namespace OMA.MO216289

open OMA.S_mo_216289

open OMA.S_mo_216289

theorem main' : 
    (∀ (a : ℕ → ℂ) (n : ℕ), half (half a) n = (n : ℂ) * a n) ∧
    (∀ (p : ℕ), 0 < p → ∀ u v : ℂ,
      (∀ (a : ℕ → ℂ) (n : ℕ),
        hecke p v (half a) n = root p * half (hecke p u a) n) ↔ v = (p : ℂ) * u) ∧
    (∀ (p k : ℕ) (χ lam : ℂ) (a : ℕ → ℂ),
      (∀ n, hecke p (χ * (p : ℂ)^k) a n = lam * a n) →
      ∀ n, hecke p (χ * (p : ℂ)^(k+1)) (half a) n = (root p * lam) * half a n)
    := by
  have RM : ∀ m n : ℕ, OMA.S_mo_216289.root (m * n) = OMA.S_mo_216289.root m * OMA.S_mo_216289.root n := by
    intro m n
    show ((Real.sqrt ((m * n : ℕ) : ℝ) : ℝ) : ℂ)
        = ((Real.sqrt (m : ℝ) : ℝ) : ℂ) * ((Real.sqrt (n : ℝ) : ℝ) : ℂ)
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m), Complex.ofReal_mul]
  have RS : ∀ n : ℕ, OMA.S_mo_216289.root n * OMA.S_mo_216289.root n = (n : ℂ) := by
    intro n
    show ((Real.sqrt (n : ℝ) : ℝ) : ℂ) * ((Real.sqrt (n : ℝ) : ℝ) : ℂ) = (n : ℂ)
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]
  have R1 : OMA.S_mo_216289.root 1 = 1 := by
    show ((Real.sqrt ((1 : ℕ) : ℝ) : ℝ) : ℂ) = 1
    rw [Nat.cast_one, Real.sqrt_one, Complex.ofReal_one]
  have R0 : OMA.S_mo_216289.root 0 = 0 := by
    show ((Real.sqrt ((0 : ℕ) : ℝ) : ℝ) : ℂ) = 0
    rw [Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero]
  have K : ∀ p n : ℕ, p ∣ n → (p : ℂ) * OMA.S_mo_216289.root (n / p) = OMA.S_mo_216289.root p * OMA.S_mo_216289.root n := by
    intro p n h
    obtain ⟨m, rfl⟩ := h
    rcases Nat.eq_zero_or_pos p with hp | hp
    · subst hp
      simp [R0]
    · rw [Nat.mul_div_cancel_left m hp, RM, ← mul_assoc, RS]
  have L : ∀ (p : ℕ) (u : ℂ) (a : ℕ → ℂ) (n : ℕ),
      OMA.S_mo_216289.hecke p ((p : ℂ) * u) (OMA.S_mo_216289.half a) n = OMA.S_mo_216289.root p * OMA.S_mo_216289.half (OMA.S_mo_216289.hecke p u a) n := by
    intro p u a n
    show OMA.S_mo_216289.root (p * n) * a (p * n)
          + (if p ∣ n then (p : ℂ) * u * (OMA.S_mo_216289.root (n / p) * a (n / p)) else 0)
        = OMA.S_mo_216289.root p * (OMA.S_mo_216289.root n * (a (p * n) + (if p ∣ n then u * a (n / p) else 0)))
    by_cases h : p ∣ n
    · rw [if_pos h, if_pos h, RM]
      linear_combination (u * a (n / p)) * K p n h
    · rw [if_neg h, if_neg h, RM]
      ring
  refine ⟨?_, ?_, ?_⟩
  · intro a n
    show OMA.S_mo_216289.root n * (OMA.S_mo_216289.root n * a n) = (n : ℂ) * a n
    rw [← mul_assoc, RS]
  · intro p hp u v
    constructor
    · intro h
      have e := h (fun _ => 1) p
      have e2 := L p u (fun _ => 1) p
      have e3 : OMA.S_mo_216289.hecke p v (OMA.S_mo_216289.half (fun _ => 1)) p
          = OMA.S_mo_216289.hecke p ((p : ℂ) * u) (OMA.S_mo_216289.half (fun _ => 1)) p := e.trans e2.symm
      have e4 : OMA.S_mo_216289.root (p * p) * 1 + (if p ∣ p then v * (OMA.S_mo_216289.root (p / p) * 1) else 0)
          = OMA.S_mo_216289.root (p * p) * 1
            + (if p ∣ p then (p : ℂ) * u * (OMA.S_mo_216289.root (p / p) * 1) else 0) := e3
      rw [if_pos (dvd_refl p), if_pos (dvd_refl p), Nat.div_self hp, R1] at e4
      linear_combination e4
    · intro h a n
      rw [h]
      exact L p u a n
  · intro p k χ lam a h n
    have e : χ * (p : ℂ) ^ (k + 1) = (p : ℂ) * (χ * (p : ℂ) ^ k) := by ring
    rw [e, L p (χ * (p : ℂ) ^ k) a n]
    show OMA.S_mo_216289.root p * (OMA.S_mo_216289.root n * OMA.S_mo_216289.hecke p (χ * (p : ℂ) ^ k) a n)
        = OMA.S_mo_216289.root p * lam * (OMA.S_mo_216289.root n * a n)
    rw [h n]
    ring

end OMA.MO216289

theorem OMA.solution : type_of% @OMA.S_mo_216289.main := by
  exact OMA.MO216289.main'
