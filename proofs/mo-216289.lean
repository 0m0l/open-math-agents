import OMAStatements.S_mo_216289
import Mathlib.Tactic.Ring

open OMA.S_mo_216289

namespace OMA.P_mo_216289

private theorem root_mul (m n : ℕ) : root (m * n) = root m * root n := by
  rw [root, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m), Complex.ofReal_mul]
  rfl

private theorem root_sq (n : ℕ) : root n * root n = (n : ℂ) := by
  unfold root
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n),
    Complex.ofReal_natCast]

private theorem intertwine (p : ℕ) (hp : 0 < p) (u : ℂ) (a : ℕ → ℂ) (n : ℕ) :
    hecke p ((p : ℂ) * u) (half a) n = root p * half (hecke p u a) n := by
  by_cases h : p ∣ n
  · obtain ⟨m, rfl⟩ := h
    have hd : p ∣ p * m := ⟨m, rfl⟩
    simp only [hecke, half, if_pos hd, Nat.mul_div_cancel_left m hp]
    rw [root_mul p (p * m), root_mul p m]
    rw [← root_sq p]
    ring
  · simp only [hecke, half, if_neg h, add_zero, root_mul]
    ring

end OMA.P_mo_216289

open OMA.P_mo_216289

theorem OMA.solution : type_of% @OMA.S_mo_216289.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro a n
    simp only [half, ← mul_assoc, root_sq]
  · intro p hp u v
    constructor
    · intro h
      have he := (h (fun _ => 1) p).trans (intertwine p hp u (fun _ => 1) p).symm
      simpa [hecke, half, Nat.div_self hp, root] using he
    · rintro rfl
      exact intertwine p hp u
  · intro p k χ lam a ha n
    by_cases hp : p = 0
    · subst p
      simp [hecke, half, root]
    · have hc : χ * (p : ℂ) ^ (k + 1) = (p : ℂ) * (χ * (p : ℂ) ^ k) := by
        rw [pow_succ]
        ring
      rw [hc, intertwine p (Nat.pos_of_ne_zero hp), half, ha n, half]
      ring
