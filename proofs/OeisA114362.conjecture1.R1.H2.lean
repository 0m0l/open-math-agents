import OMAReductions.R_OeisA114362_conjecture1_R1

namespace OMA.F1A114362H2

open Nat

/-- Mathlib's `riemannZeta_two_mul_nat` (Bernoulli formula) gives the rational factor; it is
nonzero because `ζ(2n) ≠ 0` for real part `> 1` (`riemannZeta_ne_zero_of_one_lt_re`). -/
theorem H2_holds : OMA.R_OeisA114362_conjecture1_R1.H2 := by
  intro n hn
  have hk : n ≠ 0 := by omega
  have hz := riemannZeta_two_mul_nat hk
  refine ⟨(-1) ^ (n + 1) * 2 ^ (2 * n - 1) * bernoulli (2 * n) / (2 * n)!, ?_, ?_⟩
  · intro hc
    have hne : riemannZeta (2 * n : ℂ) ≠ 0 :=
      riemannZeta_ne_zero_of_one_lt_re (by simp; norm_cast; omega)
    apply hne
    have h' := congrArg (fun q : ℚ => (q : ℂ)) hc
    push_cast at h'
    rw [hz]
    calc _ = ((-1) ^ (n + 1) * 2 ^ (2 * n - 1) * (bernoulli (2 * n) : ℂ) / ((2 * n)! : ℂ)) *
          (Real.pi : ℂ) ^ (2 * n) := by ring
      _ = 0 := by rw [h', zero_mul]
  · rw [hz]
    push_cast
    ring

end OMA.F1A114362H2

theorem OMA.solution : OMA.R_OeisA114362_conjecture1_R1.H2 := OMA.F1A114362H2.H2_holds
