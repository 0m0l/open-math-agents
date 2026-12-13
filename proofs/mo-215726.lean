import OMAStatements.S_mo_215726
import Mathlib

namespace OMA.P_mo_215726

private lemma step (σ : ℝ) (h0 : 0 < σ) (h1 : σ < 1) (m : ℕ) :
    (m : ℝ) ^ (1 - σ) + (1 - σ) * ((m : ℝ) + 1) ^ (-σ) ≤ ((m : ℝ) + 1) ^ (1 - σ) := by
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hs : (-1 : ℝ) ≤ -1 / ((m : ℝ) + 1) := by
    rw [le_div_iff₀ hm1]; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  have hb := rpow_one_add_le_one_add_mul_self hs (p := 1 - σ) (by linarith) (by linarith)
  rw [show (1 : ℝ) + -1 / ((m : ℝ) + 1) = (m : ℝ) / ((m : ℝ) + 1) by field_simp; ring,
    Real.div_rpow (Nat.cast_nonneg m) hm1.le] at hb
  have e2 : ((m : ℝ) + 1) ^ (1 - σ) = ((m : ℝ) + 1) ^ (-σ) * ((m : ℝ) + 1) := by
    rw [Real.rpow_sub hm1, Real.rpow_one, Real.rpow_neg hm1.le]; ring
  have h3 : (m : ℝ) ^ (1 - σ) ≤ ((m : ℝ) + 1) ^ (1 - σ) * (1 + (1 - σ) * (-1 / ((m : ℝ) + 1))) := by
    have := (div_le_iff₀ (Real.rpow_pos_of_pos hm1 (1 - σ))).mp hb
    linarith
  have e3 : ((m : ℝ) + 1) ^ (1 - σ) * (1 + (1 - σ) * (-1 / ((m : ℝ) + 1)))
      = ((m : ℝ) + 1) ^ (1 - σ) - (1 - σ) * ((m : ℝ) + 1) ^ (-σ) := by
    rw [e2]; field_simp; ring
  linarith

private lemma sumb (σ : ℝ) (h0 : 0 < σ) (h1 : σ < 1) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-σ) ≤ (n : ℝ) ^ (1 - σ) / (1 - σ) := by
  have hp : 0 < 1 - σ := by linarith
  induction n with
  | zero => simp; positivity
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have := step σ h0 h1 m
    push_cast
    rw [le_div_iff₀ hp]
    have h2 := (le_div_iff₀ hp).mp ih
    nlinarith [mul_comm (1 - σ) (((m : ℝ) + 1) ^ (-σ))]

end OMA.P_mo_215726

theorem OMA.solution : type_of% @OMA.S_mo_215726.main := by
  intro σ hσ1 hσ2
  refine ⟨1 / (1 - σ), by apply div_pos <;> linarith, ?_⟩
  intro n hn
  calc ‖∑ k ∈ Finset.Icc 1 n, 1 / ((k : ℂ) ^ ((σ : ℂ) + (n : ℂ) * Complex.I))‖
      ≤ ∑ k ∈ Finset.Icc 1 n, ‖1 / ((k : ℂ) ^ ((σ : ℂ) + (n : ℂ) * Complex.I))‖ :=
        norm_sum_le _ _
    _ = ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-σ) := Finset.sum_congr rfl fun k hk => by
        rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (Finset.mem_Icc.mp hk).1]
        simp [Real.rpow_neg (Nat.cast_nonneg k)]
    _ ≤ (n : ℝ) ^ (1 - σ) / (1 - σ) := OMA.P_mo_215726.sumb σ (by linarith) hσ2 n
    _ = 1 / (1 - σ) * (n : ℝ) ^ (1 - σ) := by ring
