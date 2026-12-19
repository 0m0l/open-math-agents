import OMAReductions.R_Erdos1083_erdos_1083_R2_H2_R1
import Mathlib

/-! Taking `(d+1)`-th roots: `|P|^d ≤ |Q|^(d+1)` gives `|P|^(d/(d+1)) ≤ |Q|`, and
`|P|^2 ≤ (K D)^(d+1)` gives `(1/K) |P|^(2/(d+1)) ≤ D`. -/

namespace Erdos1083Bridge

lemma root (a b p e : ℕ) (he : 1 ≤ e) (h : a ^ p ≤ b ^ e) :
    (a : ℝ) ^ (((p : ℕ) : ℝ) / ((e : ℕ) : ℝ)) ≤ b := by
  have he' : ((e : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : e ≠ 0)
  have h1 : ((a : ℝ) ^ (((p : ℕ) : ℝ) / ((e : ℕ) : ℝ))) ^ e ≤ (b : ℝ) ^ e := by
    rw [← Real.rpow_mul_natCast (by positivity), div_mul_cancel₀ _ he', Real.rpow_natCast]
    exact_mod_cast h
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega)).mp h1

end Erdos1083Bridge

theorem OMA.solution : OMA.R_Erdos1083_erdos_1083_R2_H2_R1.H1 := by
  intro h d hd
  obtain ⟨K, hK, hP⟩ := h d hd
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  refine ⟨1 / K, by positivity, fun P hP2 hnot => ?_⟩
  have h2 := hP P hP2 (by
    rintro ⟨Q, f, hf, hQ, hQ2, hc⟩
    exact hnot ⟨Q, f, hf, hQ, hQ2, Erdos1083Bridge.root _ _ _ _ (by omega) hc⟩)
  have h3 := Erdos1083Bridge.root _ _ 2 (d + 1) (by omega) h2
  rw [Nat.cast_ofNat] at h3
  rw [one_div, inv_mul_le_iff₀ hKpos]
  rw [Nat.cast_mul] at h3
  exact h3
