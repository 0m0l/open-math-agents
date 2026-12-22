import OMAReductions.R_Erdos322_erdos_322_R1_H2_R1
import Mathlib

/-! `n < r^m` gives `n^(1/m) < r`; so `c = 1/m` works on an unbounded, hence infinite, set. -/

namespace Erdos322Bridge

lemma key (n r m : ℕ) (hm : 1 ≤ m) (h : n < r ^ m) : (n : ℝ) ^ ((m : ℝ)⁻¹) < r := by
  have h1 : ((n : ℝ) ^ ((m : ℝ)⁻¹)) ^ m < (r : ℝ) ^ m := by
    rw [Real.rpow_inv_natCast_pow (by positivity) (by omega)]
    exact_mod_cast h
  exact (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by omega : m ≠ 0)).mp h1

end Erdos322Bridge

open Erdos322 in
theorem OMA.solution : OMA.R_Erdos322_erdos_322_R1_H2_R1.H1 := by
  intro h k hk
  obtain ⟨m, hm, hN⟩ := h k hk
  refine ⟨(m : ℝ)⁻¹, by positivity, ?_⟩
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨n, han, hn⟩ := hN (a + 1)
  exact ⟨n, Erdos322Bridge.key n _ m hm hn, by omega⟩
