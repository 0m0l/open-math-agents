import OMAReductions.R_arxiv_2110_10294_R1_H3_R1
import Mathlib

open Filter Finset
open scoped Topology

theorem OMA.solution : OMA.R_arxiv_2110_10294_R1_H3_R1.H1 := by
  intro N u hn h
  obtain ⟨W,hu,hw⟩ := h
  have hh (m : ℕ) (hm : m ≤ N) :
      (N:ℝ) * W 1 = (harmonic m : ℝ) + ((N:ℝ) - m) * W (m+1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have he := hw (m+1) (by omega) hm
      rw [harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast,ih (by omega)]
      rw [show (N:ℝ) + 1 - ↑(m+1 : ℕ) = (N:ℝ) - m by push_cast; ring] at he
      rw [he,add_assoc (harmonic m : ℝ)]
  have hN := hh N le_rfl
  rw [sub_self,zero_mul,add_zero] at hN
  apply (div_le_iff₀ (show (0:ℝ) < harmonic N by exact_mod_cast harmonic_pos hn.ne')).mpr
  rw [← hN]
  have hp : (0:ℝ) ≤ N := by positivity
  linarith only [mul_le_mul_of_nonneg_left hu hp]
