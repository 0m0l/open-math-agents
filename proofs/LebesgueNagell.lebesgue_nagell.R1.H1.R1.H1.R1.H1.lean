import OMAReductions.R_LebesgueNagell_lebesgue_nagell_R1_H1_R1_H1_R1
import Mathlib

/-! The paired-term normalization follows the reduction by @Oceanswave. -/
namespace PairedBinomial
private theorem pairs (f : ℕ → ℤ) (n : ℕ) :
    (∑ k ∈ Finset.range (2*n), f k) =
      ∑ j ∈ Finset.range n, (f (2*j) + f (2*j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = (2*n+1)+1 by omega, Finset.sum_range_succ f (2*n+1),
      Finset.sum_range_succ f (2*n), ih, Finset.sum_range_succ]
    ring

theorem normalize : OMA.R_LebesgueNagell_lebesgue_nagell_R1_H1_R1_H1_R1.H1 := by
  intro paired p hp odd a b hs
  obtain ⟨m, hm⟩ := odd
  have he : p = 2*m+1 := by omega
  clear hm
  subst p
  apply paired m (by have := hp.two_le; omega) hp a b
  rw [show 2*m+1+1 = 2*(m+1) by omega, pairs] at hs
  refine Eq.trans ?_ hs
  apply Finset.sum_congr rfl
  intro j hj
  try dsimp only
  rw [show (2*j+1)/2 = j by omega, show 2*j/2 = j by omega,
    show 2*m+1-(2*j+1) = 2*m-2*j by omega]
  ring
end PairedBinomial

theorem OMA.solution : OMA.R_LebesgueNagell_lebesgue_nagell_R1_H1_R1_H1_R1.H1 :=
  PairedBinomial.normalize
