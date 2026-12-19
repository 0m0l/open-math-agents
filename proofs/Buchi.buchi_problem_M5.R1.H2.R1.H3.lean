import OMAReductions.R_Buchi_buchi_problem_M5_R1_H2_R1
import Mathlib

/-!
# Buchi.buchi_problem_M5.R1.H2.R1.H3: the finite check on small normalized half-drops

The hypotheses confine c to 1..6, b to c+1..4c-1 and a to b+1..9b; the kernel checks every case.
-/

namespace BuchiH3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma key : ∀ c ∈ Finset.Icc (1 : ℤ) 6, ∀ b ∈ Finset.Icc (c + 1) (4 * c - 1),
    ∀ a ∈ Finset.Icc (b + 1) (9 * b),
    0 < (4*c-b)*a-b*(2*b+c) →
    ((a-b)*((b-c)*a+(2*b+c)*(b+c)))^2-2*a*b*((4*c-b)*a-b*(2*b+c))^2
      -6*a*b*((b-c)*a+(2*b+c)*(b+c))*((4*c-b)*a-b*(2*b+c)) ≠
      (Int.gcd ((4*c-b)*a-b*(2*b+c)) ((a-b)*((b-c)*a+(2*b+c)*(b+c))) : ℤ)^2 := by
  decide +kernel

end BuchiH3

theorem OMA.solution : OMA.R_Buchi_buchi_problem_M5_R1_H2_R1.H3 := by
  intro a b c hc hc6 hcb hba ha9 hb4
  exact BuchiH3.key c (Finset.mem_Icc.mpr ⟨by omega, hc6⟩) b (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    a (Finset.mem_Icc.mpr ⟨by omega, ha9⟩)
