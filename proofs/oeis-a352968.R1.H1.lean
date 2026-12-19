import OMAReductions.R_oeis_a352968_R1
import Mathlib

/-!
# oeis-a352968.R1.H1: every new term is positive and unused

Invariant: the two newest terms are at least 2 and 1 has been used. Then c = min of the two
newest terms is at least 2, c * (sum + 1) lies in the set defining `next`, so the infimum is a
member: positive and unused, hence also different from 1, which keeps the invariant.
-/

namespace A352968F

open OMA.S_oeis_a352968

lemma nx (L : List ℕ) (h0 : 2 ≤ L.getD 0 0) (h1 : 2 ≤ L.getD 1 0) :
    0 < next L ∧ next L ∉ L := by
  unfold next
  set c := min (L.getD 1 0) (L.getD 0 0)
  have hc : 2 ≤ c := le_min h1 h0
  have hne : ({k : ℕ | 0 < k ∧ k ∉ L ∧ 1 < Nat.gcd k c} : Set ℕ).Nonempty := by
    refine ⟨c * (L.sum + 1), ?_, ?_, ?_⟩
    · positivity
    · intro hm
      have := List.le_sum_of_mem hm
      have : L.sum + 1 ≤ c * (L.sum + 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · rw [Nat.gcd_mul_right_left]; omega
  obtain ⟨hp, hL, -⟩ := Nat.sInf_mem hne
  exact ⟨hp, hL⟩

lemma inv (j : ℕ) : 2 ≤ (terms j).getD 0 0 ∧ 2 ≤ (terms j).getD 1 0 ∧ 1 ∈ terms j := by
  induction j with
  | zero => decide
  | succ j ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    obtain ⟨n1, n2⟩ := nx (terms j) h0 h1
    show 2 ≤ (next (terms j) :: terms j).getD 0 0 ∧ 2 ≤ (next (terms j) :: terms j).getD 1 0 ∧
      1 ∈ next (terms j) :: terms j
    refine ⟨?_, by simpa using h0, List.mem_cons_of_mem _ h2⟩
    have : next (terms j) ≠ 1 := fun h => n2 (h ▸ h2)
    simp only [List.getD_cons_zero]
    omega

end A352968F

open A352968F in
theorem OMA.solution : OMA.R_oeis_a352968_R1.H1 := fun j =>
  nx (OMA.S_oeis_a352968.terms j) (inv j).1 (inv j).2.1
