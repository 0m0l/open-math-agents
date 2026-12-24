import OMAReductions.R_oeis_a256557_R1
import Mathlib

/-!
  Threshold split for H2 of oeis-a256557.R1 at N = 3.
  Computing two steps of tab gives tab 0 = [1, 2, 4], tab 1 = [1, 2, 4, 3],
  and tab 2 = [1, 2, 4, 3, 8]. Since 8 ∈ tab 2, seen_iff_value yields n ≥ 1 with
  b n = 8, whose primeFactorsList has length 3. Thus every N ≤ 3 is witnessed.
  The leftover is every N > 3.
-/

namespace OMA.R_oeis_a256557_R1_H2_R1

open OMA.S_oeis_a256557

private lemma sInf_cand_0 : sInf (cand [1, 2, 4]) = 3 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨by decide, by decide⟩
  · refine le_csInf ⟨3, by decide, by decide⟩ ?_
    rintro d ⟨hdvd, hnot⟩
    change d ∣ 15 at hdvd
    by_contra hlt
    interval_cases d
    all_goals first | (exfalso; exact hnot (by decide)) | (norm_num at hdvd)

private lemma tab_1 : tab 1 = [1, 2, 4, 3] := by
  change [1, 2, 4] ++ [sInf (cand [1, 2, 4])] = [1, 2, 4, 3]
  rw [sInf_cand_0]
  rfl

private lemma sInf_cand_1 : sInf (cand [1, 2, 4, 3]) = 8 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨by decide, by decide⟩
  · refine le_csInf ⟨8, by decide, by decide⟩ ?_
    rintro d ⟨hdvd, hnot⟩
    change d ∣ 8 at hdvd
    by_contra hlt
    interval_cases d
    all_goals first | (exfalso; exact hnot (by decide)) | (norm_num at hdvd)

private lemma tab_2 : tab 2 = [1, 2, 4, 3, 8] := by
  change tab 1 ++ [sInf (cand (tab 1))] = [1, 2, 4, 3, 8]
  rw [tab_1, sInf_cand_1]
  rfl

def H1 : Prop :=
  ∀ N : ℕ, N ≤ 3 → ∃ n : ℕ, 1 ≤ n ∧ N ≤ (b n).primeFactorsList.length

def H2 : Prop :=
  ∀ N : ℕ, 3 < N → ∃ n : ℕ, 1 ≤ n ∧ N ≤ (b n).primeFactorsList.length

theorem H1_holds : H1 := by
  intro N hN
  have h8 : ∃ n : ℕ, 1 ≤ n ∧ b n = 8 :=
    OMA.GreedyDivisorWalk.seen_iff_value.mp ⟨2, by rw [tab_2]; decide⟩
  obtain ⟨n, hn, hbn⟩ := h8
  refine ⟨n, hn, ?_⟩
  rw [hbn]
  have hlen : (8 : ℕ).primeFactorsList.length = 3 := by
    change ArithmeticFunction.cardFactors 8 = 3
    rw [show (8 : ℕ) = 2 * (2 * 2) by norm_num,
      ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num),
      ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num),
      ArithmeticFunction.cardFactors_apply_prime (by norm_num : (2 : ℕ).Prime)]
  omega

theorem main : H1 → H2 → OMA.R_oeis_a256557_R1.H2 := by
  intro h1 h2 N
  rcases Nat.lt_or_ge 3 N with h | h
  · exact h2 N h
  · exact h1 N h

end OMA.R_oeis_a256557_R1_H2_R1
