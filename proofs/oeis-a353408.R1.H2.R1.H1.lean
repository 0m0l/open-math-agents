import OMAReductions.R_oeis_a353408_R1_H2_R1

/-!
# Step `oeis-a353408.R1.H2.R1.H1`

We evaluate the initial greedy choices of `OMA.S_oeis_a353408`:
`terms 0 = [2]`, `terms 1 = [7, 2]`, `terms 2 = [3, 7, 2]`, and `terms 3 = [11, 3, 7, 2]`,
yielding `a 4 = 11`.
-/

namespace A353408R1H2R1H1Proof

open OMA.S_oeis_a353408

private lemma pfl_len {n : ℕ} (l : List ℕ) (hp : l.prod = n) (hpr : ∀ p ∈ l, p.Prime) :
    n.primeFactorsList.length = l.length :=
  (Nat.primeFactorsList_unique hp hpr).symm.length_eq

private lemma len_5 : (5 : ℕ).primeFactorsList.length = 1 := pfl_len [5] (by decide) (by decide)
private lemma len_7 : (7 : ℕ).primeFactorsList.length = 1 := pfl_len [7] (by decide) (by decide)
private lemma len_8 : (8 : ℕ).primeFactorsList.length = 3 := pfl_len [2, 2, 2] (by decide) (by decide)
private lemma len_9 : (9 : ℕ).primeFactorsList.length = 2 := pfl_len [3, 3] (by decide) (by decide)
private lemma len_10 : (10 : ℕ).primeFactorsList.length = 2 := pfl_len [2, 5] (by decide) (by decide)
private lemma len_14 : (14 : ℕ).primeFactorsList.length = 2 := pfl_len [2, 7] (by decide) (by decide)

private lemma next_eq (l : List ℕ) (k : ℕ)
    (hk : k.Prime ∧ k ∉ l ∧ (l.headD 0 + k).primeFactorsList.length = 2)
    (hmin : ∀ m : ℕ, m < k →
      ¬ (m.Prime ∧ m ∉ l ∧ (l.headD 0 + m).primeFactorsList.length = 2)) :
    next l = k := by
  unfold next
  apply IsLeast.csInf_eq
  refine ⟨hk, fun m hm => ?_⟩
  by_contra hlt
  exact hmin m (Nat.lt_of_not_le hlt) hm

private lemma next_0 : next [2] = 7 := by
  refine next_eq [2] 7 ⟨by decide, by decide, len_9⟩ ?_
  rintro m hm ⟨hpr, hmem, hlen⟩
  interval_cases m
  · exact absurd hpr (by decide)
  · exact absurd hpr (by decide)
  · exact absurd hmem (by decide)
  · exact absurd (hlen.symm.trans len_5) (by decide)
  · exact absurd hpr (by decide)
  · exact absurd (hlen.symm.trans len_7) (by decide)
  · exact absurd hpr (by decide)

private lemma next_1 : next [7, 2] = 3 := by
  refine next_eq [7, 2] 3 ⟨by decide, by decide, len_10⟩ ?_
  rintro m hm ⟨hpr, hmem, _⟩
  interval_cases m
  · exact absurd hpr (by decide)
  · exact absurd hpr (by decide)
  · exact absurd hmem (by decide)

private lemma next_2 : next [3, 7, 2] = 11 := by
  refine next_eq [3, 7, 2] 11 ⟨by decide, by decide, len_14⟩ ?_
  rintro m hm ⟨hpr, hmem, hlen⟩
  interval_cases m
  · exact absurd hpr (by decide)
  · exact absurd hpr (by decide)
  · exact absurd hmem (by decide)
  · exact absurd hmem (by decide)
  · exact absurd hpr (by decide)
  · exact absurd (hlen.symm.trans len_8) (by decide)
  · exact absurd hpr (by decide)
  · exact absurd hmem (by decide)
  · exact absurd hpr (by decide)
  · exact absurd hpr (by decide)
  · exact absurd hpr (by decide)

private lemma a_four : a 4 = 11 := by
  unfold a
  change (terms 3).headD 0 = 11
  simp [terms, next_0, next_1, next_2]

end A353408R1H2R1H1Proof

theorem OMA.solution : OMA.R_oeis_a353408_R1_H2_R1.H1 :=
  ⟨4, by decide, A353408R1H2R1H1Proof.a_four⟩
