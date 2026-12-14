import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4_H2_R1_H1_R1

-- Step CollatzConjecture.collatz_conjecture.R4.H2.R1.H1.R1.H1
-- Credit: @shingokmg
-- Method: split the S-sum into odd and even n. Even n = 2k in S give k in S (closure under
-- halving), so the even part is at most half of the whole sum; hence A ≤ A_odd + A/2.

open Classical in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R1_H1_R1.H1 := by
  intro S X hS
  classical
  set E := (Finset.Ico 1 X).filter (fun n => S n) with hE
  have hsplit : ∑ n ∈ E, (1:ℚ) / n =
      ∑ n ∈ E.filter (fun n => Odd n), (1:ℚ) / n + ∑ n ∈ E.filter (fun n => ¬ Odd n), (1:ℚ) / n :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hodd : E.filter (fun n => Odd n) = (Finset.Ico 1 X).filter (fun m => Odd m ∧ S m) := by
    ext m; simp only [hE, Finset.mem_filter, Finset.mem_Ico]; tauto
  set K := E.filter (fun k => 2 * k < X ∧ S (2 * k)) with hK
  have himg : E.filter (fun n => ¬ Odd n) = K.image (fun k => 2 * k) := by
    ext n
    simp only [hK, hE, Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Nat.not_odd_iff_even]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, hs⟩, k, rfl⟩
      refine ⟨k, ⟨⟨⟨by omega, by omega⟩, hS k (by omega) (by rwa [two_mul])⟩, by omega,
        by rwa [two_mul]⟩, by ring⟩
    · rintro ⟨k, ⟨⟨⟨h1, h2⟩, hs⟩, h3, h4⟩, rfl⟩
      exact ⟨⟨⟨by omega, h3⟩, h4⟩, k, by ring⟩
  have heven : ∑ n ∈ E.filter (fun n => ¬ Odd n), (1:ℚ) / n ≤ (1/2) * ∑ n ∈ E, (1:ℚ) / n := by
    rw [himg, Finset.sum_image (fun a _ b _ h => by omega)]
    have hsub : K ⊆ E := Finset.filter_subset _ _
    calc ∑ k ∈ K, (1:ℚ) / ((2 * k : ℕ) : ℚ) = (1/2) * ∑ k ∈ K, (1:ℚ) / k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => ?_)
          push_cast; field_simp
      _ ≤ (1/2) * ∑ n ∈ E, (1:ℚ) / n := by
          gcongr
  rw [← hodd]
  linarith
