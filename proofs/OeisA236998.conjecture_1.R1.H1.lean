import OMAReductions.R_OeisA236998_conjecture_1_R1

-- Step OeisA236998.conjecture_1.R1.H1: hypothesis H1 of reduction OeisA236998.conjecture_1.R1
-- Credit: @dogaozden (original proof); this is a shorter version of it. Each n in [9, 100] has some
-- k ≤ (n - 1) / 2 with φ k * φ (n - k) = r * r; `decide` checks each (k, r).

theorem q {n : ℕ} (k r : ℕ)
    (h : k ∈ Finset.Icc 1 ((n - 1) / 2) ∧ k.totient * (n - k).totient = r * r := by decide) :
    0 < OeisA236998.a n :=
  Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨k, h.1, by rw [if_pos ⟨r, h.2⟩]; norm_num⟩

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_OeisA236998_conjecture_1_R1.H1 := by
  intro n _ _
  interval_cases n
  exacts [q 1 2, q 2 2, q 1 2, q 2 2, q 1 2, q 2 2, q 5 4, q 7 6, q 5 4, q 1 4, q 2 4, q 4 4,
    q 6 4, q 3 6, q 3 4, q 4 4, q 6 6, q 6 4, q 3 4, q 4 4, q 12 8, q 3 6, q 4 6, q 14 6, q 1 4,
    q 2 4, q 1 4, q 2 4, q 5 8, q 1 6, q 2 6, q 8 8, q 1 4, q 2 4, q 16 12, q 6 6, q 5 8, q 7 12,
    q 10 12, q 8 8, q 1 4, q 2 4, q 17 16, q 7 12, q 5 8, q 3 8, q 4 8, q 8 8, q 3 6, q 1 6, q 2 6,
    q 6 6, q 1 4, q 2 4, q 7 12, q 1 6, q 2 6, q 11 20, q 3 8, q 4 8, q 12 12, q 6 8, q 3 8, q 4 8,
    q 10 12, q 6 8, q 1 6, q 2 6, q 1 6, q 2 6, q 5 12, q 16 16, q 5 12, q 8 12, q 3 8, q 4 8,
    q 7 12, q 1 8, q 2 8, q 7 18, q 16 24, q 5 16, q 7 12, q 14 12, q 8 16, q 3 12, q 4 12,
    q 16 16, q 6 12, q 3 12, q 3 8, q 4 8]
