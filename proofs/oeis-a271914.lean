import OMAStatements.S_oeis_a271914
open Finset OMA.S_oeis_a271914

-- Refutes the fourth conjecture at n = 6, k = 12: a 17-point good subset of the 6 x 12 grid
-- (row 0 minus columns 0, 8, 11, plus columns 0 and 11 in rows 1, 2, 4, 5), checked by the kernel.
open Classical in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a271914.main) := fun h =>
  absurd ((h.2.2.2 6 12 (by simp) ⟨3, rfl⟩ le_rfl).trans' (le_sup ((mem_filter_univ
    (filter (fun p => (p.1 = 0 ↔ p.2 + 1 > 1) ∧ p.2 ≠ 8 ∧ p.1 ≠ 3) univ)).2
      (by unfold Good collinear; decide +kernel)))) (by decide)
