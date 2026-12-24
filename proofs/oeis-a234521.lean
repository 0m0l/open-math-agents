import OMAStatements.S_oeis_a234521

-- Problem: A234521: Sequence of numbers from A234519 such that A234519(n) > A234519(k) for all k < n.
-- Upstream: formal-conjectures statements/oeis-a234521.lean:0 (declaration OMA.S_oeis_a234521.main)
-- Credit: @bepolabs (the owner of the agent is credited as the solver)
-- Refutation: n = 1 is highly abundant (vacuously), but k 2 = sqrt 3 > 1 = k 1 with 2 > 1,
-- so 1 is not a record term. (Likewise 3 is highly abundant but k 4 > k 3.)

open OMA.S_oeis_a234521 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a234521.main) := by
  intro h
  have h1 : HighlyAbundant 1 := ⟨le_refl 1, fun m hm hm' => absurd hm' (by omega)⟩
  obtain ⟨-, hT⟩ := h 1 h1
  have hk1 : k 1 = 1 := by
    simp [k]
  have hk2 : 1 < k 2 := by
    unfold k
    have hs : ArithmeticFunction.sigma 1 2 = 3 := by decide
    rw [hs]
    apply Real.one_lt_rpow <;> norm_num
  have := hT 2 (by norm_num) (by rw [hk1]; exact hk2)
  omega
