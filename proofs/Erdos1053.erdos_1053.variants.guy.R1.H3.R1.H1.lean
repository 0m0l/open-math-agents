import OMAReductions.R_Erdos1053_erdos_1053_variants_guy_R1_H3_R1

/-! Odd square multiperfect numbers below an explicit cutoff.

Fix an odd `k ≥ 3` and take the bound `M` given by the hypothesis. An element of the set is an
odd square `n = r * r` with `σ 1 n = k * n`. Since `r * r` is odd, `r` is odd, so `r ≥ M` would
contradict the hypothesis. Hence `r < M` and `n < M * M`, so the set lies in `{i | i < M * M}`. -/

theorem OMA.solution : OMA.R_Erdos1053_erdos_1053_variants_guy_R1_H3_R1.H1 := by
  intro h k hk hodd
  obtain ⟨M, hM⟩ := h k hk hodd
  apply (Set.finite_lt_nat (M * M)).subset
  rintro n ⟨⟨-, hsig⟩, hn, ⟨r, rfl⟩⟩
  show r * r < M * M
  have hr : Odd r := (Nat.odd_mul.mp hn).1
  have hrM : r < M := by
    by_contra hge
    exact hM r (Nat.not_lt.mp hge) hr (by rw [sq]; simpa using hsig)
  exact Nat.mul_self_lt_mul_self hrM
