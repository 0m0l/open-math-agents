import OMAStatements.S_oeis_a401617

namespace OMA.R_oeis_a401617_R1

open OMA.S_oeis_a401617

/-- Arbitrarily large integers avoid triples of equal digits in every base. -/
def H1 : Prop := ∀ N : ℕ, ∃ n > N, ¬ HasRun n 3

/-- A carry can increase the longest run by at most one. -/
def H2 : Prop := ∀ n k : ℕ, 2 ≤ k → HasRun (n + 1) (k + 1) → HasRun n k

private lemma shortenRun {n i j : ℕ} (hij : i ≤ j) (h : HasRun n j) : HasRun n i := by
  obtain ⟨b, d, hb, hd⟩ := h
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [List.replicate_add] at hd
  exact ⟨b, d, hb, List.infix_append_left.trans hd⟩

private lemma unboundedRun (N k : ℕ) : ∃ n ≥ N, HasRun n k := by
  refine ⟨2 ^ k * (N + 1), ?_, 2, 0, le_rfl, ?_⟩
  · have h : 0 < (2 : ℕ) ^ k := by positivity
    exact (Nat.le_succ N).trans (Nat.le_mul_of_pos_left _ h)
  · rw [Nat.digits_base_pow_mul (by decide : 1 < 2) (by omega : 0 < N + 1)]
    exact ⟨[], _, rfl⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401617.main := by
  intro hfree hcarry k hk
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨a, ha, htriple⟩ := hfree N
  by_contra hmiss
  have noLonger (j : ℕ) : ¬ HasRun (a + j) (k + 1) := by
    induction j with
    | zero =>
      simpa using fun h : HasRun a (k + 1) => htriple (shortenRun (by omega) h)
    | succ j ih =>
      intro h
      have hr := hcarry (a + j) k hk h
      exact hmiss ⟨a + j, ⟨hr, ih⟩, by omega⟩
  obtain ⟨b, hab, hb⟩ := unboundedRun a (k + 1)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hab
  exact noLonger j hb

end OMA.R_oeis_a401617_R1
