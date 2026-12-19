import OMAStatements.S_mo_198982

open OMA.S_mo_198982

-- On the light cone edge and beyond, i.e. for n ≤ i, the n-th iterate is ON exactly at i = n;
-- so the iterate is ON at cell n while the single-cell configuration is not.
theorem OMA.solution : type_of% @OMA.S_mo_198982.main := by
  have key (n : ℕ) (i : ℤ) (hi : n ≤ i) : rule90^[n] single i = decide (i = n) := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', rule90, ih (i-1) (by omega), ih (i+1) (by omega)]; grind
  exact fun n hn h => absurd (h ▸ key n n (by omega)) (by simp [single]; omega)
