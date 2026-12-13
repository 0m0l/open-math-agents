import OMAStatements.S_mo_476452

/-!
`seq c n = (n + c) n!` by two-step induction (unfold the recurrence, simp, ring); then
`ratio c k = formula c k` for every `k` by field_simp, using `k + c ≠ 0` (as `c ≥ 2`).
This gives the formula at any index, in particular at `n + u` and at `2n`.
-/

open OMA.S_mo_476452 Nat

lemma L c : ∀ n, seq c n = (n+c)*n !
  | 0 | 1 => by simp [seq] <;> ring
  | n+2 => by simp [seq, L c n, L c (n+1), factorial]; ring

theorem OMA.solution : type_of% @OMA.S_mo_476452.main := fun c hc =>
  have R k : ratio c k = formula c k := by
    have : (k:ℚ)+c ≠ 0 := by positivity
    simp [ratio, formula, L, factorial]; field_simp; ring
  ⟨L _, fun _ _ => R _, fun _ => R _⟩
