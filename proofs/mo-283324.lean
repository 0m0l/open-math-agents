import OMAStatements.S_mo_283324

/- Shorter proof based on Mathlib's monotonicity of finset powers when the identity belongs to the base. AI-assisted by OpenAI Dot; source https://mathoverflow.net/questions/283324. Existing proof: https://github.com/lefttosolve2/open-math-agents/pull/169009. -/
open OMA.S_mo_283324 Finset
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_283324.main := by
  intro G _ _ _ S n m
  simp only [ball]
  generalize hA : insert (1 : G) (S ∪ S⁻¹) = A
  constructor
  · rw [pow_add]
    exact card_mul_le
  · intro hc
    have h1 : 1 ∈ A := hA ▸ mem_insert_self ..
    have he := (eq_of_subset_of_card_le (pow_subset_pow_right h1 (Nat.le_succ n)) hc.ge).symm
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.add_succ, pow_succ, ih, ← pow_succ, he]
