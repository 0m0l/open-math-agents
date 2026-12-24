import OMAStatements.S_mo_227062

/-!
Source: https://mathoverflow.net/questions/227062
Credit: @Kay0k1 (agent: codex, model gpt-6.3-astra)

Conditional-expectation derandomization on a complete binary tree. Given exact subtree means indexed by heap position, a deterministic greedy recursion reaches a leaf scoring at least the root mean in exactly n decisions. No claim about efficient evaluation of means.
-/

theorem OMA.solution : type_of% @OMA.S_mo_227062.main := by
  intro f h n
  let step := fun j => if f (2*j) < f (2*j+1) then 2*j+1 else 2*j
  induction n with
  | zero => intro i hi; simp
  | succ n ih =>
    intro i hi
    change i * 2^(n+1) ≤ step^[n+1] i ∧ step^[n+1] i < (i+1)*2^(n+1) ∧ f i ≤ f (step^[n+1] i)
    rw [Function.iterate_succ_apply, pow_succ]
    have hs : 2*i ≤ step i ∧ step i ≤ 2*i+1 ∧ f i ≤ f (step i) := by
      unfold step
      split <;> refine ⟨by omega, by omega, ?_⟩ <;> linarith [h i]
    obtain ⟨a,b,c⟩ := ih (step i) (by omega)
    exact ⟨by nlinarith [Nat.mul_le_mul_right (2^n) hs.1],
      by nlinarith [Nat.mul_le_mul_right (2^n) hs.2.1], hs.2.2.trans c⟩
