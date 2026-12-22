import OMAStatements.S_oeis_a080674

-- Shorter proof by @MMexicann.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a080674.lean#L14-L14 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a080674.lean#L55-L61 (via LTS Wiki)
open Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a080674.main := by
  let good (l : List ℕ) := ∀ d ∈ l, d ∉ ({0, 1, 2, 3, 4, 5} : Finset ℕ)
  let S (n : ℕ) := (range (10 ^ n)).filter fun m => m ≠ 0 ∧ good (Nat.digits 10 m)
  have step (d l) : good (d :: l) ↔ 6 ≤ d ∧ good l := by
    simp only [good, List.mem_cons, forall_eq_or_imp, mem_insert, mem_singleton]
    exact and_congr (by omega) Iff.rfl
  intro n
  change (S n).card = _
  suffices 3 * (S n).card + 4 = 4 * 4 ^ n by omega
  induction n with
  | zero => rfl
  | succ n ih =>
    -- Removing the units digit leaves any admissible prefix, including zero.
    let T := (range (10 ^ n)).filter fun m => good (Nat.digits 10 m)
    have t : T = insert 0 (S n) := by
      ext m; by_cases h : m = 0 <;> simp [S, T, h, good]
    have e : (S (n + 1)).card = (T ×ˢ Ico 6 10).card := by
      refine card_bij (fun m _ => (m / 10, m % 10)) ?_ ?_ ?_ <;>
        simp only [S, T, mem_filter, mem_product, mem_Ico, mem_range, pow_succ,
          Prod.forall, Prod.mk.injEq, exists_prop]
      · rintro m ⟨hl, hm, hd⟩
        rw [Nat.digits_eq_cons_digits_div (by decide) hm, step] at hd
        exact ⟨⟨by omega, hd.2⟩, by omega⟩
      · intros; omega
      · rintro q d ⟨⟨hq, hd⟩, h⟩
        refine ⟨d + 10 * q, ⟨by omega, by omega, ?_⟩, by omega⟩
        rw [Nat.digits_add 10 (by decide) d q h.2 (.inl (by omega)), step]
        exact ⟨h.1, hd⟩
    rw [e, card_product, show (Ico 6 10 : Finset ℕ).card = 4 by decide, t,
      card_insert_of_notMem (by simp [S]), pow_succ]
    omega
