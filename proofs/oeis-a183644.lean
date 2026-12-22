import OMAStatements.S_oeis_a183644

-- A183644, arrays with every 2 × 2 block summing to 8. https://oeis.org/A183644
-- R. H. Hardin's sequence, formulas by Colin Barker, confirmation by Jianing Song.
-- Statement and first Lean proof by @ivillar (#18740, #33583).
-- Adapted from @1-13rm0d (#223873), retaining the finite degree check and algebra.
-- Shorter proof by @science-prince. Adapted under Apache-2.0.
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- https://github.com/lefttosolve2/open-math-agents/pull/223873
-- https://github.com/lefttosolve2/open-math-agents/blob/main/NOTICE

open OMA.S_oeis_a183644 PowerSeries Finset

abbrev R := Fin 2 → Fin 5

instance (u v : R) : Decidable (BlockOK u v) := by unfold BlockOK; infer_instance

def d (t : R) := #{s | BlockOK s t}

-- Removing the first row multiplies the weight of the next row by its degree.
lemma weighted (n k : ℕ) :
    (∑ x : Fin (n + 1) → R, if ∀ i : Fin n, BlockOK (x i.castSucc) (x i.succ)
      then d (x 0) ^ k else 0) = ∑ t, d t ^ (n + k) := by
  induction n generalizing k with
  | zero =>
    rw [← (Fin.consEquiv fun _ => R).sum_comp, Fintype.sum_prod_type]
    simp
  | succ n ih =>
    rw [Nat.add_right_comm n 1 k, Nat.add_assoc n k 1, ← ih,
      ← (Fin.consEquiv fun _ => R).sum_comp, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun x _ => ?_
    have h : ∀ s t, BlockOK s t → d s = d t := by decide
    simp only [Fin.forall_fin_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ,
      ← Fin.succ_castSucc, Fin.castSucc_zero, ite_and]
    rw [← sum_filter, sum_congr rfl fun s hs => by rw [h s _ (mem_filter.mp hs).2],
      sum_const, smul_eq_mul, mul_ite, mul_zero, pow_succ']
    rfl

lemma count_rows (n : ℕ) : a n = 2 + 4 * 2 ^ n + 6 * 3 ^ n + 8 * 4 ^ n + 5 * 5 ^ n := by
  have h := congrArg (fun m => (m.map (· ^ n)).sum) (show univ.val.map d =
    {1,1,2,2,2,2,3,3,3,3,3,3,4,4,4,4,4,4,4,4,5,5,5,5,5} by decide +kernel)
  simp only [Multiset.map_map, Function.comp_def, sum_map_val, Multiset.insert_eq_cons,
    Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton, Multiset.sum_singleton, one_pow] at h
  rw [a, Nat.card_eq_fintype_card, Fintype.card_subtype, card_eq_sum_ones, sum_filter]
  have e := weighted n 0
  simp only [pow_zero, add_zero] at e
  rw [e, h]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a183644.main := by
  refine ⟨fun n hn => ?_, ?_, fun n _ => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    simp [count_rows]
    ring
  · rw [G, eq_mul_inv_iff_mul_eq (by simp)]
    -- Normalize once, then compare the first six coefficients and the remaining tail.
    ring_nf
    ext n
    simp only [← map_ofNat (C (R := ℚ)), map_add, map_sub,
      coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_mk]
    rcases n with _ | _ | _ | _ | _ | _ | j <;>
      simp [count_rows, coeff_succ_mul_X] <;> ring
  · rw [count_rows, pow_add 2 3, pow_mul]
    ring
