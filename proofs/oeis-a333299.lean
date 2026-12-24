import OMAStatements.S_oeis_a333299
import Mathlib

-- Same argument as the merged proof: count words by the state of `run`, prove the order-4
-- recurrence for every state by induction (`vec_rec`), and transfer it to `a`.

namespace A333299Aux
open OMA.S_oeis_a333299 Finset

lemma run_none (l : List Move) : run l none = none := by
  induction l <;> simp_all [run, next]

open Classical in
noncomputable def F (k : ℕ) (s : State) : ℚ :=
  ∑ w : Fin k → Move, if run (List.ofFn w) s ≠ none then 1 else 0

lemma sum_cons_split (k : ℕ) (g : (Fin (k + 1) → Move) → ℚ) :
    ∑ x, g x = ∑ m : Move, ∑ w : Fin k → Move, g (Fin.cons (α := fun _ => Move) m w) :=
  (Equiv.sum_comp (Fin.consEquiv fun _ => Move) g).symm.trans (Fintype.sum_prod_type _)

lemma F_succ (k : ℕ) (s : State) : F (k + 1) s = ∑ m : Move, F k (next s m) := by
  unfold F
  rw [sum_cons_split]
  refine sum_congr rfl fun m _ => sum_congr rfl fun w _ => ?_
  rw [List.ofFn_cons]
  rfl

def cnt : ℕ → State → ℕ
  | 0, none => 0
  | 0, some _ => 1
  | _ + 1, none => 0
  | k + 1, some t => ∑ m : Move, cnt k (next (some t) m)

lemma F_eq (k : ℕ) : ∀ s : State, F k s = (cnt k s : ℚ) := by
  induction k with
  | zero => rintro (_ | t) <;> simp [F, run, cnt]
  | succ k ih =>
    rintro (_ | t)
    · simp [F, run_none, cnt]
    · simp [F_succ, ih, cnt]

lemma vec_rec (h : ℕ) : ∀ s : State, cnt (h + 4) s
    = 8 * cnt (h + 3) s + 12 * cnt (h + 2) s + 8 * cnt (h + 1) s + 2 * cnt h s := by
  induction h with
  | zero => decide +kernel
  | succ h ih =>
    rintro (_ | t)
    · rfl
    show (∑ m : Move, cnt (h + 4) (next (some t) m))
      = 8 * (∑ m : Move, cnt (h + 3) (next (some t) m))
        + 12 * (∑ m : Move, cnt (h + 2) (next (some t) m))
        + 8 * (∑ m : Move, cnt (h + 1) (next (some t) m))
        + 2 * (∑ m : Move, cnt h (next (some t) m))
    simp only [mul_sum, ← sum_add_distrib, ih]

lemma a_succ (k : ℕ) : a (k + 1) = ((∑ m : Move, cnt k (some m) : ℕ) : ℚ) := by
  unfold a
  rw [sum_cons_split, Nat.cast_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [← F_eq]
  exact sum_congr rfl fun w _ => by rw [List.ofFn_cons]; exact if_congr Iff.rfl rfl rfl

lemma a_rec (h : ℕ) : a (h + 5) = 8 * a (h + 4) + 12 * a (h + 3) + 8 * a (h + 2) + 2 * a (h + 1) := by
  simp only [a_succ, vec_rec, sum_add_distrib, ← mul_sum]
  push_cast
  ring

end A333299Aux

open OMA.S_oeis_a333299 A333299Aux PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a333299.main := by
  have v : a 0 = 1 ∧ a 1 = 12 ∧ a 2 = 114 ∧ a 3 = 1068 ∧ a 4 = 10011 := by
    norm_num [a_succ, show (∑ m : Move, cnt 0 (some m)) = 12 ∧ (∑ m : Move, cnt 1 (some m)) = 114 ∧
      (∑ m : Move, cnt 2 (some m)) = 1068 ∧ (∑ m : Move, cnt 3 (some m)) = 10011 by decide +kernel]
    simp [a, canonical]
  refine ⟨(eq_mul_inv_iff_mul_eq (by norm_num [denominator])).2 ?_, fun n hn => ?_⟩
  · rw [generatingFunction, denominator, show (1 + X : ℚ⟦X⟧) ^ 4 = X ^ 0 + X ^ 1 * 4 + X ^ 2 * 6 + X ^ 3 * 4 + X ^ 4 by ring,
      show (1 - 8 * X - 12 * X ^ 2 - 8 * X ^ 3 - 2 * X ^ 4 : ℚ⟦X⟧) =
        X ^ 0 - X ^ 1 * 8 - X ^ 2 * 12 - X ^ 3 * 8 - X ^ 4 * 2 by ring]
    ext n
    simp only [mul_sub, ← mul_assoc, map_add, map_sub, ← map_ofNat C, coeff_mul_C,
      coeff_mul_X_pow', coeff_X_pow, coeff_mk]
    rcases n with _ | _ | _ | _ | _ | n <;> simp [v, a_rec] <;> ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    simpa using a_rec m
