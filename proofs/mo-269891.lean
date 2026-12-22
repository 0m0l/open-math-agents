import OMAStatements.S_mo_269891
import Mathlib

open Polynomial

theorem OMA.tp_eq (n s : ℕ) (hs : s < n) (a : ℂ) (ha : a ^ n = a ^ s + 1) :
    ∀ k, OMA.S_mo_269891.trinomialPower n s hs a k = a ^ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [OMA.S_mo_269891.trinomialPower]
    split_ifs with hk
    · rw [ih (k - n + s) (by omega), ih (k - n) (by omega)]
      conv_rhs => rw [show k = (k - n) + n from by omega, pow_add, ha]
      ring
    · rfl

theorem OMA.solution : type_of% @OMA.S_mo_269891.main := by
  intro n s i j hs hj f g
  have hf' : f = X ^ n - (X ^ s + 1) := by simp only [f]; ring
  have hlt : natDegree (X ^ s + 1 : ℂ[X]) < natDegree (X ^ n : ℂ[X]) := by
    rw [natDegree_X_pow]
    calc _ ≤ s := by compute_degree <;> try simp
      _ < n := hs
  have hfm : f.Monic := by
    rw [hf']
    apply monic_X_pow_sub
    calc degree (X ^ s + 1 : ℂ[X]) ≤ s := by compute_degree <;> first | exact le_rfl | simp
      _ < n := by exact_mod_cast hs
  have hfdeg : f.natDegree = n := by
    rw [hf', natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  have hgdeg : g.natDegree ≤ i := by
    simp only [g]; compute_degree; all_goals omega
  have key := resultant_eq_prod_eval f g i hgdeg (IsAlgClosed.splits f)
  rw [hfdeg, hfm.leadingCoeff, one_pow, one_mul] at key
  rw [key]
  congr 1
  apply Multiset.map_congr rfl
  intro a ha
  have hr : f.eval a = 0 := (mem_roots hfm.ne_zero).1 ha
  simp [f] at hr
  simp [g, OMA.tp_eq n s hs a (by linear_combination hr)]
