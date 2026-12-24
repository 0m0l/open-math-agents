import OMAStatements.S_mo_169297
import Mathlib

open OMA.S_mo_169297

namespace OMA.P_mo_169297
open Finset

variable {n d k : ℕ}

lemma moves_pos (d k : ℕ) : (0:ℝ) < (moves d k : ℝ) := by
  unfold moves
  exact_mod_cast Fintype.card_pos

lemma surv01 (t : ℕ) (x : Config n d k) : 0 ≤ survival t x ∧ survival t x ≤ 1 := by
  induction t generalizing x with
  | zero => simp only [survival]; split_ifs <;> norm_num
  | succ t ih =>
    simp only [survival]
    split_ifs
    · norm_num
    · refine ⟨div_nonneg (sum_nonneg fun m _ => (ih _).1) (moves_pos d k).le,
        (div_le_one (moves_pos d k)).2 ?_⟩
      exact (sum_le_sum fun m _ => (ih (advance x m)).2).trans (by simp [moves])

lemma surv_add (W : ℝ) (t : ℕ) (hW : ∀ y : Config n d k, survival t y ≤ W)
    (r : ℕ) (x : Config n d k) : survival (r + t) x ≤ survival r x * W := by
  induction r generalizing x with
  | zero =>
    by_cases h : adjacent x
    · cases t <;> simp [survival, h]
    · simpa [survival, h] using hW x
  | succ r ih =>
    rw [Nat.add_right_comm]
    simp only [survival]
    split_ifs
    · simp
    · rw [div_mul_eq_mul_div, sum_mul]
      exact div_le_div_of_nonneg_right (sum_le_sum fun m _ => ih _) (moves_pos d k).le

lemma bounds (q : ℝ) (m : ℕ) (hq : q < 1) (hW : ∀ y : Config n d k, survival m y ≤ q)
    (x : Config n d k) :
    Summable (survival · x) ∧ ∑' t, survival t x ≤ partialMean m x / (1 - q) := by
  have h : ∀ N, ∑ t ∈ range N, survival t x ≤ partialMean m x / (1 - q) := fun N => by
    rw [le_div_iff₀ (sub_pos.2 hq)]
    have h1 : ∑ t ∈ range N, survival t x ≤ ∑ t ∈ range (m + N), survival t x :=
      sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left _ _))
        fun t _ _ => (surv01 t x).1
    have h2 : ∑ t ∈ range N, survival (m + t) x ≤ (∑ t ∈ range N, survival t x) * q := by
      rw [sum_mul]
      exact sum_le_sum fun t _ => by rw [add_comm]; exact surv_add q m hW t x
    rw [sum_range_add] at h1
    unfold partialMean
    linarith
  exact ⟨summable_of_sum_range_le (fun t => (surv01 t x).1) h,
    Real.tsum_le_of_sum_range_le (fun t => (surv01 t x).1) h⟩

lemma reach (c : ℕ) (x : Config n d k)
    (hx : ∑ j, (shift (x 1) 0 true j - x 0 j).val ≤ c) :
    survival c x ≤ 1 - (1/(moves d k:ℝ))^c := by
  have hM := moves_pos d k
  have h1 : (1:ℝ) ≤ moves d k := by unfold moves; exact_mod_cast Fintype.card_pos
  induction c generalizing x with
  | zero =>
    have : adjacent x := ⟨0, 1, Fin.zero_ne_one, 0, true, funext fun j =>
      (sub_eq_zero.1 ((ZMod.val_eq_zero _).1
        (sum_eq_zero_iff.1 (Nat.le_zero.1 hx) j (mem_univ j)))).symm⟩
    simp [survival, this]
  | succ c ih =>
    by_cases ha : adjacent x
    · simpa [survival, ha] using inv_le_one_of_one_le₀ (one_le_pow₀ (n := c+1) h1)
    obtain ⟨j0, hj0⟩ : ∃ j, shift (x 1) 0 true j - x 0 j ≠ 0 := by
      by_contra! h
      exact ha ⟨0, 1, Fin.zero_ne_one, 0, true, funext fun j => (sub_eq_zero.1 (h j)).symm⟩
    have h := ih (advance x (0, j0, true)) (by
      have e : advance x (0, j0, true) 1 = x 1 := Function.update_of_ne Fin.zero_ne_one.symm _ _
      have key : (shift (x 1) 0 true j0 - (x 0 j0 + 1)).val <
          (shift (x 1) 0 true j0 - x 0 j0).val := by
        rw [← sub_sub]
        exact (Fin.sub_one_lt_iff (n := n+1)).2 (Fin.pos_iff_ne_zero.2 hj0)
      refine Nat.le_of_lt_succ (lt_of_lt_of_le (sum_lt_sum (fun j _ => ?_) ⟨j0, mem_univ _, ?_⟩) hx)
      · rw [e]
        by_cases hj : j = j0
        · subst hj
          simpa [advance, shift] using key.le
        · simp [advance, shift, hj]
      · rw [e]
        simpa [advance, shift] using key)
    have hs := single_le_sum (f := fun m => 1 - survival c (advance x m))
      (fun m _ => sub_nonneg.2 (surv01 _ _).2) (mem_univ (0, j0, true))
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_one] at hs
    change _ ≤ (moves d k : ℝ) - _ at hs
    simp only [survival, if_neg ha]
    rw [div_le_iff₀ hM, pow_succ, sub_mul, mul_assoc, one_div_mul_cancel hM.ne']
    linarith

lemma tail_eq (t : ℕ) (x : Config n d k) : tail t x = survival t x := by
  induction t generalizing x with
  | zero => simp [tail, pathSafe, survival]
  | succ t ih =>
    by_cases h : adjacent x
    · simp [tail, pathSafe, survival, h]
    · simp only [survival, if_neg h, ← ih, tail]
      rw [pow_succ, ← sum_div, div_div, ← (Fin.consEquiv fun _ => Move d k).sum_comp,
        Fintype.sum_prod_type]
      simp [pathSafe, h, Fin.consEquiv]

end OMA.P_mo_169297

open OMA.P_mo_169297 Finset

theorem OMA.solution : type_of% @OMA.S_mo_169297.main := by
  intro n d k
  have hu : 0 < unitError n d k := pow_pos (one_div_pos.2 (moves_pos d k)) _
  have hB : ∀ y : Config n d k, survival (block n d) y ≤ 1 - unitError n d k := fun y =>
    reach _ y ((sum_le_sum fun j _ => (ZMod.val_lt _).le).trans (by simp [block]))
  have hmean : ∀ x : Config n d k, mean x = ∑' t, survival t x := fun x =>
    tsum_congr (tail_eq · x)
  refine ⟨tail_eq, fun j x => ?_, fun m hm => ?_⟩
  · have h := bounds _ _ (sub_lt_self 1 hu) hB x
    rw [hmean]
    refine ⟨h.1.sum_le_tsum _ fun t _ => (surv01 t x).1, ?_⟩
    rw [← h.1.sum_add_tsum_nat_add (j*block n d)]
    refine add_le_add le_rfl ?_
    have hq : 0 ≤ 1 - unitError n d k := (surv01 _ x).1.trans (hB x)
    have hj : ∀ i t, survival (t + i*block n d) x ≤ survival t x * (1 - unitError n d k)^i := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        intro t
        rw [add_one_mul, ← add_assoc, pow_succ, ← mul_assoc]
        exact (surv_add _ _ hB _ x).trans (mul_le_mul_of_nonneg_right (ih t) hq)
    refine (((summable_nat_add_iff _).2 h.1).tsum_le_tsum (hj j) (h.1.mul_right _)).trans ?_
    rw [tsum_mul_right, mul_comm]
    refine mul_le_mul_of_nonneg_left (h.2.trans ?_) (pow_nonneg hq j)
    rw [sub_sub_cancel]
    exact div_le_div_of_nonneg_right
      ((sum_le_sum fun t _ => (surv01 t x).2).trans (by simp)) hu.le
  · intro q a
    have hWq : ∀ y : Config n d k, survival m y ≤ q := fun y => le_sup' (survival m) (mem_univ y)
    have hqlt : q < 1 := (sup'_lt_iff _).2 fun y _ =>
      ((antitone_nat_of_succ_le (f := (survival · y)) (fun t =>
        (surv_add 1 1 (fun z => (surv01 1 z).2) t y).trans_eq (mul_one _)) hm).trans
        (hB y)).trans_lt (sub_lt_self 1 hu)
    have h := bounds q m hqlt hWq
    refine ⟨hqlt, sup'_le _ _ fun y _ => ?_, sup'_le _ _ fun y _ => ?_⟩
    · refine le_trans ?_ (le_sup' mean (mem_univ y))
      rw [hmean]
      exact (h y).1.sum_le_tsum _ fun t _ => (surv01 t y).1
    · rw [hmean]
      exact (h y).2.trans (div_le_div_of_nonneg_right (le_sup' (partialMean m) (mem_univ y))
        (sub_pos.2 hqlt).le)
