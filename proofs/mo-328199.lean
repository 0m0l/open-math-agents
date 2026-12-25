import OMAStatements.S_mo_328199
import Mathlib

namespace OMA.P_mo_328199

open OMA.S_mo_328199

private lemma cartanA_symm (n : ℕ) : (cartanA n).transpose = cartanA n := by
  ext i j
  simp only [cartanA, Matrix.transpose_apply, Matrix.of_apply, eq_comm, or_comm]

private lemma cartanA_det (n : ℕ) : (cartanA n).det = (n : ℤ) + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [Matrix.det_isEmpty]
    | 1 => simp [cartanA, Matrix.det_fin_one]
    | 2 =>
      rw [Matrix.det_fin_two]
      simp [cartanA]
    | m + 3 =>
      rw [Matrix.det_succ_row_zero]
      have hterm : ∀ j : Fin (m + 3),
          (-1 : ℤ) ^ j.1 * cartanA (m + 3) 0 j * ((cartanA (m + 3)).submatrix Fin.succ j.succAbove).det =
          if j = 0 then 2 * (cartanA (m + 2)).det
          else if j = 1 then -(cartanA (m + 1)).det
          else 0 := by
        intro j
        by_cases hj0 : j = 0
        · subst hj0
          simp only [Fin.val_zero, pow_zero, one_mul, ↓reduceIte]
          have h00 : cartanA (m + 3) 0 0 = 2 := by simp [cartanA]
          have hsub : (cartanA (m + 3)).submatrix Fin.succ (0 : Fin (m + 3)).succAbove = cartanA (m + 2) := by
            ext r s
            simp only [Matrix.submatrix_apply, Fin.succAbove_zero, cartanA, Matrix.of_apply,
              Fin.succ_inj, Fin.val_succ]
            by_cases hrs : r = s <;> simp [hrs]
          rw [h00, hsub]
        · by_cases hj1 : j = 1
          · subst hj1
            have h01 : cartanA (m + 3) 0 1 = -1 := by simp [cartanA]
            have hsign : (-1 : ℤ) ^ (1 : Fin (m + 3)).1 = -1 := by simp
            rw [hsign, h01]
            simp only [hj0, ↓reduceIte]
            have hdet1 : ((cartanA (m + 3)).submatrix Fin.succ (1 : Fin (m + 3)).succAbove).det =
                -(cartanA (m + 1)).det := by
              rw [Matrix.det_succ_column_zero]
              have hlt01 : (0 : Fin (m + 2)).castSucc < (1 : Fin (m + 3)) := by
                simp [Fin.lt_iff_val_lt_val, Fin.val_one']
              rw [Finset.sum_eq_single (0 : Fin (m + 2))
                (fun r _ hr => by
                  have hval : cartanA (m + 3) r.succ ((1 : Fin (m + 3)).succAbove 0) = 0 := by
                    have h0eq : (1 : Fin (m + 3)).succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt _ _ hlt01
                    rw [h0eq]
                    dsimp only [cartanA, Matrix.of_apply]
                    have hrpos : 0 < r.1 := Nat.pos_of_ne_zero fun e => hr (Fin.ext e)
                    rw [if_neg (by intro e; have := congrArg Fin.val e; dsimp at this; omega),
                        if_neg (by dsimp; omega)]
                  simp only [Matrix.submatrix_apply, hval, mul_zero, zero_mul])
                (fun h => absurd (Finset.mem_univ _) h)]
              have h00 : cartanA (m + 3) (0 : Fin (m + 2)).succ ((1 : Fin (m + 3)).succAbove 0) = -1 := by
                have h0eq : (1 : Fin (m + 3)).succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt _ _ hlt01
                rw [h0eq]
                dsimp only [cartanA, Matrix.of_apply]
                rw [if_neg (by intro e; have := congrArg Fin.val e; simp [Fin.val_succ] at this),
                    if_pos (Or.inr (by simp [Fin.val_succ]))]
              have hsub2 : ((cartanA (m + 3)).submatrix Fin.succ (1 : Fin (m + 3)).succAbove).submatrix
                  (0 : Fin (m + 2)).succAbove Fin.succ = cartanA (m + 1) := by
                ext r s
                simp only [Matrix.submatrix_apply, Fin.succAbove_zero, cartanA, Matrix.of_apply,
                  Fin.val_succ, Fin.ext_iff]
                have hs : ((1 : Fin (m + 3)).succAbove s.succ).1 = s.1 + 2 := by
                  have hge : (1 : Fin (m + 3)) ≤ s.succ.castSucc := by
                    change 1 ≤ s.1 + 1; omega
                  simp [Fin.succAbove, hge]
                rw [hs]
                by_cases hrs : r.1 = s.1
                · simp [hrs]
                · rw [if_neg (by omega), if_neg hrs]; split_ifs <;> omega
              simp only [Matrix.submatrix_apply, Fin.val_zero, pow_zero, one_mul, h00, hsub2]; ring
            rw [hdet1]; ring
          · have hj2 : 2 ≤ j.1 := by
              have hne0 : j.1 ≠ 0 := fun e => hj0 (Fin.ext e)
              have hne1 : j.1 ≠ 1 := fun e => hj1 (Fin.ext e)
              omega
            have h0j : cartanA (m + 3) 0 j = 0 := by
              dsimp only [cartanA, Matrix.of_apply]
              rw [if_neg (by intro e; have := congrArg Fin.val e; dsimp at this; omega),
                  if_neg (by dsimp; omega)]
            simp [hj0, hj1, h0j]
      rw [Finset.sum_congr rfl fun j _ => hterm j]
      have h01 : (0 : Fin (m + 3)) ≠ 1 := by simp [Fin.ext_iff]
      rw [Finset.sum_eq_add (0 : Fin (m + 3)) 1 h01
        (fun j _ ⟨hj0, hj1⟩ => by simp [hj0, hj1])
        (fun h => absurd (Finset.mem_univ _) h)
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte, h01.symm]
      rw [ih (m + 2) (by omega), ih (m + 1) (by omega)]
      push_cast; ring

private lemma cartanA_qf_eq (n : ℕ) (x : Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, x i * (cartanA n i j : ℝ) * x j =
    match n with
    | 0 => 0
    | m + 1 => x 0 ^ 2 + (∑ i : Fin m, (x i.castSucc - x i.succ) ^ 2) + x (Fin.last m) ^ 2 := by
  cases n with
  | zero => simp
  | succ m =>
    have hdiag : ∀ i : Fin (m + 1), x i * (cartanA (m + 1) i i : ℝ) * x i = 2 * x i ^ 2 := by
      intro i; simp [cartanA]; ring
    have hoff : ∀ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (if i = j then (0 : ℝ) else x i * (cartanA (m + 1) i j : ℝ) * x j) =
        (if h : i.1 + 1 < m + 1 then -x i * x ⟨i.1 + 1, h⟩ else 0) +
        (if h : 0 < i.1 then -x i * x ⟨i.1 - 1, by omega⟩ else 0) := by
      intro i
      have h1 : ∀ j : Fin (m + 1),
          (if i = j then (0 : ℝ) else x i * (cartanA (m + 1) i j : ℝ) * x j) =
          (if h : i.1 + 1 < m + 1 then if j = ⟨i.1 + 1, h⟩ then -x i * x j else 0 else 0) +
          (if h : 0 < i.1 then if j = ⟨i.1 - 1, by omega⟩ then -x i * x j else 0 else 0) := by
        intro j
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte]
          have hno1 : ∀ (h : i.1 + 1 < m + 1), i ≠ ⟨i.1 + 1, h⟩ :=
            fun h e => by have := congrArg Fin.val e; dsimp at this; omega
          have hno2 : ∀ (h : 0 < i.1), i ≠ ⟨i.1 - 1, by omega⟩ :=
            fun h e => by have := congrArg Fin.val e; dsimp at this; omega
          by_cases h1 : i.1 + 1 < m + 1 <;> by_cases h2 : 0 < i.1
          · rw [dif_pos h1, dif_pos h2, if_neg (hno1 h1), if_neg (hno2 h2), add_zero]
          · rw [dif_pos h1, dif_neg h2, if_neg (hno1 h1), add_zero]
          · rw [dif_neg h1, dif_pos h2, if_neg (hno2 h2), add_zero]
          · rw [dif_neg h1, dif_neg h2, add_zero]
        · rw [if_neg hij]
          simp only [cartanA, Matrix.of_apply, if_neg hij]
          by_cases hsucc : i.1 + 1 = j.1
          · have hlt : i.1 + 1 < m + 1 := by omega
            have hj1 : j = ⟨i.1 + 1, hlt⟩ := Fin.ext hsucc.symm
            have hj2 : ¬ (0 < i.1 ∧ j = ⟨i.1 - 1, by omega⟩) := by rintro ⟨_, e⟩; have := congrArg Fin.val e; dsimp at this; omega
            rw [if_pos (Or.inl hsucc), dif_pos hlt, if_pos hj1]
            split_ifs with h0 heq
            · exact absurd ⟨h0, heq⟩ hj2
            · push_cast; ring
            · push_cast; ring
          · by_cases hpred : j.1 + 1 = i.1
            · have hpos : 0 < i.1 := by omega
              have hj2 : j = ⟨i.1 - 1, by omega⟩ := Fin.ext (by have := i.isLt; have := j.isLt; dsimp; omega)
              rw [if_pos (Or.inr hpred), dif_pos hpos, if_pos hj2]
              split_ifs with hlt heq
              · have := congrArg Fin.val heq; dsimp at this; omega
              · push_cast; ring
              · push_cast; ring
            · rw [if_neg (by tauto)]
              split_ifs <;> try (have := congrArg Fin.val ‹_›; dsimp at this; omega)
              all_goals (push_cast; ring)
      rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_add_distrib]
      congr 1
      · split_ifs with h
        · simp
        · simp
      · split_ifs with h
        · simp
        · simp
    have hsplit : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), x i * (cartanA (m + 1) i j : ℝ) * x j =
        (∑ i : Fin (m + 1), 2 * x i ^ 2) +
        (∑ i : Fin (m + 1), if h : i.1 + 1 < m + 1 then -x i * x ⟨i.1 + 1, h⟩ else 0) +
        (∑ i : Fin (m + 1), if h : 0 < i.1 then -x i * x ⟨i.1 - 1, by omega⟩ else 0) := by
      have : ∀ i : Fin (m + 1), ∑ j : Fin (m + 1), x i * (cartanA (m + 1) i j : ℝ) * x j =
          2 * x i ^ 2 + ∑ j : Fin (m + 1),
            (if i = j then (0 : ℝ) else x i * (cartanA (m + 1) i j : ℝ) * x j) := by
        intro i
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag i]
        congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), if_pos rfl, zero_add]
        apply Finset.sum_congr rfl; intro j hj
        rw [if_neg (Ne.symm (Finset.mem_erase.mp hj).1)]
      simp only [this, hoff, Finset.sum_add_distrib, add_assoc]
    rw [hsplit]
    have hs1 : ∑ i : Fin (m + 1), (if h : i.1 + 1 < m + 1 then -x i * x ⟨i.1 + 1, h⟩ else 0) =
        ∑ i : Fin m, -x i.castSucc * x i.succ := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, lt_self_iff_false, dite_false, add_zero]
      apply Finset.sum_congr rfl; intro i _
      have hi : i.1 + 1 < m + 1 := Nat.succ_lt_succ i.isLt
      simp only [Fin.val_castSucc, dif_pos hi]; rfl
    have hs2 : ∑ i : Fin (m + 1), (if h : 0 < i.1 then -x i * x ⟨i.1 - 1, by omega⟩ else 0) =
        ∑ i : Fin m, -x i.succ * x i.castSucc := by
      rw [Fin.sum_univ_succ, dif_neg (by simp : ¬(0 < (0 : Fin (m + 1)).1)), zero_add]
      apply Finset.sum_congr rfl; intro i _
      simp only [Fin.val_succ, dif_pos (Nat.succ_pos i.1), Nat.add_sub_cancel]; rfl
    have hsq : ∑ i : Fin m, (x i.castSucc - x i.succ) ^ 2 =
        (∑ i : Fin m, x i.castSucc ^ 2) + (∑ i : Fin m, x i.succ ^ 2) -
        2 * ∑ i : Fin m, x i.castSucc * x i.succ := by
      have : ∀ i : Fin m, (x i.castSucc - x i.succ) ^ 2 =
          x i.castSucc ^ 2 + x i.succ ^ 2 - 2 * (x i.castSucc * x i.succ) := fun i => by ring
      simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum2 : ∑ i : Fin (m + 1), x i ^ 2 = x 0 ^ 2 + ∑ i : Fin m, x i.succ ^ 2 :=
      Fin.sum_univ_succ (fun i => x i ^ 2)
    have hsum2' : ∑ i : Fin (m + 1), x i ^ 2 = (∑ i : Fin m, x i.castSucc ^ 2) + x (Fin.last m) ^ 2 :=
      Fin.sum_univ_castSucc (fun i => x i ^ 2)
    dsimp only
    rw [hs1, hs2, hsq, ← Finset.mul_sum]
    have hcross : (∑ i : Fin m, -x i.castSucc * x i.succ) + (∑ i : Fin m, -x i.succ * x i.castSucc) =
        -2 * ∑ i : Fin m, x i.castSucc * x i.succ := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
    linarith

private lemma cartanA_pd (n : ℕ) (x : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, x i * (cartanA n i j : ℝ) * x j ∧
    ((∑ i : Fin n, ∑ j : Fin n, x i * (cartanA n i j : ℝ) * x j) = 0 → x = 0) := by
  rw [cartanA_qf_eq]
  cases n with
  | zero => exact ⟨le_rfl, fun _ => funext fun i => i.elim0⟩
  | succ m =>
    have hsum_nn : 0 ≤ ∑ i : Fin m, (x i.castSucc - x i.succ) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    refine ⟨by nlinarith [sq_nonneg (x 0), sq_nonneg (x (Fin.last m)), hsum_nn], fun h0 => ?_⟩
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x (Fin.last m)), hsum_nn]
    have hdiff0 : ∑ i : Fin m, (x i.castSucc - x i.succ) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x 0), sq_nonneg (x (Fin.last m)), hsum_nn]
    have hstep : ∀ i : Fin m, x i.castSucc = x i.succ := fun i =>
      sub_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hdiff0 i (Finset.mem_univ i)))
    funext ⟨k, hk⟩
    induction k with
    | zero => exact hx0
    | succ r ih =>
      have hr : r < m := by omega
      exact (hstep ⟨r, hr⟩).symm.trans (ih (by omega))

end OMA.P_mo_328199

open OMA.P_mo_328199 OMA.S_mo_328199 in
theorem OMA.solution : type_of% @OMA.S_mo_328199.main := by
  refine ⟨fun n => ⟨cartanA_symm n, cartanA_det n, cartanA_pd n⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by decide, by decide, fun x h0 => ?_⟩
    have hq : ∑ i : Fin 4, ∑ j : Fin 4, x i * (cartanD4 i j : ℝ) * x j =
        (1 / 2 : ℝ) * x 0 ^ 2 + 2 * (x 1 - x 0 / 2) ^ 2 + 2 * (x 2 - x 0 / 2) ^ 2 +
        2 * (x 3 - x 0 / 2) ^ 2 := by
      simp only [Fin.sum_univ_four, cartanD4, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      norm_num; ring
    rw [hq] at h0
    have e0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1 - x 0 / 2), sq_nonneg (x 2 - x 0 / 2), sq_nonneg (x 3 - x 0 / 2)]
    have e1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1 - x 0 / 2), sq_nonneg (x 2 - x 0 / 2), sq_nonneg (x 3 - x 0 / 2)]
    have e2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1 - x 0 / 2), sq_nonneg (x 2 - x 0 / 2), sq_nonneg (x 3 - x 0 / 2)]
    have e3 : x 3 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1 - x 0 / 2), sq_nonneg (x 2 - x 0 / 2), sq_nonneg (x 3 - x 0 / 2)]
    funext i; fin_cases i <;> assumption
  · refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, ?_, fun x h0 => ?_⟩
    · rw [Matrix.det_succ_row_zero]
      simp only [Fin.sum_univ_six, Fin.val_zero, Fin.val_one, Fin.val_two,
        cartanE6, Matrix.submatrix_apply, Matrix.det_succ_row_zero, Fin.sum_univ_five,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      decide
    have hq : ∑ i : Fin 6, ∑ j : Fin 6, x i * (cartanE6 i j : ℝ) * x j =
        2 * (x 0 - x 1 / 2) ^ 2 + (3 / 2 : ℝ) * (x 1 - 2 * x 2 / 3) ^ 2 +
        2 * (x 4 - x 3 / 2) ^ 2 + (3 / 2 : ℝ) * (x 3 - 2 * x 2 / 3) ^ 2 +
        2 * (x 5 - x 2 / 2) ^ 2 + (1 / 6 : ℝ) * x 2 ^ 2 := by
      have hf6 : ∀ f : Fin 6 → ℝ, ∑ i : Fin 6, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 :=
        fun f => Fin.sum_univ_six f
      have hcZ : ∀ i j : Fin 6, cartanE6 i j =
        if i = j then (2 : ℤ)
        else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
          (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨
          (i = 2 ∧ j = 5) ∨ (i = 5 ∧ j = 2) then -1 else 0 := by
        intro i j; fin_cases i <;> fin_cases j <;> decide
      have hc : ∀ i j : Fin 6, (cartanE6 i j : ℝ) =
        if i = j then 2
        else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
          (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨
          (i = 2 ∧ j = 5) ∨ (i = 5 ∧ j = 2) then -1 else 0 := by
        intro i j; rw [hcZ i j]; split_ifs <;> norm_num
      simp_rw [hf6, hc]
      simp only [Fin.isValue, Fin.reduceEq, true_and, false_and, and_true, and_false,
        true_or, false_or, or_true, or_false, ite_true, ite_false]
      ring
    rw [hq] at h0
    have s0 := sq_nonneg (x 0 - x 1 / 2)
    have s1 := sq_nonneg (x 1 - 2 * x 2 / 3)
    have s2 := sq_nonneg (x 4 - x 3 / 2)
    have s3 := sq_nonneg (x 3 - 2 * x 2 / 3)
    have s4 := sq_nonneg (x 5 - x 2 / 2)
    have s5 := sq_nonneg (x 2)
    have z0 : x 0 - x 1 / 2 = 0 := sq_eq_zero_iff.mp (by linarith only [h0, s0, s1, s2, s3, s4, s5])
    have z1 : x 1 - 2 * x 2 / 3 = 0 := sq_eq_zero_iff.mp (by linarith only [h0, s0, s1, s2, s3, s4, s5])
    have z2 : x 4 - x 3 / 2 = 0 := sq_eq_zero_iff.mp (by linarith only [h0, s0, s1, s2, s3, s4, s5])
    have z3 : x 3 - 2 * x 2 / 3 = 0 := sq_eq_zero_iff.mp (by linarith only [h0, s0, s1, s2, s3, s4, s5])
    have z4 : x 5 - x 2 / 2 = 0 := sq_eq_zero_iff.mp (by linarith only [h0, s0, s1, s2, s3, s4, s5])
    have e2 : x 2 = 0 := sq_eq_zero_iff.mp (by linarith only [h0, s0, s1, s2, s3, s4, s5])
    have e1 : x 1 = 0 := by linarith only [z1, e2]
    have e0 : x 0 = 0 := by linarith only [z0, e1]
    have e3 : x 3 = 0 := by linarith only [z3, e2]
    have e4 : x 4 = 0 := by linarith only [z2, e3]
    have e5 : x 5 = 0 := by linarith only [z4, e2]
    funext i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5
  · rintro k M hdet ⟨e⟩
    let y := e.symm 1
    obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective y
    have hmem : M.det • v ∈ LinearMap.range (Matrix.toLin' M) := by
      refine ⟨M.adjugate.mulVec v, ?_⟩
      change M.mulVec (M.adjugate.mulVec v) = M.det • v
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hzero : M.det • y = 0 := by
      rw [← hv]
      change QuotientAddGroup.mk (M.det • v) = 0
      exact (QuotientAddGroup.eq_zero_iff _).mpr hmem
    have h1 : e (M.det • y) = 0 := by rw [hzero, map_zero]
    simp only [map_zsmul, y, AddEquiv.apply_symm_apply, zsmul_eq_mul, mul_one] at h1
    exact hdet h1
  · exact ⟨by norm_num, by norm_num, fun r hr => by omega⟩
  · intro x y z hs
    refine ⟨by unfold contactVolCoeff; rw [hs]; norm_num,
      by unfold contactVolCoeff; rw [hs]; norm_num,
      by simp [contactForm]⟩
