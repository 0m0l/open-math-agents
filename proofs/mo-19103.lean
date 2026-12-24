import OMAStatements.S_mo_19103
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic

open OMA.S_mo_19103 Finset

namespace OMA.P_mo_19103

variable {R : Type*} [CommRing R] {m : ℕ}

def flip (S : Finset (Fin m)) (i : Fin m) := if i ∈ S then S.erase i else insert i S

lemma mem_flip (S : Finset (Fin m)) (i j : Fin m) :
    j ∈ flip S i ↔ if j = i then i ∉ S else j ∈ S := by
  by_cases h : j = i
  · subst j
    by_cases hi : i ∈ S <;> simp [flip, hi]
  · by_cases hi : i ∈ S <;> simp [flip, hi, h]

lemma flip_flip (S : Finset (Fin m)) (i : Fin m) : flip (flip S i) i = S := by
  by_cases hi : i ∈ S <;> simp [flip, hi]

lemma flip_swap (S : Finset (Fin m)) {i j : Fin m} (h : i ≠ j) :
    flip (flip S i) j = flip (flip S j) i := by
  ext k
  by_cases hki : k = i <;> by_cases hkj : k = j <;> simp_all [mem_flip]

def sign (S : Finset (Fin m)) (j : Fin m) : R := (-1) ^ (S.filter (· < j)).card

lemma sign_flip (S : Finset (Fin m)) (i j : Fin m) :
    sign (R := R) (flip S i) j = (if i < j then -1 else 1) * sign S j := by
  unfold sign
  by_cases hij : i < j
  · by_cases hi : i ∈ S
    · have hc := card_erase_add_one (s := S.filter (· < j)) (a := i) (by simp [hi, hij])
      simp only [flip, hi, hij, if_true, filter_erase]
      rw [← hc, pow_succ]
      ring
    · simp [flip, hi, hij, filter_insert, card_insert_of_notMem, pow_succ, mul_comm]
  · by_cases hi : i ∈ S
    · simp [flip, hi, hij, filter_erase, erase_eq_of_notMem]
    · simp [flip, hi, hij, filter_insert]

def weight (a b : Fin m → R) (S : Finset (Fin m)) (i : Fin m) :=
  sign S i * (if i ∈ S then a i else b i)

def op (a b : Fin m → R) (ω : Finset (Fin m) → R) (S : Finset (Fin m)) :=
  ∑ i, weight a b S i * ω (flip S i)

lemma op_eq (a b : Fin m → R) (ω : Finset (Fin m) → R) (S : Finset (Fin m)) :
    op a b ω S = koszulOp a b ω S := by
  let f i := sign S i * a i * ω (S.erase i)
  let g i := sign S i * b i * ω (insert i S)
  change op a b ω S = (∑ i ∈ S, f i) + ∑ i ∈ _, g i
  have hs : (univ : Finset (Fin m)).filter (· ∈ S) = S := by ext i; simp
  have ht := filter_notMem_eq_sdiff (s := (univ : Finset (Fin m))) (t := S)
  have hf : (∑ i, if i ∈ S then f i else 0) = ∑ i ∈ S, f i := by rw [← sum_filter, hs]
  have hg : (∑ i, if i ∉ S then g i else 0) = ∑ i ∈ univ \ S, g i := by rw [← sum_filter, ht]
  rw [← hf, ← hg, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ S <;> simp [op, weight, flip, hi, f, g]

lemma op_square (a b : Fin m → R) (ω : Finset (Fin m) → R) (S : Finset (Fin m)) :
    op a b (op a b ω) S = (∑ i, b i * a i) * ω S := by
  let f := fun p : Fin m × Fin m =>
    weight a b S p.1 * (weight a b (flip S p.1) p.2 * ω (flip (flip S p.1) p.2))
  have hd (i : Fin m) : f (i, i) = b i * a i * ω S := by
    have hh : sign (R := R) S i * sign S i = 1 := by
      unfold sign
      rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
    dsimp [f]
    rw [flip_flip]
    simp only [weight, sign_flip, lt_irrefl, if_false, one_mul, mem_flip, if_true]
    by_cases hi : i ∈ S <;> simp only [hi, not_true_eq_false, not_false_eq_true, if_true, if_false] <;>
      linear_combination (a i * b i * ω S) * hh
  have ho (i j : Fin m) (h : i ≠ j) : f (i, j) + f (j, i) = 0 := by
    dsimp [f]
    rw [flip_swap S h]
    simp only [weight, sign_flip, mem_flip, h, h.symm, if_false]
    rcases lt_or_gt_of_ne h with hlt | hgt
    · simp only [hlt, not_lt_of_ge hlt.le, if_true, if_false]; ring
    · simp only [hgt, not_lt_of_ge hgt.le, if_true, if_false]; ring
  have hz : ∑ p : Fin m × Fin m, (if p.1 = p.2 then 0 else f p) = 0 := by
    apply sum_ninvolution Prod.swap
    · rintro ⟨i, j⟩
      by_cases h : i = j
      · subst j; simp
      · simpa [h, Ne.symm h] using ho i j h
    · rintro ⟨i, j⟩ hh he
      have h : i = j := (congrArg Prod.snd he)
      subst j
      exact hh (by simp)
    · simp
    · simp
  unfold op
  simp only [mul_sum, sum_mul]
  change (∑ i, ∑ j, f (i, j)) = ∑ i, b i * a i * ω S
  rw [← sum_product' univ univ (fun i j => f (i, j)), univ_product_univ]
  calc
    _ = (∑ p : Fin m × Fin m, if p.1 = p.2 then b p.1 * a p.1 * ω S else 0) +
        (∑ p : Fin m × Fin m, if p.1 = p.2 then 0 else f p) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      rintro ⟨i, j⟩ _
      by_cases h : i = j
      · subst j; simp [hd]
      · simp [h]
    _ = _ := by
      rw [hz, add_zero, ← univ_product_univ, sum_product]
      simp

lemma op_parity (a b : Fin m → R) (ω : Finset (Fin m) → R) (S : Finset (Fin m))
    (k : ℕ) (hk : k ≤ 1) (hs : S.card % 2 = k)
    (hw : ∀ T, T.card % 2 = 1 - k → ω T = 0) : koszulOp a b ω S = 0 := by
  rw [← op_eq]
  apply sum_eq_zero
  intro i _
  have hpar : (flip S i).card % 2 = 1 - k := by
    by_cases hi : i ∈ S
    · have hh := card_erase_add_one hi
      simp only [flip, hi, if_true]
      omega
    · simp only [flip, hi, if_false, card_insert_of_notMem hi]
      omega
  simp [hw _ hpar]

end OMA.P_mo_19103

open OMA.P_mo_19103

theorem OMA.solution : type_of% @OMA.S_mo_19103.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ r F a b hab hba n
    have hc (M : Matrix (Fin r) (Fin r) R) (k : ℕ) : (b * M * a) ^ k = b * M ^ k * a := by
      induction k with
      | zero => simp [hba]
      | succ k ih =>
        simp only [pow_succ, ih]
        calc
          _ = b * M ^ k * (a * b) * M * a := by simp only [mul_assoc]
          _ = _ := by simp [hab, mul_assoc]
    refine ⟨hc F n, ?_⟩
    rw [show -(b * F * a) = b * (-F) * a by simp, hc, Matrix.trace_mul_cycle, hab, one_mul, sub_self]
  · intro R _ r
    refine ⟨?_, ?_, ?_⟩
    · intro P S Q T
      simp [blockMul, superTrace, Matrix.trace_mul_comm Q P, Matrix.trace_mul_comm T S]
    · intro Q A T B
      simp [blockMul, superTrace, Matrix.trace_mul_comm A T, Matrix.trace_mul_comm B Q]
    · intro a b
      refine ⟨by simp [blockMul], ?_⟩
      have h (k : ℕ) : (b * a) ^ k * b = b * (a * b) ^ k := by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ' (b * a), pow_succ' (a * b), mul_assoc, ih]; simp [mul_assoc]
      intro n hn
      cases n with
      | zero => omega
      | succ k =>
        simp only [superTrace, sub_eq_zero]
        rw [pow_succ (b * a), ← mul_assoc, h, Matrix.trace_mul_comm, ← mul_assoc, ← pow_succ']
  · intro R _ m v φ ω
    have hw (w) : op v 0 w = extWedge v w :=
      funext fun S => by simp [op_eq, koszulOp, extContract]
    have hc (w) : op 0 φ w = extContract φ w :=
      funext fun S => by simp [op_eq, koszulOp, extWedge]
    refine ⟨?_, ?_, ?_, fun h S hs => op_parity v φ ω S 0 (by decide) hs h,
      fun h S hs => op_parity v φ ω S 1 (by decide) hs h⟩
    · intro S
      simpa only [hw, Pi.zero_apply, zero_mul, sum_const_zero] using op_square v 0 ω S
    · intro S
      simpa only [hc, Pi.zero_apply, mul_zero, sum_const_zero, zero_mul] using op_square (0 : Fin m → R) φ ω S
    · intro S
      have hop (w) : op v φ w = koszulOp v φ w := funext (op_eq v φ w)
      simpa only [hop] using op_square v φ ω S
  · intro R _ m u
    have h : koszulCh u = ∏ i, (1 - u i) := by
      simpa [koszulCh] using (Finset.prod_sub (fun _ : Fin m => (1 : R)) u univ).symm
    refine ⟨h, fun x t ht => ?_⟩
    simp only [h, ht, prod_mul_distrib]
