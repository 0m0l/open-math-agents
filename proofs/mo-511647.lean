import OMAStatements.S_mo_511647

open OMA.S_mo_511647 Matrix Fin.NatCast

namespace OMA.P_mo_511647

def E (n i j : ℕ) : Index n → ℤ :=
  fun r => if r.val.1.val = min i j ∧ r.val.2.val = max i j then 1 else 0

lemma E_comm (n i j : ℕ) : E n i j = E n j i := by
  unfold E
  rw [min_comm i j, max_comm i j]

lemma E_out {n i j : ℕ} (h : ¬ (i < n ∧ j < n)) : E n i j = 0 := by
  funext r
  have hr := r.val.2.isLt
  have hm : ¬ (r.val.1.val = min i j ∧ r.val.2.val = max i j) := by omega
  simp [E, hm]

lemma E_single {n i j : ℕ} (h : i ≤ j) (hj : j < n) :
    E n i j = Pi.single (⟨(⟨i, by omega⟩, ⟨j, hj⟩), h⟩ : Index n) 1 := by
  funext r
  simp [E, min_eq_left h, max_eq_right h, Pi.single_apply, Subtype.ext_iff,
    Prod.ext_iff, ← Fin.val_eq_val]

def F (n i j : ℕ) : Index n → ℤ :=
  E n (i-1) (j-1) -
    (if 0 < j then E n (i-1) (n-1) else 0) -
    (if 0 < i then E n (j-1) (n-1) else 0) +
    (if 0 < i ∧ 0 < j then E n (n-1) (n-1) else 0)

lemma F_comm (n i j : ℕ) : F n i j = F n j i := by
  unfold F
  rw [E_comm n (i-1) (j-1)]
  by_cases hi : 0 < i <;> by_cases hj : 0 < j <;> simp [hi, hj] <;> abel

lemma act_sorted {n i j : ℕ} (h : i ≤ j) (hj : j < n) :
    matrix n *ᵥ E n i j = F n i j := by
  rw [E_single h hj, Matrix.mulVec_single_one]
  funext r
  have h1 : i-1 ≤ j-1 := by omega
  have h2 : i-1 ≤ n-1 := by omega
  have h3 : j-1 ≤ n-1 := by omega
  by_cases hi : 0 < i <;> by_cases hj' : 0 < j
  all_goals
    simp [F, E, matrix, Matrix.col, previousPair, previous, lastRow, lastIndex,
      min_eq_left h1, max_eq_right h1, min_eq_left h2, max_eq_right h2,
      min_eq_left h3, max_eq_right h3, Subtype.ext_iff, Prod.ext_iff,
      ← Fin.val_eq_val, hi, hj']
  all_goals try omega

lemma act (n i j : ℕ) : matrix n *ᵥ E n i j =
    if i < n ∧ j < n then F n i j else 0 := by
  split
  next h =>
    by_cases hij : i ≤ j
    · exact act_sorted hij h.2
    · rw [E_comm n i j, F_comm n i j]
      exact act_sorted (by omega) h.1
  next h => rw [E_out h, Matrix.mulVec_zero]

lemma F_last {n j : ℕ} (hn : 2 ≤ n) : F n n j = 0 := by
  unfold F
  rw [E_comm n (n-1) (j-1)]
  by_cases h : 0 < j <;> simp [h, show 0 < n by omega]

lemma act' {n i j : ℕ} (hn : 2 ≤ n) (hi : i ≤ n) (hj : j ≤ n) :
    matrix n *ᵥ E n i j = F n i j := by
  rw [act]
  split
  · rfl
  next h =>
    by_cases hi' : i = n
    · subst i
      rw [F_last hn]
    · have hj' : j = n := by omega
      subst j
      rw [F_comm, F_last hn]

def W (n i j : ℕ) : Index n → ℤ :=
  E n i j - E n (i+1) j - E n i (j+1) + E n (i+1) (j+1)

lemma rotate_val {n : ℕ} (h2 : 2 ≤ n) [NeZero n] (i : Fin n) :
    (finRotate n i).val = if i.val + 1 < n then i.val + 1 else 0 := by
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega)]
  have hn := i.isLt
  by_cases h : i.val + 1 < n
  · rw [if_pos h, Nat.mod_eq_of_lt h]
  · rw [if_neg h, show i.val + 1 = n by omega, Nat.mod_self]

lemma step {n : ℕ} (hn : 2 ≤ n) [NeZero n] (i j : Fin n) :
    matrix n *ᵥ W n (finRotate n i).val (finRotate n j).val = W n i.val j.val := by
  have hi := i.isLt
  have hj := j.isLt
  rw [rotate_val hn, rotate_val hn]
  by_cases a : i.val+1 < n <;> by_cases b : j.val+1 < n
  all_goals
    simp [a,b,W,Matrix.mulVec_add,Matrix.mulVec_sub]
    simp (disch := omega) only [act' hn, F, if_pos, if_neg, Nat.add_sub_cancel,
      Nat.zero_sub, Nat.one_sub, Nat.zero_add, E_out]
  all_goals try rw [show i.val = n-1 by omega]
  all_goals try rw [show j.val = n-1 by omega]
  all_goals
    try simp (disch := omega) only [E_out, E_comm]
    abel

lemma powW {n : ℕ} (hn : 2 ≤ n) [NeZero n] (k : ℕ) (i j : Fin n) :
    matrix n ^ k *ᵥ W n (i + (Nat.cast k : Fin n)).val (j + (Nat.cast k : Fin n)).val =
      W n i.val j.val := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, Nat.cast_succ, ← add_assoc, ← add_assoc,
      ← finRotate_apply, ← finRotate_apply, step hn, ih]

lemma powE {n : ℕ} (hn : 2 ≤ n) [NeZero n] (k i j : ℕ)
    (hk : n-i + (n-j) = k) : matrix n ^ n *ᵥ E n i j = E n i j := by
  induction k using Nat.strong_induction_on generalizing i j with
  | h k ih =>
    by_cases h : i < n ∧ j < n
    · have hw := powW hn n (⟨i,h.1⟩ : Fin n) (⟨j,h.2⟩ : Fin n)
      simp only [Fin.natCast_self, add_zero] at hw
      have h1 := ih (n-(i+1)+(n-j)) (by omega) (i+1) j rfl
      have h2 := ih (n-i+(n-(j+1))) (by omega) i (j+1) rfl
      have h3 := ih (n-(i+1)+(n-(j+1))) (by omega) (i+1) (j+1) rfl
      simp only [W, Matrix.mulVec_add, Matrix.mulVec_sub, h1, h2, h3] at hw
      apply add_right_cancel (b := -E n (i+1) j + (-E n i (j+1) + E n (i+1) (j+1)))
      simpa only [sub_eq_add_neg, add_assoc] using hw
    · rw [E_out h, Matrix.mulVec_zero]

end OMA.P_mo_511647

open OMA.P_mo_511647

theorem OMA.solution : type_of% @OMA.S_mo_511647.main := by
  intro n hn
  letI : NeZero n := ⟨by omega⟩
  apply Matrix.ext_of_mulVec_single
  intro c
  have h := powE hn (n-c.val.1.val+(n-c.val.2.val)) c.val.1.val c.val.2.val rfl
  rw [E_single c.property c.val.2.isLt] at h
  simpa only [Matrix.one_mulVec] using h
