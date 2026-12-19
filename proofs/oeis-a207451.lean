import OMAStatements.S_oeis_a207451
import Mathlib

namespace OMA.Arrays207451

open OMA.S_oeis_a207451
open PowerSeries

private abbrev q0 := Fin 6 → Fin 2

private def q1 (r : q0) : Prop := ∀ j : Fin 4,
  let t := ((r ⟨j, by omega⟩).val, (r ⟨j+1, by omega⟩).val, (r ⟨j+2, by omega⟩).val)
  t ≠ (0,0,0) ∧ t ≠ (0,0,1)

private instance (r : q0) : Decidable (q1 r) := by unfold q1; infer_instance

private def q2 {n : ℕ} (u : q0) (x : Fin n → q0) : Prop :=
  (∀ i, q1 (x i)) ∧ (∀ i, x i ≤ u) ∧ Antitone x

private def q3 : q0 := fun _ => 1

private theorem q4 (r : q0) : r ≤ q3 := fun j => by
  change r j ≤ (1 : Fin 2)
  omega

private theorem q5 (a b c : Fin 2) :
    (((a.val,b.val,c.val) ≠ (0,0,1) ∧ (a.val,b.val,c.val) ≠ (1,0,1)) ↔ c ≤ b) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private theorem q6 {n : ℕ} (x : Fin n → q0) :
    (∀ i < n, ∀ j < 6-2,
      (get x i j, get x i (j+1), get x i (j+2)) ≠ (0,0,0) ∧
      (get x i j, get x i (j+1), get x i (j+2)) ≠ (0,0,1)) ↔ ∀ i, q1 (x i) := by
  constructor
  · intro h i j
    simpa [OMA.S_oeis_a207451.get, i.isLt, show j.val < 6 by omega, show j.val+1 < 6 by omega,
      show j.val+2 < 6 by omega] using h i i.isLt j j.isLt
  · intro h i hi j hj
    simpa [OMA.S_oeis_a207451.get, hi, show j < 6 by omega, show j+1 < 6 by omega, show j+2 < 6 by omega]
      using h ⟨i,hi⟩ ⟨j,hj⟩

private theorem q7 {n : ℕ} (x : Fin (n+1) → q0) :
    (∀ i < n+1-2, ∀ j < 6,
      (get x i j, get x (i+1) j, get x (i+2) j) ≠ (0,0,1) ∧
      (get x i j, get x (i+1) j, get x (i+2) j) ≠ (1,0,1)) ↔
    Antitone (fun i : Fin n => x i.succ) := by
  cases n with
  | zero => simp [Antitone]
  | succ n =>
    rw [Fin.antitone_iff_succ_le]
    constructor
    · intro h i j
      change x ⟨i.val+2,by omega⟩ j ≤ x ⟨i.val+1,by omega⟩ j
      apply (q5 (x ⟨i,by omega⟩ j) _ _).mp
      simpa [OMA.S_oeis_a207451.get, j.isLt, show i.val < n+1+1 by omega,
        show i.val+1 < n+1+1 by omega, show i.val+2 < n+1+1 by omega]
        using h i (by omega) j j.isLt
    · intro h i hi j hj
      have hh := (q5 (x ⟨i,by omega⟩ ⟨j,hj⟩) _ _).mpr (h ⟨i,by omega⟩ ⟨j,hj⟩)
      simpa [OMA.S_oeis_a207451.get, hj, show i < n+1+1 by omega, show i+1 < n+1+1 by omega,
        show i+2 < n+1+1 by omega] using hh

private theorem q8 {n : ℕ} (x : Fin (n+1) → q0) :
    avoids x = true ↔ q1 (x 0) ∧ q2 q3 (fun i => x i.succ) := by
  simp only [avoids, decide_eq_true_eq, q6, q7, q2, Fin.forall_fin_succ]
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨a,b,fun i => q4 _,c⟩, fun ⟨a,b,_,c⟩ => ⟨⟨a,b⟩,c⟩⟩

private theorem q9 {n : ℕ} (u : q0) (x : Fin (n+1) → q0) :
    q2 u x ↔ (q1 (x 0) ∧ x 0 ≤ u) ∧ q2 (x 0) (fun i => x i.succ) := by
  constructor
  · intro ⟨hl,hb,ha⟩
    exact ⟨⟨hl 0,hb 0⟩,fun i => hl _,fun i => ha (Fin.zero_le _),
      fun i j hij => ha (Fin.succ_le_succ_iff.mpr hij)⟩
  · intro ⟨⟨h0,hu⟩,hl,hb,ha⟩
    refine ⟨Fin.forall_fin_succ.mpr ⟨h0,hl⟩, Fin.forall_fin_succ.mpr
      ⟨hu,fun i => (hb i).trans hu⟩,?_⟩
    rw [Fin.antitone_iff_succ_le]
    intro i
    cases n with
    | zero => exact Fin.elim0 i
    | succ n => exact Fin.cases (hb 0) (fun j => ha (Fin.castSucc_le_succ j)) i


private abbrev q10 (n : ℕ) (u : q0) := {x : Fin n → q0 // q2 u x}

private noncomputable instance (n : ℕ) (u : q0) : Fintype (q10 n u) :=
  Fintype.ofFinite _

private def q11 (n : ℕ) (u : q0) :
    q10 (n+1) u ≃ (Σ r : {r : q0 // q1 r ∧ r ≤ u}, q10 n r.val) where
  toFun x :=
    let h := (q9 u x.val).mp x.property
    ⟨⟨x.val 0,h.1⟩, ⟨fun i => x.val i.succ,h.2⟩⟩
  invFun y := ⟨Fin.cons y.1.val y.2.val, (q9 _ _).mpr (by
    simpa only [Fin.cons_zero,Fin.cons_succ] using And.intro y.1.property y.2.property)⟩
  left_inv x := Subtype.ext (Fin.cons_self_tail _)
  right_inv y := by rcases y with ⟨⟨r,hr⟩,⟨x,hx⟩⟩; rfl

private def q12 (n : ℕ) :
    {x : Fin (n+1) → q0 // avoids x = true} ≃ {r : q0 // q1 r} × q10 n q3 where
  toFun x :=
    let h := (q8 x.val).mp x.property
    (⟨x.val 0,h.1⟩,⟨fun i => x.val i.succ,h.2⟩)
  invFun y := ⟨Fin.cons y.1.val y.2.val, (q8 _).mpr (by
    simpa only [Fin.cons_zero,Fin.cons_succ] using And.intro y.1.property y.2.property)⟩
  left_inv x := Subtype.ext (Fin.cons_self_tail _)
  right_inv y := by rcases y with ⟨⟨r,hr⟩,⟨x,hx⟩⟩; rfl

private noncomputable def q13 (n : ℕ) (u : q0) : ℤ := Fintype.card (q10 n u)

private instance (r u : q0) : Decidable (r ≤ u) :=
  inferInstanceAs (Decidable (∀ j, r j ≤ u j))

private def q14 (f : q0 → ℤ) (u : q0) : ℤ := ∑ r : {r : q0 // q1 r ∧ r ≤ u}, f r.val

private theorem q15 (n : ℕ) : q13 (n+1) = q14 (q13 n) := by
  funext u
  simp [q13,q14,Fintype.card_congr (q11 n u),Fintype.card_sigma]

private theorem q16 : q13 0 = fun _ => 1 := by
  funext u
  have : Unique (q10 0 u) :=
    { default := ⟨Fin.elim0, fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩
      uniq := fun x => Subtype.ext (funext fun i => i.elim0) }
  simp [q13]

private theorem q17 (n : ℕ) : a (n+1) = 26 * q13 n q3 := by
  have rows : Fintype.card {r : q0 // q1 r} = 26 := by decide +kernel
  have h := Fintype.card_congr (q12 n)
  rw [Fintype.card_prod,rows] at h
  unfold a
  rw [← Fintype.card_subtype, h]
  push_cast
  rfl

private def q18 (r : q0) : Fin 64 :=
  ⟨32*(r 0).val + 16*(r 1).val + 8*(r 2).val + 4*(r 3).val + 2*(r 4).val + 1*(r 5).val, by omega⟩

private def q19 : Fin 6 → Fin 64 → ℤ :=
  ![![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 4, 0, 0, 1, 2, 2, 4, 5, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 2, 3, 6, 0, 0, 0, 0, 2, 4, 4, 8, 0, 0, 3, 6, 5, 10, 13, 26],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 3, 9, 0, 0, 1, 3, 3, 9, 11, 33, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1, 3, 5, 15, 0, 0, 0, 0, 3, 9, 9, 27, 0, 0, 5, 15, 11, 33, 43, 129],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 4, 16, 0, 0, 1, 4, 4, 16, 19, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 1, 4, 7, 28, 0, 0, 0, 0, 4, 16, 16, 64, 0, 0, 7, 28, 19, 76, 97, 388],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 5, 25, 0, 0, 1, 5, 5, 25, 29, 145, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 1, 5, 9, 45, 0, 0, 0, 0, 5, 25, 25, 125, 0, 0, 9, 45, 29, 145, 181, 905],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 6, 6, 36, 0, 0, 1, 6, 6, 36, 41, 246, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 6, 1, 6, 11, 66, 0, 0, 0, 0, 6, 36, 36, 216, 0, 0, 11, 66, 41, 246, 301, 1806]]

private def q20 (k : Fin 6) (r : q0) : ℤ := q19 k (q18 r)

private theorem q21 : ∀ k : Fin 5, ∀ u : q0,
    q20 k.succ u = q14 (q20 k.castSucc) u := by decide +kernel

private theorem q22 (k : Fin 6) : q13 k.val = q20 k := by
  induction k using Fin.induction with
  | zero =>
    rw [Fin.val_zero,q16]
    exact funext ((by decide +kernel) : ∀ u : q0, 1 = q20 0 u)
  | succ k ih =>
    rw [Fin.val_succ,q15]
    change q14 (q13 k.castSucc.val) = q20 k.succ
    rw [ih]
    exact funext fun u => (q21 k u).symm

private theorem q23 (n : ℕ) : ∀ u : q0, q1 u →
    q13 (n+5) u = 5*q13 (n+4) u - 10*q13 (n+3) u + 10*q13 (n+2) u - 5*q13 (n+1) u + q13 n u := by
  induction n with
  | zero =>
    have e0 : q13 0 = q20 0 := q22 0
    have e1 : q13 1 = q20 1 := q22 1
    have e2 : q13 2 = q20 2 := q22 2
    have e3 : q13 3 = q20 3 := q22 3
    have e4 : q13 4 = q20 4 := q22 4
    have e5 : q13 5 = q20 5 := q22 5
    simp only [Nat.zero_add,e0,e1,e2,e3,e4,e5]
    decide +kernel
  | succ n ih =>
    intro u hu
    change q13 ((n+5)+1) u = _
    rw [q15 (n+5)]
    change (∑ r : {r : q0 // q1 r ∧ r ≤ u}, q13 (n+5) r.val) = _
    rw [Finset.sum_congr rfl (fun (r : {r : q0 // q1 r ∧ r ≤ u}) _ => ih r.val r.property.1)]
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
    have sum_v (t : ℕ) : (∑ r : {r : q0 // q1 r ∧ r ≤ u}, q13 t r.val) = q13 (t+1) u :=
      (congrFun (q15 t) u).symm
    simp only [sum_v]

private theorem q24 (n : ℕ) (hn : 6 ≤ n) :
    (a n : ℚ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5) := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+6 := ⟨n-6,by omega⟩
  have h := q23 m q3 (by decide +kernel)
  exact_mod_cast (show a (m+6) = _ from by simp [q17]; linarith)

private theorem q25 :
    PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * ((1 - X) ^ 5 : PowerSeries ℚ) = 26 * X * (1 + 21 * X + 9 * X ^ 2 - 7 * X ^ 3) := by
  let S := mk (fun n => if n < 1 then 0 else (a n : ℚ))
  change S * _ = _
  have lhs : S*(1-X)^5 = S - (5:ℕ) • (S*X^1) + (10:ℕ) • (S*X^2) - (10:ℕ) • (S*X^3) + (5:ℕ) • (S*X^4) - (S*X^5) := by simp only [nsmul_eq_mul]; ring
  have rhs : (26 * X * (1 + 21 * X + 9 * X ^ 2 - 7 * X ^ 3) : PowerSeries ℚ) = (26:ℕ) • X^1 + (546:ℕ) • X^2 + (234:ℕ) • X^3 - (182:ℕ) • X^4 := by simp only [nsmul_eq_mul]; ring
  rw [lhs,rhs]
  ext n
  simp only [map_add,map_sub,map_nsmul,coeff_mul_X_pow',coeff_X_pow,S,coeff_mk]
  by_cases h : 6 ≤ n
  · have recn := q24 n h
    simp only [nsmul_eq_mul, if_pos (show 1 ≤ n by omega),
      if_pos (show 2 ≤ n by omega),
      if_pos (show 3 ≤ n by omega),
      if_pos (show 4 ≤ n by omega),
      if_pos (show 5 ≤ n by omega),
      if_neg (show ¬ n < 1 by omega),
      if_neg (show ¬ n-1 < 1 by omega),
      if_neg (show ¬ n-2 < 1 by omega),
      if_neg (show ¬ n-3 < 1 by omega),
      if_neg (show ¬ n-4 < 1 by omega),
      if_neg (show ¬ n-5 < 1 by omega),
      if_neg (show n ≠ 1 by omega),
      if_neg (show n ≠ 2 by omega),
      if_neg (show n ≠ 3 by omega),
      if_neg (show n ≠ 4 by omega)]
    norm_num
    linarith
  · have e1 : a 1 = 26 := (q17 0).trans (by rw [show q13 0 = _ from q22 0]; decide +kernel)
    have e2 : a 2 = 676 := (q17 1).trans (by rw [show q13 1 = _ from q22 1]; decide +kernel)
    have e3 : a 3 = 3354 := (q17 2).trans (by rw [show q13 2 = _ from q22 2]; decide +kernel)
    have e4 : a 4 = 10088 := (q17 3).trans (by rw [show q13 3 = _ from q22 3]; decide +kernel)
    have e5 : a 5 = 23530 := (q17 4).trans (by rw [show q13 4 = _ from q22 4]; decide +kernel)
    interval_cases n <;> norm_num [e1,e2,e3,e4,e5]

theorem q26 : type_of% @OMA.S_oeis_a207451.main := ⟨q25,q24⟩

end OMA.Arrays207451

theorem OMA.solution : type_of% @OMA.S_oeis_a207451.main := OMA.Arrays207451.q26
