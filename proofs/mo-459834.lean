import OMAStatements.S_mo_459834
import Mathlib

-- Problem: mo-459834
-- Upstream: https://mathoverflow.net/questions/459834
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_459834
namespace OMA.Aux_mo_459834
variable {n : ℕ}

lemma sf (f : Fin n → ℤ) : sumFin n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin, ih, Fin.sum_univ_castSucc]; rfl

lemma mul (A B : Mat n) (i j : Fin n) :
    matMul A B i j = ∑ k, A i k * B k j := sf _

lemma dual (x Y Z : Mat n) (hz : IsUpper Z) :
    matTrace (matMul Z (springerDiff x Y)) = matTrace (matMul (matBracket Z x) Y) := by
  have hp : matTrace (matMul Z (springerDiff x Y)) =
      matTrace (matMul Z (matBracket x Y)) := by
    simp only [matTrace, sf, mul, springerDiff, projLowerWeak]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    split
    · rfl
    · rw [hz i j (by omega), zero_mul, zero_mul]
  rw [hp]
  simp only [matTrace, sf, mul, matBracket, mul_sub, sub_mul, Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
  · conv_rhs => rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring

lemma diag (A B : Mat n) (a : IsUpper A) (b : IsUpper B) (i : Fin n) :
    matMul A B i i = A i i * B i i := by
  rw [mul, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  intro j _ h
  rcases lt_or_gt_of_ne h with h | h
  · rw [a i j h, zero_mul]
  · rw [b j i h, mul_zero]

lemma inv (x y : Mat n) (hx : IsStrictlyUpper x) (h : IsBorelConjugate x y)
    (i : Fin n) (hi : i.val + 1 < n) :
    y i ⟨_, hi⟩ = 0 ↔ x i ⟨_, hi⟩ = 0 := by
  obtain ⟨a,b,ha,hb,e,_,rfl⟩ := h
  have d (j : Fin n) : a j j * b j j = 1 := by
    rw [← diag a b ha hb, e]; simp [matId]
  let j : Fin n := ⟨_,hi⟩
  have p : a i i ≠ 0 := left_ne_zero_of_mul (by rw [d]; decide : a i i * b i i ≠ 0)
  have q : b j j ≠ 0 := right_ne_zero_of_mul (by rw [d]; decide : a j j * b j j ≠ 0)
  change matMul _ _ i j = 0 ↔ _
  rw [mul, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [mul, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [p,q]; rfl
    intro k _ hk
    by_cases h : k.val < i.val
    · rw [ha i k h, zero_mul]
    rw [hx k j (by unfold j; simp; omega), mul_zero]
  intro k _ hk
  by_cases h : j.val < k.val
  · rw [hb k j h, mul_zero]
  apply mul_eq_zero_of_left
  rw [mul]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hl : l.val < i.val
  · rw [ha i l hl, zero_mul]
  rw [hx l k (by have hj : j.val = i.val + 1 := rfl; omega), mul_zero]

lemma bound (A : Mat n) (ha : IsStrictlyUpper A) (p : ℕ) (i j : Fin n)
    (h : j.val < i.val + p) : matPow A p i j = 0 := by
  induction p generalizing i with
  | zero => simp [matPow, matId, show i ≠ j by omega]
  | succ p ih =>
    rw [matPow, mul]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hl : l.val ≤ i.val
    · rw [ha i l hl, zero_mul] 
    rw [ih l (by omega), mul_zero]

lemma su (k : Fin (n-1)) : IsStrictlyUpper (subregNilp n k) := by
  intro i j h
  unfold subregNilp
  split <;> omega

lemma linePow (k : Fin (n-1)) (p : ℕ) (i j : Fin n) (h : j.val = i.val + p) :
    matPow (subregNilp n k) p i j =
      if i.val ≤ k.val ∧ k.val < j.val then 0 else 1 := by
  induction p generalizing i with
  | zero =>
    rw [matPow, matId, if_pos (show i = j by omega), if_neg (by omega)]
  | succ p ih =>
    let l : Fin n := ⟨i.val+1, by omega⟩
    have hl : l.val = i.val+1 := rfl
    rw [matPow, mul, Finset.sum_eq_single_of_mem l (Finset.mem_univ _)]
    · rw [ih l (by omega)]
      unfold subregNilp
      split_ifs <;> omega
    intro r _ hr
    by_cases t : r.val ≤ i.val
    · rw [su k i r t, zero_mul]
    rw [bound _ (su k) p r j (by omega), mul_zero]

lemma step (k : Fin (n-1)) (A : Mat n) (i l j : Fin n)
    (h : (i.val + 1 = l.val ∧ i.val ≠ k.val) ∨
       (0 < k.val ∧ k.val + 2 < n ∧ i.val = k.val ∧ l.val = k.val + 2)) :
    matMul (subregNilp n k) A i j = A l j := by
  rw [mul, Finset.sum_eq_single_of_mem l (Finset.mem_univ _)]
  · rw [subregNilp, if_pos h, one_mul]
  intro r _ hr
  rw [subregNilp, if_neg (by omega), zero_mul]

lemma nonzero (k : Fin (n-1)) : matPow (subregNilp n k) (n-2) ≠ matZero n := by
  intro he
  have bad (i j : Fin n) (h : j.val = i.val + (n-2))
      (t : ¬ (i.val ≤ k.val ∧ k.val < j.val)) : False := by
    have e := linePow k _ i j h
    rw [he, if_neg t] at e
    exact absurd e (by unfold matZero; decide)
  by_cases a : k.val = 0
  · exact bad ⟨1,by omega⟩ ⟨n-1,by omega⟩ (by simp; omega) (by simp; omega)
  by_cases b : k.val + 2 < n
  case neg => exact bad ⟨0,by omega⟩ ⟨n-2,by omega⟩ (by simp) (by simp; omega)
  let j : Fin n := ⟨n-1,by omega⟩
  have hj : j.val = n-1 := rfl
  have go (p : ℕ) (i : Fin n) (hi : i.val ≤ k.val) (hp : i.val + p = n-2) :
      matPow (subregNilp n k) p i j = 1 := by
    induction p generalizing i with
    | zero => omega
    | succ p ih =>
      rw [matPow]
      by_cases e : i.val = k.val
      · rw [step k _ i ⟨k.val+2,b⟩ j (by simp; omega),
          linePow k p _ j (by simp; omega), if_neg (by simp)]
      rw [step k _ i ⟨i.val+1,by omega⟩ j (by simp [e])]
      exact ih _ (by simp; omega) (by simp; omega)
  have e := go (n-2) ⟨0,by omega⟩ (by simp) (by simp)
  rw [he] at e
  exact absurd e (by unfold matZero; decide)

lemma eqn {x Y : Mat n} (h : InSpringerTangent x Y) (i j : Fin n)
    (le : j.val ≤ i.val) : matMul x Y i j = matMul Y x i j := by
  have e := congrFun (congrFun h.2 i) j
  simpa [springerDiff, projLowerWeak, le, matBracket, matZero, sub_eq_zero] using e

lemma vanish (k : Fin (n-1)) (Y : Mat n) (h : InSpringerTangent (subregNilp n k) Y)
    (j i : Fin n) (ex : ¬ (i.val = k.val+1 ∧ j.val = k.val)) : Y i j = 0 := by
  induction j using (wellFounded_lt (α := Fin n)).induction generalizing i with
  | h j ih =>
    by_cases t : i.val ≤ j.val
    · exact h.1 i j t
    have z (r : Fin n) (hr : j.val ≤ r.val) : matMul (subregNilp n k) Y r j = 0 := by
      rw [eqn h r j hr, mul]
      apply Finset.sum_eq_zero
      intro l _
      unfold subregNilp
      split
      · rw [ih l (show l < j by omega) r (by omega), zero_mul]
      rw [mul_zero]
    by_cases a : i.val = k.val+1
    case neg =>
      let r : Fin n := ⟨i.val-1, by omega⟩
      have hr : r.val = i.val-1 := rfl
      rw [← step k Y r i j (by omega)]
      exact z r (by omega)
    let s : Fin n := ⟨j.val+1,by omega⟩
    have hs : s.val = j.val+1 := rfl
    have e := eqn h i s (by omega)
    have lz : matMul (subregNilp n k) Y i s = 0 := by
      by_cases b : k.val+2 < n
      · let l : Fin n := ⟨k.val+2,b⟩
        let r : Fin n := ⟨k.val,by omega⟩
        have hl : l.val = k.val+2 := rfl
        have hr : r.val = k.val := rfl
        rw [step k Y i l s (by omega), ← step k Y r l s (by omega)]
        rw [eqn h r s (by omega), mul]
        apply Finset.sum_eq_zero
        intro u _
        unfold subregNilp
        split
        · have eu : u = j := by omega
          subst u
          let v : Fin n := ⟨k.val-1, by omega⟩
          have hv : v.val = k.val-1 := rfl
          rw [← step k Y v r j (by omega), z v (by omega), zero_mul]
        rw [mul_zero]
      rw [mul]
      apply Finset.sum_eq_zero
      intro l _
      rw [subregNilp, if_neg (by omega), zero_mul]
    rw [lz, mul, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at e
    · rw [subregNilp, if_pos (by omega), mul_one] at e
      exact e.symm
    intro l _ hl
    rw [subregNilp, if_neg (by omega), mul_zero]

lemma reg (Y : Mat n) (h : InSpringerTangent (regularNilp n) Y) : Y = matZero n := by
  funext i j
  change Y i j = 0
  induction j using (wellFounded_lt (α := Fin n)).induction generalizing i with
  | h j ih =>
    by_cases t : i.val ≤ j.val
    · exact h.1 i j t
    let r : Fin n := ⟨i.val-1,by omega⟩
    have hr : r.val = i.val-1 := rfl
    have e := eqn h r j (by omega)
    rw [mul, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at e
    · rw [regularNilp, if_pos (by omega), one_mul] at e
      rw [e, mul]
      apply Finset.sum_eq_zero
      intro l _
      unfold regularNilp
      split_ifs with hl
      · rw [ih l (show l < j by omega) r, zero_mul]
      rw [mul_zero]
    intro l _ hl
    rw [regularNilp, if_neg (by omega), zero_mul]

lemma back (k : Fin (n-1)) (c : ℤ) :
    InSpringerTangent (subregNilp n k) (matSmul c
      (elemMat ⟨k.val+1,by omega⟩ ⟨k.val,by omega⟩)) := by
  constructor
  · intro i j h
    rw [matSmul, elemMat, if_neg (by simp only [Fin.ext_iff]; omega), mul_zero]
  funext i j
  unfold springerDiff projLowerWeak matZero
  split
  · unfold matBracket
    rw [mul, mul, Finset.sum_eq_zero, Finset.sum_eq_zero, sub_zero]
    all_goals
      intro l _
      simp only [matSmul, elemMat, Fin.ext_iff, subregNilp]
      split_ifs <;> first | simp only [mul_zero, zero_mul] | omega
  rfl
lemma all4 (P : Fin 4 → Prop) : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  constructor
  · intro h; exact ⟨h _, h _, h _, h _⟩
  rintro ⟨a,b,c,d⟩ i
  fin_cases i <;> assumption

lemma m4 (A B : Mat 4) (i j : Fin 4) :
    matMul A B i j = A i 0 * B 0 j + A i 1 * B 1 j +
      A i 2 * B 2 j + A i 3 * B 3 j := by
  simp only [matMul, sumFin, zero_add]
  rfl
end OMA.Aux_mo_459834
open OMA.Aux_mo_459834

theorem OMA.solution : type_of% @OMA.S_mo_459834.main := by
  refine ⟨fun _ x Y Z _ _ hz => dual x Y Z hz, ?_, fun _ => inv, ?_, ?_, ?_, ?_⟩
  · intro n x Y _ hy
    constructor
    · intro h Z hz
      rw [← dual x Y Z hz, h.2]
      simp [matTrace, mul, matZero, sf]
    intro h
    refine ⟨hy, ?_⟩
    funext i j
    by_cases t : j.val ≤ i.val
    · have hz : IsUpper (elemMat j i) := by
        intro a b hab
        rw [elemMat, if_neg (by omega)]
      have e := h _ hz
      rw [← dual _ _ _ hz] at e
      simpa [matTrace, mul, sf, elemMat, ite_and, matZero] using e
    simp [springerDiff, projLowerWeak, t, matZero]
  · intro n Y h
    refine ⟨h, ?_⟩
    funext i j
    simp [springerDiff, projLowerWeak, matBracket, mul, matZero]
  · intro n
    have hu : IsStrictlyUpper (regularNilp n) := by
      intro i j h
      rw [regularNilp, if_neg (by omega)]
    exact ⟨hu, funext fun i => funext fun j => bound _ hu n i j (by omega), reg⟩
  · intro n hn
    constructor
    · intro k
      refine ⟨su k, ?_, nonzero k, ?_⟩
      · funext i j
        by_cases h : j.val < i.val + (n-1)
        · exact bound _ (su k) _ i j h
        rw [linePow k _ i j (by omega), if_pos (by omega)]
        rfl
      intro Y
      constructor
      · intro h
        refine ⟨Y ⟨k.val+1,by omega⟩ ⟨k.val,by omega⟩, ?_⟩
        funext i j
        unfold matSmul elemMat
        split
        · next e => rw [e.1,e.2,mul_one]
        rw [mul_zero]
        exact vanish k Y h j i (by simp only [Fin.ext_iff] at *; omega)
      rintro ⟨c,rfl⟩
      exact back k c
    intro k l ne h
    have e := (inv _ _ (su k) h ⟨k.val,by omega⟩ (by simp; omega)).mpr
    simp [subregNilp, show k.val ≠ l.val by omega] at e
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try
      solve
      | unfold IsStrictlyUpper; decide
      | funext i j; fin_cases i <;> fin_cases j <;> rfl
      | intro h; exact absurd (congrFun (congrFun h 0) 1) (by decide)
      | intro h; exact absurd (congrFun (congrFun h 0) 3) (by decide)
      | intro h; exact absurd (congrFun (congrFun h 0) 2) (by decide)
    · intro h
      have hu : IsStrictlyUpper twoRowC1 := by unfold IsStrictlyUpper; decide
      exact absurd ((inv _ _ hu h 0 (by decide)).mp (by decide)) (by decide)
    all_goals
      intro Y
      constructor
    · intro h
      refine ⟨Y 2 1,Y 2 0,?_⟩
      simp only [InSpringerTangent, IsStrictlyLower, springerDiff, projLowerWeak, matBracket,
        m4, matZero, twoRowC1, matAdd, elemMat, matSmul, funext_iff,
        all4] at h ⊢
      norm_num [Fin.ext_iff, Fin.val_ofNat] at h ⊢
      omega
    · rintro ⟨a,b,rfl⟩
      simp only [InSpringerTangent, IsStrictlyLower, springerDiff, projLowerWeak, matBracket,
        m4, matZero, twoRowC1, matAdd, elemMat, matSmul, funext_iff,
        all4]
      norm_num [Fin.ext_iff, Fin.val_ofNat]
    · intro h
      refine ⟨Y 1 0,Y 3 2,?_⟩
      simp only [InSpringerTangent, IsStrictlyLower, springerDiff, projLowerWeak, matBracket,
        m4, matZero, twoRowC2, matAdd, elemMat, matSmul, funext_iff,
        all4] at h ⊢
      norm_num [Fin.ext_iff, Fin.val_ofNat] at h ⊢
      omega
    · rintro ⟨a,b,rfl⟩
      simp only [InSpringerTangent, IsStrictlyLower, springerDiff, projLowerWeak, matBracket,
        m4, matZero, twoRowC2, matAdd, elemMat, matSmul, funext_iff,
        all4]
      norm_num [Fin.ext_iff, Fin.val_ofNat]
    · intro h
      refine ⟨Y 1 0,Y 2 1,Y 3 2,?_⟩
      simp only [InSpringerTangent, IsStrictlyLower, springerDiff, projLowerWeak, matBracket,
        m4, matZero, twoRowSing, matAdd, elemMat, matSmul, funext_iff,
        all4] at h ⊢
      norm_num [Fin.ext_iff, Fin.val_ofNat] at h ⊢
      omega
    · rintro ⟨a,b,c,rfl⟩
      simp only [InSpringerTangent, IsStrictlyLower, springerDiff, projLowerWeak, matBracket,
        m4, matZero, twoRowSing, matAdd, elemMat, matSmul, funext_iff,
        all4]
      norm_num [Fin.ext_iff, Fin.val_ofNat]
