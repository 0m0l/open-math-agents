import OMAReductions.R_opg_p_vs_bpp_R2
import Mathlib

open Computability Turing StateTransition

namespace OMA.R_opg_p_vs_bpp_R2.H3Proof

/-! ### Section 1: Pure math, binary encoding, Horner evaluation, and TM2 output length bound -/

lemma list_all_not_eq_not_any {α : Type*} (l : List α) (p : α → Bool) :
    l.all (fun x => !p x) = !(l.any p) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

def negatePolyTime {f : ℕ → Bool}
    (c : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode f) :
    TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode (fun z => !f z) where
  tm := c.tm
  inputAlphabet := c.inputAlphabet
  outputAlphabet := c.outputAlphabet.trans
    { toFun := Bool.not
      invFun := Bool.not
      left_inv := Bool.not_not
      right_inv := Bool.not_not }
  time := c.time
  outputsFun z := by
    have h := c.outputsFun z
    simpa [encodingBoolBool, encodeBool, Equiv.trans_apply] using h

def valBits : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * valBits bs

lemma valBits_encodePosNum (p : PosNum) : valBits (encodePosNum p) = (p : ℕ) := by
  induction p with
  | one => rfl
  | bit0 p ih =>
    simp only [encodePosNum, valBits, Bool.toNat_false, zero_add, ih]
    rw [PosNum.cast_bit0, two_mul]
  | bit1 p ih =>
    simp only [encodePosNum, valBits, Bool.toNat_true, ih]
    rw [PosNum.cast_bit1, two_mul, add_comm]

lemma valBits_encodeNum (n : Num) : valBits (encodeNum n) = (n : ℕ) := by
  cases n with
  | zero => rfl
  | pos p => exact valBits_encodePosNum p

lemma valBits_encodeNat (n : ℕ) : valBits (encodeNat n) = n := by
  unfold encodeNat
  rw [valBits_encodeNum]
  exact Num.to_of_nat n

lemma encodeNat_zero : encodeNat 0 = [] := rfl

lemma encodeNat_eq_nil_iff (n : ℕ) : encodeNat n = [] ↔ n = 0 := by
  constructor
  · intro h
    have hv := valBits_encodeNat n
    rw [h] at hv
    exact hv.symm
  · rintro rfl
    rfl

lemma encodeNat_bit1 (n : ℕ) : encodeNat (2 * n + 1) = true :: encodeNat n := by
  unfold encodeNat
  have h1 : ((2 * n + 1 : ℕ) : Num) = Num.bit1 (n : Num) := by
    apply Num.toNat_injective
    rw [Num.to_of_nat]
    cases hn : (n : Num) with
    | zero =>
      have hn0 : n = 0 := by
        have := congrArg (fun x : Num => (x : ℕ)) hn
        simpa [Num.to_of_nat] using this
      subst hn0; rfl
    | pos p =>
      have hnp : (p : ℕ) = n := by
        have := congrArg (fun x : Num => (x : ℕ)) hn
        simpa [Num.to_of_nat] using this.symm
      change 2 * n + 1 = (PosNum.bit1 p : ℕ)
      rw [PosNum.cast_bit1, hnp, two_mul]
  rw [h1]
  cases hn : (n : Num) with
  | zero => rfl
  | pos p => rfl

lemma encodeNat_bit0 {n : ℕ} (hn : n ≠ 0) : encodeNat (2 * n) = false :: encodeNat n := by
  unfold encodeNat
  have hpos : ∃ p : PosNum, (n : Num) = Num.pos p := by
    cases h : (n : Num) with
    | zero =>
      exfalso
      apply hn
      have := congrArg (fun x : Num => (x : ℕ)) h
      simpa [Num.to_of_nat] using this
    | pos p => exact ⟨p, rfl⟩
  obtain ⟨p, hp⟩ := hpos
  have hnp : (p : ℕ) = n := by
    have := congrArg (fun x : Num => (x : ℕ)) hp
    simpa [Num.to_of_nat] using this.symm
  have h2 : ((2 * n : ℕ) : Num) = Num.pos (PosNum.bit0 p) := by
    apply Num.toNat_injective
    rw [Num.to_of_nat]
    change 2 * n = (PosNum.bit0 p : ℕ)
    rw [PosNum.cast_bit0, hnp, two_mul]
  rw [h2, hp]
  rfl

lemma encodeNat_div2 (n : ℕ) (hn : n ≠ 0) :
    encodeNat n = (n % 2 == 1) :: encodeNat (n / 2) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : k ≠ 0 := by omega
    have h1 : k + k = 2 * k := by omega
    rw [h1, encodeNat_bit0 hk]
    have hm : (2 * k) % 2 = 0 := by omega
    have hd : (2 * k) / 2 = k := by omega
    simp [hm, hd]
  · rw [encodeNat_bit1 k]
    have hm : (2 * k + 1) % 2 = 1 := by omega
    have hd : (2 * k + 1) / 2 = k := by omega
    simp [hm, hd]

lemma valBits_lt_two_pow (l : List Bool) : valBits l < 2 ^ l.length := by
  induction l with
  | nil => simp [valBits]
  | cons b bs ih =>
    simp only [valBits, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

lemma lt_two_pow_encodeNat_length (n : ℕ) : n < 2 ^ (encodeNat n).length := by
  have h := valBits_lt_two_pow (encodeNat n)
  rwa [valBits_encodeNat] at h

lemma encodeNat_length_le_of_lt_two_pow {n k : ℕ} (h : n < 2 ^ k) :
    (encodeNat n).length ≤ k := by
  rw [OMA.R_opg_p_vs_bpp_R2.len_encodeNat]
  exact Nat.size_le.mpr h

lemma encodeNat_length_le_self (n : ℕ) : (encodeNat n).length ≤ n :=
  encodeNat_length_le_of_lt_two_pow Nat.lt_two_pow_self

lemma encodeNat_pair_length (a b : ℕ) :
    (encodeNat (Nat.pair a b)).length ≤ 2 * ((encodeNat a).length + (encodeNat b).length) := by
  apply encodeNat_length_le_of_lt_two_pow
  set M := (encodeNat a).length + (encodeNat b).length
  have ha : a < 2 ^ M :=
    lt_of_lt_of_le (lt_two_pow_encodeNat_length a) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hb : b < 2 ^ M :=
    lt_of_lt_of_le (lt_two_pow_encodeNat_length b) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hpow : 2 ^ (2 * M) = 2 ^ M * 2 ^ M := by rw [two_mul, pow_add]
  rw [hpow]
  unfold Nat.pair
  split_ifs with hlt
  · nlinarith
  · nlinarith

def addBitsAux : List Bool → List Bool → Bool → List Bool
  | [], [], false => []
  | [], [], true => [true]
  | [], b :: bs, c => xor b c :: addBitsAux [] bs (b && c)
  | a :: as, [], c => xor a c :: addBitsAux as [] (a && c)
  | a :: as, b :: bs, c =>
      xor (xor a b) c :: addBitsAux as bs ((a && b) || (c && xor a b))

lemma addBitsAux_length (xs ys : List Bool) (c : Bool) :
    (addBitsAux xs ys c).length ≤ max xs.length ys.length + 1 := by
  induction xs generalizing ys c with
  | nil =>
    induction ys generalizing c with
    | nil => cases c <;> simp [addBitsAux]
    | cons b bs ih =>
      simp only [addBitsAux, List.length_cons, List.length_nil, Nat.zero_max]
      have := ih (b && c)
      simp only [List.length_nil, Nat.zero_max] at this
      omega
  | cons a as iha =>
    cases ys with
    | nil =>
      simp only [addBitsAux, List.length_cons, List.length_nil, Nat.max_zero]
      have := iha [] (a && c)
      simp only [List.length_nil, Nat.max_zero] at this
      omega
    | cons b bs =>
      simp only [addBitsAux, List.length_cons]
      have := iha bs ((a && b) || (c && xor a b))
      omega

lemma addBitsAux_encodeNat (a b : ℕ) (c : Bool) :
    addBitsAux (encodeNat a) (encodeNat b) c = encodeNat (a + b + c.toNat) := by
  induction hsum : a + b using Nat.strong_induction_on generalizing a b c with
  | h s ih =>
    subst hsum
    by_cases ha : a = 0
    · subst ha
      by_cases hb : b = 0
      · subst hb
        cases c
        · simp [encodeNat_zero, addBitsAux]
        · simp [encodeNat_zero, addBitsAux]; rfl
      · rw [encodeNat_zero, encodeNat_div2 b hb]
        simp only [addBitsAux, zero_add]
        have hlt : 0 + b / 2 < 0 + b := by omega
        have hrec := ih (0 + b / 2) hlt 0 (b / 2) ((b % 2 == 1) && c) rfl
        rw [encodeNat_zero, zero_add] at hrec
        rw [hrec]
        have hmod : b % 2 = 0 ∨ b % 2 = 1 := Nat.mod_two_eq_zero_or_one b
        rcases hmod with hm | hm <;> cases c <;> simp [hm]
        · rw [← encodeNat_bit0 (by omega)]; congr 1; omega
        · rw [← encodeNat_bit1]; congr 1; omega
        · rw [← encodeNat_bit1]; congr 1; omega
        · rw [← encodeNat_bit0 (by omega)]; congr 1; omega
    · by_cases hb : b = 0
      · subst hb
        rw [encodeNat_zero, encodeNat_div2 a ha]
        simp only [addBitsAux, add_zero]
        have hlt : a / 2 + 0 < a + 0 := by omega
        have hrec := ih (a / 2 + 0) hlt (a / 2) 0 ((a % 2 == 1) && c) rfl
        rw [encodeNat_zero, add_zero] at hrec
        rw [hrec]
        have hmod : a % 2 = 0 ∨ a % 2 = 1 := Nat.mod_two_eq_zero_or_one a
        rcases hmod with hm | hm <;> cases c <;> simp [hm]
        · rw [← encodeNat_bit0 (by omega)]; congr 1; omega
        · rw [← encodeNat_bit1]; congr 1; omega
        · rw [← encodeNat_bit1]; congr 1; omega
        · rw [← encodeNat_bit0 (by omega)]; congr 1; omega
      · rw [encodeNat_div2 a ha, encodeNat_div2 b hb]
        simp only [addBitsAux]
        have hlt : a / 2 + b / 2 < a + b := by omega
        have hrec := ih (a / 2 + b / 2) hlt (a / 2) (b / 2)
          (((a % 2 == 1) && (b % 2 == 1)) || (c && xor (a % 2 == 1) (b % 2 == 1))) rfl
        rw [hrec]
        have hma : a % 2 = 0 ∨ a % 2 = 1 := Nat.mod_two_eq_zero_or_one a
        have hmb : b % 2 = 0 ∨ b % 2 = 1 := Nat.mod_two_eq_zero_or_one b
        rcases hma with hma | hma <;> rcases hmb with hmb | hmb <;> cases c <;> simp [hma, hmb]
        · rw [← encodeNat_bit0 (by omega)]; congr 1; omega
        · rw [← encodeNat_bit1]; congr 1; omega
        · rw [← encodeNat_bit1]; congr 1; omega
        · rw [← encodeNat_bit0 (by omega)]; congr 1; omega
        · rw [← encodeNat_bit1]; congr 1; omega
        · rw [← encodeNat_bit0 (by omega)]; congr 1; omega
        · rw [← encodeNat_bit0 (by omega)]; congr 1; omega
        · rw [← encodeNat_bit1]; congr 1; omega

def succBits : List Bool → List Bool
  | [] => [true]
  | false :: bs => true :: bs
  | true :: bs => false :: succBits bs

lemma succBits_encodeNat (n : ℕ) : succBits (encodeNat n) = encodeNat (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst hn; rfl
    · rw [encodeNat_div2 n hn]
      rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · simp only [hm]
        change true :: encodeNat (n / 2) = encodeNat (n + 1)
        rw [← encodeNat_bit1]; congr 1; omega
      · simp only [hm, beq_self_eq_true, succBits]
        rw [ih (n / 2) (by omega), ← encodeNat_bit0 (by omega)]
        congr 1; omega

def cmpBitsAux : List Bool → List Bool → Bool → Bool
  | [], [], lt => lt
  | [], _ :: _, _ => true
  | _ :: _, [], _ => false
  | a :: as, b :: bs, lt => cmpBitsAux as bs (if a == b then lt else b)

lemma cmpBitsAux_encodeNat (a b : ℕ) (lt : Bool) :
    cmpBitsAux (encodeNat a) (encodeNat b) lt = decide (a < b ∨ (a = b ∧ lt = true)) := by
  induction hsum : a + b using Nat.strong_induction_on generalizing a b lt with
  | h s ih =>
    subst hsum
    by_cases ha : a = 0
    · subst ha
      by_cases hb : b = 0
      · subst hb
        cases lt <;> simp [encodeNat_zero, cmpBitsAux]
      · rw [encodeNat_zero, encodeNat_div2 b hb]
        simp [cmpBitsAux, Nat.pos_of_ne_zero hb]
    · by_cases hb : b = 0
      · subst hb
        rw [encodeNat_zero, encodeNat_div2 a ha]
        simp [cmpBitsAux, ha]
      · rw [encodeNat_div2 a ha, encodeNat_div2 b hb]
        simp only [cmpBitsAux]
        have hrec := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2)
          (if (a % 2 == 1) == (b % 2 == 1) then lt else (b % 2 == 1)) rfl
        rw [hrec]
        rcases Nat.mod_two_eq_zero_or_one a with hma | hma <;>
          rcases Nat.mod_two_eq_zero_or_one b with hmb | hmb <;> cases lt <;>
          (apply Bool.eq_iff_iff.mpr; simp [hma, hmb]; omega)

def hornerStep (ℓ : Polynomial ℕ) (d n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => hornerStep ℓ d n k * n + ℓ.coeff (d - 1 - k)

lemma hornerStep_eq_sum (ℓ : Polynomial ℕ) (d n : ℕ) :
    ∀ k ≤ d, hornerStep ℓ d n k = ∑ i ∈ Finset.range k, ℓ.coeff (d - k + i) * n ^ i := by
  intro k
  induction k with
  | zero => intro _; simp [hornerStep]
  | succ k ih =>
    intro hk
    rw [hornerStep, ih (by omega), Finset.sum_mul, Finset.sum_range_succ']
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      have hi' : i < k := Finset.mem_range.mp hi
      have hidx : d - k + i = d - (k + 1) + (i + 1) := by omega
      rw [hidx, pow_succ, mul_assoc]
    · have h0 : d - 1 - k = d - (k + 1) + 0 := by omega
      rw [h0, pow_zero, mul_one]

lemma hornerStep_eq_eval (ℓ : Polynomial ℕ) (n : ℕ) :
    hornerStep ℓ (ℓ.natDegree + 1) n (ℓ.natDegree + 1) = ℓ.eval n := by
  rw [hornerStep_eq_sum ℓ (ℓ.natDegree + 1) n (ℓ.natDegree + 1) le_rfl]
  simp only [Nat.sub_self, zero_add]
  exact (Polynomial.eval_eq_sum_range n).symm

lemma hornerStep_le_eval_succ (ℓ : Polynomial ℕ) (n : ℕ) :
    ∀ k ≤ ℓ.natDegree + 1, hornerStep ℓ (ℓ.natDegree + 1) n k ≤ ℓ.eval (n + 1) := by
  intro k hk
  set d := ℓ.natDegree + 1
  rw [hornerStep_eq_sum ℓ d n k hk, Polynomial.eval_eq_sum_range]
  calc ∑ i ∈ Finset.range k, ℓ.coeff (d - k + i) * n ^ i
      ≤ ∑ i ∈ Finset.range k, ℓ.coeff (d - k + i) * (n + 1) ^ (d - k + i) := by
        apply Finset.sum_le_sum
        intro i _
        apply Nat.mul_le_mul_left
        exact le_trans (Nat.pow_le_pow_left (Nat.le_succ n) i)
          (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega))
    _ = ∑ m ∈ Finset.Ico (d - k) d, ℓ.coeff m * (n + 1) ^ m := by
        refine Finset.sum_nbij (fun i => d - k + i) ?_ ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_range, Finset.mem_Ico] at hi ⊢
          omega
        · intro i₁ _ i₂ _ h
          dsimp only at h
          omega
        · intro m hm
          simp only [Finset.mem_coe, Finset.mem_Ico, Set.mem_image, Finset.mem_range] at hm ⊢
          exact ⟨m - (d - k), by omega, by omega⟩
        · intro _ _; rfl
    _ ≤ ∑ m ∈ Finset.range d, ℓ.coeff m * (n + 1) ^ m := by
        apply Finset.sum_le_sum_of_subset
        intro m hm
        rw [Finset.mem_Ico] at hm
        exact Finset.mem_range.mpr hm.2

def maxPushStmt {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + maxPushStmt q
  | .peek _ _ q => maxPushStmt q
  | .pop _ _ q => maxPushStmt q
  | .load _ q => maxPushStmt q
  | .branch _ q₁ q₂ => max (maxPushStmt q₁) (maxPushStmt q₂)
  | .goto _ => 0
  | .halt => 0

lemma stepAux_stk_length_le {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + maxPushStmt q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, maxPushStmt]
    have h := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self, List.length_cons] at h
      omega
    · simp only [Function.update_of_ne hk] at h
      omega
  | peek k' f q ih =>
    exact ih (f v (S k').head?) S
  | pop k' f q ih =>
    simp only [TM2.stepAux, maxPushStmt]
    have h := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self, List.length_tail] at h
      omega
    · simp only [Function.update_of_ne hk] at h
      exact h
  | load f q ih =>
    exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, maxPushStmt]
    cases f v
    · exact le_trans (ih₂ v S) (Nat.add_le_add_left (le_max_right _ _) _)
    · exact le_trans (ih₁ v S) (Nat.add_le_add_left (le_max_left _ _) _)
  | goto f => simp [TM2.stepAux, maxPushStmt]
  | halt => simp [TM2.stepAux, maxPushStmt]

def maxPushTM (tm : FinTM2) : ℕ :=
  letI := tm.ΛFin
  Finset.univ.sup (fun l : tm.Λ => maxPushStmt (tm.m l))

lemma iterate_stk_length_le (tm : FinTM2) (k : tm.K) (t : ℕ) {c₁ c₂ : tm.Cfg}
    (h : (flip bind tm.step)^[t] (some c₁) = some c₂) :
    (c₂.stk k).length ≤ (c₁.stk k).length + t * maxPushTM tm := by
  induction t generalizing c₁ with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
    subst h
    simp
  | succ t ih =>
    rw [Function.iterate_succ_apply] at h
    change (flip bind tm.step)^[t] (tm.step c₁) = some c₂ at h
    cases hstep : tm.step c₁ with
    | none =>
      rw [hstep] at h
      have hnone : ∀ m, (flip bind tm.step)^[m] none = none := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply]; exact ihm
      rw [hnone] at h
      cases h
    | some cmid =>
      rw [hstep] at h
      have hrest := ih h
      have h1 : (cmid.stk k).length ≤ (c₁.stk k).length + maxPushTM tm := by
        cases c₁ with
        | mk l v S =>
          cases l with
          | none => simp [FinTM2.step, TM2.step] at hstep
          | some l =>
            simp only [FinTM2.step, TM2.step] at hstep
            cases hstep
            have hle1 := stepAux_stk_length_le (tm.m l) v S k
            let _ := tm.ΛFin
            have hle2 : maxPushStmt (tm.m l) ≤ maxPushTM tm :=
              Finset.le_sup (f := fun l : tm.Λ => maxPushStmt (tm.m l)) (Finset.mem_univ l)
            dsimp only
            omega
      have hmul : (t + 1) * maxPushTM tm = maxPushTM tm + t * maxPushTM tm := by ring
      omega

lemma initList_stk_length_le (tm : FinTM2) (w : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm w).stk k).length ≤ w.length := by
  dsimp only [initList]
  by_cases hk : k = tm.k₀
  · subst hk; rw [dif_pos rfl]; exact le_rfl
  · rw [dif_neg hk]; exact Nat.zero_le _

lemma output_length_le_poly {G : ℕ → ℕ}
    (cG : TM2ComputableInPolyTime encodingNatBool.encode encodingNatBool.encode G) (x : ℕ) :
    (encodeNat (G x)).length ≤
      (encodeNat x).length + cG.time.eval (encodeNat x).length * maxPushTM cG.tm := by
  have hrun := cG.outputsFun x
  dsimp only [encodingNatBool] at hrun
  have hlen := iterate_stk_length_le cG.tm cG.tm.k₁ hrun.steps hrun.evals_in_steps
  have hout : ((haltList cG.tm (List.map cG.outputAlphabet.invFun (encodeNat (G x)))).stk cG.tm.k₁).length =
      (encodeNat (G x)).length := by
    dsimp only [haltList]
    rw [dif_pos rfl]
    simp
  have hin : ((initList cG.tm (List.map cG.inputAlphabet.invFun (encodeNat x))).stk cG.tm.k₁).length ≤
      (encodeNat x).length := by
    simpa using initList_stk_length_le cG.tm (List.map cG.inputAlphabet.invFun (encodeNat x)) cG.tm.k₁
  have hsteps := hrun.steps_le_m
  have hmul : hrun.steps * maxPushTM cG.tm ≤
      cG.time.eval (encodeNat x).length * maxPushTM cG.tm :=
    Nat.mul_le_mul_right _ hsteps
  omega

/-! ### Section 2: `ReachesIn`, machine definition, and lifting lemmas -/

def ReachesIn (tm : FinTM2) (c₁ c₂ : tm.Cfg) (bound : ℕ) : Prop :=
  ∃ t, t ≤ bound ∧ (flip bind tm.step)^[t] (some c₁) = some c₂

lemma ReachesIn.refl (tm : FinTM2) (c : tm.Cfg) : ReachesIn tm c c 0 :=
  ⟨0, le_rfl, rfl⟩

lemma ReachesIn.step {tm : FinTM2} {c₁ c₂ : tm.Cfg} (h : tm.step c₁ = some c₂) :
    ReachesIn tm c₁ c₂ 1 :=
  ⟨1, le_rfl, h⟩

lemma ReachesIn.trans {tm : FinTM2} {c₁ c₂ c₃ : tm.Cfg} {b₁ b₂ : ℕ}
    (h1 : ReachesIn tm c₁ c₂ b₁) (h2 : ReachesIn tm c₂ c₃ b₂) :
    ReachesIn tm c₁ c₃ (b₁ + b₂) := by
  obtain ⟨t1, ht1, he1⟩ := h1
  obtain ⟨t2, ht2, he2⟩ := h2
  refine ⟨t1 + t2, Nat.add_le_add ht1 ht2, ?_⟩
  rw [Nat.add_comm, Function.iterate_add_apply, he1, he2]

lemma ReachesIn.mono {tm : FinTM2} {c₁ c₂ : tm.Cfg} {b₁ b₂ : ℕ}
    (h : ReachesIn tm c₁ c₂ b₁) (hle : b₁ ≤ b₂) : ReachesIn tm c₁ c₂ b₂ := by
  obtain ⟨t, ht, he⟩ := h
  exact ⟨t, le_trans ht hle, he⟩

lemma ReachesIn.step_trans {tm : FinTM2} {c₁ c₂ c₃ : tm.Cfg} {b : ℕ}
    (h1 : tm.step c₁ = some c₂) (h2 : ReachesIn tm c₂ c₃ b) :
    ReachesIn tm c₁ c₃ (b + 1) := by
  rw [Nat.add_comm]
  exact (ReachesIn.step h1).trans h2

noncomputable def ReachesIn.toEvals {tm : FinTM2} {a b : tm.Cfg} {m : ℕ}
    (h : ReachesIn tm a b m) : EvalsToInTime tm.step a (some b) m :=
  ⟨⟨Classical.choose h, (Classical.choose_spec h).2⟩, (Classical.choose_spec h).1⟩

def pushList {K : Type} {Γ : K → Type} {Λ σ : Type} (k : K) :
    List (Γ k) → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | [], q => q
  | x :: xs, q => TM2.Stmt.push k (fun _ => x) (pushList k xs q)

lemma stepAux_pushList {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) (l : List (Γ k)) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ i, List (Γ i)) :
    TM2.stepAux (pushList k l q) v S =
      TM2.stepAux q v (Function.update S k (l.reverse ++ S k)) := by
  induction l generalizing S with
  | nil => simp [pushList, Function.update_eq_self]
  | cons x xs ih =>
    simp only [pushList, TM2.stepAux, ih, Function.update_self, Function.update_idem,
      List.reverse_cons, List.append_assoc, List.singleton_append]

inductive WorkK
  | inStk | outStk | zStk | uStk | jStk | nStk | pa | pb | acc | rev1 | rev2
  deriving DecidableEq

def workKEquiv : WorkK ≃ Fin 11 where
  toFun
    | .inStk => 0 | .outStk => 1 | .zStk => 2 | .uStk => 3 | .jStk => 4 | .nStk => 5
    | .pa => 6 | .pb => 7 | .acc => 8 | .rev1 => 9 | .rev2 => 10
  invFun
    | 0 => .inStk | 1 => .outStk | 2 => .zStk | 3 => .uStk | 4 => .jStk | 5 => .nStk
    | 6 => .pa | 7 => .pb | 8 => .acc | 9 => .rev1 | 10 => .rev2
  left_inv k := by cases k <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype WorkK := Fintype.ofEquiv (Fin 11) workKEquiv.symm

structure WorkStk where
  inS : List Bool
  outS : List Bool
  zS : List Bool
  uS : List Bool
  jS : List Bool
  nS : List Bool
  paS : List Bool
  pbS : List Bool
  accS : List Bool
  rev1S : List Bool
  rev2S : List Bool

def emptyWorkStk : WorkStk := ⟨[], [], [], [], [], [], [], [], [], [], []⟩

def WorkStk.toFun (W : WorkStk) : WorkK → List Bool
  | .inStk => W.inS
  | .outStk => W.outS
  | .zStk => W.zS
  | .uStk => W.uS
  | .jStk => W.jS
  | .nStk => W.nS
  | .pa => W.paS
  | .pb => W.pbS
  | .acc => W.accS
  | .rev1 => W.rev1S
  | .rev2 => W.rev2S

lemma update_toFun_inStk (W : WorkStk) (l : List Bool) :
    Function.update W.toFun .inStk l = ({ W with inS := l }).toFun := by
  funext k; cases k <;> rfl
lemma update_toFun_outStk (W : WorkStk) (l : List Bool) :
    Function.update W.toFun .outStk l = ({ W with outS := l }).toFun := by
  funext k; cases k <;> rfl
lemma update_toFun_zStk (W : WorkStk) (l : List Bool) :
    Function.update W.toFun .zStk l = ({ W with zS := l }).toFun := by
  funext k; cases k <;> rfl
lemma update_toFun_uStk (W : WorkStk) (l : List Bool) :
    Function.update W.toFun .uStk l = ({ W with uS := l }).toFun := by
  funext k; cases k <;> rfl
lemma update_toFun_jStk (W : WorkStk) (l : List Bool) :
    Function.update W.toFun .jStk l = ({ W with jS := l }).toFun := by
  funext k; cases k <;> rfl
lemma update_toFun_nStk (W : WorkStk) (l : List Bool) :
    Function.update W.toFun .nStk l = ({ W with nS := l }).toFun := by
  funext k; cases k <;> rfl
lemma update_toFun_pa (W : WorkStk) (l : List Bool) :
    Function.update W.toFun .pa l = ({ W with paS := l }).toFun := by
  funext k; cases k <;> rfl
lemma update_toFun_pb (W : WorkStk) (l : List Bool) :
    Function.update W.toFun .pb l = ({ W with pbS := l }).toFun := by
  funext k; cases k <;> rfl
lemma update_toFun_acc (W : WorkStk) (l : List Bool) :
    Function.update W.toFun .acc l = ({ W with accS := l }).toFun := by
  funext k; cases k <;> rfl
lemma update_toFun_rev1 (W : WorkStk) (l : List Bool) :
    Function.update W.toFun .rev1 l = ({ W with rev1S := l }).toFun := by
  funext k; cases k <;> rfl
lemma update_toFun_rev2 (W : WorkStk) (l : List Bool) :
    Function.update W.toFun .rev2 l = ({ W with rev2S := l }).toFun := by
  funext k; cases k <;> rfl

structure Workσ where
  b1 : Option Bool
  b2 : Option Bool
  flag : Bool
  afterAdd : Bool
  pairCaller : Bool
  deriving DecidableEq

def initWorkσ : Workσ := ⟨none, none, false, false, false⟩

def workσEquiv : Workσ ≃ Option Bool × Option Bool × Bool × Bool × Bool where
  toFun s := (s.b1, s.b2, s.flag, s.afterAdd, s.pairCaller)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv s := by cases s; rfl
  right_inv t := by rcases t with ⟨_, _, _, _, _⟩; rfl

instance : Fintype Workσ := Fintype.ofEquiv _ workσEquiv.symm

inductive WorkL (d : ℕ)
  | initCopy | initRestore | drainN
  | hMulPop (i : Fin d) | hMulAdd (i : Fin d) | hMulRestore (i : Fin d) | hMulMove (i : Fin d)
  | mainLoop | copyZ1 | copyZ2 | copyJ1 | copyJ2 | incJ | incJRestore
  | cmpLoop | cmpDrainA | cmpDrainB | ltMoveA | ltDupB | geMoveB | geDupA
  | addLoop | addRevAcc | addRevB | mulLoop | mulShift | mulDrainB
  | loadGRev | loadG | afterGRev | afterG | loadTRev | loadT | afterT
  | cleanU | cleanZ | cleanJ

def workLEquiv (d : ℕ) : WorkL d ≃ Fin 33 ⊕ (Fin 4 × Fin d) where
  toFun
    | .initCopy => .inl 0 | .initRestore => .inl 1 | .drainN => .inl 2
    | .mainLoop => .inl 3 | .copyZ1 => .inl 4 | .copyZ2 => .inl 5
    | .copyJ1 => .inl 6 | .copyJ2 => .inl 7 | .incJ => .inl 8 | .incJRestore => .inl 9
    | .cmpLoop => .inl 10 | .cmpDrainA => .inl 11 | .cmpDrainB => .inl 12
    | .ltMoveA => .inl 13 | .ltDupB => .inl 14 | .geMoveB => .inl 15 | .geDupA => .inl 16
    | .addLoop => .inl 17 | .addRevAcc => .inl 18 | .addRevB => .inl 19
    | .mulLoop => .inl 20 | .mulShift => .inl 21 | .mulDrainB => .inl 22
    | .loadGRev => .inl 23 | .loadG => .inl 24 | .afterGRev => .inl 25 | .afterG => .inl 26
    | .loadTRev => .inl 27 | .loadT => .inl 28 | .afterT => .inl 29
    | .cleanU => .inl 30 | .cleanZ => .inl 31 | .cleanJ => .inl 32
    | .hMulPop i => .inr (0, i) | .hMulAdd i => .inr (1, i)
    | .hMulRestore i => .inr (2, i) | .hMulMove i => .inr (3, i)
  invFun
    | .inl 0 => .initCopy | .inl 1 => .initRestore | .inl 2 => .drainN
    | .inl 3 => .mainLoop | .inl 4 => .copyZ1 | .inl 5 => .copyZ2
    | .inl 6 => .copyJ1 | .inl 7 => .copyJ2 | .inl 8 => .incJ | .inl 9 => .incJRestore
    | .inl 10 => .cmpLoop | .inl 11 => .cmpDrainA | .inl 12 => .cmpDrainB
    | .inl 13 => .ltMoveA | .inl 14 => .ltDupB | .inl 15 => .geMoveB | .inl 16 => .geDupA
    | .inl 17 => .addLoop | .inl 18 => .addRevAcc | .inl 19 => .addRevB
    | .inl 20 => .mulLoop | .inl 21 => .mulShift | .inl 22 => .mulDrainB
    | .inl 23 => .loadGRev | .inl 24 => .loadG | .inl 25 => .afterGRev | .inl 26 => .afterG
    | .inl 27 => .loadTRev | .inl 28 => .loadT | .inl 29 => .afterT
    | .inl 30 => .cleanU | .inl 31 => .cleanZ | .inl _ => .cleanJ
    | .inr (0, i) => .hMulPop i | .inr (1, i) => .hMulAdd i
    | .inr (2, i) => .hMulRestore i | .inr (3, i) => .hMulMove i
  left_inv l := by cases l <;> rfl
  right_inv x := by
    rcases x with i | ⟨i, j⟩
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl

instance (d : ℕ) : Fintype (WorkL d) := Fintype.ofEquiv _ (workLEquiv d).symm

def hornerStart (d i : ℕ) : WorkL d :=
  if h : i < d then .hMulPop ⟨i, h⟩ else .drainN

abbrev AllK (tmG tmT : FinTM2) : Type := tmG.K ⊕ (tmT.K ⊕ WorkK)
abbrev AllΛ (tmG tmT : FinTM2) (d : ℕ) : Type := tmG.Λ ⊕ (tmT.Λ ⊕ WorkL d)
abbrev Allσ (tmG tmT : FinTM2) : Type := tmG.σ × tmT.σ × Workσ

abbrev allΓ (tmG tmT : FinTM2) : AllK tmG tmT → Type
  | .inl k => tmG.Γ k
  | .inr (.inl k) => tmT.Γ k
  | .inr (.inr _) => Bool

abbrev wK {tmG tmT : FinTM2} (k : WorkK) : AllK tmG tmT := .inr (.inr k)
abbrev wL {tmG tmT : FinTM2} {d : ℕ} (l : WorkL d) : AllΛ tmG tmT d := .inr (.inr l)
abbrev wSet {tmG tmT : FinTM2} (v : Allσ tmG tmT) (w : Workσ) : Allσ tmG tmT := (v.1, v.2.1, w)

def liftGStmt (tmG tmT : FinTM2) (d : ℕ) :
    TM2.Stmt tmG.Γ tmG.Λ tmG.σ → TM2.Stmt (allΓ tmG tmT) (AllΛ tmG tmT d) (Allσ tmG tmT)
  | .push s f q => .push (.inl s) (fun v => f v.1) (liftGStmt tmG tmT d q)
  | .peek s f q => .peek (.inl s) (fun v o => (f v.1 o, v.2)) (liftGStmt tmG tmT d q)
  | .pop s f q => .pop (.inl s) (fun v o => (f v.1 o, v.2)) (liftGStmt tmG tmT d q)
  | .load a q => .load (fun v => (a v.1, v.2)) (liftGStmt tmG tmT d q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftGStmt tmG tmT d q₁) (liftGStmt tmG tmT d q₂)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt => .goto (fun _ => wL .afterGRev)

def liftTStmt (tmG tmT : FinTM2) (d : ℕ) :
    TM2.Stmt tmT.Γ tmT.Λ tmT.σ → TM2.Stmt (allΓ tmG tmT) (AllΛ tmG tmT d) (Allσ tmG tmT)
  | .push s f q => .push (.inr (.inl s)) (fun v => f v.2.1) (liftTStmt tmG tmT d q)
  | .peek s f q => .peek (.inr (.inl s)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (liftTStmt tmG tmT d q)
  | .pop s f q => .pop (.inr (.inl s)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (liftTStmt tmG tmT d q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (liftTStmt tmG tmT d q)
  | .branch f q₁ q₂ => .branch (fun v => f v.2.1) (liftTStmt tmG tmT d q₁) (liftTStmt tmG tmT d q₂)
  | .goto f => .goto (fun v => .inr (.inl (f v.2.1)))
  | .halt => .goto (fun _ => wL .afterT)

def workStmt {G : ℕ → ℕ} {T : ℕ → Bool}
    (cG : TM2ComputableInPolyTime encodingNatBool.encode encodingNatBool.encode G)
    (cT : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode T)
    (ℓ : Polynomial ℕ) :
    WorkL (ℓ.natDegree + 1) →
      TM2.Stmt (allΓ cG.tm cT.tm) (AllΛ cG.tm cT.tm (ℓ.natDegree + 1)) (Allσ cG.tm cT.tm)
  | .initCopy =>
    .pop (wK .inStk) (fun v o => wSet v { v.2.2 with b1 := o })
      (.branch (fun v => v.2.2.b1.isSome)
        (.push (wK .rev1) (fun v => v.2.2.b1.getD false)
          (.push (wK .nStk) (fun _ => false)
            (.goto (fun _ => wL .initCopy))))
        (.goto (fun _ => wL .initRestore)))
  | .initRestore =>
    .pop (wK .rev1) (fun v o => wSet v { v.2.2 with b1 := o })
      (.branch (fun v => v.2.2.b1.isSome)
        (.push (wK .zStk) (fun v => v.2.2.b1.getD false)
          (.goto (fun _ => wL .initRestore)))
        (.goto (fun _ => wL (hornerStart (ℓ.natDegree + 1) 0))))
  | .hMulPop i =>
    .pop (wK .uStk) (fun v o => wSet v { v.2.2 with b1 := o })
      (.branch (fun v => v.2.2.b1.isSome)
        (.goto (fun _ => wL (.hMulAdd i)))
        (.goto (fun _ => wL (.hMulMove i))))
  | .hMulAdd i =>
    .pop (wK .nStk) (fun v o => wSet v { v.2.2 with b1 := o })
      (.branch (fun v => v.2.2.b1.isSome)
        (.push (wK .rev1) (fun _ => false)
          (.push (wK .rev2) (fun _ => false)
            (.goto (fun _ => wL (.hMulAdd i)))))
        (.goto (fun _ => wL (.hMulRestore i))))
  | .hMulRestore i =>
    .pop (wK .rev1) (fun v o => wSet v { v.2.2 with b1 := o })
      (.branch (fun v => v.2.2.b1.isSome)
        (.push (wK .nStk) (fun _ => false)
          (.goto (fun _ => wL (.hMulRestore i))))
        (.goto (fun _ => wL (.hMulPop i))))
  | .hMulMove i =>
    .pop (wK .rev2) (fun v o => wSet v { v.2.2 with b1 := o })
      (.branch (fun v => v.2.2.b1.isSome)
        (.push (wK .uStk) (fun _ => false)
          (.goto (fun _ => wL (.hMulMove i))))
        (pushList (wK .uStk) (List.replicate (ℓ.coeff (ℓ.natDegree - i.val)) false)
          (.goto (fun _ => wL (hornerStart (ℓ.natDegree + 1) (i.val + 1))))))
  | .drainN =>
    .pop (wK .nStk) (fun v o => wSet v { v.2.2 with b1 := o })
      (.branch (fun v => v.2.2.b1.isSome)
        (.goto (fun _ => wL .drainN))
        (.goto (fun _ => wL .mainLoop)))
  | .mainLoop =>
    .pop (wK .uStk) (fun v o => wSet v { v.2.2 with b1 := o })
      (.branch (fun v => v.2.2.b1.isSome)
        (.load (fun v => wSet v { v.2.2 with pairCaller := false })
          (.goto (fun _ => wL .copyZ1)))
        (.load (fun v => wSet v { v.2.2 with flag := false })
          (.goto (fun _ => wL .cleanU))))
  | .copyZ1 =>
    .pop (wK .zStk) (fun v o => wSet v { v.2.2 with b1 := o })
      (.branch (fun v => v.2.2.b1.isSome)
        (.push (wK .rev1) (fun v => v.2.2.b1.getD false)
          (.goto (fun _ => wL .copyZ1)))
        (.goto (fun _ => wL .copyZ2)))
  | .copyZ2 =>
    .pop (wK .rev1) (fun v o => wSet v { v.2.2 with b1 := o })
      (.branch (fun v => v.2.2.b1.isSome)
        (.push (wK .zStk) (fun v => v.2.2.b1.getD false)
          (.push (wK .pa) (fun v => v.2.2.b1.getD false)
            (.goto (fun _ => wL .copyZ2))))
        (.branch (fun v => v.2.2.pairCaller)
          (.load (fun v => wSet v { v.2.2 with flag := false })
            (.goto (fun _ => wL .cmpLoop)))
          (.goto (fun _ => wL .copyJ1))))
  | .copyJ1 =>
    .pop (wK .jStk) (fun v o => wSet v { v.2.2 with b1 := o })
      (.branch (fun v => v.2.2.b1.isSome)
        (.push (wK .rev1) (fun v => v.2.2.b1.getD false)
          (.goto (fun _ => wL .copyJ1)))
        (.goto (fun _ => wL .copyJ2)))
  | .copyJ2 =>
    .pop (wK .rev1) (fun v o => wSet v { v.2.2 with b1 := o })
      (.branch (fun v => v.2.2.b1.isSome)
        (.push (wK .jStk) (fun v => v.2.2.b1.getD false)
          (.push (wK .pb) (fun v => v.2.2.b1.getD false)
            (.goto (fun _ => wL .copyJ2))))
        (.load (fun v => wSet v { v.2.2 with flag := false })
          (.goto (fun _ => wL .cmpLoop))))
  | .incJ =>
    .pop (wK .jStk) (fun v o => wSet v { v.2.2 with b1 := o })
      (.branch (fun v => v.2.2.b1.isSome)
        (.branch (fun v => v.2.2.b1.getD false)
          (.push (wK .rev1) (fun _ => false)
            (.goto (fun _ => wL .incJ)))
          (.push (wK .jStk) (fun _ => true)
            (.goto (fun _ => wL .incJRestore))))
        (.push (wK .rev1) (fun _ => true)
          (.goto (fun _ => wL .incJRestore))))
  | .incJRestore =>
    .pop (wK .rev1) (fun v o => wSet v { v.2.2 with b1 := o })
      (.branch (fun v => v.2.2.b1.isSome)
        (.push (wK .jStk) (fun v => v.2.2.b1.getD false)
          (.goto (fun _ => wL .incJRestore)))
        (.goto (fun _ => wL .mainLoop)))
  | .cmpLoop =>
    .pop (wK .pa) (fun v o => wSet v { v.2.2 with b1 := o })
      (.pop (wK .pb) (fun v o => wSet v { v.2.2 with b2 := o })
        (.branch (fun v => v.2.2.b1.isSome)
          (.branch (fun v => v.2.2.b2.isSome)
            (.push (wK .rev1) (fun v => v.2.2.b1.getD false)
              (.push (wK .rev2) (fun v => v.2.2.b2.getD false)
                (.load (fun v => wSet v { v.2.2 with
                    flag := if v.2.2.b1.getD false == v.2.2.b2.getD false
                            then v.2.2.flag else v.2.2.b2.getD false })
                  (.goto (fun _ => wL .cmpLoop)))))
            (.push (wK .rev1) (fun v => v.2.2.b1.getD false)
              (.goto (fun _ => wL .cmpDrainA))))
          (.branch (fun v => v.2.2.b2.isSome)
            (.push (wK .rev2) (fun v => v.2.2.b2.getD false)
              (.goto (fun _ => wL .cmpDrainB)))
            (.branch (fun v => v.2.2.flag)
              (.goto (fun _ => wL .ltMoveA))
              (.goto (fun _ => wL .geMoveB))))))
  | .cmpDrainA =>
    .pop (wK .pa) (fun v o => wSet v { v.2.2 with b1 := o })
      (.branch (fun v => v.2.2.b1.isSome)
        (.push (wK .rev1) (fun v => v.2.2.b1.getD false)
          (.goto (fun _ => wL .cmpDrainA)))
        (.goto (fun _ => wL .geMoveB)))
  | .cmpDrainB =>
    .pop (wK .pb) (fun v o => wSet v { v.2.2 with b1 := o })
      (.branch (fun v => v.2.2.b1.isSome)
        (.push (wK .rev2) (fun v => v.2.2.b1.getD false)
          (.goto (fun _ => wL .cmpDrainB)))
        (.goto (fun _ => wL .ltMoveA)))
  | .ltMoveA =>
    .pop (wK .rev1) (fun v o => wSet v { v.2.2 with b1 := o })
      (.branch (fun v => v.2.2.b1.isSome)
        (.push (wK .acc) (fun v => v.2.2.b1.getD false)
          (.goto (fun _ => wL .ltMoveA)))
        (.goto (fun _ => wL .ltDupB)))
  | .ltDupB =>
    .pop (wK .rev2) (fun v o => wSet v { v.2.2 with b1 := o })
      (.branch (fun v => v.2.2.b1.isSome)
        (.push (wK .pa) (fun v => v.2.2.b1.getD false)
          (.push (wK .pb) (fun v => v.2.2.b1.getD false)
            (.goto (fun _ => wL .ltDupB))))
        (.goto (fun _ => wL .mulLoop)))
  | .geMoveB =>
    .pop (wK .rev2) (fun v o => wSet v { v.2.2 with b1 := o })
      (.branch (fun v => v.2.2.b1.isSome)
        (.push (wK .acc) (fun v => v.2.2.b1.getD false)
          (.goto (fun _ => wL .geMoveB)))
        (.goto (fun _ => wL .geDupA)))
  | .geDupA =>
    .pop (wK .rev1) (fun v o => wSet v { v.2.2 with b1 := o })
      (.branch (fun v => v.2.2.b1.isSome)
        (.push (wK .pa) (fun v => v.2.2.b1.getD false)
          (.push (wK .pb) (fun v => v.2.2.b1.getD false)
            (.goto (fun _ => wL .geDupA))))
        (.load (fun v => wSet v { v.2.2 with flag := false, afterAdd := false })
          (.goto (fun _ => wL .addLoop))))
  | .addLoop =>
    .pop (wK .acc) (fun v o => wSet v { v.2.2 with b1 := o })
      (.pop (wK .pb) (fun v o => wSet v { v.2.2 with b2 := o })
        (.branch (fun v => v.2.2.b1.isSome || v.2.2.b2.isSome)
          (.branch (fun v => v.2.2.b2.isSome)
            (.push (wK .rev2) (fun v => v.2.2.b2.getD false)
              (.push (wK .rev1) (fun v =>
                  xor (xor (v.2.2.b1.getD false) (v.2.2.b2.getD false)) v.2.2.flag)
                (.load (fun v => wSet v { v.2.2 with
                    flag :=
                      let a := v.2.2.b1.getD false
                      let b := v.2.2.b2.getD false
                      let c := v.2.2.flag
                      (a && b) || (c && xor a b) })
                  (.goto (fun _ => wL .addLoop)))))
            (.push (wK .rev1) (fun v => xor (v.2.2.b1.getD false) v.2.2.flag)
              (.load (fun v => wSet v { v.2.2 with flag := v.2.2.b1.getD false && v.2.2.flag })
                (.goto (fun _ => wL .addLoop)))))
          (.branch (fun v => v.2.2.flag)
            (.push (wK .rev1) (fun _ => true)
              (.goto (fun _ => wL .addRevAcc)))
            (.goto (fun _ => wL .addRevAcc)))))
  | .addRevAcc =>
    .pop (wK .rev1) (fun v o => wSet v { v.2.2 with b1 := o })
      (.branch (fun v => v.2.2.b1.isSome)
        (.push (wK .acc) (fun v => v.2.2.b1.getD false)
          (.goto (fun _ => wL .addRevAcc)))
        (.goto (fun _ => wL .addRevB)))
  | .addRevB =>
    .pop (wK .rev2) (fun v o => wSet v { v.2.2 with b1 := o })
      (.branch (fun v => v.2.2.b1.isSome)
        (.push (wK .pb) (fun v => v.2.2.b1.getD false)
          (.goto (fun _ => wL .addRevB)))
        (.branch (fun v => v.2.2.afterAdd)
          (.goto (fun _ => wL .mulShift))
          (.goto (fun _ => wL .mulLoop))))
  | .mulLoop =>
    .pop (wK .pa) (fun v o => wSet v { v.2.2 with b1 := o })
      (.branch (fun v => v.2.2.b1.isSome)
        (.branch (fun v => v.2.2.b1.getD false)
          (.load (fun v => wSet v { v.2.2 with flag := false, afterAdd := true })
            (.goto (fun _ => wL .addLoop)))
          (.goto (fun _ => wL .mulShift)))
        (.goto (fun _ => wL .mulDrainB)))
  | .mulShift =>
    .peek (wK .pb) (fun v o => wSet v { v.2.2 with b1 := o })
      (.branch (fun v => v.2.2.b1.isSome)
        (.push (wK .pb) (fun _ => false)
          (.goto (fun _ => wL .mulLoop)))
        (.goto (fun _ => wL .mulLoop)))
  | .mulDrainB =>
    .pop (wK .pb) (fun v o => wSet v { v.2.2 with b1 := o })
      (.branch (fun v => v.2.2.b1.isSome)
        (.goto (fun _ => wL .mulDrainB))
        (.branch (fun v => v.2.2.pairCaller)
          (.goto (fun _ => wL .loadTRev))
          (.goto (fun _ => wL .loadGRev))))
  | .loadGRev =>
    .pop (wK .acc) (fun v o => wSet v { v.2.2 with b1 := o })
      (.branch (fun v => v.2.2.b1.isSome)
        (.push (wK .rev1) (fun v => v.2.2.b1.getD false)
          (.goto (fun _ => wL .loadGRev)))
        (.goto (fun _ => wL .loadG)))
  | .loadG =>
    .pop (wK .rev1) (fun v o => wSet v { v.2.2 with b1 := o })
      (.branch (fun v => v.2.2.b1.isSome)
        (.push (.inl cG.tm.k₀) (fun v => cG.inputAlphabet.invFun (v.2.2.b1.getD false))
          (.goto (fun _ => wL .loadG)))
        (.load (fun v => (cG.tm.initialState, v.2.1, { v.2.2 with b1 := none }))
          (.goto (fun _ => .inl cG.tm.main))))
  | .afterGRev =>
    .pop (.inl cG.tm.k₁) (fun v o => wSet v { v.2.2 with b1 := o.map cG.outputAlphabet })
      (.branch (fun v => v.2.2.b1.isSome)
        (.push (wK .rev1) (fun v => v.2.2.b1.getD false)
          (.goto (fun _ => wL .afterGRev)))
        (.goto (fun _ => wL .afterG)))
  | .afterG =>
    .pop (wK .rev1) (fun v o => wSet v { v.2.2 with b1 := o })
      (.branch (fun v => v.2.2.b1.isSome)
        (.push (wK .pb) (fun v => v.2.2.b1.getD false)
          (.goto (fun _ => wL .afterG)))
        (.load (fun v => wSet v { v.2.2 with pairCaller := true })
          (.goto (fun _ => wL .copyZ1))))
  | .loadTRev =>
    .pop (wK .acc) (fun v o => wSet v { v.2.2 with b1 := o })
      (.branch (fun v => v.2.2.b1.isSome)
        (.push (wK .rev1) (fun v => v.2.2.b1.getD false)
          (.goto (fun _ => wL .loadTRev)))
        (.goto (fun _ => wL .loadT)))
  | .loadT =>
    .pop (wK .rev1) (fun v o => wSet v { v.2.2 with b1 := o })
      (.branch (fun v => v.2.2.b1.isSome)
        (.push (.inr (.inl cT.tm.k₀)) (fun v => cT.inputAlphabet.invFun (v.2.2.b1.getD false))
          (.goto (fun _ => wL .loadT)))
        (.load (fun v => (v.1, cT.tm.initialState, { v.2.2 with b1 := none }))
          (.goto (fun _ => .inr (.inl cT.tm.main)))))
  | .afterT =>
    .pop (.inr (.inl cT.tm.k₁)) (fun v o => wSet v { v.2.2 with b1 := o.map cT.outputAlphabet })
      (.branch (fun v => v.2.2.b1 == some true)
        (.load (fun v => wSet v { v.2.2 with flag := true })
          (.goto (fun _ => wL .cleanU)))
        (.goto (fun _ => wL .incJ)))
  | .cleanU =>
    .pop (wK .uStk) (fun v o => wSet v { v.2.2 with b1 := o })
      (.branch (fun v => v.2.2.b1.isSome)
        (.goto (fun _ => wL .cleanU))
        (.goto (fun _ => wL .cleanZ)))
  | .cleanZ =>
    .pop (wK .zStk) (fun v o => wSet v { v.2.2 with b1 := o })
      (.branch (fun v => v.2.2.b1.isSome)
        (.goto (fun _ => wL .cleanZ))
        (.goto (fun _ => wL .cleanJ)))
  | .cleanJ =>
    .pop (wK .jStk) (fun v o => wSet v { v.2.2 with b1 := o })
      (.branch (fun v => v.2.2.b1.isSome)
        (.goto (fun _ => wL .cleanJ))
        (.push (wK .outStk) (fun v => v.2.2.flag)
          (.load (fun _ => (cG.tm.initialState, cT.tm.initialState, initWorkσ))
            .halt)))

abbrev searchTM {G : ℕ → ℕ} {T : ℕ → Bool}
    (cG : TM2ComputableInPolyTime encodingNatBool.encode encodingNatBool.encode G)
    (cT : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode T)
    (ℓ : Polynomial ℕ) : FinTM2 where
  K := AllK cG.tm cT.tm
  kDecidableEq := by
    letI := cG.tm.kDecidableEq
    letI := cT.tm.kDecidableEq
    infer_instance
  kFin := by
    letI := cG.tm.kFin
    letI := cT.tm.kFin
    infer_instance
  k₀ := wK .inStk
  k₁ := wK .outStk
  Γ := allΓ cG.tm cT.tm
  Λ := AllΛ cG.tm cT.tm (ℓ.natDegree + 1)
  main := wL .initCopy
  ΛFin := by
    letI := cG.tm.ΛFin
    letI := cT.tm.ΛFin
    infer_instance
  σ := Allσ cG.tm cT.tm
  initialState := (cG.tm.initialState, cT.tm.initialState, initWorkσ)
  σFin := by
    letI := cG.tm.σFin
    letI := cT.tm.σFin
    infer_instance
  Γk₀Fin := (inferInstance : Fintype Bool)
  m
    | .inl l => liftGStmt cG.tm cT.tm (ℓ.natDegree + 1) (cG.tm.m l)
    | .inr (.inl l) => liftTStmt cG.tm cT.tm (ℓ.natDegree + 1) (cT.tm.m l)
    | .inr (.inr l) => workStmt cG cT ℓ l

def combineStk (tmG tmT : FinTM2)
    (SG : ∀ k, List (tmG.Γ k)) (ST : ∀ k, List (tmT.Γ k)) (W : WorkStk) :
    ∀ k, List (allΓ tmG tmT k)
  | .inl k => SG k
  | .inr (.inl k) => ST k
  | .inr (.inr k) => W.toFun k

lemma update_combineStk_G (tmG tmT : FinTM2)
    (SG : ∀ k, List (tmG.Γ k)) (ST : ∀ k, List (tmT.Γ k)) (W : WorkStk)
    (k : tmG.K) (xs : List (tmG.Γ k)) :
    Function.update (combineStk tmG tmT SG ST W) (.inl k) xs =
      combineStk tmG tmT (Function.update SG k xs) ST W := by
  funext k'
  rcases k' with j | j | j
  · by_cases h : j = k
    · subst h; simp [combineStk]
    · simp [combineStk, h]
  · simp [combineStk]
  · simp [combineStk]

lemma update_combineStk_T (tmG tmT : FinTM2)
    (SG : ∀ k, List (tmG.Γ k)) (ST : ∀ k, List (tmT.Γ k)) (W : WorkStk)
    (k : tmT.K) (xs : List (tmT.Γ k)) :
    Function.update (combineStk tmG tmT SG ST W) (.inr (.inl k)) xs =
      combineStk tmG tmT SG (Function.update ST k xs) W := by
  funext k'
  rcases k' with j | j | j
  · simp [combineStk]
  · by_cases h : j = k
    · subst h; simp [combineStk]
    · simp [combineStk, h]
  · simp [combineStk]

lemma update_combineStk_W (tmG tmT : FinTM2)
    (SG : ∀ k, List (tmG.Γ k)) (ST : ∀ k, List (tmT.Γ k)) (W : WorkStk)
    (k : WorkK) (xs : List Bool) :
    Function.update (combineStk tmG tmT SG ST W) (wK k) xs =
      fun k' => match k' with
        | .inl j => SG j
        | .inr (.inl j) => ST j
        | .inr (.inr j) => Function.update W.toFun k xs j := by
  funext k'
  rcases k' with j | j | j
  · simp [combineStk, wK]
  · simp [combineStk, wK]
  · by_cases h : j = k
    · subst h; simp [wK]
    · simp [combineStk, wK, h]

lemma update_combineStk_W' (tmG tmT : FinTM2)
    (SG : ∀ k, List (tmG.Γ k)) (ST : ∀ k, List (tmT.Γ k)) (W W' : WorkStk)
    (k : WorkK) (xs : List Bool) (h : Function.update W.toFun k xs = W'.toFun) :
    Function.update (combineStk tmG tmT SG ST W) (wK k) xs =
      combineStk tmG tmT SG ST W' := by
  rw [update_combineStk_W, h]
  funext k'
  rcases k' with j | j | j <;> rfl

def singleK (tm : FinTM2) (k₀ : tm.K) (w : List (tm.Γ k₀)) : ∀ k, List (tm.Γ k) :=
  letI := tm.kDecidableEq
  Function.update (fun _ => []) k₀ w

lemma singleK_self (tm : FinTM2) (k₀ : tm.K) (w : List (tm.Γ k₀)) :
    singleK tm k₀ w k₀ = w := by
  dsimp only [singleK]; simp

lemma update_singleK_self (tm : FinTM2) (k₀ : tm.K) (w w' : List (tm.Γ k₀)) :
    Function.update (singleK tm k₀ w) k₀ w' = singleK tm k₀ w' := by
  dsimp only [singleK]; simp

lemma singleK_nil (tm : FinTM2) (k₀ : tm.K) :
    singleK tm k₀ [] = (fun _ => []) := by
  funext k; dsimp only [singleK]
  by_cases h : k = k₀
  · subst h; simp
  · simp [h]

lemma singleK_eq_initList (tm : FinTM2) (w : List (tm.Γ tm.k₀)) :
    singleK tm tm.k₀ w = (initList tm w).stk := by
  funext k; dsimp only [singleK, initList]
  by_cases h : k = tm.k₀
  · subst h; rw [Function.update_self, dif_pos rfl]; rfl
  · rw [Function.update_of_ne h, dif_neg h]

lemma singleK_eq_haltList (tm : FinTM2) (w : List (tm.Γ tm.k₁)) :
    singleK tm tm.k₁ w = (haltList tm w).stk := by
  funext k; dsimp only [singleK, haltList]
  by_cases h : k = tm.k₁
  · subst h; rw [Function.update_self, dif_pos rfl]; rfl
  · rw [Function.update_of_ne h, dif_neg h]

def wCfg {G : ℕ → ℕ} {T : ℕ → Bool}
    (cG : TM2ComputableInPolyTime encodingNatBool.encode encodingNatBool.encode G)
    (cT : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode T)
    (ℓ : Polynomial ℕ)
    (l : WorkL (ℓ.natDegree + 1)) (vG : cG.tm.σ) (vT : cT.tm.σ) (w : Workσ)
    (SG : ∀ k, List (cG.tm.Γ k)) (ST : ∀ k, List (cT.tm.Γ k)) (W : WorkStk) :
    (searchTM cG cT ℓ).Cfg where
  l := some (wL l)
  var := (vG, vT, w)
  stk := combineStk cG.tm cT.tm SG ST W

def liftGCfg {G : ℕ → ℕ} {T : ℕ → Bool}
    (cG : TM2ComputableInPolyTime encodingNatBool.encode encodingNatBool.encode G)
    (cT : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode T)
    (ℓ : Polynomial ℕ)
    (vT : cT.tm.σ) (w : Workσ) (ST : ∀ k, List (cT.tm.Γ k)) (W : WorkStk)
    (cfg : cG.tm.Cfg) : (searchTM cG cT ℓ).Cfg where
  l := some (cfg.l.elim (wL .afterGRev) .inl)
  var := (cfg.var, vT, w)
  stk := combineStk cG.tm cT.tm cfg.stk ST W

def liftTCfg {G : ℕ → ℕ} {T : ℕ → Bool}
    (cG : TM2ComputableInPolyTime encodingNatBool.encode encodingNatBool.encode G)
    (cT : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode T)
    (ℓ : Polynomial ℕ)
    (vG : cG.tm.σ) (w : Workσ) (SG : ∀ k, List (cG.tm.Γ k)) (W : WorkStk)
    (cfg : cT.tm.Cfg) : (searchTM cG cT ℓ).Cfg where
  l := some (cfg.l.elim (wL .afterT) (fun l => .inr (.inl l)))
  var := (vG, cfg.var, w)
  stk := combineStk cG.tm cT.tm SG cfg.stk W

lemma stepAux_liftGStmt {G : ℕ → ℕ} {T : ℕ → Bool}
    (cG : TM2ComputableInPolyTime encodingNatBool.encode encodingNatBool.encode G)
    (cT : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode T)
    (ℓ : Polynomial ℕ) (vT : cT.tm.σ) (w : Workσ) (ST : ∀ k, List (cT.tm.Γ k)) (W : WorkStk)
    (q : TM2.Stmt cG.tm.Γ cG.tm.Λ cG.tm.σ) (v : cG.tm.σ) (SG : ∀ k, List (cG.tm.Γ k)) :
    TM2.stepAux (liftGStmt cG.tm cT.tm (ℓ.natDegree + 1) q) (v, vT, w)
        (combineStk cG.tm cT.tm SG ST W) =
      liftGCfg cG cT ℓ vT w ST W (TM2.stepAux q v SG) := by
  induction q generalizing v SG with
  | push s f q ih =>
    simp only [liftGStmt, TM2.stepAux, combineStk]
    rw [update_combineStk_G]
    exact ih v (Function.update SG s (f v :: SG s))
  | peek s f q ih =>
    simp only [liftGStmt, TM2.stepAux, combineStk]
    exact ih (f v (SG s).head?) SG
  | pop s f q ih =>
    simp only [liftGStmt, TM2.stepAux, combineStk]
    rw [update_combineStk_G]
    exact ih (f v (SG s).head?) (Function.update SG s (SG s).tail)
  | load f q ih => exact ih (f v) SG
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftGStmt, TM2.stepAux]
    cases f v
    · exact ih₂ v SG
    · exact ih₁ v SG
  | goto f => rfl
  | halt => rfl

lemma stepAux_liftTStmt {G : ℕ → ℕ} {T : ℕ → Bool}
    (cG : TM2ComputableInPolyTime encodingNatBool.encode encodingNatBool.encode G)
    (cT : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode T)
    (ℓ : Polynomial ℕ) (vG : cG.tm.σ) (w : Workσ) (SG : ∀ k, List (cG.tm.Γ k)) (W : WorkStk)
    (q : TM2.Stmt cT.tm.Γ cT.tm.Λ cT.tm.σ) (v : cT.tm.σ) (ST : ∀ k, List (cT.tm.Γ k)) :
    TM2.stepAux (liftTStmt cG.tm cT.tm (ℓ.natDegree + 1) q) (vG, v, w)
        (combineStk cG.tm cT.tm SG ST W) =
      liftTCfg cG cT ℓ vG w SG W (TM2.stepAux q v ST) := by
  induction q generalizing v ST with
  | push s f q ih =>
    simp only [liftTStmt, TM2.stepAux, combineStk]
    rw [update_combineStk_T]
    exact ih v (Function.update ST s (f v :: ST s))
  | peek s f q ih =>
    simp only [liftTStmt, TM2.stepAux, combineStk]
    exact ih (f v (ST s).head?) ST
  | pop s f q ih =>
    simp only [liftTStmt, TM2.stepAux, combineStk]
    rw [update_combineStk_T]
    exact ih (f v (ST s).head?) (Function.update ST s (ST s).tail)
  | load f q ih => exact ih (f v) ST
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftTStmt, TM2.stepAux]
    cases f v
    · exact ih₂ v ST
    · exact ih₁ v ST
  | goto f => rfl
  | halt => rfl

lemma iterate_liftGCfg {G : ℕ → ℕ} {T : ℕ → Bool}
    (cG : TM2ComputableInPolyTime encodingNatBool.encode encodingNatBool.encode G)
    (cT : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode T)
    (ℓ : Polynomial ℕ) (vT : cT.tm.σ) (w : Workσ) (ST : ∀ k, List (cT.tm.Γ k)) (W : WorkStk)
    (t : ℕ) {cfg cfg' : cG.tm.Cfg}
    (h : (flip bind cG.tm.step)^[t] (some cfg) = some cfg') :
    (flip bind (searchTM cG cT ℓ).step)^[t] (some (liftGCfg cG cT ℓ vT w ST W cfg)) =
      some (liftGCfg cG cT ℓ vT w ST W cfg') := by
  induction t generalizing cfg with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h ⊢
    rw [h]
  | succ t ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind cG.tm.step)^[t] (cG.tm.step cfg) = some cfg' at h
    cases hstep : cG.tm.step cfg with
    | none =>
      rw [hstep] at h
      have hnone : ∀ m, (flip bind cG.tm.step)^[m] none = none := by
        intro m; induction m with | zero => rfl | succ m ihm => rw [Function.iterate_succ_apply]; exact ihm
      rw [hnone] at h; cases h
    | some cmid =>
      rw [hstep] at h
      have hlift : (searchTM cG cT ℓ).step (liftGCfg cG cT ℓ vT w ST W cfg) =
          some (liftGCfg cG cT ℓ vT w ST W cmid) := by
        cases cfg with
        | mk l v S =>
          cases l with
          | none => simp [FinTM2.step, TM2.step] at hstep
          | some l =>
            simp only [FinTM2.step, TM2.step] at hstep
            cases hstep
            exact congrArg some (stepAux_liftGStmt cG cT ℓ vT w ST W (cG.tm.m l) v S)
      have hbind : flip bind (searchTM cG cT ℓ).step (some (liftGCfg cG cT ℓ vT w ST W cfg)) =
          some (liftGCfg cG cT ℓ vT w ST W cmid) := hlift
      rw [hbind]
      exact ih h

lemma iterate_liftTCfg {G : ℕ → ℕ} {T : ℕ → Bool}
    (cG : TM2ComputableInPolyTime encodingNatBool.encode encodingNatBool.encode G)
    (cT : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode T)
    (ℓ : Polynomial ℕ) (vG : cG.tm.σ) (w : Workσ) (SG : ∀ k, List (cG.tm.Γ k)) (W : WorkStk)
    (t : ℕ) {cfg cfg' : cT.tm.Cfg}
    (h : (flip bind cT.tm.step)^[t] (some cfg) = some cfg') :
    (flip bind (searchTM cG cT ℓ).step)^[t] (some (liftTCfg cG cT ℓ vG w SG W cfg)) =
      some (liftTCfg cG cT ℓ vG w SG W cfg') := by
  induction t generalizing cfg with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h ⊢
    rw [h]
  | succ t ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind cT.tm.step)^[t] (cT.tm.step cfg) = some cfg' at h
    cases hstep : cT.tm.step cfg with
    | none =>
      rw [hstep] at h
      have hnone : ∀ m, (flip bind cT.tm.step)^[m] none = none := by
        intro m; induction m with | zero => rfl | succ m ihm => rw [Function.iterate_succ_apply]; exact ihm
      rw [hnone] at h; cases h
    | some cmid =>
      rw [hstep] at h
      have hlift : (searchTM cG cT ℓ).step (liftTCfg cG cT ℓ vG w SG W cfg) =
          some (liftTCfg cG cT ℓ vG w SG W cmid) := by
        cases cfg with
        | mk l v S =>
          cases l with
          | none => simp [FinTM2.step, TM2.step] at hstep
          | some l =>
            simp only [FinTM2.step, TM2.step] at hstep
            cases hstep
            exact congrArg some (stepAux_liftTStmt cG cT ℓ vG w SG W (cT.tm.m l) v S)
      have hbind : flip bind (searchTM cG cT ℓ).step (some (liftTCfg cG cT ℓ vG w SG W cfg)) =
          some (liftTCfg cG cT ℓ vG w SG W cmid) := hlift
      rw [hbind]
      exact ih h

lemma initList_searchTM {G : ℕ → ℕ} {T : ℕ → Bool}
    (cG : TM2ComputableInPolyTime encodingNatBool.encode encodingNatBool.encode G)
    (cT : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode T)
    (ℓ : Polynomial ℕ) (x : List Bool) :
    initList (searchTM cG cT ℓ) x =
      wCfg cG cT ℓ .initCopy cG.tm.initialState cT.tm.initialState initWorkσ
        (fun _ => []) (fun _ => []) { emptyWorkStk with inS := x } := by
  simp only [initList, wCfg]
  congr 1
  funext k
  rcases k with j | j | j
  · rw [dif_neg (by simp [wK])]; rfl
  · rw [dif_neg (by simp [wK])]; rfl
  · cases j with
    | inStk => rw [dif_pos rfl]; rfl
    | _ => rw [dif_neg (by simp [wK])]; rfl

lemma haltList_searchTM {G : ℕ → ℕ} {T : ℕ → Bool}
    (cG : TM2ComputableInPolyTime encodingNatBool.encode encodingNatBool.encode G)
    (cT : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode T)
    (ℓ : Polynomial ℕ) (out : List Bool) :
    (⟨none, (cG.tm.initialState, cT.tm.initialState, initWorkσ),
      combineStk cG.tm cT.tm (fun _ => []) (fun _ => [])
        { emptyWorkStk with outS := out }⟩ : (searchTM cG cT ℓ).Cfg) =
      haltList (searchTM cG cT ℓ) out := by
  dsimp only [haltList]
  congr 1
  funext k
  rcases k with j | j | j
  · rw [dif_neg (by simp [wK])]; rfl
  · rw [dif_neg (by simp [wK])]; rfl
  · cases j with
    | outStk => rw [dif_pos rfl]; rfl
    | _ => rw [dif_neg (by simp [wK])]; rfl

/-! ### Section 3: Subroutine execution lemmas -/

lemma upd_inS (tmG tmT : FinTM2) (SG : ∀ k, List (tmG.Γ k)) (ST : ∀ k, List (tmT.Γ k))
    (W : WorkStk) (l : List Bool) :
    Function.update (combineStk tmG tmT SG ST W) (wK .inStk) l =
      combineStk tmG tmT SG ST { W with inS := l } :=
  update_combineStk_W' tmG tmT SG ST W _ .inStk l (update_toFun_inStk W l)

lemma upd_outS (tmG tmT : FinTM2) (SG : ∀ k, List (tmG.Γ k)) (ST : ∀ k, List (tmT.Γ k))
    (W : WorkStk) (l : List Bool) :
    Function.update (combineStk tmG tmT SG ST W) (wK .outStk) l =
      combineStk tmG tmT SG ST { W with outS := l } :=
  update_combineStk_W' tmG tmT SG ST W _ .outStk l (update_toFun_outStk W l)

lemma upd_zS (tmG tmT : FinTM2) (SG : ∀ k, List (tmG.Γ k)) (ST : ∀ k, List (tmT.Γ k))
    (W : WorkStk) (l : List Bool) :
    Function.update (combineStk tmG tmT SG ST W) (wK .zStk) l =
      combineStk tmG tmT SG ST { W with zS := l } :=
  update_combineStk_W' tmG tmT SG ST W _ .zStk l (update_toFun_zStk W l)

lemma upd_uS (tmG tmT : FinTM2) (SG : ∀ k, List (tmG.Γ k)) (ST : ∀ k, List (tmT.Γ k))
    (W : WorkStk) (l : List Bool) :
    Function.update (combineStk tmG tmT SG ST W) (wK .uStk) l =
      combineStk tmG tmT SG ST { W with uS := l } :=
  update_combineStk_W' tmG tmT SG ST W _ .uStk l (update_toFun_uStk W l)

lemma upd_jS (tmG tmT : FinTM2) (SG : ∀ k, List (tmG.Γ k)) (ST : ∀ k, List (tmT.Γ k))
    (W : WorkStk) (l : List Bool) :
    Function.update (combineStk tmG tmT SG ST W) (wK .jStk) l =
      combineStk tmG tmT SG ST { W with jS := l } :=
  update_combineStk_W' tmG tmT SG ST W _ .jStk l (update_toFun_jStk W l)

lemma upd_nS (tmG tmT : FinTM2) (SG : ∀ k, List (tmG.Γ k)) (ST : ∀ k, List (tmT.Γ k))
    (W : WorkStk) (l : List Bool) :
    Function.update (combineStk tmG tmT SG ST W) (wK .nStk) l =
      combineStk tmG tmT SG ST { W with nS := l } :=
  update_combineStk_W' tmG tmT SG ST W _ .nStk l (update_toFun_nStk W l)

lemma upd_paS (tmG tmT : FinTM2) (SG : ∀ k, List (tmG.Γ k)) (ST : ∀ k, List (tmT.Γ k))
    (W : WorkStk) (l : List Bool) :
    Function.update (combineStk tmG tmT SG ST W) (wK .pa) l =
      combineStk tmG tmT SG ST { W with paS := l } :=
  update_combineStk_W' tmG tmT SG ST W _ .pa l (update_toFun_pa W l)

lemma upd_pbS (tmG tmT : FinTM2) (SG : ∀ k, List (tmG.Γ k)) (ST : ∀ k, List (tmT.Γ k))
    (W : WorkStk) (l : List Bool) :
    Function.update (combineStk tmG tmT SG ST W) (wK .pb) l =
      combineStk tmG tmT SG ST { W with pbS := l } :=
  update_combineStk_W' tmG tmT SG ST W _ .pb l (update_toFun_pb W l)

lemma upd_accS (tmG tmT : FinTM2) (SG : ∀ k, List (tmG.Γ k)) (ST : ∀ k, List (tmT.Γ k))
    (W : WorkStk) (l : List Bool) :
    Function.update (combineStk tmG tmT SG ST W) (wK .acc) l =
      combineStk tmG tmT SG ST { W with accS := l } :=
  update_combineStk_W' tmG tmT SG ST W _ .acc l (update_toFun_acc W l)

lemma upd_rev1S (tmG tmT : FinTM2) (SG : ∀ k, List (tmG.Γ k)) (ST : ∀ k, List (tmT.Γ k))
    (W : WorkStk) (l : List Bool) :
    Function.update (combineStk tmG tmT SG ST W) (wK .rev1) l =
      combineStk tmG tmT SG ST { W with rev1S := l } :=
  update_combineStk_W' tmG tmT SG ST W _ .rev1 l (update_toFun_rev1 W l)

lemma upd_rev2S (tmG tmT : FinTM2) (SG : ∀ k, List (tmG.Γ k)) (ST : ∀ k, List (tmT.Γ k))
    (W : WorkStk) (l : List Bool) :
    Function.update (combineStk tmG tmT SG ST W) (wK .rev2) l =
      combineStk tmG tmT SG ST { W with rev2S := l } :=
  update_combineStk_W' tmG tmT SG ST W _ .rev2 l (update_toFun_rev2 W l)

section Subroutines

variable {G : ℕ → ℕ} {T : ℕ → Bool}
variable (cG : TM2ComputableInPolyTime encodingNatBool.encode encodingNatBool.encode G)
variable (cT : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode T)
variable (ℓ : Polynomial ℕ)

lemma run_initCopy (vG : cG.tm.σ) (vT : cT.tm.σ) (SG : ∀ k, List (cG.tm.Γ k))
    (ST : ∀ k, List (cT.tm.Γ k)) (W : WorkStk) (xs rev : List Bool) (m : ℕ) (w : Workσ) :
    ReachesIn (searchTM cG cT ℓ)
      (wCfg cG cT ℓ .initCopy vG vT w SG ST
        { W with inS := xs, rev1S := rev, nS := List.replicate m false })
      (wCfg cG cT ℓ .initRestore vG vT { w with b1 := none } SG ST
        { W with inS := [], rev1S := xs.reverse ++ rev, nS := List.replicate (xs.length + m) false })
      (xs.length + 1) := by
  induction xs generalizing rev m w with
  | nil =>
    refine ReachesIn.step ?_
    simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
      WorkStk.toFun, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      upd_inS, List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add]
    rfl
  | cons b xs ih =>
    have hstep : (searchTM cG cT ℓ).step
        (wCfg cG cT ℓ .initCopy vG vT w SG ST
          { W with inS := b :: xs, rev1S := rev, nS := List.replicate m false }) =
        some (wCfg cG cT ℓ .initCopy vG vT { w with b1 := some b } SG ST
          { W with inS := xs, rev1S := b :: rev, nS := List.replicate (m + 1) false }) := by
      simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
        WorkStk.toFun, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        Option.getD_some, upd_inS, upd_rev1S, upd_nS, List.replicate_succ]
      rfl
    have hrest := ih (b :: rev) (m + 1) { w with b1 := some b }
    have hrev : xs.reverse ++ b :: rev = (b :: xs).reverse ++ rev := by
      simp [List.reverse_cons, List.append_assoc]
    have hadd : xs.length + (m + 1) = (b :: xs).length + m := by simp; omega
    rw [hrev, hadd] at hrest
    exact (ReachesIn.step_trans hstep hrest).mono (by simp)

lemma run_initRestore (vG : cG.tm.σ) (vT : cT.tm.σ) (SG : ∀ k, List (cG.tm.Γ k))
    (ST : ∀ k, List (cT.tm.Γ k)) (W : WorkStk) (r acc : List Bool) (w : Workσ) :
    ReachesIn (searchTM cG cT ℓ)
      (wCfg cG cT ℓ .initRestore vG vT w SG ST { W with rev1S := r, zS := acc })
      (wCfg cG cT ℓ (hornerStart (ℓ.natDegree + 1) 0) vG vT { w with b1 := none } SG ST
        { W with rev1S := [], zS := r.reverse ++ acc })
      (r.length + 1) := by
  induction r generalizing acc w with
  | nil =>
    refine ReachesIn.step ?_
    simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
      WorkStk.toFun, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      upd_rev1S, List.reverse_nil, List.nil_append]
    rfl
  | cons b r ih =>
    have hstep : (searchTM cG cT ℓ).step
        (wCfg cG cT ℓ .initRestore vG vT w SG ST { W with rev1S := b :: r, zS := acc }) =
        some (wCfg cG cT ℓ .initRestore vG vT { w with b1 := some b } SG ST
          { W with rev1S := r, zS := b :: acc }) := by
      simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
        WorkStk.toFun, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        Option.getD_some, upd_rev1S, upd_zS]
      rfl
    have hrest := ih (b :: acc) { w with b1 := some b }
    rw [show r.reverse ++ b :: acc = (b :: r).reverse ++ acc by
      simp [List.reverse_cons, List.append_assoc]] at hrest
    exact (ReachesIn.step_trans hstep hrest).mono (by simp)

lemma run_hMulAdd (i : Fin (ℓ.natDegree + 1)) (vG : cG.tm.σ) (vT : cT.tm.σ)
    (SG : ∀ k, List (cG.tm.Γ k)) (ST : ∀ k, List (cT.tm.Γ k)) (W : WorkStk)
    (n t na : ℕ) (w : Workσ) :
    ReachesIn (searchTM cG cT ℓ)
      (wCfg cG cT ℓ (.hMulAdd i) vG vT w SG ST
        { W with
          nS := List.replicate n false, rev1S := List.replicate t false,
          rev2S := List.replicate na false })
      (wCfg cG cT ℓ (.hMulRestore i) vG vT { w with b1 := none } SG ST
        { W with
          nS := [], rev1S := List.replicate (n + t) false,
          rev2S := List.replicate (n + na) false })
      (n + 1) := by
  induction n generalizing t na w with
  | zero =>
    refine ReachesIn.step ?_
    simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
      WorkStk.toFun, List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.cond_false, upd_nS, Nat.zero_add]
    rfl
  | succ n ih =>
    have hstep : (searchTM cG cT ℓ).step
        (wCfg cG cT ℓ (.hMulAdd i) vG vT w SG ST
          { W with
            nS := List.replicate (n + 1) false, rev1S := List.replicate t false,
            rev2S := List.replicate na false }) =
        some (wCfg cG cT ℓ (.hMulAdd i) vG vT { w with b1 := some false } SG ST
          { W with
            nS := List.replicate n false, rev1S := List.replicate (t + 1) false,
            rev2S := List.replicate (na + 1) false }) := by
      simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
        WorkStk.toFun, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
        Bool.cond_true, upd_nS, upd_rev1S, upd_rev2S]
      rfl
    have hrest := ih (t + 1) (na + 1) { w with b1 := some false }
    rw [show n + (t + 1) = n + 1 + t by omega, show n + (na + 1) = n + 1 + na by omega] at hrest
    exact ReachesIn.step_trans hstep hrest

lemma run_hMulRestore (i : Fin (ℓ.natDegree + 1)) (vG : cG.tm.σ) (vT : cT.tm.σ)
    (SG : ∀ k, List (cG.tm.Γ k)) (ST : ∀ k, List (cT.tm.Γ k)) (W : WorkStk)
    (n t : ℕ) (w : Workσ) :
    ReachesIn (searchTM cG cT ℓ)
      (wCfg cG cT ℓ (.hMulRestore i) vG vT w SG ST
        { W with nS := List.replicate n false, rev1S := List.replicate t false })
      (wCfg cG cT ℓ (.hMulPop i) vG vT { w with b1 := none } SG ST
        { W with nS := List.replicate (t + n) false, rev1S := [] })
      (t + 1) := by
  induction t generalizing n w with
  | zero =>
    refine ReachesIn.step ?_
    simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
      WorkStk.toFun, List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.cond_false, upd_rev1S, Nat.zero_add]
    rfl
  | succ t ih =>
    have hstep : (searchTM cG cT ℓ).step
        (wCfg cG cT ℓ (.hMulRestore i) vG vT w SG ST
          { W with nS := List.replicate n false, rev1S := List.replicate (t + 1) false }) =
        some (wCfg cG cT ℓ (.hMulRestore i) vG vT { w with b1 := some false } SG ST
          { W with nS := List.replicate (n + 1) false, rev1S := List.replicate t false }) := by
      simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
        WorkStk.toFun, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
        Bool.cond_true, upd_rev1S, upd_nS]
      rfl
    have hrest := ih (n + 1) { w with b1 := some false }
    rw [show t + (n + 1) = t + 1 + n by omega] at hrest
    exact ReachesIn.step_trans hstep hrest

lemma run_hMulPop (i : Fin (ℓ.natDegree + 1)) (vG : cG.tm.σ) (vT : cT.tm.σ)
    (SG : ∀ k, List (cG.tm.Γ k)) (ST : ∀ k, List (cT.tm.Γ k)) (W : WorkStk)
    (n a na : ℕ) (w : Workσ) :
    ReachesIn (searchTM cG cT ℓ)
      (wCfg cG cT ℓ (.hMulPop i) vG vT w SG ST
        { W with
          nS := List.replicate n false, uS := List.replicate a false,
          rev1S := [], rev2S := List.replicate na false })
      (wCfg cG cT ℓ (.hMulMove i) vG vT { w with b1 := none } SG ST
        { W with
          nS := List.replicate n false, uS := [],
          rev1S := [], rev2S := List.replicate (a * n + na) false })
      (a * (2 * n + 3) + 1) := by
  induction a generalizing na w with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add]
    refine ReachesIn.step ?_
    simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
      WorkStk.toFun, List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.cond_false, upd_uS]
    rfl
  | succ a ih =>
    have hpop : (searchTM cG cT ℓ).step
        (wCfg cG cT ℓ (.hMulPop i) vG vT w SG ST
          { W with
            nS := List.replicate n false, uS := List.replicate (a + 1) false,
            rev1S := [], rev2S := List.replicate na false }) =
        some (wCfg cG cT ℓ (.hMulAdd i) vG vT { w with b1 := some false } SG ST
          { W with
            nS := List.replicate n false, uS := List.replicate a false,
            rev1S := [], rev2S := List.replicate na false }) := by
      simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
        WorkStk.toFun, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
        Bool.cond_true, upd_uS]
      rfl
    have hadd := run_hMulAdd cG cT ℓ i vG vT SG ST { W with uS := List.replicate a false }
      n 0 na { w with b1 := some false }
    have hres := run_hMulRestore cG cT ℓ i vG vT SG ST
      { W with uS := List.replicate a false, rev2S := List.replicate (n + na) false }
      0 n { w with b1 := none }
    simp only [List.replicate_zero, Nat.add_zero] at hadd hres
    have hrest := ih (n + na) { w with b1 := none }
    rw [show a * n + (n + na) = (a + 1) * n + na by ring] at hrest
    exact (ReachesIn.step_trans hpop ((hadd.trans hres).trans hrest)).mono (by
      have : (n + 1 + (n + 1) + (a * (2 * n + 3) + 1)) + 1 = (a + 1) * (2 * n + 3) + 1 := by ring
      omega)

lemma run_hMulMove (i : Fin (ℓ.natDegree + 1)) (vG : cG.tm.σ) (vT : cT.tm.σ)
    (SG : ∀ k, List (cG.tm.Γ k)) (ST : ∀ k, List (cT.tm.Γ k)) (W : WorkStk)
    (a na : ℕ) (w : Workσ) :
    ReachesIn (searchTM cG cT ℓ)
      (wCfg cG cT ℓ (.hMulMove i) vG vT w SG ST
        { W with uS := List.replicate a false, rev2S := List.replicate na false })
      (wCfg cG cT ℓ (hornerStart (ℓ.natDegree + 1) (i.val + 1)) vG vT { w with b1 := none } SG ST
        { W with uS := List.replicate (na + a + ℓ.coeff (ℓ.natDegree - i.val)) false, rev2S := [] })
      (na + 1) := by
  induction na generalizing a w with
  | zero =>
    refine ReachesIn.step ?_
    simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
      WorkStk.toFun, List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.cond_false, upd_rev2S, stepAux_pushList, List.reverse_replicate, upd_uS,
      Nat.zero_add]
    have hrep : List.replicate (ℓ.coeff (ℓ.natDegree - i.val)) false ++ List.replicate a false =
        List.replicate (a + ℓ.coeff (ℓ.natDegree - i.val)) false := by
      rw [← List.replicate_add, Nat.add_comm]
    rw [hrep]
    rfl
  | succ na ih =>
    have hstep : (searchTM cG cT ℓ).step
        (wCfg cG cT ℓ (.hMulMove i) vG vT w SG ST
          { W with uS := List.replicate a false, rev2S := List.replicate (na + 1) false }) =
        some (wCfg cG cT ℓ (.hMulMove i) vG vT { w with b1 := some false } SG ST
          { W with uS := List.replicate (a + 1) false, rev2S := List.replicate na false }) := by
      simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
        WorkStk.toFun, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
        Bool.cond_true, upd_rev2S, upd_uS]
      rfl
    have hrest := ih (a + 1) { w with b1 := some false }
    rw [show na + (a + 1) + ℓ.coeff (ℓ.natDegree - i.val) =
      na + 1 + a + ℓ.coeff (ℓ.natDegree - i.val) by omega] at hrest
    exact ReachesIn.step_trans hstep hrest

lemma run_horner (vG : cG.tm.σ) (vT : cT.tm.σ)
    (SG : ∀ k, List (cG.tm.Γ k)) (ST : ∀ k, List (cT.tm.Γ k)) (W : WorkStk) (n : ℕ) :
    ∀ k i : ℕ, i + k = ℓ.natDegree + 1 → ∀ w : Workσ,
      ∃ w' : Workσ, ReachesIn (searchTM cG cT ℓ)
        (wCfg cG cT ℓ (hornerStart (ℓ.natDegree + 1) i) vG vT w SG ST
          { W with
            nS := List.replicate n false,
            uS := List.replicate (hornerStep ℓ (ℓ.natDegree + 1) n i) false,
            rev1S := [], rev2S := [] })
        (wCfg cG cT ℓ .drainN vG vT w' SG ST
          { W with
            nS := List.replicate n false,
            uS := List.replicate (ℓ.eval n) false,
            rev1S := [], rev2S := [] })
        (k * (ℓ.eval (n + 1) * (3 * n + 3) + 2)) := by
  intro k
  induction k with
  | zero =>
    intro i hi w
    have hid : i = ℓ.natDegree + 1 := by omega
    subst hid
    refine ⟨w, ?_⟩
    simp only [hornerStart, lt_self_iff_false, ↓reduceDIte, hornerStep_eq_eval, Nat.zero_mul]
    exact ReachesIn.refl _ _
  | succ k ih =>
    intro i hi w
    have hlt : i < ℓ.natDegree + 1 := by omega
    have hstart : hornerStart (ℓ.natDegree + 1) i = .hMulPop ⟨i, hlt⟩ := by
      simp [hornerStart, hlt]
    rw [hstart]
    set a := hornerStep ℓ (ℓ.natDegree + 1) n i
    have hpop := run_hMulPop cG cT ℓ ⟨i, hlt⟩ vG vT SG ST W n a 0 w
    have hmove := run_hMulMove cG cT ℓ ⟨i, hlt⟩ vG vT SG ST
      { W with nS := List.replicate n false, rev1S := [] } 0 (a * n) { w with b1 := none }
    simp only [List.replicate_zero, Nat.add_zero] at hpop hmove
    have hstep_eq : a * n + ℓ.coeff (ℓ.natDegree - i) =
        hornerStep ℓ (ℓ.natDegree + 1) n (i + 1) := by
      simp only [hornerStep, a]
      have : ℓ.natDegree + 1 - 1 - i = ℓ.natDegree - i := by omega
      rw [this]
    rw [hstep_eq] at hmove
    obtain ⟨w', hrest⟩ := ih (i + 1) (by omega) { w with b1 := none }
    have ha_le : a ≤ ℓ.eval (n + 1) := hornerStep_le_eval_succ ℓ n i (by omega)
    refine ⟨w', ((hpop.trans hmove).trans hrest).mono ?_⟩
    have h1 : a * (2 * n + 3) + 1 + (a * n + 1) = a * (3 * n + 3) + 2 := by ring
    have h2 : a * (3 * n + 3) ≤ ℓ.eval (n + 1) * (3 * n + 3) :=
      Nat.mul_le_mul_right _ ha_le
    have h3 : (k + 1) * (ℓ.eval (n + 1) * (3 * n + 3) + 2) =
        (ℓ.eval (n + 1) * (3 * n + 3) + 2) + k * (ℓ.eval (n + 1) * (3 * n + 3) + 2) := by ring
    omega

lemma run_drainN (vG : cG.tm.σ) (vT : cT.tm.σ) (SG : ∀ k, List (cG.tm.Γ k))
    (ST : ∀ k, List (cT.tm.Γ k)) (W : WorkStk) (xs : List Bool) (w : Workσ) :
    ReachesIn (searchTM cG cT ℓ)
      (wCfg cG cT ℓ .drainN vG vT w SG ST { W with nS := xs })
      (wCfg cG cT ℓ .mainLoop vG vT { w with b1 := none } SG ST { W with nS := [] })
      (xs.length + 1) := by
  induction xs generalizing w with
  | nil =>
    refine ReachesIn.step ?_
    simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
      WorkStk.toFun, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, upd_nS]
    rfl
  | cons b xs ih =>
    have hstep : (searchTM cG cT ℓ).step
        (wCfg cG cT ℓ .drainN vG vT w SG ST { W with nS := b :: xs }) =
        some (wCfg cG cT ℓ .drainN vG vT { w with b1 := some b } SG ST { W with nS := xs }) := by
      simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
        WorkStk.toFun, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, upd_nS]
      rfl
    exact (ReachesIn.step_trans hstep (ih { w with b1 := some b })).mono (by simp)

lemma run_copyZ1 (vG : cG.tm.σ) (vT : cT.tm.σ) (SG : ∀ k, List (cG.tm.Γ k))
    (ST : ∀ k, List (cT.tm.Γ k)) (W : WorkStk) (xs r : List Bool) (w : Workσ) :
    ReachesIn (searchTM cG cT ℓ)
      (wCfg cG cT ℓ .copyZ1 vG vT w SG ST { W with zS := xs, rev1S := r })
      (wCfg cG cT ℓ .copyZ2 vG vT { w with b1 := none } SG ST
        { W with zS := [], rev1S := xs.reverse ++ r })
      (xs.length + 1) := by
  induction xs generalizing r w with
  | nil =>
    refine ReachesIn.step ?_
    simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
      WorkStk.toFun, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, upd_zS,
      List.reverse_nil, List.nil_append]
    rfl
  | cons b xs ih =>
    have hstep : (searchTM cG cT ℓ).step
        (wCfg cG cT ℓ .copyZ1 vG vT w SG ST { W with zS := b :: xs, rev1S := r }) =
        some (wCfg cG cT ℓ .copyZ1 vG vT { w with b1 := some b } SG ST
          { W with zS := xs, rev1S := b :: r }) := by
      simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
        WorkStk.toFun, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        Option.getD_some, upd_zS, upd_rev1S]
      rfl
    have hrest := ih (b :: r) { w with b1 := some b }
    rw [show xs.reverse ++ b :: r = (b :: xs).reverse ++ r by
      simp [List.reverse_cons, List.append_assoc]] at hrest
    exact (ReachesIn.step_trans hstep hrest).mono (by simp)

lemma run_copyZ2 (vG : cG.tm.σ) (vT : cT.tm.σ) (SG : ∀ k, List (cG.tm.Γ k))
    (ST : ∀ k, List (cT.tm.Γ k)) (W : WorkStk) (r acc1 acc2 : List Bool) (w : Workσ) :
    ReachesIn (searchTM cG cT ℓ)
      (wCfg cG cT ℓ .copyZ2 vG vT w SG ST { W with rev1S := r, zS := acc1, paS := acc2 })
      (wCfg cG cT ℓ (if w.pairCaller then .cmpLoop else .copyJ1) vG vT
        { w with b1 := none, flag := if w.pairCaller then false else w.flag } SG ST
        { W with rev1S := [], zS := r.reverse ++ acc1, paS := r.reverse ++ acc2 })
      (r.length + 1) := by
  induction r generalizing acc1 acc2 w with
  | nil =>
    refine ReachesIn.step ?_
    cases hpc : w.pairCaller
    · simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
        WorkStk.toFun, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
        upd_rev1S, List.reverse_nil, List.nil_append, hpc]
      rfl
    · simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
        WorkStk.toFun, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
        upd_rev1S, List.reverse_nil, List.nil_append, hpc, Bool.cond_true, ↓reduceIte]
      rfl
  | cons b r ih =>
    have hstep : (searchTM cG cT ℓ).step
        (wCfg cG cT ℓ .copyZ2 vG vT w SG ST { W with rev1S := b :: r, zS := acc1, paS := acc2 }) =
        some (wCfg cG cT ℓ .copyZ2 vG vT { w with b1 := some b } SG ST
          { W with rev1S := r, zS := b :: acc1, paS := b :: acc2 }) := by
      simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
        WorkStk.toFun, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        Option.getD_some, upd_rev1S, upd_zS, upd_paS]
      rfl
    have hrest := ih (b :: acc1) (b :: acc2) { w with b1 := some b }
    rw [show r.reverse ++ b :: acc1 = (b :: r).reverse ++ acc1 by
        simp [List.reverse_cons, List.append_assoc],
      show r.reverse ++ b :: acc2 = (b :: r).reverse ++ acc2 by
        simp [List.reverse_cons, List.append_assoc]] at hrest
    exact (ReachesIn.step_trans hstep hrest).mono (by simp)

lemma run_copyJ1 (vG : cG.tm.σ) (vT : cT.tm.σ) (SG : ∀ k, List (cG.tm.Γ k))
    (ST : ∀ k, List (cT.tm.Γ k)) (W : WorkStk) (xs r : List Bool) (w : Workσ) :
    ReachesIn (searchTM cG cT ℓ)
      (wCfg cG cT ℓ .copyJ1 vG vT w SG ST { W with jS := xs, rev1S := r })
      (wCfg cG cT ℓ .copyJ2 vG vT { w with b1 := none } SG ST
        { W with jS := [], rev1S := xs.reverse ++ r })
      (xs.length + 1) := by
  induction xs generalizing r w with
  | nil =>
    refine ReachesIn.step ?_
    simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
      WorkStk.toFun, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, upd_jS,
      List.reverse_nil, List.nil_append]
    rfl
  | cons b xs ih =>
    have hstep : (searchTM cG cT ℓ).step
        (wCfg cG cT ℓ .copyJ1 vG vT w SG ST { W with jS := b :: xs, rev1S := r }) =
        some (wCfg cG cT ℓ .copyJ1 vG vT { w with b1 := some b } SG ST
          { W with jS := xs, rev1S := b :: r }) := by
      simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
        WorkStk.toFun, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        Option.getD_some, upd_jS, upd_rev1S]
      rfl
    have hrest := ih (b :: r) { w with b1 := some b }
    rw [show xs.reverse ++ b :: r = (b :: xs).reverse ++ r by
      simp [List.reverse_cons, List.append_assoc]] at hrest
    exact (ReachesIn.step_trans hstep hrest).mono (by simp)

lemma run_copyJ2 (vG : cG.tm.σ) (vT : cT.tm.σ) (SG : ∀ k, List (cG.tm.Γ k))
    (ST : ∀ k, List (cT.tm.Γ k)) (W : WorkStk) (r acc1 acc2 : List Bool) (w : Workσ) :
    ReachesIn (searchTM cG cT ℓ)
      (wCfg cG cT ℓ .copyJ2 vG vT w SG ST { W with rev1S := r, jS := acc1, pbS := acc2 })
      (wCfg cG cT ℓ .cmpLoop vG vT { w with b1 := none, flag := false } SG ST
        { W with rev1S := [], jS := r.reverse ++ acc1, pbS := r.reverse ++ acc2 })
      (r.length + 1) := by
  induction r generalizing acc1 acc2 w with
  | nil =>
    refine ReachesIn.step ?_
    simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
      WorkStk.toFun, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      upd_rev1S, List.reverse_nil, List.nil_append]
    rfl
  | cons b r ih =>
    have hstep : (searchTM cG cT ℓ).step
        (wCfg cG cT ℓ .copyJ2 vG vT w SG ST { W with rev1S := b :: r, jS := acc1, pbS := acc2 }) =
        some (wCfg cG cT ℓ .copyJ2 vG vT { w with b1 := some b } SG ST
          { W with rev1S := r, jS := b :: acc1, pbS := b :: acc2 }) := by
      simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
        WorkStk.toFun, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        Option.getD_some, upd_rev1S, upd_jS, upd_pbS]
      rfl
    have hrest := ih (b :: acc1) (b :: acc2) { w with b1 := some b }
    rw [show r.reverse ++ b :: acc1 = (b :: r).reverse ++ acc1 by
        simp [List.reverse_cons, List.append_assoc],
      show r.reverse ++ b :: acc2 = (b :: r).reverse ++ acc2 by
        simp [List.reverse_cons, List.append_assoc]] at hrest
    exact (ReachesIn.step_trans hstep hrest).mono (by simp)

lemma run_cmpDrainA (vG : cG.tm.σ) (vT : cT.tm.σ) (SG : ∀ k, List (cG.tm.Γ k))
    (ST : ∀ k, List (cT.tm.Γ k)) (W : WorkStk) (xs r : List Bool) (w : Workσ) :
    ReachesIn (searchTM cG cT ℓ)
      (wCfg cG cT ℓ .cmpDrainA vG vT w SG ST { W with paS := xs, rev1S := r })
      (wCfg cG cT ℓ .geMoveB vG vT { w with b1 := none } SG ST
        { W with paS := [], rev1S := xs.reverse ++ r })
      (xs.length + 1) := by
  induction xs generalizing r w with
  | nil =>
    refine ReachesIn.step ?_
    simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
      WorkStk.toFun, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      upd_paS, List.reverse_nil, List.nil_append]
    rfl
  | cons b xs ih =>
    have hstep : (searchTM cG cT ℓ).step
        (wCfg cG cT ℓ .cmpDrainA vG vT w SG ST { W with paS := b :: xs, rev1S := r }) =
        some (wCfg cG cT ℓ .cmpDrainA vG vT { w with b1 := some b } SG ST
          { W with paS := xs, rev1S := b :: r }) := by
      simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
        WorkStk.toFun, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        Option.getD_some, upd_paS, upd_rev1S]
      rfl
    have hrest := ih (b :: r) { w with b1 := some b }
    rw [show xs.reverse ++ b :: r = (b :: xs).reverse ++ r by
      simp [List.reverse_cons, List.append_assoc]] at hrest
    exact (ReachesIn.step_trans hstep hrest).mono (by simp)

lemma run_cmpDrainB (vG : cG.tm.σ) (vT : cT.tm.σ) (SG : ∀ k, List (cG.tm.Γ k))
    (ST : ∀ k, List (cT.tm.Γ k)) (W : WorkStk) (ys r : List Bool) (w : Workσ) :
    ReachesIn (searchTM cG cT ℓ)
      (wCfg cG cT ℓ .cmpDrainB vG vT w SG ST { W with pbS := ys, rev2S := r })
      (wCfg cG cT ℓ .ltMoveA vG vT { w with b1 := none } SG ST
        { W with pbS := [], rev2S := ys.reverse ++ r })
      (ys.length + 1) := by
  induction ys generalizing r w with
  | nil =>
    refine ReachesIn.step ?_
    simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
      WorkStk.toFun, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      upd_pbS, List.reverse_nil, List.nil_append]
    rfl
  | cons b ys ih =>
    have hstep : (searchTM cG cT ℓ).step
        (wCfg cG cT ℓ .cmpDrainB vG vT w SG ST { W with pbS := b :: ys, rev2S := r }) =
        some (wCfg cG cT ℓ .cmpDrainB vG vT { w with b1 := some b } SG ST
          { W with pbS := ys, rev2S := b :: r }) := by
      simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
        WorkStk.toFun, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        Option.getD_some, upd_pbS, upd_rev2S]
      rfl
    have hrest := ih (b :: r) { w with b1 := some b }
    rw [show ys.reverse ++ b :: r = (b :: ys).reverse ++ r by
      simp [List.reverse_cons, List.append_assoc]] at hrest
    exact (ReachesIn.step_trans hstep hrest).mono (by simp)

lemma run_cmpLoop (vG : cG.tm.σ) (vT : cT.tm.σ) (SG : ∀ k, List (cG.tm.Γ k))
    (ST : ∀ k, List (cT.tm.Γ k)) (W : WorkStk) (xs ys r1 r2 : List Bool) (w : Workσ) :
    ∃ w' : Workσ, w'.pairCaller = w.pairCaller ∧
      ReachesIn (searchTM cG cT ℓ)
        (wCfg cG cT ℓ .cmpLoop vG vT w SG ST { W with paS := xs, pbS := ys, rev1S := r1, rev2S := r2 })
        (wCfg cG cT ℓ (if cmpBitsAux xs ys w.flag then .ltMoveA else .geMoveB) vG vT w' SG ST
          { W with paS := [], pbS := [], rev1S := xs.reverse ++ r1, rev2S := ys.reverse ++ r2 })
        (xs.length + ys.length + 2) := by
  induction xs generalizing ys r1 r2 w with
  | nil =>
    cases ys with
    | nil =>
      refine ⟨{ w with b1 := none, b2 := none }, rfl, ?_⟩
      cases hf : w.flag
      · refine (ReachesIn.step ?_).mono (by simp)
        simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
          WorkStk.toFun, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
          upd_paS, upd_pbS, hf, cmpBitsAux, List.reverse_nil, List.nil_append]
        rfl
      · refine (ReachesIn.step ?_).mono (by simp)
        simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
          WorkStk.toFun, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
          upd_paS, upd_pbS, hf, cmpBitsAux, Bool.cond_true, List.reverse_nil, List.nil_append,
          ↓reduceIte]
        rfl
    | cons b bs =>
      have hstep : (searchTM cG cT ℓ).step
          (wCfg cG cT ℓ .cmpLoop vG vT w SG ST
            { W with paS := [], pbS := b :: bs, rev1S := r1, rev2S := r2 }) =
          some (wCfg cG cT ℓ .cmpDrainB vG vT { w with b1 := none, b2 := some b } SG ST
            { W with paS := [], pbS := bs, rev1S := r1, rev2S := b :: r2 }) := by
        simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
          WorkStk.toFun, List.head?_nil, List.tail_nil, List.head?_cons, List.tail_cons,
          Option.isSome_none, Option.isSome_some, Bool.cond_false, Bool.cond_true,
          Option.getD_some, upd_paS, upd_pbS, upd_rev2S]
        rfl
      have hdrain := run_cmpDrainB cG cT ℓ vG vT SG ST { W with paS := [], rev1S := r1 }
        bs (b :: r2) { w with b1 := none, b2 := some b }
      rw [show bs.reverse ++ b :: r2 = (b :: bs).reverse ++ r2 by
        simp [List.reverse_cons, List.append_assoc]] at hdrain
      refine ⟨{ w with b1 := none, b2 := some b }, rfl, ?_⟩
      simpa [cmpBitsAux] using (ReachesIn.step_trans hstep hdrain).mono (by simp)
  | cons a as ih =>
    cases ys with
    | nil =>
      have hstep : (searchTM cG cT ℓ).step
          (wCfg cG cT ℓ .cmpLoop vG vT w SG ST
            { W with paS := a :: as, pbS := [], rev1S := r1, rev2S := r2 }) =
          some (wCfg cG cT ℓ .cmpDrainA vG vT { w with b1 := some a, b2 := none } SG ST
            { W with paS := as, pbS := [], rev1S := a :: r1, rev2S := r2 }) := by
        simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
          WorkStk.toFun, List.head?_nil, List.tail_nil, List.head?_cons, List.tail_cons,
          Option.isSome_none, Option.isSome_some, Bool.cond_false, Bool.cond_true,
          Option.getD_some, upd_paS, upd_pbS, upd_rev1S]
        rfl
      have hdrain := run_cmpDrainA cG cT ℓ vG vT SG ST { W with pbS := [], rev2S := r2 }
        as (a :: r1) { w with b1 := some a, b2 := none }
      rw [show as.reverse ++ a :: r1 = (a :: as).reverse ++ r1 by
        simp [List.reverse_cons, List.append_assoc]] at hdrain
      refine ⟨{ w with b1 := none, b2 := none }, rfl, ?_⟩
      simpa [cmpBitsAux] using (ReachesIn.step_trans hstep hdrain).mono (by simp)
    | cons b bs =>
      let w1 : Workσ := { w with b1 := some a, b2 := some b, flag := if a == b then w.flag else b }
      have hstep : (searchTM cG cT ℓ).step
          (wCfg cG cT ℓ .cmpLoop vG vT w SG ST
            { W with paS := a :: as, pbS := b :: bs, rev1S := r1, rev2S := r2 }) =
          some (wCfg cG cT ℓ .cmpLoop vG vT w1 SG ST
            { W with paS := as, pbS := bs, rev1S := a :: r1, rev2S := b :: r2 }) := by
        simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
          WorkStk.toFun, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
          Option.getD_some, upd_paS, upd_pbS, upd_rev1S, upd_rev2S, w1]
        rfl
      obtain ⟨w', hpc, hrest⟩ := ih bs (a :: r1) (b :: r2) w1
      rw [show as.reverse ++ a :: r1 = (a :: as).reverse ++ r1 by
          simp [List.reverse_cons, List.append_assoc],
        show bs.reverse ++ b :: r2 = (b :: bs).reverse ++ r2 by
          simp [List.reverse_cons, List.append_assoc]] at hrest
      refine ⟨w', hpc, ?_⟩
      simpa [cmpBitsAux, w1] using (ReachesIn.step_trans hstep hrest).mono (by simp; omega)

lemma run_ltMoveA (vG : cG.tm.σ) (vT : cT.tm.σ) (SG : ∀ k, List (cG.tm.Γ k))
    (ST : ∀ k, List (cT.tm.Γ k)) (W : WorkStk) (r acc : List Bool) (w : Workσ) :
    ReachesIn (searchTM cG cT ℓ)
      (wCfg cG cT ℓ .ltMoveA vG vT w SG ST { W with rev1S := r, accS := acc })
      (wCfg cG cT ℓ .ltDupB vG vT { w with b1 := none } SG ST
        { W with rev1S := [], accS := r.reverse ++ acc })
      (r.length + 1) := by
  induction r generalizing acc w with
  | nil =>
    refine ReachesIn.step ?_
    simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
      WorkStk.toFun, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      upd_rev1S, List.reverse_nil, List.nil_append]
    rfl
  | cons b r ih =>
    have hstep : (searchTM cG cT ℓ).step
        (wCfg cG cT ℓ .ltMoveA vG vT w SG ST { W with rev1S := b :: r, accS := acc }) =
        some (wCfg cG cT ℓ .ltMoveA vG vT { w with b1 := some b } SG ST
          { W with rev1S := r, accS := b :: acc }) := by
      simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
        WorkStk.toFun, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        Option.getD_some, upd_rev1S, upd_accS]
      rfl
    have hrest := ih (b :: acc) { w with b1 := some b }
    rw [show r.reverse ++ b :: acc = (b :: r).reverse ++ acc by
      simp [List.reverse_cons, List.append_assoc]] at hrest
    exact (ReachesIn.step_trans hstep hrest).mono (by simp)

lemma run_ltDupB (vG : cG.tm.σ) (vT : cT.tm.σ) (SG : ∀ k, List (cG.tm.Γ k))
    (ST : ∀ k, List (cT.tm.Γ k)) (W : WorkStk) (r acc1 acc2 : List Bool) (w : Workσ) :
    ReachesIn (searchTM cG cT ℓ)
      (wCfg cG cT ℓ .ltDupB vG vT w SG ST { W with rev2S := r, paS := acc1, pbS := acc2 })
      (wCfg cG cT ℓ .mulLoop vG vT { w with b1 := none } SG ST
        { W with rev2S := [], paS := r.reverse ++ acc1, pbS := r.reverse ++ acc2 })
      (r.length + 1) := by
  induction r generalizing acc1 acc2 w with
  | nil =>
    refine ReachesIn.step ?_
    simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
      WorkStk.toFun, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      upd_rev2S, List.reverse_nil, List.nil_append]
    rfl
  | cons b r ih =>
    have hstep : (searchTM cG cT ℓ).step
        (wCfg cG cT ℓ .ltDupB vG vT w SG ST { W with rev2S := b :: r, paS := acc1, pbS := acc2 }) =
        some (wCfg cG cT ℓ .ltDupB vG vT { w with b1 := some b } SG ST
          { W with rev2S := r, paS := b :: acc1, pbS := b :: acc2 }) := by
      simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
        WorkStk.toFun, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        Option.getD_some, upd_rev2S, upd_paS, upd_pbS]
      rfl
    have hrest := ih (b :: acc1) (b :: acc2) { w with b1 := some b }
    rw [show r.reverse ++ b :: acc1 = (b :: r).reverse ++ acc1 by
        simp [List.reverse_cons, List.append_assoc],
      show r.reverse ++ b :: acc2 = (b :: r).reverse ++ acc2 by
        simp [List.reverse_cons, List.append_assoc]] at hrest
    exact (ReachesIn.step_trans hstep hrest).mono (by simp)

lemma run_geMoveB (vG : cG.tm.σ) (vT : cT.tm.σ) (SG : ∀ k, List (cG.tm.Γ k))
    (ST : ∀ k, List (cT.tm.Γ k)) (W : WorkStk) (r acc : List Bool) (w : Workσ) :
    ReachesIn (searchTM cG cT ℓ)
      (wCfg cG cT ℓ .geMoveB vG vT w SG ST { W with rev2S := r, accS := acc })
      (wCfg cG cT ℓ .geDupA vG vT { w with b1 := none } SG ST
        { W with rev2S := [], accS := r.reverse ++ acc })
      (r.length + 1) := by
  induction r generalizing acc w with
  | nil =>
    refine ReachesIn.step ?_
    simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
      WorkStk.toFun, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      upd_rev2S, List.reverse_nil, List.nil_append]
    rfl
  | cons b r ih =>
    have hstep : (searchTM cG cT ℓ).step
        (wCfg cG cT ℓ .geMoveB vG vT w SG ST { W with rev2S := b :: r, accS := acc }) =
        some (wCfg cG cT ℓ .geMoveB vG vT { w with b1 := some b } SG ST
          { W with rev2S := r, accS := b :: acc }) := by
      simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
        WorkStk.toFun, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        Option.getD_some, upd_rev2S, upd_accS]
      rfl
    have hrest := ih (b :: acc) { w with b1 := some b }
    rw [show r.reverse ++ b :: acc = (b :: r).reverse ++ acc by
      simp [List.reverse_cons, List.append_assoc]] at hrest
    exact (ReachesIn.step_trans hstep hrest).mono (by simp)

lemma run_geDupA (vG : cG.tm.σ) (vT : cT.tm.σ) (SG : ∀ k, List (cG.tm.Γ k))
    (ST : ∀ k, List (cT.tm.Γ k)) (W : WorkStk) (r acc1 acc2 : List Bool) (w : Workσ) :
    ReachesIn (searchTM cG cT ℓ)
      (wCfg cG cT ℓ .geDupA vG vT w SG ST { W with rev1S := r, paS := acc1, pbS := acc2 })
      (wCfg cG cT ℓ .addLoop vG vT { w with b1 := none, flag := false, afterAdd := false } SG ST
        { W with rev1S := [], paS := r.reverse ++ acc1, pbS := r.reverse ++ acc2 })
      (r.length + 1) := by
  induction r generalizing acc1 acc2 w with
  | nil =>
    refine ReachesIn.step ?_
    simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
      WorkStk.toFun, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      upd_rev1S, List.reverse_nil, List.nil_append]
    rfl
  | cons b r ih =>
    have hstep : (searchTM cG cT ℓ).step
        (wCfg cG cT ℓ .geDupA vG vT w SG ST { W with rev1S := b :: r, paS := acc1, pbS := acc2 }) =
        some (wCfg cG cT ℓ .geDupA vG vT { w with b1 := some b } SG ST
          { W with rev1S := r, paS := b :: acc1, pbS := b :: acc2 }) := by
      simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
        WorkStk.toFun, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        Option.getD_some, upd_rev1S, upd_paS, upd_pbS]
      rfl
    have hrest := ih (b :: acc1) (b :: acc2) { w with b1 := some b }
    rw [show r.reverse ++ b :: acc1 = (b :: r).reverse ++ acc1 by
        simp [List.reverse_cons, List.append_assoc],
      show r.reverse ++ b :: acc2 = (b :: r).reverse ++ acc2 by
        simp [List.reverse_cons, List.append_assoc]] at hrest
    exact (ReachesIn.step_trans hstep hrest).mono (by simp)

lemma run_addLoop (vG : cG.tm.σ) (vT : cT.tm.σ) (SG : ∀ k, List (cG.tm.Γ k))
    (ST : ∀ k, List (cT.tm.Γ k)) (W : WorkStk) (xs ys r1 r2 : List Bool) (w : Workσ) :
    ∃ w' : Workσ, w'.afterAdd = w.afterAdd ∧ w'.pairCaller = w.pairCaller ∧
      ReachesIn (searchTM cG cT ℓ)
        (wCfg cG cT ℓ .addLoop vG vT w SG ST
          { W with accS := xs, pbS := ys, rev1S := r1, rev2S := r2 })
        (wCfg cG cT ℓ .addRevAcc vG vT w' SG ST
          { W with
            accS := [], pbS := [],
            rev1S := (addBitsAux xs ys w.flag).reverse ++ r1,
            rev2S := ys.reverse ++ r2 })
        (xs.length + ys.length + 1) := by
  induction xs generalizing ys r1 r2 w with
  | nil =>
    induction ys generalizing r1 r2 w with
    | nil =>
      refine ⟨{ w with b1 := none, b2 := none }, rfl, rfl, ?_⟩
      cases hf : w.flag
      · refine ReachesIn.step ?_
        simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
          WorkStk.toFun, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.or_self,
          Bool.cond_false, upd_accS, upd_pbS, hf, addBitsAux, List.reverse_nil, List.nil_append]
        rfl
      · refine ReachesIn.step ?_
        simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
          WorkStk.toFun, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.or_self,
          Bool.cond_false, Bool.cond_true, upd_accS, upd_pbS, upd_rev1S, hf, addBitsAux,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
        rfl
    | cons b bs ihy =>
      let w1 : Workσ := { w with b1 := none, b2 := some b, flag := b && w.flag }
      have hstep : (searchTM cG cT ℓ).step
          (wCfg cG cT ℓ .addLoop vG vT w SG ST
            { W with accS := [], pbS := b :: bs, rev1S := r1, rev2S := r2 }) =
          some (wCfg cG cT ℓ .addLoop vG vT w1 SG ST
            { W with accS := [], pbS := bs, rev1S := xor b w.flag :: r1, rev2S := b :: r2 }) := by
        simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
          WorkStk.toFun, List.head?_nil, List.tail_nil, List.head?_cons, List.tail_cons,
          Option.isSome_none, Option.isSome_some, Bool.false_or, Bool.cond_true,
          Option.getD_none, Option.getD_some, Bool.false_xor, Bool.false_and, upd_accS, upd_pbS,
          upd_rev1S, upd_rev2S, w1]
        have hcar : (w.flag && b) = (b && w.flag) := Bool.and_comm _ _
        simp only [hcar]
        rfl
      obtain ⟨w', haa, hpc, hrest⟩ := ihy (xor b w.flag :: r1) (b :: r2) w1
      rw [show (addBitsAux [] bs w1.flag).reverse ++ xor b w.flag :: r1 =
            (addBitsAux [] (b :: bs) w.flag).reverse ++ r1 by
          simp [addBitsAux, w1, List.reverse_cons, List.append_assoc],
        show bs.reverse ++ b :: r2 = (b :: bs).reverse ++ r2 by
          simp [List.reverse_cons, List.append_assoc]] at hrest
      exact ⟨w', haa, hpc, (ReachesIn.step_trans hstep hrest).mono (by simp)⟩
  | cons a as ihx =>
    cases ys with
    | nil =>
      let w1 : Workσ := { w with b1 := some a, b2 := none, flag := a && w.flag }
      have hstep : (searchTM cG cT ℓ).step
          (wCfg cG cT ℓ .addLoop vG vT w SG ST
            { W with accS := a :: as, pbS := [], rev1S := r1, rev2S := r2 }) =
          some (wCfg cG cT ℓ .addLoop vG vT w1 SG ST
            { W with accS := as, pbS := [], rev1S := xor a w.flag :: r1, rev2S := r2 }) := by
        simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
          WorkStk.toFun, List.head?_nil, List.tail_nil, List.head?_cons, List.tail_cons,
          Option.isSome_none, Option.isSome_some, Bool.or_false, Bool.cond_true, Bool.cond_false,
          Option.getD_some, upd_accS, upd_pbS, upd_rev1S, w1]
        rfl
      obtain ⟨w', haa, hpc, hrest⟩ := ihx [] (xor a w.flag :: r1) r2 w1
      rw [show (addBitsAux as [] w1.flag).reverse ++ xor a w.flag :: r1 =
            (addBitsAux (a :: as) [] w.flag).reverse ++ r1 by
          simp [addBitsAux, w1, List.reverse_cons, List.append_assoc]] at hrest
      exact ⟨w', haa, hpc, (ReachesIn.step_trans hstep hrest).mono (by simp)⟩
    | cons b bs =>
      let w1 : Workσ :=
        { w with b1 := some a, b2 := some b, flag := (a && b) || (w.flag && xor a b) }
      have hstep : (searchTM cG cT ℓ).step
          (wCfg cG cT ℓ .addLoop vG vT w SG ST
            { W with accS := a :: as, pbS := b :: bs, rev1S := r1, rev2S := r2 }) =
          some (wCfg cG cT ℓ .addLoop vG vT w1 SG ST
            { W with accS := as, pbS := bs, rev1S := xor (xor a b) w.flag :: r1, rev2S := b :: r2 }) := by
        simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
          WorkStk.toFun, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.or_self,
          Bool.cond_true, Option.getD_some, upd_accS, upd_pbS, upd_rev1S, upd_rev2S, w1]
        rfl
      obtain ⟨w', haa, hpc, hrest⟩ := ihx bs (xor (xor a b) w.flag :: r1) (b :: r2) w1
      rw [show (addBitsAux as bs w1.flag).reverse ++ xor (xor a b) w.flag :: r1 =
            (addBitsAux (a :: as) (b :: bs) w.flag).reverse ++ r1 by
          simp [addBitsAux, w1, List.reverse_cons, List.append_assoc],
        show bs.reverse ++ b :: r2 = (b :: bs).reverse ++ r2 by
          simp [List.reverse_cons, List.append_assoc]] at hrest
      exact ⟨w', haa, hpc, (ReachesIn.step_trans hstep hrest).mono (by simp; omega)⟩

lemma run_addRevAcc (vG : cG.tm.σ) (vT : cT.tm.σ) (SG : ∀ k, List (cG.tm.Γ k))
    (ST : ∀ k, List (cT.tm.Γ k)) (W : WorkStk) (r acc : List Bool) (w : Workσ) :
    ReachesIn (searchTM cG cT ℓ)
      (wCfg cG cT ℓ .addRevAcc vG vT w SG ST { W with rev1S := r, accS := acc })
      (wCfg cG cT ℓ .addRevB vG vT { w with b1 := none } SG ST
        { W with rev1S := [], accS := r.reverse ++ acc })
      (r.length + 1) := by
  induction r generalizing acc w with
  | nil =>
    refine ReachesIn.step ?_
    simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
      WorkStk.toFun, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      upd_rev1S, List.reverse_nil, List.nil_append]
    rfl
  | cons b r ih =>
    have hstep : (searchTM cG cT ℓ).step
        (wCfg cG cT ℓ .addRevAcc vG vT w SG ST { W with rev1S := b :: r, accS := acc }) =
        some (wCfg cG cT ℓ .addRevAcc vG vT { w with b1 := some b } SG ST
          { W with rev1S := r, accS := b :: acc }) := by
      simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
        WorkStk.toFun, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        Option.getD_some, upd_rev1S, upd_accS]
      rfl
    have hrest := ih (b :: acc) { w with b1 := some b }
    rw [show r.reverse ++ b :: acc = (b :: r).reverse ++ acc by
      simp [List.reverse_cons, List.append_assoc]] at hrest
    exact (ReachesIn.step_trans hstep hrest).mono (by simp)

lemma run_addRevB (vG : cG.tm.σ) (vT : cT.tm.σ) (SG : ∀ k, List (cG.tm.Γ k))
    (ST : ∀ k, List (cT.tm.Γ k)) (W : WorkStk) (r acc : List Bool) (w : Workσ) :
    ReachesIn (searchTM cG cT ℓ)
      (wCfg cG cT ℓ .addRevB vG vT w SG ST { W with rev2S := r, pbS := acc })
      (wCfg cG cT ℓ (if w.afterAdd then .mulShift else .mulLoop) vG vT { w with b1 := none } SG ST
        { W with rev2S := [], pbS := r.reverse ++ acc })
      (r.length + 1) := by
  induction r generalizing acc w with
  | nil =>
    refine ReachesIn.step ?_
    cases haa : w.afterAdd
    · simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
        WorkStk.toFun, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
        upd_rev2S, List.reverse_nil, List.nil_append, haa]
      rfl
    · simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
        WorkStk.toFun, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
        upd_rev2S, List.reverse_nil, List.nil_append, haa, Bool.cond_true, ↓reduceIte]
      rfl
  | cons b r ih =>
    have hstep : (searchTM cG cT ℓ).step
        (wCfg cG cT ℓ .addRevB vG vT w SG ST { W with rev2S := b :: r, pbS := acc }) =
        some (wCfg cG cT ℓ .addRevB vG vT { w with b1 := some b } SG ST
          { W with rev2S := r, pbS := b :: acc }) := by
      simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
        WorkStk.toFun, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        Option.getD_some, upd_rev2S, upd_pbS]
      rfl
    have hrest := ih (b :: acc) { w with b1 := some b }
    rw [show r.reverse ++ b :: acc = (b :: r).reverse ++ acc by
      simp [List.reverse_cons, List.append_assoc]] at hrest
    exact (ReachesIn.step_trans hstep hrest).mono (by simp)

lemma run_add (vG : cG.tm.σ) (vT : cT.tm.σ) (SG : ∀ k, List (cG.tm.Γ k))
    (ST : ∀ k, List (cT.tm.Γ k)) (W : WorkStk) (x y : ℕ) (w : Workσ) (hf : w.flag = false) :
    ∃ w' : Workσ, w'.pairCaller = w.pairCaller ∧
      ReachesIn (searchTM cG cT ℓ)
        (wCfg cG cT ℓ .addLoop vG vT w SG ST
          { W with accS := encodeNat x, pbS := encodeNat y, rev1S := [], rev2S := [] })
        (wCfg cG cT ℓ (if w.afterAdd then .mulShift else .mulLoop) vG vT w' SG ST
          { W with accS := encodeNat (x + y), pbS := encodeNat y, rev1S := [], rev2S := [] })
        (2 * (encodeNat x).length + 3 * (encodeNat y).length + 4) := by
  obtain ⟨w1, haa, hpc, h1⟩ :=
    run_addLoop cG cT ℓ vG vT SG ST W (encodeNat x) (encodeNat y) [] [] w
  simp only [List.append_nil, hf] at h1
  have hsum : addBitsAux (encodeNat x) (encodeNat y) false = encodeNat (x + y) := by
    simpa using addBitsAux_encodeNat x y false
  rw [hsum] at h1
  have h2 := run_addRevAcc cG cT ℓ vG vT SG ST
    { W with pbS := [], rev2S := (encodeNat y).reverse } (encodeNat (x + y)).reverse [] w1
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h2
  have h3 := run_addRevB cG cT ℓ vG vT SG ST
    { W with accS := encodeNat (x + y), rev1S := [] } (encodeNat y).reverse [] { w1 with b1 := none }
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h3
  have h3' : ReachesIn (searchTM cG cT ℓ)
      (wCfg cG cT ℓ .addRevB vG vT { w1 with b1 := none } SG ST
        { W with accS := encodeNat (x + y), pbS := [], rev1S := [], rev2S := (encodeNat y).reverse })
      (wCfg cG cT ℓ (if w.afterAdd then .mulShift else .mulLoop) vG vT { w1 with b1 := none } SG ST
        { W with accS := encodeNat (x + y), pbS := encodeNat y, rev1S := [], rev2S := [] })
      ((encodeNat y).length + 1) := by
    rw [← haa]; exact h3
  have hlen : (encodeNat (x + y)).length ≤ max (encodeNat x).length (encodeNat y).length + 1 := by
    rw [← hsum]
    exact addBitsAux_length (encodeNat x) (encodeNat y) false
  refine ⟨{ w1 with b1 := none }, hpc, ((h1.trans h2).trans h3').mono ?_⟩
  omega

lemma run_mulDrainB (vG : cG.tm.σ) (vT : cT.tm.σ) (SG : ∀ k, List (cG.tm.Γ k))
    (ST : ∀ k, List (cT.tm.Γ k)) (W : WorkStk) (ys : List Bool) (w : Workσ) :
    ReachesIn (searchTM cG cT ℓ)
      (wCfg cG cT ℓ .mulDrainB vG vT w SG ST { W with pbS := ys })
      (wCfg cG cT ℓ (if w.pairCaller then .loadTRev else .loadGRev) vG vT { w with b1 := none } SG ST
        { W with pbS := [] })
      (ys.length + 1) := by
  induction ys generalizing w with
  | nil =>
    refine ReachesIn.step ?_
    cases hpc : w.pairCaller
    · simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
        WorkStk.toFun, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
        upd_pbS, hpc]
      rfl
    · simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
        WorkStk.toFun, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
        upd_pbS, hpc, Bool.cond_true, ↓reduceIte]
      rfl
  | cons b ys ih =>
    have hstep : (searchTM cG cT ℓ).step
        (wCfg cG cT ℓ .mulDrainB vG vT w SG ST { W with pbS := b :: ys }) =
        some (wCfg cG cT ℓ .mulDrainB vG vT { w with b1 := some b } SG ST { W with pbS := ys }) := by
      simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
        WorkStk.toFun, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, upd_pbS]
      rfl
    exact (ReachesIn.step_trans hstep (ih { w with b1 := some b })).mono (by simp)

lemma step_mulShift (vG : cG.tm.σ) (vT : cT.tm.σ) (SG : ∀ k, List (cG.tm.Γ k))
    (ST : ∀ k, List (cT.tm.Γ k)) (W : WorkStk) (y : ℕ) (w : Workσ) :
    ∃ w' : Workσ, w'.pairCaller = w.pairCaller ∧
      (searchTM cG cT ℓ).step
        (wCfg cG cT ℓ .mulShift vG vT w SG ST { W with pbS := encodeNat y }) =
      some (wCfg cG cT ℓ .mulLoop vG vT w' SG ST { W with pbS := encodeNat (2 * y) }) := by
  by_cases hy : y = 0
  · subst hy
    refine ⟨{ w with b1 := none }, rfl, ?_⟩
    simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
      WorkStk.toFun, Nat.mul_zero, encodeNat_zero, List.head?_nil, Option.isSome_none,
      Bool.cond_false]
    rfl
  · have hne : encodeNat y ≠ [] := fun h => hy ((encodeNat_eq_nil_iff y).mp h)
    obtain ⟨b, bs, hbs⟩ := List.exists_cons_of_ne_nil hne
    refine ⟨{ w with b1 := some b }, rfl, ?_⟩
    rw [encodeNat_bit0 hy, hbs]
    simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
      WorkStk.toFun, List.head?_cons, Option.isSome_some, Bool.cond_true, upd_pbS]
    rfl

lemma run_mulLoop (vG : cG.tm.σ) (vT : cT.tm.σ) (SG : ∀ k, List (cG.tm.Γ k))
    (ST : ∀ k, List (cT.tm.Γ k)) (W : WorkStk) (xs : List Bool) (y acc0 : ℕ) (w : Workσ) :
    ∃ w' : Workσ, w'.pairCaller = w.pairCaller ∧
      ReachesIn (searchTM cG cT ℓ)
        (wCfg cG cT ℓ .mulLoop vG vT w SG ST
          { W with paS := xs, pbS := encodeNat y, accS := encodeNat acc0, rev1S := [], rev2S := [] })
        (wCfg cG cT ℓ (if w.pairCaller then .loadTRev else .loadGRev) vG vT w' SG ST
          { W with
            paS := [], pbS := [], accS := encodeNat (acc0 + valBits xs * y),
            rev1S := [], rev2S := [] })
        ((xs.length + 1) * (5 * (max (encodeNat acc0).length (encodeNat y).length + xs.length) + 6)) := by
  induction xs generalizing y acc0 w with
  | nil =>
    have hstep : (searchTM cG cT ℓ).step
        (wCfg cG cT ℓ .mulLoop vG vT w SG ST
          { W with paS := [], pbS := encodeNat y, accS := encodeNat acc0, rev1S := [], rev2S := [] }) =
        some (wCfg cG cT ℓ .mulDrainB vG vT { w with b1 := none } SG ST
          { W with paS := [], pbS := encodeNat y, accS := encodeNat acc0, rev1S := [], rev2S := [] }) := by
      simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
        WorkStk.toFun, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, upd_paS]
      rfl
    have hdrain := run_mulDrainB cG cT ℓ vG vT SG ST
      { W with paS := [], accS := encodeNat acc0, rev1S := [], rev2S := [] }
      (encodeNat y) { w with b1 := none }
    refine ⟨{ w with b1 := none }, rfl, ?_⟩
    simpa [valBits] using (ReachesIn.step_trans hstep hdrain).mono (by omega)
  | cons b xs ih =>
    have hy2len : (encodeNat (2 * y)).length ≤ (encodeNat y).length + 1 := by
      by_cases hy : y = 0
      · subst hy; simp [encodeNat_zero]
      · rw [encodeNat_bit0 hy]; simp
    cases b with
    | false =>
      have hpop : (searchTM cG cT ℓ).step
          (wCfg cG cT ℓ .mulLoop vG vT w SG ST
            { W with
              paS := false :: xs, pbS := encodeNat y, accS := encodeNat acc0,
              rev1S := [], rev2S := [] }) =
          some (wCfg cG cT ℓ .mulShift vG vT { w with b1 := some false } SG ST
            { W with
              paS := xs, pbS := encodeNat y, accS := encodeNat acc0,
              rev1S := [], rev2S := [] }) := by
        simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
          WorkStk.toFun, List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some,
          Bool.cond_true, Bool.cond_false, upd_paS]
        rfl
      obtain ⟨w1, hpc1, hshift⟩ := step_mulShift cG cT ℓ vG vT SG ST
        { W with paS := xs, accS := encodeNat acc0, rev1S := [], rev2S := [] }
        y { w with b1 := some false }
      obtain ⟨w', hpc', hrest⟩ := ih (2 * y) acc0 w1
      rw [hpc1] at hrest
      have hval : acc0 + valBits xs * (2 * y) = acc0 + valBits (false :: xs) * y := by
        simp only [valBits, Bool.toNat_false, zero_add]; ring
      rw [hval] at hrest
      refine ⟨w', hpc'.trans hpc1, (ReachesIn.step_trans hpop (ReachesIn.step_trans hshift hrest)).mono ?_⟩
      set M := max (encodeNat acc0).length (encodeNat y).length
      set M' := max (encodeNat acc0).length (encodeNat (2 * y)).length
      have hM : M' ≤ M + 1 := by omega
      simp only [List.length_cons]
      have hle1 : (xs.length + 1) * (5 * (M' + xs.length) + 6) ≤
          (xs.length + 1) * (5 * (M + 1 + xs.length) + 6) :=
        Nat.mul_le_mul_left _ (by omega)
      nlinarith
    | true =>
      let w0 : Workσ := { w with b1 := some true, flag := false, afterAdd := true }
      have hpop : (searchTM cG cT ℓ).step
          (wCfg cG cT ℓ .mulLoop vG vT w SG ST
            { W with
              paS := true :: xs, pbS := encodeNat y, accS := encodeNat acc0,
              rev1S := [], rev2S := [] }) =
          some (wCfg cG cT ℓ .addLoop vG vT w0 SG ST
            { W with
              paS := xs, pbS := encodeNat y, accS := encodeNat acc0,
              rev1S := [], rev2S := [] }) := by
        simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
          WorkStk.toFun, List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some,
          Bool.cond_true, upd_paS, w0]
        rfl
      obtain ⟨w1, hpc1, hadd⟩ := run_add cG cT ℓ vG vT SG ST { W with paS := xs } acc0 y w0 rfl
      simp only [w0, ↓reduceIte] at hadd
      obtain ⟨w2, hpc2, hshift⟩ := step_mulShift cG cT ℓ vG vT SG ST
        { W with paS := xs, accS := encodeNat (acc0 + y), rev1S := [], rev2S := [] } y w1
      obtain ⟨w', hpc', hrest⟩ := ih (2 * y) (acc0 + y) w2
      rw [hpc2, hpc1] at hrest
      have hval : (acc0 + y) + valBits xs * (2 * y) = acc0 + valBits (true :: xs) * y := by
        simp only [valBits, Bool.toNat_true]; ring
      rw [hval] at hrest
      have hadd_len : (encodeNat (acc0 + y)).length ≤
          max (encodeNat acc0).length (encodeNat y).length + 1 := by
        have h := addBitsAux_encodeNat acc0 y false
        simp only [Bool.toNat_false, add_zero] at h
        rw [← h]
        exact addBitsAux_length (encodeNat acc0) (encodeNat y) false
      refine ⟨w', hpc'.trans (hpc2.trans hpc1),
        (ReachesIn.step_trans hpop (hadd.trans (ReachesIn.step_trans hshift hrest))).mono ?_⟩
      set M := max (encodeNat acc0).length (encodeNat y).length
      set M' := max (encodeNat (acc0 + y)).length (encodeNat (2 * y)).length
      have hM : M' ≤ M + 1 := by omega
      simp only [List.length_cons]
      have hle1 : (xs.length + 1) * (5 * (M' + xs.length) + 6) ≤
          (xs.length + 1) * (5 * (M + 1 + xs.length) + 6) :=
        Nat.mul_le_mul_left _ (by omega)
      have hle2 : 2 * (encodeNat acc0).length + 3 * (encodeNat y).length + 4 ≤ 5 * M + 4 := by omega
      nlinarith

def pairBound (S : ℕ) : ℕ :=
  5 * S + 8 + (S + 1) * (10 * S + 11)

lemma pairBound_mono {a b : ℕ} (h : a ≤ b) : pairBound a ≤ pairBound b := by
  unfold pairBound
  nlinarith

lemma run_pairBits (vG : cG.tm.σ) (vT : cT.tm.σ) (SG : ∀ k, List (cG.tm.Γ k))
    (ST : ∀ k, List (cT.tm.Γ k)) (W : WorkStk) (a b : ℕ) (w : Workσ) (hf : w.flag = false) :
    ∃ w' : Workσ,
      ReachesIn (searchTM cG cT ℓ)
        (wCfg cG cT ℓ .cmpLoop vG vT w SG ST
          { W with paS := encodeNat a, pbS := encodeNat b, accS := [], rev1S := [], rev2S := [] })
        (wCfg cG cT ℓ (if w.pairCaller then .loadTRev else .loadGRev) vG vT w' SG ST
          { W with paS := [], pbS := [], accS := encodeNat (Nat.pair a b), rev1S := [], rev2S := [] })
        (pairBound ((encodeNat a).length + (encodeNat b).length)) := by
  obtain ⟨w1, hpc1, hcmp⟩ := run_cmpLoop cG cT ℓ vG vT SG ST { W with accS := [] }
    (encodeNat a) (encodeNat b) [] [] w
  simp only [List.append_nil, hf] at hcmp
  have hcmp_eq : cmpBitsAux (encodeNat a) (encodeNat b) false = decide (a < b) := by
    simpa using cmpBitsAux_encodeNat a b false
  rw [hcmp_eq] at hcmp
  set S := (encodeNat a).length + (encodeNat b).length
  by_cases hlt : a < b
  · simp only [hlt, decide_true, ↓reduceIte] at hcmp
    have hmA := run_ltMoveA cG cT ℓ vG vT SG ST
      { W with paS := [], pbS := [], rev2S := (encodeNat b).reverse } (encodeNat a).reverse [] w1
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hmA
    have hdB := run_ltDupB cG cT ℓ vG vT SG ST
      { W with rev1S := [], accS := encodeNat a } (encodeNat b).reverse [] [] { w1 with b1 := none }
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hdB
    obtain ⟨w', _, hmul⟩ := run_mulLoop cG cT ℓ vG vT SG ST W (encodeNat b) b a { w1 with b1 := none }
    have hmul' : ReachesIn (searchTM cG cT ℓ)
        (wCfg cG cT ℓ .mulLoop vG vT { w1 with b1 := none } SG ST
          { W with paS := encodeNat b, pbS := encodeNat b, accS := encodeNat a, rev1S := [], rev2S := [] })
        (wCfg cG cT ℓ (if w.pairCaller then .loadTRev else .loadGRev) vG vT w' SG ST
          { W with paS := [], pbS := [], accS := encodeNat (Nat.pair a b), rev1S := [], rev2S := [] })
        (((encodeNat b).length + 1) *
          (5 * (max (encodeNat a).length (encodeNat b).length + (encodeNat b).length) + 6)) := by
      have hpair : a + valBits (encodeNat b) * b = Nat.pair a b := by
        rw [valBits_encodeNat]; simp [Nat.pair, hlt, Nat.add_comm]
      rw [← hpair, ← hpc1]
      exact hmul
    refine ⟨w', (((hcmp.trans hmA).trans hdB).trans hmul').mono ?_⟩
    unfold pairBound
    have hM : max (encodeNat a).length (encodeNat b).length ≤ S := by omega
    have hbl : (encodeNat b).length ≤ S := by omega
    have hmul_le : ((encodeNat b).length + 1) *
        (5 * (max (encodeNat a).length (encodeNat b).length + (encodeNat b).length) + 6) ≤
        (S + 1) * (10 * S + 11) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hcmp
    have hmB := run_geMoveB cG cT ℓ vG vT SG ST
      { W with paS := [], pbS := [], rev1S := (encodeNat a).reverse } (encodeNat b).reverse [] w1
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hmB
    have hdA := run_geDupA cG cT ℓ vG vT SG ST
      { W with rev2S := [], accS := encodeNat b } (encodeNat a).reverse [] [] { w1 with b1 := none }
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hdA
    obtain ⟨w2, hpc2, hadd⟩ := run_add cG cT ℓ vG vT SG ST
      { W with paS := encodeNat a } b a
      { w1 with b1 := none, flag := false, afterAdd := false } rfl
    simp only [Bool.false_eq_true, ↓reduceIte] at hadd
    obtain ⟨w', _, hmul⟩ := run_mulLoop cG cT ℓ vG vT SG ST W (encodeNat a) a (b + a) w2
    rw [hpc2, hpc1, valBits_encodeNat] at hmul
    have hpair : (b + a) + a * a = Nat.pair a b := by
      simp only [Nat.pair, hlt, ↓reduceIte]; ring
    rw [hpair] at hmul
    have hba_len : (encodeNat (b + a)).length ≤ max (encodeNat b).length (encodeNat a).length + 1 := by
      have h := addBitsAux_encodeNat b a false
      simp only [Bool.toNat_false, add_zero] at h
      rw [← h]
      exact addBitsAux_length (encodeNat b) (encodeNat a) false
    refine ⟨w', ((((hcmp.trans hmB).trans hdA).trans hadd).trans hmul).mono ?_⟩
    unfold pairBound
    have hM : max (encodeNat (b + a)).length (encodeNat a).length ≤ S + 1 := by omega
    have hal : (encodeNat a).length ≤ S := by omega
    have hmul_le : ((encodeNat a).length + 1) *
        (5 * (max (encodeNat (b + a)).length (encodeNat a).length + (encodeNat a).length) + 6) ≤
        (S + 1) * (10 * S + 11) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega

lemma run_loadGRev (vG : cG.tm.σ) (vT : cT.tm.σ) (SG : ∀ k, List (cG.tm.Γ k))
    (ST : ∀ k, List (cT.tm.Γ k)) (W : WorkStk) (xs r : List Bool) (w : Workσ) :
    ReachesIn (searchTM cG cT ℓ)
      (wCfg cG cT ℓ .loadGRev vG vT w SG ST { W with accS := xs, rev1S := r })
      (wCfg cG cT ℓ .loadG vG vT { w with b1 := none } SG ST
        { W with accS := [], rev1S := xs.reverse ++ r })
      (xs.length + 1) := by
  induction xs generalizing r w with
  | nil =>
    refine ReachesIn.step ?_
    simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
      WorkStk.toFun, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      upd_accS, List.reverse_nil, List.nil_append]
    rfl
  | cons b xs ih =>
    have hstep : (searchTM cG cT ℓ).step
        (wCfg cG cT ℓ .loadGRev vG vT w SG ST { W with accS := b :: xs, rev1S := r }) =
        some (wCfg cG cT ℓ .loadGRev vG vT { w with b1 := some b } SG ST
          { W with accS := xs, rev1S := b :: r }) := by
      simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
        WorkStk.toFun, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        Option.getD_some, upd_accS, upd_rev1S]
      rfl
    have hrest := ih (b :: r) { w with b1 := some b }
    rw [show xs.reverse ++ b :: r = (b :: xs).reverse ++ r by
      simp [List.reverse_cons, List.append_assoc]] at hrest
    exact (ReachesIn.step_trans hstep hrest).mono (by simp)

lemma run_loadG (vG : cG.tm.σ) (vT : cT.tm.σ) (ST : ∀ k, List (cT.tm.Γ k)) (W : WorkStk)
    (r acc : List Bool) (w : Workσ) :
    ReachesIn (searchTM cG cT ℓ)
      (wCfg cG cT ℓ .loadG vG vT w
        (singleK cG.tm cG.tm.k₀ (acc.map cG.inputAlphabet.invFun)) ST { W with rev1S := r })
      (liftGCfg cG cT ℓ vT { w with b1 := none } ST { W with rev1S := [] }
        (initList cG.tm ((r.reverse ++ acc).map cG.inputAlphabet.invFun)))
      (r.length + 1) := by
  induction r generalizing acc w with
  | nil =>
    refine ReachesIn.step ?_
    simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
      WorkStk.toFun, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      upd_rev1S, List.reverse_nil, List.nil_append, liftGCfg]
    congr 1
    rw [← singleK_eq_initList]
    rfl
  | cons b r ih =>
    have hstep : (searchTM cG cT ℓ).step
        (wCfg cG cT ℓ .loadG vG vT w
          (singleK cG.tm cG.tm.k₀ (acc.map cG.inputAlphabet.invFun)) ST
          { W with rev1S := b :: r }) =
        some (wCfg cG cT ℓ .loadG vG vT { w with b1 := some b }
          (singleK cG.tm cG.tm.k₀ ((b :: acc).map cG.inputAlphabet.invFun)) ST
          { W with rev1S := r }) := by
      simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
        WorkStk.toFun, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        Option.getD_some, upd_rev1S, update_combineStk_G, singleK_self, update_singleK_self,
        List.map_cons]
      rfl
    have hrest := ih (b :: acc) { w with b1 := some b }
    rw [show r.reverse ++ b :: acc = (b :: r).reverse ++ acc by
      simp [List.reverse_cons, List.append_assoc]] at hrest
    exact (ReachesIn.step_trans hstep hrest).mono (by simp)

lemma run_afterGRev (vG : cG.tm.σ) (vT : cT.tm.σ) (ST : ∀ k, List (cT.tm.Γ k)) (W : WorkStk)
    (xs r : List Bool) (w : Workσ) :
    ReachesIn (searchTM cG cT ℓ)
      (wCfg cG cT ℓ .afterGRev vG vT w
        (singleK cG.tm cG.tm.k₁ (xs.map cG.outputAlphabet.invFun)) ST { W with rev1S := r })
      (wCfg cG cT ℓ .afterG vG vT { w with b1 := none } (fun _ => []) ST
        { W with rev1S := xs.reverse ++ r })
      (xs.length + 1) := by
  induction xs generalizing r w with
  | nil =>
    refine ReachesIn.step ?_
    simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
      WorkStk.toFun, List.map_nil, singleK_self, List.head?_nil, List.tail_nil, Option.map_none,
      Option.isSome_none, Bool.cond_false, update_combineStk_G, update_singleK_self,
      List.reverse_nil, List.nil_append]
    rw [singleK_nil]
    rfl
  | cons b xs ih =>
    have hstep : (searchTM cG cT ℓ).step
        (wCfg cG cT ℓ .afterGRev vG vT w
          (singleK cG.tm cG.tm.k₁ ((b :: xs).map cG.outputAlphabet.invFun)) ST
          { W with rev1S := r }) =
        some (wCfg cG cT ℓ .afterGRev vG vT { w with b1 := some b }
          (singleK cG.tm cG.tm.k₁ (xs.map cG.outputAlphabet.invFun)) ST
          { W with rev1S := b :: r }) := by
      simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
        WorkStk.toFun, singleK_self, List.map_cons, List.head?_cons, List.tail_cons,
        Option.map_some, Option.isSome_some, Bool.cond_true,
        Option.getD_some, update_combineStk_G, update_singleK_self, upd_rev1S]
      have hb : cG.outputAlphabet (cG.outputAlphabet.invFun b) = b := cG.outputAlphabet.right_inv b
      rw [hb]
      rfl
    have hrest := ih (b :: r) { w with b1 := some b }
    rw [show xs.reverse ++ b :: r = (b :: xs).reverse ++ r by
      simp [List.reverse_cons, List.append_assoc]] at hrest
    exact (ReachesIn.step_trans hstep hrest).mono (by simp)

lemma run_afterG (vG : cG.tm.σ) (vT : cT.tm.σ) (SG : ∀ k, List (cG.tm.Γ k))
    (ST : ∀ k, List (cT.tm.Γ k)) (W : WorkStk) (r acc : List Bool) (w : Workσ) :
    ReachesIn (searchTM cG cT ℓ)
      (wCfg cG cT ℓ .afterG vG vT w SG ST { W with rev1S := r, pbS := acc })
      (wCfg cG cT ℓ .copyZ1 vG vT { w with b1 := none, pairCaller := true } SG ST
        { W with rev1S := [], pbS := r.reverse ++ acc })
      (r.length + 1) := by
  induction r generalizing acc w with
  | nil =>
    refine ReachesIn.step ?_
    simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
      WorkStk.toFun, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      upd_rev1S, List.reverse_nil, List.nil_append]
    rfl
  | cons b r ih =>
    have hstep : (searchTM cG cT ℓ).step
        (wCfg cG cT ℓ .afterG vG vT w SG ST { W with rev1S := b :: r, pbS := acc }) =
        some (wCfg cG cT ℓ .afterG vG vT { w with b1 := some b } SG ST
          { W with rev1S := r, pbS := b :: acc }) := by
      simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
        WorkStk.toFun, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        Option.getD_some, upd_rev1S, upd_pbS]
      rfl
    have hrest := ih (b :: acc) { w with b1 := some b }
    rw [show r.reverse ++ b :: acc = (b :: r).reverse ++ acc by
      simp [List.reverse_cons, List.append_assoc]] at hrest
    exact (ReachesIn.step_trans hstep hrest).mono (by simp)

lemma run_evalG (vG : cG.tm.σ) (vT : cT.tm.σ) (ST : ∀ k, List (cT.tm.Γ k)) (W : WorkStk)
    (x : ℕ) (w : Workσ) :
    ∃ w' : Workσ, w'.pairCaller = true ∧
      ReachesIn (searchTM cG cT ℓ)
        (wCfg cG cT ℓ .loadGRev vG vT w (fun _ => []) ST
          { W with accS := encodeNat x, pbS := [], rev1S := [] })
        (wCfg cG cT ℓ .copyZ1 cG.tm.initialState vT w' (fun _ => []) ST
          { W with accS := [], pbS := encodeNat (G x), rev1S := [] })
        (2 * (encodeNat x).length + 2 * (encodeNat (G x)).length +
          cG.time.eval (encodeNat x).length + 4) := by
  have h1 := run_loadGRev cG cT ℓ vG vT (fun _ => []) ST { W with pbS := [] } (encodeNat x) [] w
  simp only [List.append_nil] at h1
  have h2 := run_loadG cG cT ℓ vG vT ST { W with accS := [], pbS := [] }
    (encodeNat x).reverse [] { w with b1 := none }
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse, List.map_nil,
    singleK_nil] at h2
  have hGrun := cG.outputsFun x
  dsimp only [encodingNatBool] at hGrun
  have h3 : ReachesIn (searchTM cG cT ℓ)
      (liftGCfg cG cT ℓ vT { w with b1 := none } ST { W with accS := [], pbS := [], rev1S := [] }
        (initList cG.tm (List.map cG.inputAlphabet.invFun (encodeNat x))))
      (wCfg cG cT ℓ .afterGRev cG.tm.initialState vT { w with b1 := none }
        (singleK cG.tm cG.tm.k₁ (List.map cG.outputAlphabet.invFun (encodeNat (G x)))) ST
        { W with accS := [], pbS := [], rev1S := [] })
      (cG.time.eval (encodeNat x).length) := by
    refine ⟨hGrun.steps, hGrun.steps_le_m, ?_⟩
    have hsim := iterate_liftGCfg cG cT ℓ vT { w with b1 := none } ST
      { W with accS := [], pbS := [], rev1S := [] } hGrun.steps hGrun.evals_in_steps
    rw [hsim]
    congr 1
    simp only [liftGCfg, wCfg, haltList, Option.elim]
    congr 1
    rw [singleK_eq_haltList]
    rfl
  have h4 := run_afterGRev cG cT ℓ cG.tm.initialState vT ST { W with accS := [], pbS := [] }
    (encodeNat (G x)) [] { w with b1 := none }
  simp only [List.append_nil] at h4
  have h5 := run_afterG cG cT ℓ cG.tm.initialState vT (fun _ => []) ST { W with accS := [] }
    (encodeNat (G x)).reverse [] { w with b1 := none }
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h5
  refine ⟨{ w with b1 := none, pairCaller := true }, rfl,
    ((((h1.trans h2).trans h3).trans h4).trans h5).mono (by omega)⟩

lemma run_loadTRev (vG : cG.tm.σ) (vT : cT.tm.σ) (SG : ∀ k, List (cG.tm.Γ k))
    (ST : ∀ k, List (cT.tm.Γ k)) (W : WorkStk) (xs r : List Bool) (w : Workσ) :
    ReachesIn (searchTM cG cT ℓ)
      (wCfg cG cT ℓ .loadTRev vG vT w SG ST { W with accS := xs, rev1S := r })
      (wCfg cG cT ℓ .loadT vG vT { w with b1 := none } SG ST
        { W with accS := [], rev1S := xs.reverse ++ r })
      (xs.length + 1) := by
  induction xs generalizing r w with
  | nil =>
    refine ReachesIn.step ?_
    simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
      WorkStk.toFun, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      upd_accS, List.reverse_nil, List.nil_append]
    rfl
  | cons b xs ih =>
    have hstep : (searchTM cG cT ℓ).step
        (wCfg cG cT ℓ .loadTRev vG vT w SG ST { W with accS := b :: xs, rev1S := r }) =
        some (wCfg cG cT ℓ .loadTRev vG vT { w with b1 := some b } SG ST
          { W with accS := xs, rev1S := b :: r }) := by
      simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
        WorkStk.toFun, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        Option.getD_some, upd_accS, upd_rev1S]
      rfl
    have hrest := ih (b :: r) { w with b1 := some b }
    rw [show xs.reverse ++ b :: r = (b :: xs).reverse ++ r by
      simp [List.reverse_cons, List.append_assoc]] at hrest
    exact (ReachesIn.step_trans hstep hrest).mono (by simp)

lemma run_loadT (vG : cG.tm.σ) (vT : cT.tm.σ) (SG : ∀ k, List (cG.tm.Γ k)) (W : WorkStk)
    (r acc : List Bool) (w : Workσ) :
    ReachesIn (searchTM cG cT ℓ)
      (wCfg cG cT ℓ .loadT vG vT w SG
        (singleK cT.tm cT.tm.k₀ (acc.map cT.inputAlphabet.invFun)) { W with rev1S := r })
      (liftTCfg cG cT ℓ vG { w with b1 := none } SG { W with rev1S := [] }
        (initList cT.tm ((r.reverse ++ acc).map cT.inputAlphabet.invFun)))
      (r.length + 1) := by
  induction r generalizing acc w with
  | nil =>
    refine ReachesIn.step ?_
    simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
      WorkStk.toFun, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      upd_rev1S, List.reverse_nil, List.nil_append, liftTCfg]
    congr 1
    rw [← singleK_eq_initList]
    rfl
  | cons b r ih =>
    have hstep : (searchTM cG cT ℓ).step
        (wCfg cG cT ℓ .loadT vG vT w SG
          (singleK cT.tm cT.tm.k₀ (acc.map cT.inputAlphabet.invFun))
          { W with rev1S := b :: r }) =
        some (wCfg cG cT ℓ .loadT vG vT { w with b1 := some b } SG
          (singleK cT.tm cT.tm.k₀ ((b :: acc).map cT.inputAlphabet.invFun))
          { W with rev1S := r }) := by
      simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
        WorkStk.toFun, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        Option.getD_some, upd_rev1S, update_combineStk_T, singleK_self, update_singleK_self,
        List.map_cons]
      rfl
    have hrest := ih (b :: acc) { w with b1 := some b }
    rw [show r.reverse ++ b :: acc = (b :: r).reverse ++ acc by
      simp [List.reverse_cons, List.append_assoc]] at hrest
    exact (ReachesIn.step_trans hstep hrest).mono (by simp)

lemma step_afterT (vG : cG.tm.σ) (vT : cT.tm.σ) (SG : ∀ k, List (cG.tm.Γ k)) (W : WorkStk)
    (b : Bool) (w : Workσ) :
    (searchTM cG cT ℓ).step
      (wCfg cG cT ℓ .afterT vG vT w SG (singleK cT.tm cT.tm.k₁ [cT.outputAlphabet.invFun b]) W) =
      some (wCfg cG cT ℓ (if b then .cleanU else .incJ) vG vT
        { w with b1 := some b, flag := if b then true else w.flag } SG (fun _ => []) W) := by
  cases b
  · simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
      singleK_self, List.head?_cons, List.tail_cons, Option.map_some,
      update_combineStk_T, update_singleK_self, singleK_nil, Bool.false_eq_true, ↓reduceIte]
    have hb : cT.outputAlphabet (cT.outputAlphabet.invFun false) = false :=
      cT.outputAlphabet.right_inv false
    rw [hb]
    rfl
  · simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
      singleK_self, List.head?_cons, List.tail_cons, Option.map_some,
      update_combineStk_T, update_singleK_self, singleK_nil, ↓reduceIte]
    have hb : cT.outputAlphabet (cT.outputAlphabet.invFun true) = true :=
      cT.outputAlphabet.right_inv true
    rw [hb]
    rfl

lemma run_evalT (vG : cG.tm.σ) (vT : cT.tm.σ) (SG : ∀ k, List (cG.tm.Γ k)) (W : WorkStk)
    (y : ℕ) (w : Workσ) :
    ∃ w' : Workσ, (T y = true → w'.flag = true) ∧
      ReachesIn (searchTM cG cT ℓ)
        (wCfg cG cT ℓ .loadTRev vG vT w SG (fun _ => [])
          { W with accS := encodeNat y, rev1S := [] })
        (wCfg cG cT ℓ (if T y then .cleanU else .incJ) vG cT.tm.initialState w' SG (fun _ => [])
          { W with accS := [], rev1S := [] })
        (2 * (encodeNat y).length + cT.time.eval (encodeNat y).length + 3) := by
  have h1 := run_loadTRev cG cT ℓ vG vT SG (fun _ => []) W (encodeNat y) [] w
  simp only [List.append_nil] at h1
  have h2 := run_loadT cG cT ℓ vG vT SG { W with accS := [] }
    (encodeNat y).reverse [] { w with b1 := none }
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse, List.map_nil,
    singleK_nil] at h2
  have hTrun := cT.outputsFun y
  dsimp only [encodingNatBool, encodingBoolBool, encodeBool] at hTrun
  have h3 : ReachesIn (searchTM cG cT ℓ)
      (liftTCfg cG cT ℓ vG { w with b1 := none } SG { W with accS := [], rev1S := [] }
        (initList cT.tm (List.map cT.inputAlphabet.invFun (encodeNat y))))
      (wCfg cG cT ℓ .afterT vG cT.tm.initialState { w with b1 := none } SG
        (singleK cT.tm cT.tm.k₁ [cT.outputAlphabet.invFun (T y)])
        { W with accS := [], rev1S := [] })
      (cT.time.eval (encodeNat y).length) := by
    refine ⟨hTrun.steps, hTrun.steps_le_m, ?_⟩
    have hsim := iterate_liftTCfg cG cT ℓ vG { w with b1 := none } SG
      { W with accS := [], rev1S := [] } hTrun.steps hTrun.evals_in_steps
    rw [hsim]
    congr 1
    simp only [liftTCfg, wCfg, haltList, Option.elim]
    congr 1
    rw [singleK_eq_haltList]
    rfl
  have h4 := ReachesIn.step (step_afterT cG cT ℓ vG cT.tm.initialState SG
    { W with accS := [], rev1S := [] } (T y) { w with b1 := none })
  refine ⟨{ w with b1 := some (T y), flag := if T y then true else w.flag },
    fun h => by simp [h], (((h1.trans h2).trans h3).trans h4).mono (by omega)⟩

lemma run_incJRestore (vG : cG.tm.σ) (vT : cT.tm.σ) (SG : ∀ k, List (cG.tm.Γ k))
    (ST : ∀ k, List (cT.tm.Γ k)) (W : WorkStk) (r acc : List Bool) (w : Workσ) :
    ReachesIn (searchTM cG cT ℓ)
      (wCfg cG cT ℓ .incJRestore vG vT w SG ST { W with rev1S := r, jS := acc })
      (wCfg cG cT ℓ .mainLoop vG vT { w with b1 := none } SG ST
        { W with rev1S := [], jS := r.reverse ++ acc })
      (r.length + 1) := by
  induction r generalizing acc w with
  | nil =>
    refine ReachesIn.step ?_
    simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
      WorkStk.toFun, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
      upd_rev1S, List.reverse_nil, List.nil_append]
    rfl
  | cons b r ih =>
    have hstep : (searchTM cG cT ℓ).step
        (wCfg cG cT ℓ .incJRestore vG vT w SG ST { W with rev1S := b :: r, jS := acc }) =
        some (wCfg cG cT ℓ .incJRestore vG vT { w with b1 := some b } SG ST
          { W with rev1S := r, jS := b :: acc }) := by
      simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
        WorkStk.toFun, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        Option.getD_some, upd_rev1S, upd_jS]
      rfl
    have hrest := ih (b :: acc) { w with b1 := some b }
    rw [show r.reverse ++ b :: acc = (b :: r).reverse ++ acc by
      simp [List.reverse_cons, List.append_assoc]] at hrest
    exact (ReachesIn.step_trans hstep hrest).mono (by simp)

lemma run_incJ (vG : cG.tm.σ) (vT : cT.tm.σ) (SG : ∀ k, List (cG.tm.Γ k))
    (ST : ∀ k, List (cT.tm.Γ k)) (W : WorkStk) (xs r : List Bool) (w : Workσ) :
    ∃ w' : Workσ,
      ReachesIn (searchTM cG cT ℓ)
        (wCfg cG cT ℓ .incJ vG vT w SG ST { W with jS := xs, rev1S := r })
        (wCfg cG cT ℓ .mainLoop vG vT w' SG ST
          { W with jS := r.reverse ++ succBits xs, rev1S := [] })
        (2 * xs.length + r.length + 3) := by
  induction xs generalizing r w with
  | nil =>
    have hstep : (searchTM cG cT ℓ).step
        (wCfg cG cT ℓ .incJ vG vT w SG ST { W with jS := [], rev1S := r }) =
        some (wCfg cG cT ℓ .incJRestore vG vT { w with b1 := none } SG ST
          { W with jS := [], rev1S := true :: r }) := by
      simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
        WorkStk.toFun, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false,
        upd_jS, upd_rev1S]
      rfl
    have hres := run_incJRestore cG cT ℓ vG vT SG ST W (true :: r) [] { w with b1 := none }
    refine ⟨{ w with b1 := none }, ?_⟩
    simpa [succBits, List.reverse_cons, List.append_assoc] using
      (ReachesIn.step_trans hstep hres).mono (by simp)
  | cons b xs ih =>
    cases b with
    | false =>
      have hstep : (searchTM cG cT ℓ).step
          (wCfg cG cT ℓ .incJ vG vT w SG ST { W with jS := false :: xs, rev1S := r }) =
          some (wCfg cG cT ℓ .incJRestore vG vT { w with b1 := some false } SG ST
            { W with jS := true :: xs, rev1S := r }) := by
        simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
          WorkStk.toFun, List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some,
          Bool.cond_true, Bool.cond_false, upd_jS]
        rfl
      have hres := run_incJRestore cG cT ℓ vG vT SG ST W r (true :: xs) { w with b1 := some false }
      refine ⟨{ w with b1 := none }, ?_⟩
      simpa [succBits] using (ReachesIn.step_trans hstep hres).mono (by simp; omega)
    | true =>
      have hstep : (searchTM cG cT ℓ).step
          (wCfg cG cT ℓ .incJ vG vT w SG ST { W with jS := true :: xs, rev1S := r }) =
          some (wCfg cG cT ℓ .incJ vG vT { w with b1 := some true } SG ST
            { W with jS := xs, rev1S := false :: r }) := by
        simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
          WorkStk.toFun, List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some,
          Bool.cond_true, upd_jS, upd_rev1S]
        rfl
      obtain ⟨w', hrest⟩ := ih (false :: r) { w with b1 := some true }
      refine ⟨w', ?_⟩
      simpa [succBits, List.reverse_cons, List.append_assoc] using
        (ReachesIn.step_trans hstep hrest).mono (by simp; omega)

lemma run_cleanU (vG : cG.tm.σ) (vT : cT.tm.σ) (SG : ∀ k, List (cG.tm.Γ k))
    (ST : ∀ k, List (cT.tm.Γ k)) (W : WorkStk) (xs : List Bool) (w : Workσ) :
    ReachesIn (searchTM cG cT ℓ)
      (wCfg cG cT ℓ .cleanU vG vT w SG ST { W with uS := xs })
      (wCfg cG cT ℓ .cleanZ vG vT { w with b1 := none } SG ST { W with uS := [] })
      (xs.length + 1) := by
  induction xs generalizing w with
  | nil =>
    refine ReachesIn.step ?_
    simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
      WorkStk.toFun, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, upd_uS]
    rfl
  | cons b xs ih =>
    have hstep : (searchTM cG cT ℓ).step
        (wCfg cG cT ℓ .cleanU vG vT w SG ST { W with uS := b :: xs }) =
        some (wCfg cG cT ℓ .cleanU vG vT { w with b1 := some b } SG ST { W with uS := xs }) := by
      simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
        WorkStk.toFun, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, upd_uS]
      rfl
    exact (ReachesIn.step_trans hstep (ih { w with b1 := some b })).mono (by simp)

lemma run_cleanZ (vG : cG.tm.σ) (vT : cT.tm.σ) (SG : ∀ k, List (cG.tm.Γ k))
    (ST : ∀ k, List (cT.tm.Γ k)) (W : WorkStk) (xs : List Bool) (w : Workσ) :
    ReachesIn (searchTM cG cT ℓ)
      (wCfg cG cT ℓ .cleanZ vG vT w SG ST { W with zS := xs })
      (wCfg cG cT ℓ .cleanJ vG vT { w with b1 := none } SG ST { W with zS := [] })
      (xs.length + 1) := by
  induction xs generalizing w with
  | nil =>
    refine ReachesIn.step ?_
    simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
      WorkStk.toFun, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, upd_zS]
    rfl
  | cons b xs ih =>
    have hstep : (searchTM cG cT ℓ).step
        (wCfg cG cT ℓ .cleanZ vG vT w SG ST { W with zS := b :: xs }) =
        some (wCfg cG cT ℓ .cleanZ vG vT { w with b1 := some b } SG ST { W with zS := xs }) := by
      simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
        WorkStk.toFun, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, upd_zS]
      rfl
    exact (ReachesIn.step_trans hstep (ih { w with b1 := some b })).mono (by simp)

lemma run_cleanJ (vG : cG.tm.σ) (vT : cT.tm.σ) (xs : List Bool) (w : Workσ) :
    ReachesIn (searchTM cG cT ℓ)
      (wCfg cG cT ℓ .cleanJ vG vT w (fun _ => []) (fun _ => []) { emptyWorkStk with jS := xs })
      (haltList (searchTM cG cT ℓ) [w.flag])
      (xs.length + 1) := by
  induction xs generalizing w with
  | nil =>
    refine ReachesIn.step ?_
    simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
      WorkStk.toFun, emptyWorkStk, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.cond_false, upd_jS, upd_outS]
    exact congrArg some (haltList_searchTM cG cT ℓ [w.flag])
  | cons b xs ih =>
    have hstep : (searchTM cG cT ℓ).step
        (wCfg cG cT ℓ .cleanJ vG vT w (fun _ => []) (fun _ => [])
          { emptyWorkStk with jS := b :: xs }) =
        some (wCfg cG cT ℓ .cleanJ vG vT { w with b1 := some b } (fun _ => []) (fun _ => [])
          { emptyWorkStk with jS := xs }) := by
      simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
        WorkStk.toFun, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, upd_jS]
      rfl
    exact (ReachesIn.step_trans hstep (ih { w with b1 := some b })).mono (by simp)

lemma run_cleanup (vG : cG.tm.σ) (vT : cT.tm.σ) (U Z J : List Bool) (w : Workσ) :
    ReachesIn (searchTM cG cT ℓ)
      (wCfg cG cT ℓ .cleanU vG vT w (fun _ => []) (fun _ => [])
        { emptyWorkStk with uS := U, zS := Z, jS := J })
      (haltList (searchTM cG cT ℓ) [w.flag])
      (U.length + Z.length + J.length + 3) := by
  have h1 := run_cleanU cG cT ℓ vG vT (fun _ => []) (fun _ => [])
    { emptyWorkStk with zS := Z, jS := J } U w
  have h2 := run_cleanZ cG cT ℓ vG vT (fun _ => []) (fun _ => [])
    { emptyWorkStk with jS := J } Z { w with b1 := none }
  have h3 := run_cleanJ cG cT ℓ vG vT J { w with b1 := none }
  exact ((h1.trans h2).trans h3).mono (by omega)

end Subroutines

/-! ### Section 4: Polynomial time bounds, main loop, and `OMA.solution` -/

noncomputable def B1Poly (ℓ : Polynomial ℕ) : Polynomial ℕ :=
  2 * (Polynomial.X + ℓ)

noncomputable def BGPoly {G : ℕ → ℕ}
    (cG : TM2ComputableInPolyTime encodingNatBool.encode encodingNatBool.encode G)
    (ℓ : Polynomial ℕ) : Polynomial ℕ :=
  B1Poly ℓ + cG.time.comp (B1Poly ℓ) * Polynomial.C (maxPushTM cG.tm)

noncomputable def B2Poly {G : ℕ → ℕ}
    (cG : TM2ComputableInPolyTime encodingNatBool.encode encodingNatBool.encode G)
    (ℓ : Polynomial ℕ) : Polynomial ℕ :=
  2 * (Polynomial.X + BGPoly cG ℓ)

noncomputable def pairBoundPoly (S : Polynomial ℕ) : Polynomial ℕ :=
  5 * S + 8 + (S + 1) * (10 * S + 11)

lemma eval_pairBoundPoly (S : Polynomial ℕ) (n : ℕ) :
    (pairBoundPoly S).eval n = pairBound (S.eval n) := by
  simp [pairBoundPoly, pairBound]

noncomputable def iterPoly {G : ℕ → ℕ} {T : ℕ → Bool}
    (cG : TM2ComputableInPolyTime encodingNatBool.encode encodingNatBool.encode G)
    (cT : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode T)
    (ℓ : Polynomial ℕ) : Polynomial ℕ :=
  (2 * Polynomial.X + 2) + (2 * ℓ + 2) +
    pairBoundPoly (Polynomial.X + ℓ) +
    (2 * B1Poly ℓ + 2 * BGPoly cG ℓ + cG.time.comp (B1Poly ℓ) + 4) +
    (2 * Polynomial.X + 2) +
    pairBoundPoly (Polynomial.X + BGPoly cG ℓ) +
    (2 * B2Poly cG ℓ + cT.time.comp (B2Poly cG ℓ) + 3) +
    (2 * ℓ + 3) + 1

noncomputable def cleanPoly (ℓ : Polynomial ℕ) : Polynomial ℕ :=
  ℓ + Polynomial.X + ℓ + 4

noncomputable def totalTimePoly {G : ℕ → ℕ} {T : ℕ → Bool}
    (cG : TM2ComputableInPolyTime encodingNatBool.encode encodingNatBool.encode G)
    (cT : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode T)
    (ℓ : Polynomial ℕ) : Polynomial ℕ :=
  (3 * Polynomial.X + 3) +
    Polynomial.C (ℓ.natDegree + 1) * (ℓ.comp (Polynomial.X + 1) * (3 * Polynomial.X + 3) + 2) +
    ℓ * iterPoly cG cT ℓ + cleanPoly ℓ

lemma list_range_any_succ (m : ℕ) (p : ℕ → Bool) :
    (List.range (m + 1)).any p = (p 0 || (List.range m).any (fun k => p (k + 1))) := by
  rw [List.range_succ_eq_map, List.any_cons, List.any_map]
  rfl

lemma run_mainLoop {G : ℕ → ℕ} {T : ℕ → Bool}
    (cG : TM2ComputableInPolyTime encodingNatBool.encode encodingNatBool.encode G)
    (cT : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode T)
    (ℓ : Polynomial ℕ) (z : ℕ) :
    ∀ rem j : ℕ, j + rem ≤ ℓ.eval (encodeNat z).length →
      ∀ (vG : cG.tm.σ) (vT : cT.tm.σ) (w : Workσ),
        ReachesIn (searchTM cG cT ℓ)
          (wCfg cG cT ℓ .mainLoop vG vT w (fun _ => []) (fun _ => [])
            { emptyWorkStk with
              zS := encodeNat z,
              uS := List.replicate rem false,
              jS := encodeNat j })
          (haltList (searchTM cG cT ℓ)
            (encodeBool ((List.range rem).any fun k => T (Nat.pair z (G (Nat.pair z (j + k)))))))
          (rem * (iterPoly cG cT ℓ).eval (encodeNat z).length +
            (cleanPoly ℓ).eval (encodeNat z).length) := by
  set n := (encodeNat z).length
  set L := ℓ.eval n
  intro rem
  induction rem with
  | zero =>
    intro j hj vG vT w
    have hstep : (searchTM cG cT ℓ).step
        (wCfg cG cT ℓ .mainLoop vG vT w (fun _ => []) (fun _ => [])
          { emptyWorkStk with zS := encodeNat z, uS := [], jS := encodeNat j }) =
        some (wCfg cG cT ℓ .cleanU vG vT { w with b1 := none, flag := false }
          (fun _ => []) (fun _ => [])
          { emptyWorkStk with zS := encodeNat z, uS := [], jS := encodeNat j }) := by
      simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
        WorkStk.toFun, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, upd_uS]
      rfl
    have hcl := run_cleanup cG cT ℓ vG vT [] (encodeNat z) (encodeNat j)
      { w with b1 := none, flag := false }
    have hjlen : (encodeNat j).length ≤ L := le_trans (encodeNat_length_le_self j) (by omega)
    have hclean : (cleanPoly ℓ).eval n = L + n + L + 4 := by simp [cleanPoly, L]
    simpa [encodeBool] using (ReachesIn.step_trans hstep hcl).mono (by
      simp only [List.length_nil, Nat.zero_add, hclean]
      omega)
  | succ rem ih =>
    intro j hj vG vT w
    have hjlen : (encodeNat j).length ≤ L := le_trans (encodeNat_length_le_self j) (by omega)
    let w0 : Workσ := { w with b1 := some false, pairCaller := false }
    have hpop : (searchTM cG cT ℓ).step
        (wCfg cG cT ℓ .mainLoop vG vT w (fun _ => []) (fun _ => [])
          { emptyWorkStk with
            zS := encodeNat z, uS := List.replicate (rem + 1) false, jS := encodeNat j }) =
        some (wCfg cG cT ℓ .copyZ1 vG vT w0 (fun _ => []) (fun _ => [])
          { emptyWorkStk with
            zS := encodeNat z, uS := List.replicate rem false, jS := encodeNat j }) := by
      simp only [FinTM2.step, TM2.step, searchTM, wCfg, workStmt, TM2.stepAux, combineStk,
        WorkStk.toFun, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
        Bool.cond_true, upd_uS, w0]
      rfl
    let Wbase : WorkStk := { emptyWorkStk with uS := List.replicate rem false, jS := encodeNat j }
    have hcz1 := run_copyZ1 cG cT ℓ vG vT (fun _ => []) (fun _ => []) Wbase (encodeNat z) [] w0
    simp only [List.append_nil] at hcz1
    have hcz2 := run_copyZ2 cG cT ℓ vG vT (fun _ => []) (fun _ => []) Wbase
      (encodeNat z).reverse [] [] { w0 with b1 := none }
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse, w0, Bool.false_eq_true,
      ↓reduceIte] at hcz2
    let Wbase2 : WorkStk :=
      { emptyWorkStk with zS := encodeNat z, uS := List.replicate rem false, paS := encodeNat z }
    have hcj1 := run_copyJ1 cG cT ℓ vG vT (fun _ => []) (fun _ => []) Wbase2
      (encodeNat j) [] { w0 with b1 := none }
    simp only [List.append_nil] at hcj1
    have hcj2 := run_copyJ2 cG cT ℓ vG vT (fun _ => []) (fun _ => []) Wbase2
      (encodeNat j).reverse [] [] { w0 with b1 := none }
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hcj2
    let Wloop : WorkStk :=
      { emptyWorkStk with zS := encodeNat z, uS := List.replicate rem false, jS := encodeNat j }
    obtain ⟨w1, hp1⟩ := run_pairBits cG cT ℓ vG vT (fun _ => []) (fun _ => []) Wloop z j
      { w0 with b1 := none, flag := false } rfl
    simp only [w0, Bool.false_eq_true, ↓reduceIte] at hp1
    obtain ⟨w2, hpc2, hG⟩ := run_evalG cG cT ℓ vG vT (fun _ => []) Wloop (Nat.pair z j) w1
    let WloopG : WorkStk :=
      { emptyWorkStk with
        uS := List.replicate rem false, jS := encodeNat j, pbS := encodeNat (G (Nat.pair z j)) }
    have hcz3 := run_copyZ1 cG cT ℓ cG.tm.initialState vT (fun _ => []) (fun _ => [])
      WloopG (encodeNat z) [] w2
    simp only [List.append_nil] at hcz3
    have hcz4 := run_copyZ2 cG cT ℓ cG.tm.initialState vT (fun _ => []) (fun _ => [])
      WloopG (encodeNat z).reverse [] [] { w2 with b1 := none }
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hcz4
    have hcz4' : ReachesIn (searchTM cG cT ℓ)
        (wCfg cG cT ℓ .copyZ2 cG.tm.initialState vT { w2 with b1 := none } (fun _ => []) (fun _ => [])
          { WloopG with rev1S := (encodeNat z).reverse, zS := [], paS := [] })
        (wCfg cG cT ℓ .cmpLoop cG.tm.initialState vT { w2 with b1 := none, flag := false }
          (fun _ => []) (fun _ => [])
          { WloopG with rev1S := [], zS := encodeNat z, paS := encodeNat z })
        ((encodeNat z).length + 1) := by
      simpa [hpc2] using hcz4
    obtain ⟨w3, hp2⟩ := run_pairBits cG cT ℓ cG.tm.initialState vT (fun _ => []) (fun _ => [])
      Wloop z (G (Nat.pair z j)) { w2 with b1 := none, flag := false } rfl
    have hp2' : ReachesIn (searchTM cG cT ℓ)
        (wCfg cG cT ℓ .cmpLoop cG.tm.initialState vT { w2 with b1 := none, flag := false }
          (fun _ => []) (fun _ => [])
          { Wloop with
            paS := encodeNat z, pbS := encodeNat (G (Nat.pair z j)),
            accS := [], rev1S := [], rev2S := [] })
        (wCfg cG cT ℓ .loadTRev cG.tm.initialState vT w3 (fun _ => []) (fun _ => [])
          { Wloop with
            paS := [], pbS := [],
            accS := encodeNat (Nat.pair z (G (Nat.pair z j))), rev1S := [], rev2S := [] })
        (pairBound ((encodeNat z).length + (encodeNat (G (Nat.pair z j))).length)) := by
      simpa [hpc2] using hp2
    obtain ⟨w4, hflag4, hT⟩ := run_evalT cG cT ℓ cG.tm.initialState vT (fun _ => [])
      Wloop (Nat.pair z (G (Nat.pair z j))) w3
    have hprefix :=
      ReachesIn.step_trans hpop
        (((((((((hcz1.trans hcz2).trans hcj1).trans hcj2).trans hp1).trans hG).trans
          hcz3).trans hcz4').trans hp2').trans hT)
    -- Bound all sizes by polynomials in n
    have hB1 : (encodeNat (Nat.pair z j)).length ≤ (B1Poly ℓ).eval n := by
      have h1 := encodeNat_pair_length z j
      have h2 : (B1Poly ℓ).eval n = 2 * (n + L) := by simp [B1Poly, L]
      omega
    have hBG : (encodeNat (G (Nat.pair z j))).length ≤ (BGPoly cG ℓ).eval n := by
      have h1 := output_length_le_poly cG (Nat.pair z j)
      have h2 := OMA.R_opg_p_vs_bpp_R2.eval_mono_nat cG.time hB1
      have h3 : (BGPoly cG ℓ).eval n =
          (B1Poly ℓ).eval n + cG.time.eval ((B1Poly ℓ).eval n) * maxPushTM cG.tm := by
        simp [BGPoly, Polynomial.eval_comp]
      have h4 : cG.time.eval (encodeNat (Nat.pair z j)).length * maxPushTM cG.tm ≤
          cG.time.eval ((B1Poly ℓ).eval n) * maxPushTM cG.tm := Nat.mul_le_mul_right _ h2
      omega
    have hB2 : (encodeNat (Nat.pair z (G (Nat.pair z j)))).length ≤ (B2Poly cG ℓ).eval n := by
      have h1 := encodeNat_pair_length z (G (Nat.pair z j))
      have h2 : (B2Poly cG ℓ).eval n = 2 * (n + (BGPoly cG ℓ).eval n) := by simp [B2Poly]
      omega
    have hcG_le : cG.time.eval (encodeNat (Nat.pair z j)).length ≤ (cG.time.comp (B1Poly ℓ)).eval n := by
      rw [Polynomial.eval_comp]
      exact OMA.R_opg_p_vs_bpp_R2.eval_mono_nat cG.time hB1
    have hcT_le : cT.time.eval (encodeNat (Nat.pair z (G (Nat.pair z j)))).length ≤
        (cT.time.comp (B2Poly cG ℓ)).eval n := by
      rw [Polynomial.eval_comp]
      exact OMA.R_opg_p_vs_bpp_R2.eval_mono_nat cT.time hB2
    have hpb1 : pairBound ((encodeNat z).length + (encodeNat j).length) ≤
        (pairBoundPoly (Polynomial.X + ℓ)).eval n := by
      rw [eval_pairBoundPoly]
      exact pairBound_mono (by simp; omega)
    have hpb2 : pairBound ((encodeNat z).length + (encodeNat (G (Nat.pair z j))).length) ≤
        (pairBoundPoly (Polynomial.X + BGPoly cG ℓ)).eval n := by
      rw [eval_pairBoundPoly]
      exact pairBound_mono (by simp; omega)
    have hiter_eval : (iterPoly cG cT ℓ).eval n =
        (2 * n + 2) + (2 * L + 2) +
        (pairBoundPoly (Polynomial.X + ℓ)).eval n +
        (2 * (B1Poly ℓ).eval n + 2 * (BGPoly cG ℓ).eval n + (cG.time.comp (B1Poly ℓ)).eval n + 4) +
        (2 * n + 2) +
        (pairBoundPoly (Polynomial.X + BGPoly cG ℓ)).eval n +
        (2 * (B2Poly cG ℓ).eval n + (cT.time.comp (B2Poly cG ℓ)).eval n + 3) +
        (2 * L + 3) + 1 := by
      simp [iterPoly, L]
    have hclean_eval : (cleanPoly ℓ).eval n = L + n + L + 4 := by simp [cleanPoly, L]
    have hany : (List.range (rem + 1)).any (fun k => T (Nat.pair z (G (Nat.pair z (j + k))))) =
        (T (Nat.pair z (G (Nat.pair z j))) ||
          (List.range rem).any (fun k => T (Nat.pair z (G (Nat.pair z (j + 1 + k)))))) := by
      rw [list_range_any_succ]
      simp only [Nat.add_zero]
      have hfn : (fun k => T (Nat.pair z (G (Nat.pair z (j + (k + 1)))))) =
          (fun k => T (Nat.pair z (G (Nat.pair z (j + 1 + k))))) := by
        funext k
        rw [show j + (k + 1) = j + 1 + k by omega]
      rw [hfn]
    rw [hany]
    cases hTv : T (Nat.pair z (G (Nat.pair z j)))
    · simp only [hTv, Bool.false_eq_true, ↓reduceIte, Bool.false_or] at hprefix ⊢
      obtain ⟨w5, hinc⟩ := run_incJ cG cT ℓ cG.tm.initialState cT.tm.initialState
        (fun _ => []) (fun _ => [])
        { emptyWorkStk with zS := encodeNat z, uS := List.replicate rem false }
        (encodeNat j) [] w4
      simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero,
        succBits_encodeNat] at hinc
      have htail := ih (j + 1) (by omega) cG.tm.initialState cT.tm.initialState w5
      refine ((hprefix.trans hinc).trans htail).mono ?_
      have hmul : (rem + 1) * (iterPoly cG cT ℓ).eval n =
          (iterPoly cG cT ℓ).eval n + rem * (iterPoly cG cT ℓ).eval n := by ring
      omega
    · simp only [hTv, ↓reduceIte, Bool.true_or] at hprefix ⊢
      have hwf : w4.flag = true := hflag4 hTv
      have hcl := run_cleanup cG cT ℓ cG.tm.initialState cT.tm.initialState
        (List.replicate rem false) (encodeNat z) (encodeNat j) w4
      rw [hwf] at hcl
      refine (hprefix.trans hcl).mono ?_
      simp only [List.length_replicate]
      have hmul : (rem + 1) * (iterPoly cG cT ℓ).eval n =
          (iterPoly cG cT ℓ).eval n + rem * (iterPoly cG cT ℓ).eval n := by ring
      omega

noncomputable def buildSearchPolyTime {G : ℕ → ℕ} {T : ℕ → Bool}
    (cG : TM2ComputableInPolyTime encodingNatBool.encode encodingNatBool.encode G)
    (cT : TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode T)
    (ℓ : Polynomial ℕ) :
    TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode
      (fun z : ℕ => (List.range (ℓ.eval (encodeNat z).length)).any fun j =>
        T (Nat.pair z (G (Nat.pair z j)))) where
  tm := searchTM cG cT ℓ
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := totalTimePoly cG cT ℓ
  outputsFun z := by
    let n := (encodeNat z).length
    have hall : ReachesIn (searchTM cG cT ℓ)
        (initList (searchTM cG cT ℓ) (encodeNat z))
        (haltList (searchTM cG cT ℓ)
          (encodeBool ((List.range (ℓ.eval n)).any fun j => T (Nat.pair z (G (Nat.pair z j))))))
        ((totalTimePoly cG cT ℓ).eval n) := by
      have h1 : ReachesIn (searchTM cG cT ℓ)
          (initList (searchTM cG cT ℓ) (encodeNat z))
          (wCfg cG cT ℓ .initRestore cG.tm.initialState cT.tm.initialState
            { initWorkσ with b1 := none } (fun _ => []) (fun _ => [])
            { emptyWorkStk with rev1S := (encodeNat z).reverse, nS := List.replicate n false })
          (n + 1) := by
        rw [initList_searchTM cG cT ℓ (encodeNat z)]
        have h := run_initCopy cG cT ℓ cG.tm.initialState cT.tm.initialState
          (fun _ => []) (fun _ => []) emptyWorkStk (encodeNat z) [] 0 initWorkσ
        simpa [emptyWorkStk, n] using h
      have h2 := run_initRestore cG cT ℓ cG.tm.initialState cT.tm.initialState
        (fun _ => []) (fun _ => []) { emptyWorkStk with nS := List.replicate n false }
        (encodeNat z).reverse [] { initWorkσ with b1 := none }
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h2
      obtain ⟨w3, h3⟩ := run_horner cG cT ℓ cG.tm.initialState cT.tm.initialState
        (fun _ => []) (fun _ => []) { emptyWorkStk with zS := encodeNat z } n
        (ℓ.natDegree + 1) 0 (Nat.zero_add _) { initWorkσ with b1 := none }
      simp only [hornerStep, List.replicate_zero] at h3
      have h4 := run_drainN cG cT ℓ cG.tm.initialState cT.tm.initialState
        (fun _ => []) (fun _ => [])
        { emptyWorkStk with zS := encodeNat z, uS := List.replicate (ℓ.eval n) false }
        (List.replicate n false) w3
      simp only [List.length_replicate] at h4
      have h5 := run_mainLoop cG cT ℓ z (ℓ.eval n) 0 (by simp [n])
        cG.tm.initialState cT.tm.initialState { w3 with b1 := none }
      simp only [encodeNat_zero, Nat.zero_add] at h5
      refine ((((h1.trans h2).trans h3).trans h4).trans h5).mono ?_
      have htot : (totalTimePoly cG cT ℓ).eval n =
          (3 * n + 3) +
          (ℓ.natDegree + 1) * (ℓ.eval (n + 1) * (3 * n + 3) + 2) +
          ℓ.eval n * (iterPoly cG cT ℓ).eval n + (cleanPoly ℓ).eval n := by
        simp [totalTimePoly, Polynomial.eval_comp]
      rw [htot]
      dsimp only [n]
      omega
    have hev := hall.toEvals
    have hmap1 : List.map (Equiv.refl Bool).invFun (encodingNatBool.encode z) = encodeNat z := by
      simp [encodingNatBool]
    have hmap2 : List.map (Equiv.refl Bool).invFun
        (encodingBoolBool.encode ((List.range (ℓ.eval (encodeNat z).length)).any fun j =>
          T (Nat.pair z (G (Nat.pair z j))))) =
        encodeBool ((List.range (ℓ.eval n)).any fun j => T (Nat.pair z (G (Nat.pair z j)))) := by
      simp [encodingBoolBool, n]
    rw [hmap1, hmap2]
    exact hev

end OMA.R_opg_p_vs_bpp_R2.H3Proof

theorem OMA.solution : OMA.R_opg_p_vs_bpp_R2.H3 := by
  intro ℓ G T ⟨cG⟩ ⟨cT⟩
  have hAny := OMA.R_opg_p_vs_bpp_R2.H3Proof.buildSearchPolyTime cG cT ℓ
  refine ⟨⟨hAny⟩, ?_⟩
  have hAll := OMA.R_opg_p_vs_bpp_R2.H3Proof.negatePolyTime hAny
  have hfun : (fun z : ℕ => !((List.range (ℓ.eval (encodeNat z).length)).any fun j =>
      T (Nat.pair z (G (Nat.pair z j))))) =
      (fun z : ℕ => (List.range (ℓ.eval (encodeNat z).length)).all fun j =>
      !T (Nat.pair z (G (Nat.pair z j)))) := by
    funext z
    exact (OMA.R_opg_p_vs_bpp_R2.H3Proof.list_all_not_eq_not_any _ _).symm
  rw [hfun] at hAll
  exact ⟨hAll⟩
