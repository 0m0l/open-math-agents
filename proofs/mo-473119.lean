import OMAStatements.S_mo_473119
import Mathlib

/-!
# Proof of Kurkov's reversed-row conjecture

Source: Mikhail Kurkov, https://mathoverflow.net/questions/473119.

The rising factorial F_m is an eigenvector with eigenvalue m of the
zero-bit operator D(P)=X(P(X+1)−P(X)). A one bit multiplies by X,
sending F_m to F_{m+1}−m F_m. Thus a one followed by f zeros has exactly
the two weights in the proposed reversed-coefficient recursion. Before
any bits are read, the ordinary coefficients of F_m are the unsigned
Stirling numbers of the first kind. The numerical binary-logarithm
definition of f is connected to these operators in runs_bit below.
-/

namespace OMA.S_mo_473119

def bump : List ℕ → List ℕ
  | [] => []
  | x::xs => (x+1)::xs

@[simp] lemma runs_zero : runs 0=[] := by rw [runs];simp
@[simp] lemma runs_one : runs 1=[0] := by
  rw [runs,if_neg (by decide : (1:ℕ) ≠ 0)]
  change runs 0 ++ [0]=[0]
  rw [runs_zero];rfl

lemma runs_pos {n : ℕ} (hn : n ≠ 0) : runs n=runs (remHigh n) ++ [gap n] := by
  rw [runs,if_neg hn]
lemma runs_nonempty {n : ℕ} (hn : n ≠ 0) : runs n ≠ [] := by simp [runs_pos hn]

lemma log_bit (b : Bool) {n : ℕ} (hn : n ≠ 0) : (n.bit b).log2=n.log2+1 := by
  rw [Nat.log2_eq_succ_log2_shiftRight (by rwa [Nat.bit_shiftRight_one]),Nat.bit_shiftRight_one]

lemma rem_bit (b : Bool) {n : ℕ} (hn : n ≠ 0) : remHigh (n.bit b) = (remHigh n).bit b := by
  unfold remHigh
  rw [log_bit b hn,pow_succ]
  have h := Nat.log2_self_le hn
  cases b <;> simp only [Nat.bit_false,Nat.bit_true] <;> omega

lemma runs_bit (b : Bool) (n : ℕ) :
    runs (n.bit b) = if b then 0::runs n else bump (runs n) := by
  induction n using Nat.strong_induction_on generalizing b with
  | h n ih =>
    by_cases hn : n=0
    · subst n; cases b <;> simp [bump]
    have hbit : n.bit b ≠ 0 := by cases b <;> simp [hn]
    have hrlt : remHigh n < n := Nat.sub_lt (Nat.pos_of_ne_zero hn) (by positivity : 0 < 2^n.log2)
    rw [runs_pos hbit,rem_bit b hn,runs_pos hn]
    by_cases hr : remHigh n=0
    · rw [hr]
      cases b
      · simp only [Nat.bit_false, mul_zero,runs_zero,List.nil_append,Bool.false_eq_true,↓reduceIte,bump]
        have e : gap (n.bit false)=n.log2+1 := by
          unfold gap; rw [rem_bit _ hn,hr,log_bit _ hn];rfl
        have e' : gap n=n.log2 := by simp [gap,hr]
        simpa [e'] using e
      · simp only [Nat.bit_true,mul_zero,zero_add,runs_one,runs_zero,List.nil_append,↓reduceIte,List.cons_append]
        have e : gap (n.bit true)=n.log2 := by
          unfold gap;rw [rem_bit _ hn,hr,log_bit _ hn];rfl
        have e' : gap n=n.log2 := by simp [gap,hr]
        simpa [e'] using e
    · have hrem : (remHigh n).bit b ≠ 0 := by cases b <;> simp [hr]
      have e : gap (n.bit b)=gap n := by
        unfold gap
        rw [rem_bit b hn,if_neg hrem,if_neg hr,log_bit b hn,log_bit b hr]
        omega
      rw [e,ih _ hrlt b]
      cases b
      · have hne := runs_nonempty hr
        cases q : runs (remHigh n) with
        | nil => exact (hne q).elim
        | cons x xs => simp [bump]
      · rfl

lemma runs_length (n : ℕ) : (runs n).length=n.bits.count true := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n h ih =>
    rw [runs_bit,Nat.bits_append_bit _ _ h]
    cases b
    · simp only [Bool.false_eq_true,↓reduceIte,List.count_cons_of_ne (by decide : false ≠ true)]
      rw [←ih]
      cases runs n <;> rfl
    · simp [ih]

end OMA.S_mo_473119

namespace OMA.S_mo_473119
open Polynomial
noncomputable section

def mulXOp : Module.End ℤ ℤ[X] := LinearMap.mulLeft ℤ X
def diffOp : Module.End ℤ ℤ[X] := mulXOp * (taylor 1 - 1)
def blockOp (f : ℕ) : Module.End ℤ ℤ[X] := diffOp^f * mulXOp

def chain : List ℕ → Module.End ℤ ℤ[X]
  | [] => 1
  | f::rs => chain rs * blockOp f

@[simp] lemma mulX_apply (P : ℤ[X]) : mulXOp P=X*P := rfl
@[simp] lemma diff_apply (P : ℤ[X]) : diffOp P=X*(P.comp (X+1)-P) := by
  simp [diffOp,Module.End.mul_apply,taylor_apply]
@[simp] lemma chain_append (r s : List ℕ) : chain (r++s)=chain s * chain r := by
  induction r with
  | nil => simp [chain]
  | cons a t ih => simp [chain,ih,mul_assoc]

lemma mulX_rising (m : ℕ) : mulXOp (ascPochhammer ℤ m) =
    ascPochhammer ℤ (m+1) - (m:ℤ) • ascPochhammer ℤ m := by
  rw [ascPochhammer_succ_right,mulX_apply,smul_eq_C_mul,map_natCast];ring

lemma diff_rising (m : ℕ) : diffOp (ascPochhammer ℤ m) = (m:ℤ) • ascPochhammer ℤ m := by
  rw [diff_apply,mul_sub,←ascPochhammer_succ_left,ascPochhammer_succ_right,smul_eq_C_mul,map_natCast];ring

lemma diff_pow (m f : ℕ) : (diffOp^f) (ascPochhammer ℤ m) =
    (m:ℤ)^f • ascPochhammer ℤ m := by
  induction f with
  | zero => simp
  | succ f ih => rw [pow_succ,Module.End.mul_apply,diff_rising,map_smul,ih,smul_smul,pow_succ,mul_comm]

lemma chain_cons_rising (r : List ℕ) (f m : ℕ) : chain (f::r) (ascPochhammer ℤ m) =
    (m+1:ℤ)^f • chain r (ascPochhammer ℤ (m+1)) -
      (m:ℤ)^(f+1) • chain r (ascPochhammer ℤ m) := by
  simp only [chain,blockOp,Module.End.mul_apply,mulX_rising,map_sub,map_smul,diff_pow,Nat.cast_succ,
    smul_smul,pow_succ]
  rw [mul_comm (m:ℤ)]

lemma coeff_rising (m k : ℕ) : (ascPochhammer ℤ m).coeff k=(Nat.stirlingFirst m k:ℤ) := by
  induction m generalizing k with
  | zero => cases k <;> simp [coeff_one]
  | succ m ih =>
    cases k with
    | zero => simp [coeff_zero_eq_eval_zero]
    | succ k =>
      rw [ascPochhammer_succ_right,mul_add,coeff_add,coeff_mul_X,←C_eq_natCast,coeff_mul_C,ih,ih,
        Nat.stirlingFirst_succ_succ,Nat.cast_add,Nat.cast_mul]
      ring

lemma reverse_zero (r : List ℕ) (m : ℕ) : reverseEntry r m 0=0 := by cases r <;> simp [reverseEntry]

lemma coeff_chain (r : List ℕ) (m d : ℕ) (hd : 0 < d) :
    (chain r (ascPochhammer ℤ m)).coeff d = reverseEntry r m (m+r.length+1-d) := by
  induction r generalizing m with
  | nil =>
    simp only [chain,Module.End.one_apply,List.length_nil,add_zero,coeff_rising,reverseEntry]
    by_cases h : d ≤ m
    · rw [if_pos (by omega),show m-(m+1-d)+1=d by omega]
    · rw [if_neg (by omega),Nat.stirlingFirst_eq_zero_of_lt (by omega)];rfl
  | cons f rs ih =>
    rw [chain_cons_rising,coeff_sub,coeff_smul,coeff_smul,ih,ih]
    simp only [List.length_cons,reverseEntry,smul_eq_mul]
    by_cases hk : m+(rs.length+1)+1-d=0
    · rw [if_pos hk,show m+1+rs.length+1-d=0 by omega,show m+rs.length+1-d=0 by omega]
      simp [reverse_zero]
    · rw [if_neg hk,show (m+(rs.length+1)+1-d)-1=m+rs.length+1-d by omega,
        show m+(rs.length+1)+1-d=m+1+rs.length+1-d by omega]
end
end OMA.S_mo_473119

namespace OMA.S_mo_473119
open Polynomial
noncomputable section

lemma chain_bump (xs : List ℕ) : chain (bump xs).reverse X=diffOp (chain xs.reverse X) := by
  cases xs with
  | nil => simp [bump,chain,diff_apply]
  | cons f rs =>
    simp only [bump,List.reverse_cons,chain_append,chain,one_mul,blockOp,pow_succ',Module.End.mul_apply]

lemma row_run (n : ℕ) : row n=chain (runs n).reverse X := by
  induction n using Nat.binaryRec' with
  | zero => simp [row,chain]
  | bit b n h ih =>
    have he : row (n.bit b)=if b then mulXOp (row n) else diffOp (row n) := by
      unfold row
      rw [Nat.binaryRec_eq _ _ (Or.inr h)]
      cases b <;> simp
    rw [he,runs_bit,ih]
    cases b
    · simp only [Bool.false_eq_true,↓reduceIte,chain_bump]
    · simp only [↓reduceIte,List.reverse_cons,chain_append,chain,one_mul,blockOp,pow_zero,
        Module.End.mul_apply]

theorem reversed_stirling_rows (n k : ℕ) (hk : 0 < k) (_hk' : k ≤ n.bits.count true+1) :
    (row n).coeff k=b n 1 (n.bits.count true+2-k) := by
  have he := coeff_chain (runs n).reverse 1 k hk
  rw [ascPochhammer_one,←row_run,List.length_reverse,runs_length] at he
  unfold b
  convert he using 2; omega

end
end OMA.S_mo_473119
theorem OMA.solution : type_of% @OMA.S_mo_473119.main := OMA.S_mo_473119.reversed_stirling_rows

