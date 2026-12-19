import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1

/-  The general forest enumeration and soundness argument are from the merged four-unit least-prime proof, with its original credits below. The residual state with one ternary recipient after cancelling 383 and the certificates below are derived separately. -/
/- 
# Forest bounds for the exponent-eleven census of Erdős problem 1052

The census through `below_two` comes from `Erdos1052ElevenCensus.lean`.
The remaining forest bounds come from `RapidFourRemaining.lean` through
`coverage_bound`. Their state records whether 37 is present and the unused
factors of three. Both choices of side are covered.

The nine-prime normalization follows PR #41536 and @studer's six-prime balance
in PR #35627. The finite candidate and Mersenne arguments build on MatriX-'s
PR #42675 and @studer's prime-path inequalities. The upstream prime-source
lemmas are due to @adammcarter and @Dugongue. @npnelson and @huurou supplied
earlier numerical evidence for the exponent-eleven support restrictions.
The structural reduction identifying 19 and the two branches is PR #43647.

The source census targets Lean 4.33.1 and formal-conjectures commit
9097e2f90e66d2f6244209cb1c07f7120d17ec53.
-/

namespace Core243Event
def products (H : Nat) : List Nat → List Nat
  | [] => if 1 ≤ H then [1] else []
  | c :: cs =>
    let rest := products H cs
    rest ++ (rest.map (fun d => c*d)).filter (fun d => decide (d ≤ H))
theorem products_filter_complete (H : Nat) (slots : List Nat) (f : Nat → Bool)
    (hp : ∀ c ∈ slots, 0 < c) (hH : (slots.filter f).prod ≤ H) :
    (slots.filter f).prod ∈ products H slots := by
  induction slots with
  | nil =>
    have h1 : 1 ≤ H := by simpa using hH
    simp [products,h1]
  | cons c cs ih =>
    have hc : 0 < c := hp c (by simp)
    have hcs : ∀ d ∈ cs, 0 < d := fun d hd => hp d (by simp [hd])
    by_cases hf : f c = true
    · have hprod : c * (cs.filter f).prod ≤ H := by
        simpa [hf] using hH
      have htail : (cs.filter f).prod ≤ H := by
        calc
          (cs.filter f).prod = 1 * (cs.filter f).prod := by simp
          _ ≤ c * (cs.filter f).prod := Nat.mul_le_mul_right _ (by omega)
          _ ≤ H := hprod
      have hm := ih hcs htail
      have hfilter : (c::cs).filter f = c :: cs.filter f := by simp [hf]
      rw [hfilter,List.prod_cons,products,List.mem_append]
      right
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,hm,rfl⟩,decide_eq_true_eq.mpr hprod⟩
    · have hf' : f c = false := by cases hfc : f c <;> simp_all
      have htail : (cs.filter f).prod ≤ H := by simpa [hf'] using hH
      have hfilter : (c::cs).filter f = cs.filter f := by simp [hf']
      rw [hfilter,products,List.mem_append]
      exact Or.inl (ih hcs htail)
def doubles (H : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, z => if z ≤ H then z :: doubles H fuel (2*z) else []
theorem doubles_complete (H fuel z k : Nat) (hk : k < fuel)
    (hH : z*2^k ≤ H) : z*2^k ∈ doubles H fuel z := by
  induction fuel generalizing z k with
  | zero => omega
  | succ n ih =>
    have hz : z ≤ H := calc
      z = z*1 := by simp
      _ ≤ z*2^k := Nat.mul_le_mul_left _ (by
        have h : 0 < (2:Nat)^k := by positivity
        omega)
      _ ≤ H := hH
    rw [doubles, if_pos hz]
    cases k with
    | zero => simp
    | succ k =>
      have hval : z*2^(k+1) = (2*z)*2^k := by rw [pow_succ]; ac_rfl
      rw [hval] at hH ⊢
      exact List.mem_cons_of_mem _ (ih (2*z) k (by omega) hH)
def shifts (K b hi : Nat) (slots : List Nat) : List Nat :=
  (products (hi+1) slots).flatMap fun d =>
    (List.range (b+1)).flatMap fun j =>
      doubles (hi+1) K (2*(3^j*d))
def candidates (K b lo hi : Nat) (slots : List Nat) : List Nat :=
  ((shifts K b hi slots).map (fun z => z-1)).filter
    (fun p => decide (lo < p ∧ p ≤ hi))
theorem candidate_of_form {K b lo hi p k j : Nat} {slots : List Nat}
    (f : Nat → Bool) (hslots : ∀ c ∈ slots, 0 < c)
    (hk : 1 ≤ k) (hkK : k ≤ K) (hjb : j ≤ b)
    (hlo : lo < p) (hhi : p ≤ hi)
    (hform : p+1 = 2^k*3^j*(slots.filter f).prod) :
    p ∈ candidates K b lo hi slots := by
  let d := (slots.filter f).prod
  have hd : d ≤ hi+1 := by
    have hpow : 1 ≤ 2^k*3^j := by
      have hpos : 0 < (2:Nat)^k*3^j := by positivity
      omega
    calc
      d = 1*d := by simp
      _ ≤ (2^k*3^j)*d := Nat.mul_le_mul_right _ hpow
      _ = p+1 := hform.symm
      _ ≤ hi+1 := by omega
  have hdm : d ∈ products (hi+1) slots := products_filter_complete _ _ f hslots hd
  obtain ⟨r,hr⟩ : ∃ r : Nat, k = r+1 := ⟨k-1,by omega⟩
  have hshift : p+1 = (2*(3^j*d))*2^r := by
    rw [hform,hr,pow_succ]
    change (2^r*2)*3^j*d = _
    ac_rfl
  have hm : p+1 ∈ shifts K b hi slots := by
    unfold shifts
    apply List.mem_flatMap.mpr
    refine ⟨d,hdm,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨j,List.mem_range.mpr (by omega),?_⟩
    rw [hshift]
    exact doubles_complete _ _ _ _ (by omega) (by rw [← hshift]; omega)
  unfold candidates
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p+1,hm,by omega⟩,
    decide_eq_true_eq.mpr ⟨hlo,hhi⟩⟩


/-  Process four binary digits of the exponent per division. -/
def powWindow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | n + 1, e =>
    if e = 0 then 1 % m else
    ((powWindow m a n (e / 16)) ^ 16 * a ^ (e % 16)) % m

theorem powWindow_lt (m a n e : Nat) (hm : 0 < m) : powWindow m a n e < m := by
  cases n with
  | zero => exact Nat.mod_lt _ hm
  | succ n => simp only [powWindow]; split <;> exact Nat.mod_lt _ hm

theorem powWindow_congr (m a n e : Nat) (he : e < 16^n) :
    powWindow m a n e ≡ a^e [MOD m] := by
  induction n generalizing e with
  | zero =>
    have h : e = 0 := by simpa using he
    simp [h,powWindow,Nat.ModEq]
  | succ n ih =>
    by_cases h : e = 0
    · simp [h,powWindow,Nat.ModEq]
    · have q : e/16 < 16^n := by rw [pow_succ] at he; omega
      have val := ((ih (e/16) q).pow 16).mul_right (a^(e%16))
      simp only [powWindow,if_neg h]
      apply Nat.ModEq.trans (Nat.mod_modEq _ _)
      rw [← pow_mul, ← pow_add] at val
      rwa [show e / 16 * 16 + e % 16 = e by omega] at val

theorem powWindow_correct (m a n e : Nat) (hm : 0 < m) (he : e < 16^n) :
    powWindow m a n e = a^e % m := by
  have h := powWindow_congr m a n e he
  change powWindow m a n e % m = a^e % m at h
  rwa [Nat.mod_eq_of_lt (powWindow_lt m a n e hm)] at h

def divisorReject (p a : Nat) : Bool := decide (1<a ∧ a<p ∧ p%a=0)
theorem divisorReject_sound {p a : Nat} (h : divisorReject p a = true) : ¬ p.Prime := by
  intro hp
  unfold divisorReject at h
  obtain ⟨ha,hap,hd⟩ := decide_eq_true_eq.mp h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with h1 | h2 <;> omega
def fermatReject (fuel p a : Nat) : Bool :=
  decide (1<a ∧ a<p ∧ p-1<16^fuel) && !(powWindow p a fuel (p-1) == 1)
theorem fermatReject_sound {fuel p a : Nat} (h : fermatReject fuel p a = true) :
    ¬ p.Prime := by
  intro hp
  unfold fermatReject at h
  obtain ⟨hguard,hbad⟩ := (Bool.and_eq_true_eq_eq_true_and_eq_true _ _).mp h
  obtain ⟨ha,hap,hfuel⟩ := decide_eq_true_eq.mp hguard
  have hn : ¬ p ∣ a := fun hd => by
    have hle := Nat.le_of_dvd (by omega : 0<a) hd
    omega
  have hc : a.Coprime p := ((hp.coprime_iff_not_dvd).mpr hn).symm
  have hf := Nat.ModEq.pow_card_sub_one_eq_one hp hc
  change a^(p-1)%p = 1%p at hf
  have hmod : powWindow p a fuel (p-1) = 1 := by
    rw [powWindow_correct _ _ _ _ hp.pos hfuel,hf,Nat.mod_eq_of_lt hp.one_lt]
  simp [hmod] at hbad
def trialBases : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,157]
def trialReject (p : Nat) : Bool := trialBases.any (divisorReject p)

theorem trialReject_sound {p : Nat} (h : trialReject p = true) : ¬ p.Prime := by
  unfold trialReject at h
  obtain ⟨a,_,ha⟩ := List.any_eq_true.mp h
  exact divisorReject_sound ha

end Core243Event

namespace Core243Large

structure Frac where
  n : Nat
  d : Nat
  deriving DecidableEq, Repr
def Frac.mul (a b : Frac) : Frac := ⟨a.n*b.n, a.d*b.d⟩
def Frac.pow (a : Frac) (k : Nat) : Frac := ⟨a.n^k,a.d^k⟩
def Frac.val (a : Frac) : ℚ := (a.n : ℚ)/a.d
def bWeight (p : Nat) : Frac := ⟨p+1,p-1⟩

def mExponents : List Nat := [2, 3, 5, 7, 13, 17, 19, 31, 61]
def mValues : List Nat := [3, 7, 31, 127, 8191, 131071, 524287, 2147483647, 2305843009213693951]
def mDivisors : List Nat := [0, 0, 0, 0, 3, 0, 3, 0, 3, 7, 3, 23, 3, 0, 3, 7, 3, 0, 3, 0, 3, 7, 3, 47, 3, 31, 3, 7, 3, 233, 3, 0, 3, 7, 3, 31, 3, 223, 3, 7, 3, 13367, 3, 431, 3, 7, 3, 2351, 3, 127, 3, 7, 3, 6361, 3, 31, 3, 7, 3, 179951, 3, 0]
def mDiv (k : Nat) : Nat := mDivisors[k]?.getD 0
def mCheck (k : Nat) : Bool :=
  decide (k < 2) || mExponents.contains k ||
    Core243Event.divisorReject (2^k-1) (mDiv k)
private theorem mCheck_all : (List.range 62).all mCheck = true := by decide
private theorem mExp_allowed {q k : Nat} (hq : q.Prime)
    (hk : q+1=2^k) (h62 : k<62) : k ∈ mExponents := by
  have hm := (List.all_eq_true.mp mCheck_all) k (List.mem_range.mpr h62)
  have heq : 2^k-1=q := by omega
  simp only [mCheck, Bool.or_eq_true, decide_eq_true_eq, or_assoc] at hm
  rcases hm with hlt | hmem | h
  · have hp := hq.two_le
    interval_cases k <;> norm_num at hk <;> omega
  · simpa using hmem
  · rw [heq] at h
    exact False.elim (Core243Event.divisorReject_sound h hq)
private theorem mValues_map :
    mExponents.map (fun k => 2^k-1) = mValues := by decide
private theorem mValues_nodup : mValues.Nodup := by decide
private theorem mValues_ge (p : Nat) (hp : p ∈ mValues) : 2 ≤ p := by
  simp only [mValues,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with h|h|h|h|h|h|h|h|h <;> omega
private theorem mSmall {q k : Nat} (hq : q.Prime) (hk : q+1=2^k)
    (hsmall : q<2^62-1) : q ∈ mValues := by
  have hk62 : k<62 := by
    by_contra! hn
    have hp : 2^62 ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hn
    omega
  rw [← mValues_map]
  exact List.mem_map.mpr ⟨k,mExp_allowed hq hk hk62,by omega⟩
def mt (x : Nat) : Frac :=
  mValues.foldl (fun acc p => acc.mul (if x<p then bWeight p else ⟨1,1⟩))
    ⟨2^60,2^60-1⟩

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

private def AW (p : Nat) : ℚ := 1 + 1 / (p : ℚ)
private def BW (p : Nat) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private theorem aw_ge (p : Nat) : 1 ≤ AW p := by
  unfold AW
  exact le_add_of_nonneg_right (by positivity)
private theorem aw_pos (p : Nat) : 0 < AW p := by
  have := aw_ge p
  linarith
private theorem bw_ge {p : Nat} (hp : 2 ≤ p) : 1 ≤ BW p :=
  (aw_ge p).trans (one_add_le_B hp)
private theorem bw_pos {p : Nat} (hp : 2 ≤ p) : 0 < BW p := by
  have := bw_ge hp
  linarith

private theorem val_mul (a b : Frac) : (a.mul b).val = a.val * b.val := by
  simp only [Frac.mul, Frac.val, Nat.cast_mul, div_mul_div_comm]

private theorem val_b {p : Nat} (hp : 2 ≤ p) : (bWeight p).val = BW p := by
  simp [bWeight, Frac.val, BW, Nat.cast_sub (by omega : 1 ≤ p)]

private theorem fold_val (l : List Nat) (f : Nat → Frac) (a : Frac) :
    (l.foldl (fun acc p => acc.mul (f p)) a).val =
      a.val * (l.map (fun p => (f p).val)).prod := by
  induction l generalizing a with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons, ih, val_mul, List.map_cons, List.prod_cons, mul_assoc]

private def MB (x p : Nat) : ℚ := if x < p then BW p else 1
private theorem mb_ge (x : Nat) {p : Nat} (hp : 2 ≤ p) : 1 ≤ MB x p := by
  unfold MB
  split <;> first | exact bw_ge hp | exact le_rfl
private theorem mt_val (x : Nat) :
    (mt x).val = (∏ p ∈ mValues.toFinset, MB x p) *
      ((2^60 : ℚ)/(2^60-1)) := by
  unfold mt
  rw [fold_val,List.prod_toFinset _ mValues_nodup]
  have hm : mValues.map (fun p => (if x<p then bWeight p else ⟨1,1⟩ : Frac).val) =
      mValues.map (MB x) := by
    apply List.map_congr_left
    intro p hp
    by_cases hxp : x<p
    · simp only [MB,if_pos hxp]
      exact val_b (mValues_ge p hp)
    · simp [MB,hxp,Frac.val]
  rw [hm]
  change ((2^60 : Nat) : ℚ) / (((2^60 : Nat)-1 : Nat) : ℚ) *
    (mValues.map (MB x)).prod = _
  norm_num
  ring
theorem mersenne_large (x : Nat) (R : Finset Nat)
    (hp : ∀ p ∈ R, p.Prime)
    (hm : ∀ p ∈ R, ∃ k : Nat, p+1=2^k)
    (hx : ∀ p ∈ R, x<p) :
    ∏ p ∈ R, BW p ≤ (mt x).val := by
  classical
  let S := R.filter (fun p => p<2^62-1)
  let Q := R.filter (fun p => ¬p<2^62-1)
  have hS : S ⊆ R := Finset.filter_subset _ _
  have hQ : Q ⊆ R := Finset.filter_subset _ _
  have hsub : S ⊆ mValues.toFinset := by
    intro p hps
    obtain ⟨k,hk⟩ := hm p (hS hps)
    exact List.mem_toFinset.mpr (mSmall (hp p (hS hps)) hk (Finset.mem_filter.mp hps).2)
  have hB : (∏ p ∈ S, BW p) = ∏ p ∈ S, MB x p :=
    Finset.prod_congr rfl (fun p hps => (if_pos (hx p (hS hps))).symm)
  have hsmall : (∏ p ∈ S, BW p) ≤ ∏ p ∈ mValues.toFinset, MB x p := by
    rw [hB]
    apply Finset.prod_le_prod_of_subset_of_one_le hsub
    · intro p hps
      exact le_trans (by norm_num) (mb_ge x (hp p (hS hps)).two_le)
    · intro p hpm _
      exact mb_ge x (mValues_ge p (List.mem_toFinset.mp hpm))
  have htail : (∏ p ∈ Q, BW p) ≤ (2^60 : ℚ)/(2^60-1) := by
    have ht := tail_bound Q.card Q (2^62-1) rfl (by norm_num)
      (fun p hpq => by have hh := (Finset.mem_filter.mp hpq).2; omega)
      (fun p hpq p' hpq' hlt => by
        obtain ⟨k,hk⟩ := hm p (hQ hpq)
        obtain ⟨k',hk'⟩ := hm p' (hQ hpq')
        have hkk : k<k' := by
          by_contra! hn
          have hh : 2^k' ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hn
          omega
        have hh : 2^(k+1) ≤ 2^k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at hh
        omega)
    convert ht using 1 <;> norm_num [BW]
  have hsplit : (∏ p ∈ R, BW p) = (∏ p ∈ S, BW p) * ∏ p ∈ Q, BW p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => p<2^62-1) BW).symm
  rw [hsplit,mt_val]
  exact mul_le_mul hsmall htail
    (Finset.prod_nonneg (fun p hpq => (bw_pos (hp p (hQ hpq)).two_le).le))
    (Finset.prod_nonneg (fun p hpm => (le_trans (by norm_num) (mb_ge x (mValues_ge p (List.mem_toFinset.mp hpm))))))

end Core243Large

/-
# Transporting the exponent-eleven balance through the two finite searches

The initial cancellations are those of the R3 census. The remaining positive
three-adic valuations determine its initial partition. Erasing a chosen prime
updates that same partition and the exact integer balance.
-/
namespace OMA.ElevenPartitionStart
open Finset

def balance (a : ℕ) (T : Finset ℕ) : Prop :=
  (2^a+1)*2^21*(∏ p ∈ T, (p+1)) = 2^(a+1)*(3^5*257*19)*(∏ p ∈ T, p)

theorem present_root {a : ℕ} {T : Finset ℕ} (bal : balance a T)
    (cost : ∑ p ∈ T, (p+1).factorization 3 = 5) (h : 37 ∈ T) :
    let S := T.erase 37
    (2^a+1)*2^22*(∏ p ∈ S, (p+1)) = 2^(a+1)*2310687*(∏ p ∈ S, p) ∧
    ∑ p ∈ S, (p+1).factorization 3 = 5 := by
  classical
  dsimp only
  unfold balance at bal
  rw [← mul_prod_erase T (fun p : ℕ => p+1) h, ← mul_prod_erase T (fun p : ℕ => p) h] at bal
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 19)
    calc
      19 * ((2^a+1)*2^22*(∏ p ∈ T.erase 37, (p+1))) =
          (2^a+1)*2^21*((37+1)*(∏ p ∈ T.erase 37, (p+1))) := by ring
      _ = 2^(a+1)*(3^5*257*19)*(37*(∏ p ∈ T.erase 37, p)) := bal
      _ = 19*(2^(a+1)*2310687*(∏ p ∈ T.erase 37, p)) := by ring
  · rw [← add_sum_erase T (fun p : ℕ => (p+1).factorization 3) h] at cost
    simpa only [show (37+1 : ℕ).factorization 3 = 0 by decide +kernel, zero_add] using cost

end OMA.ElevenPartitionStart

namespace OMA.ElevenPartitionBridge
open Finset

abbrev cost (p : ℕ) := (p+1).factorization 3

def count (S : Finset ℕ) (j : ℕ) := (S.filter (fun p => cost p = j)).card

structure Pattern where
  ones : ℕ
  twos : ℕ
  threes : ℕ
  fours : ℕ
  fives : ℕ
deriving DecidableEq

def partition (S : Finset ℕ) : Pattern :=
  ⟨count S 1,count S 2,count S 3,count S 4,count S 5⟩

def value (p : Pattern) := p.ones + 2*p.twos + 3*p.threes + 4*p.fours + 5*p.fives

/-  The entries count parts of size one through five, in that order. -/
def presentPatterns : List Pattern :=
  [⟨0,0,0,0,1⟩, ⟨1,0,0,1,0⟩, ⟨0,1,1,0,0⟩, ⟨2,0,1,0,0⟩,
   ⟨1,2,0,0,0⟩, ⟨3,1,0,0,0⟩, ⟨5,0,0,0,0⟩]

theorem count_insert {p : ℕ} {S : Finset ℕ} (hp : p ∉ S) (j : ℕ) :
    count (insert p S) j = count S j + if cost p = j then 1 else 0 := by
  classical
  by_cases e : cost p = j <;> simp [count,filter_insert,e,hp]

theorem partition_value (S : Finset ℕ) (small : ∀ p ∈ S, cost p ≤ 5) :
    value (partition S) = ∑ p ∈ S,cost p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [value,partition,count]
  | @insert p S hp ih =>
    have ih' := ih (fun q hq => small q (mem_insert_of_mem hq))
    have ple := small p (mem_insert_self _ _)
    have cases : cost p = 0 ∨ cost p = 1 ∨ cost p = 2 ∨ cost p = 3 ∨ cost p = 4 ∨ cost p = 5 := by omega
    simp only [value,partition] at ih' ⊢
    rw [sum_insert hp, ← ih']
    simp only [count_insert hp]
    rcases cases with h|h|h|h|h|h <;> simp [h] <;> omega

private theorem five {p : Pattern} (hv : value p = 5) : p ∈ presentPatterns := by
  rcases p with ⟨u,v,w,x,y⟩
  change u+2*v+3*w+4*x+5*y = 5 at hv
  simp only [presentPatterns,List.mem_cons,List.not_mem_nil,or_false,Pattern.mk.injEq]
  by_cases hy : 0 < y
  · left; omega
  by_cases hx : 0 < x
  · right; left; omega
  by_cases hw : 0 < w
  · by_cases h : 0 < v
    · right; right; left; omega
    · right; right; right; left; omega
  by_cases hv2 : v = 2
  · right; right; right; right; left; omega
  by_cases hv1 : v = 1
  · right; right; right; right; right; left; omega
  · right; right; right; right; right; right; omega

theorem bounded_cost {S : Finset ℕ} (h : ∑ p∈S,cost p ≤ 5) :
    ∀ p ∈ S, cost p ≤ 5 := by
  intro p hp
  exact (Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hp).trans h

/-  Every actual normalized solution starts in one of the seven 37-present jobs. -/
theorem present {a : ℕ} {T : Finset ℕ} (bal : ElevenPartitionStart.balance a T)
    (budget : ∑ p ∈ T,cost p = 5) (h : 37 ∈ T) :
    let S := T.erase 37
    (2^a+1)*2^22*(∏ p∈S,(p+1)) = 2^(a+1)*2310687*(∏ p∈S,p) ∧
    partition S ∈ presentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.present_root bal budget h
  exact ⟨eq,five ((partition_value _ (bounded_cost sum.le)).trans sum)⟩

/-  Every actual normalized solution in the 37-absent case starts in one of the five jobs. -/
/-  An actual positive cost is always admitted by its partition slot. -/
theorem count_pos {S : Finset ℕ} {p : ℕ} (hp : p∈S) : 0 < count S (cost p) := by
  exact Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩

/-  Erasing one prime updates every slot exactly, including repeated costs. -/
theorem erase_count {S : Finset ℕ} {p : ℕ} (hp : p∈S) (j : ℕ) :
    count (S.erase p) j = count S j - if cost p=j then 1 else 0 := by
  have he := count_insert (Finset.notMem_erase p S) j
  rw [Finset.insert_erase hp] at he
  omega

/-  This is the exact integer update in the C++ visit loop, conditional on
the independently verified successor shape and positive odd divisor. -/
theorem erase_balance {S : Finset ℕ} {p a z k D d : ℕ} (hp : p∈S)
    (shape : p+1 = 2^k*d) (dpos : 0<d) (div : d∣D)
    (bal : (2^a+1)*2^z*(∏ q∈S,(q+1)) = 2^(a+1)*D*(∏ q∈S,q)) :
    (2^a+1)*2^(z+k)*(∏ q∈S.erase p,(q+1)) =
      2^(a+1)*((D/d)*p)*(∏ q∈S.erase p,q) := by
  rw [← mul_prod_erase S (fun q : ℕ => q+1) hp, ← mul_prod_erase S (fun q : ℕ => q) hp] at bal
  have D_eq := Nat.div_mul_cancel div
  apply Nat.eq_of_mul_eq_mul_left dpos
  calc
    d*((2^a+1)*2^(z+k)*(∏ q∈S.erase p,(q+1))) =
      (2^a+1)*2^z*((p+1)*(∏ q∈S.erase p,(q+1))) := by rw [shape,pow_add]; ring
    _ = 2^(a+1)*D*(p*(∏ q∈S.erase p,q)) := bal
    _ = 2^(a+1)*((D/d)*d)*(p*(∏ q∈S.erase p,q)) := by rw [D_eq]
    _ = d*(2^(a+1)*((D/d)*p)*(∏ q∈S.erase p,q)) := by ring


end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

/-  The simple factors consumed by this successor. -/
def used (p : ℕ) := ((p+1).primeFactors.erase 2).erase 3

theorem used_iff {p c : ℕ} : c ∈ used p ↔ c.Prime ∧ c ≠ 2 ∧ c ≠ 3 ∧ c ∣ p+1 := by
  simp only [used,mem_erase,Nat.mem_primeFactors]
  have : p+1 ≠ 0 := by omega
  tauto

/-  The search can preload 37, or 19,23,31, before starting at 4. No order
assumption between already open primes and future primes is required. -/
theorem least_consumes_open {O S : Finset ℕ} {p : ℕ} (hp : p∈S)
    (least : ∀ q∈S,p≤q) (pr : p.Prime) (p5 : 5≤p)
    (children : ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∈O∪S) :
    used p ⊆ O := by
  intro c hc
  obtain ⟨prime,c2,c3,div⟩ := used_iff.mp hc
  rcases mem_union.mp (children p hp c prime c2 c3 div) with old|future
  · exact old
  · have small := two_mul_le prime c2 pr (by omega) div
    have := least c future
    omega

/-  Squarefreeness of the odd factors other than 3 gives the exact
candidate shape, including the case with no simple factors. -/
theorem candidate_shape {p : ℕ}
    (square : ∀ c, c.Prime → c≠2 → c≠3 → ¬ c*c ∣ p+1) :
    p+1 = 2^(p+1).factorization 2 * 3^(cost p) * ∏ c∈used p,c := by
  classical
  let f := fun c : ℕ => c^(p+1).factorization c
  have all : (p+1).primeFactors ⊆ insert 2 (insert 3 (used p)) := by
    intro c hc
    by_cases e : c=2
    · simp [e]
    by_cases t : c=3
    · simp [t]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨t,mem_erase.mpr ⟨e,hc⟩⟩))
  have same : ∏ c∈(p+1).primeFactors,f c = ∏ c∈insert 2 (insert 3 (used p)),f c := by
    apply Finset.prod_subset all
    intro c _ hn
    have zero : (p+1).factorization c=0 := Finsupp.notMem_support_iff.mp hn
    simp [f,zero]
  have first : 2 ∉ insert 3 (used p) := by simp [used]
  have second : 3 ∉ used p := by simp [used]
  have unweighted : ∏ c∈used p,f c = ∏ c∈used p,c := by
    apply prod_congr rfl
    intro c hc
    obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
    have positive := pr.factorization_pos_of_dvd (by omega : p+1≠0) dv
    have less : (p+1).factorization c < 2 := by
      by_contra! h
      have dbl := (pr.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mpr h
      exact square c pr c2 c3 (by simpa only [pow_two] using dbl)
    simp [f,show (p+1).factorization c=1 by omega]
  calc
    p+1 = ∏ c∈(p+1).primeFactors,f c := Nat.prod_primeFactors_pow_factorization (by omega)
    _ = ∏ c∈insert 2 (insert 3 (used p)),f c := same
    _ = _ := by rw [prod_insert first,prod_insert second,unweighted]; simp [f,cost,mul_assoc]

/-  Erasing a chosen supplier removes each simple factor it consumed from
the open set. Unique supply prevents any remaining successor from using it. -/
end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

def denominator (b : ℕ) (O : Finset ℕ) := 257*3^b*(∏ c∈O,c)
def oddPart (p : ℕ) := 3^(cost p)*(∏ c∈used p,c)

theorem oddPart_pos (p : ℕ) : 0 < oddPart p :=
  Nat.mul_pos (by positivity) (Finset.prod_pos fun c hc => (used_iff.mp hc).1.pos)

/-  The exact division in the implementation is justified by the product
of the current open primes and the remaining three-adic budget. -/
theorem denominator_step {O : Finset ℕ} {p b : ℕ} (sub : used p ⊆ O)
    (fresh : p ∉ O) (budget : cost p ≤ b) :
    oddPart p ∣ denominator b O ∧
    (denominator b O / oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) := by
  have hp : 3^b = 3^(b-cost p)*3^(cost p) := by rw [←pow_add,Nat.sub_add_cancel budget]
  have hs : (∏ c∈O \ used p,c)*(∏ c∈used p,c) = ∏ c∈O,c := Finset.prod_sdiff sub
  have eq : denominator b O = denominator (b-cost p) (O \ used p)*oddPart p := by
    unfold denominator oddPart
    rw [←hs,hp]
    ring
  refine ⟨⟨_,eq.trans (Nat.mul_comm _ _)⟩,?_⟩
  rw [eq,Nat.mul_div_cancel _ (oddPart_pos p)]
  have fn : p∉O \ used p := fun h => fresh (mem_sdiff.mp h).1
  simp only [denominator,prod_insert fn]
  ring

def recipients (x : Pattern) := x.ones+x.twos+x.threes+x.fours+x.fives

/-  This identifies the number of paths charged by the C++ horizon to the
number of positive three-adic recipients in the actual remaining set. -/
theorem recipient_count (S : Finset ℕ) (small : ∀ p∈S,cost p ≤ 5) :
    recipients (partition S) = (S.filter (fun p => 3∣p+1)).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [recipients,partition,count]
  | @insert p S hp ih =>
    have ih' := ih (fun q hq => small q (mem_insert_of_mem hq))
    have ple := small p (mem_insert_self _ _)
    have cases : cost p = 0 ∨ cost p = 1 ∨ cost p = 2 ∨ cost p = 3 ∨ cost p = 4 ∨ cost p = 5 := by omega
    have hd : 3∣p+1 ↔ 0<cost p := ⟨Nat.prime_three.factorization_pos_of_dvd (by omega),
      fun v => Nat.dvd_of_factorization_pos v.ne'⟩
    simp only [recipients,partition] at ih' ⊢
    simp only [count_insert hp,filter_insert]
    by_cases v : 3∣p+1
    · have pos := hd.mp v
      simp [v,hp,←ih']
      rcases cases with h|h|h|h|h|h <;> simp [h] at * <;> omega
    · have zero : cost p=0 := by have hn := mt hd.mpr v; omega
      simp [v,zero,ih']

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

/-  Every state records the unexpanded actual prime set. The integer equation,
rather than the output of an external program, constrains each transition. -/
structure State (a z b : ℕ) (O S : Finset ℕ) : Prop where
  old : ∀ r∈O,r.Prime ∧ 5≤r
  future : ∀ r∈S,r.Prime ∧ 5≤r
  disjoint : Disjoint O S
  no257 : ∀ r∈S,¬257∣r+1
  total : ∑ r∈S,cost r = b
  balance : (2^a+1)*2^z*(∏ r∈S,(r+1)) = 2^(a+1)*denominator b O*(∏ r∈S,r)

private theorem ordinary_budget {a z b c : ℕ} {O S : Finset ℕ}
    (state : State a z b O S) (pr : c.Prime) (c2 : c≠2) (c3 : c≠3) (c257 : c≠257) :
    ∑ r∈S,(r+1).factorization c ≤ if c∈O∪S then 1 else 0 := by
  let P := O∪S
  have primes (r : ℕ) (hr : r∈P) : r.Prime := by
    rcases mem_union.mp hr with ho|hs
    · exact (state.old r ho).1
    · exact (state.future r hs).1
  have prodpos : (∏ r∈P,r) ≠ 0 := (Finset.prod_pos (fun r hr => (primes r hr).pos)).ne'
  have incpos : (∏ r∈S,(r+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by omega)
  have countP : (∏ r∈P,r).factorization c = if c∈P then 1 else 0 := by
    rw [Nat.factorization_prod_apply (fun r hr => (primes r hr).ne_zero)]
    calc
      _ = ∑ r∈P, if r=c then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro r hr
        simp [(primes r hr).factorization,Finsupp.single_apply,eq_comm]
      _ = _ := by simp
  have nodiv : ¬c ∣ 2^(a+1)*257*3^b := by
    intro dv
    rcases pr.dvd_mul.mp dv with v|v
    · rcases pr.dvd_mul.mp v with t|t
      · exact c2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow t))
      · exact c257 ((Nat.prime_dvd_prime_iff_eq pr (by norm_num : Nat.Prime 257)).mp t)
    · exact c3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow v))
  have eq : (2^a+1)*2^z*(∏ r∈S,(r+1)) = (2^(a+1)*257*3^b)*(∏ r∈P,r) := by
    rw [state.balance,show (∏r∈P,r)=(∏r∈O,r)*(∏r∈S,r) from prod_union state.disjoint]
    unfold denominator
    ring
  have valuations := congrArg (fun x : ℕ => x.factorization c) eq
  rw [Nat.factorization_mul (by positivity : (2^a+1)*2^z≠0) incpos,
    Nat.factorization_mul (by positivity : 2^(a+1)*257*3^b≠0) prodpos,
    Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nodiv,
    zero_add,countP,Nat.factorization_prod_apply (fun _ _ => by omega)] at valuations
  change _ ≤ if c∈P then 1 else 0
  omega

/-  The right side of the exact state equation contains every open or future
ordinary prime just once. This rules out both repeated use and squares. -/
theorem graph {a z b : ℕ} {O S : Finset ℕ} (state : State a z b O S) :
    (∀ p∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣p+1 → c∈O∪S) ∧
    (∀ p∈S, ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣p+1 → c∣q+1 → p=q) ∧
    (∀ p∈S, ∀ c, c.Prime → c≠2 → c≠3 → ¬ c*c∣p+1) := by
  have one {c p : ℕ} (hp : p∈S) (pr : c.Prime) (c2 : c≠2) (c3 : c≠3) (dv : c∣p+1) :=
    ordinary_budget state pr c2 c3 (fun he => state.no257 p hp (he ▸ dv))
  have bound {c p : ℕ} (hp : p∈S) : (p+1).factorization c ≤ ∑ r∈S,(r+1).factorization c :=
    Finset.single_le_sum (f := fun r => (r+1).factorization c) (fun _ _ => Nat.zero_le _) hp
  refine ⟨?_,?_,?_⟩
  · intro p hp c pr c2 c3 dv
    by_contra hn
    have l := one hp pr c2 c3 dv
    have h := bound (c:=c) hp
    have pos := pr.factorization_pos_of_dvd (by omega : p+1≠0) dv
    rw [if_neg hn] at l
    omega
  · intro p hp q hq c pr c2 c3 vp vq
    by_contra hn
    have l := one hp pr c2 c3 vp
    have ppos := pr.factorization_pos_of_dvd (by omega : p+1≠0) vp
    have qpos := pr.factorization_pos_of_dvd (by omega : q+1≠0) vq
    have erased := Finset.single_le_sum (f := fun r => (r+1).factorization c)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨Ne.symm hn,hq⟩ : q ∈ S.erase p)
    rw [← add_sum_erase S (fun r => (r+1).factorization c) hp] at l
    split at l <;> omega
  · intro p hp c pr c2 c3 sq
    have l := one hp pr c2 c3 ((dvd_mul_right c c).trans sq)
    have h := bound (c:=c) hp
    have high := (pr.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mp
      (show c^2 ∣ p+1 by simpa only [pow_two] using sq)
    split at l <;> omega

theorem advance {a z b p : ℕ} {O S : Finset ℕ} (state : State a z b O S)
    (hp : p∈S) (least : ∀ q∈S,p≤q) :
    0<(p+1).factorization 2 ∧
    used p ⊆ O ∧
    p+1 = 2^(p+1).factorization 2 * oddPart p ∧
    oddPart p ∣ denominator b O ∧
    (denominator b O / oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) ∧
    State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) := by
  obtain ⟨closure,_,sq⟩ := graph state
  obtain ⟨pr,p5⟩ := state.future p hp
  have odd := (pr.eq_two_or_odd).resolve_left (by omega)
  have even : 2∣p+1 := by omega
  have two := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
  have sub := least_consumes_open hp least pr p5 closure
  have shape : p+1 = 2^(p+1).factorization 2 * oddPart p := by
    simpa only [oddPart,mul_assoc] using candidate_shape (sq p hp)
  have cb := (Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hp).trans state.total.le
  obtain ⟨div,dstep⟩ := denominator_step sub (fun ho => Finset.disjoint_left.mp state.disjoint ho hp) cb
  have next := erase_balance hp shape (oddPart_pos p) div state.balance
  rw [dstep] at next
  refine ⟨two,sub,shape,div,dstep,?_,?_,?_,?_,?_,next⟩
  · intro q hq
    rcases mem_insert.mp hq with rfl|ho
    · exact state.future _ hp
    · exact state.old _ (mem_sdiff.mp ho).1
  · exact fun q hq => state.future q (mem_of_mem_erase hq)
  · apply Finset.disjoint_left.mpr
    intro q old future
    rcases mem_insert.mp old with rfl|ho
    · exact (mem_erase.mp future).1 rfl
    · exact Finset.disjoint_left.mp state.disjoint (mem_sdiff.mp ho).1 (mem_of_mem_erase future)
  · exact fun q hq => state.no257 q (mem_of_mem_erase hq)
  · have h := state.total
    rw [← add_sum_erase S cost hp] at h
    omega

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

/-  An empty actual remainder necessarily triggers the recorded exact-terminal
condition. The census requires the count of such terminal hits to be zero. -/
end OMA.ElevenPartitionBridge

namespace ElevenCensusState

def W (p : ℕ) : ℚ := ((p:ℚ)+1)/p
theorem lower_prime (N D p : ℕ) (upper : N*(p+1)<2*D*p) :
    N/(2*D-N)<p := by
  have same : N<2*D := by
    by_contra! rev
    have := Nat.mul_le_mul_right p rev
    nlinarith
  apply (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt same)).mpr
  rw [Nat.mul_sub]
  have bound : p*N+N<p*(2*D) := by nlinarith only [upper]
  omega
theorem from_integer_balance (H V N D : ℕ) (T : Finset ℕ) (le : H≤V) (hd : 0<D)
    (positive : ∀ p∈T, 0<p)
    (balance : (V+1)*N*(∏ p∈T, (p+1)) = 2*V*D*(∏ p∈T, p)) :
    2*(D:ℚ)*(H:ℚ)/((H:ℚ)+1) ≤ (N:ℚ)*∏ p∈T, W p ∧
    (N:ℚ)*∏ p∈T, W p < 2*D := by
  let A : ℚ := ∏p∈T, ((p:ℚ)+1)
  let B : ℚ := ∏p∈T, (p:ℚ)
  have hB : 0<B := Finset.prod_pos (fun p hp => by exact_mod_cast positive p hp)
  have bal : ((V:ℚ)+1)*N*A = 2*V*D*B := by
    have cast := congrArg (Nat.cast : ℕ → ℚ) balance
    push_cast at cast
    exact cast
  have exact : (N:ℚ)*∏p∈T, W p = 2*(V:ℚ)*D/((V:ℚ)+1) := by
    change (N:ℚ)*∏p∈T, (((p:ℚ)+1)/(p:ℚ)) = _
    rw [Finset.prod_div_distrib]
    change (N:ℚ)*(A/B) = _
    apply (eq_div_iff (by positivity : (V:ℚ)+1≠0)).mpr
    apply (mul_left_inj' (ne_of_gt hB)).mp
    field_simp [ne_of_gt hB]
    linarith only [bal,show (N:ℚ)*A*((V:ℚ)+1) = ((V:ℚ)+1)*N*A by ring]
  rw [exact]
  have hD : (0:ℚ)<D := by exact_mod_cast hd
  have hle : (H:ℚ)≤V := by exact_mod_cast le
  constructor
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hle hD.le]
  · apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
end ElevenCensusState

/- Candidate-specific path inequality for the exponent-eleven census. The underlying
finite path argument is adapted from MatriX- (PR #42675), using @studer's path_bound.
The open set need not be a prefix of the complete ordered support. -/
namespace ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
def AW (p : Nat) : ℚ := 1 + 1 / (p : ℚ)
def BW (p : Nat) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private theorem aw_ge (p : Nat) : 1 ≤ AW p := by
  unfold AW
  exact le_add_of_nonneg_right (by positivity)
private theorem aw_pos (p : Nat) : 0 < AW p := by
  have := aw_ge p
  linarith
private theorem bw_ge {p : Nat} (hp : 2 ≤ p) : 1 ≤ BW p :=
  (aw_ge p).trans (one_add_le_B hp)
private theorem bw_pos {p : Nat} (hp : 2 ≤ p) : 0 < BW p := by
  have := bw_ge hp
  linarith
private theorem child_lt {p c : Nat} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ p+1) : c < p := by
  have hh := two_mul_le hc hc2 hp hp2 hd
  have hc' := hc.two_le
  omega

/-  Once every possible supplier of an open prime r has been proved at least L r,
its remaining path costs at most BW (L r). All other paths start at Mersenne
primes or primes with successor supported on two and three. -/
theorem weight_by_roots (O T : Finset ℕ) (L : ℕ → ℕ) (smooth mers : ℚ)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p)
    (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 →
        c ∣ p+1 → c ∣ p'+1 → p = p')
    (hL : ∀ r ∈ O, 2 ≤ L r)
    (hsupplier : ∀ r ∈ O, ∀ p ∈ T, r ∣ p+1 → L r ≤ p)
    (hsmooth : ∀ R ⊆ T, (∀ p ∈ R, 3 ∣ p+1 ∧ ∃ k j : ℕ, p+1 = 2^k*3^j) →
        ∏ p ∈ R, BW p ≤ smooth)
    (hmers : ∀ R ⊆ T, (∀ p ∈ R, ∃ k : ℕ, p+1 = 2^k) →
        ∏ p ∈ R, BW p ≤ mers) :
    (∏ p ∈ T, AW p) ≤ (∏ r ∈ O, BW (L r)) * (smooth * mers) := by
  classical
  have hnot : ∀ p ∈ T, p ∉ O := fun p hp ho => Finset.disjoint_left.mp hdis ho hp
  obtain ⟨g,hg⟩ := exists_child ({3} : Finset Nat)
  let f : Nat → Nat := fun p => if p ∈ O then 1 else g p
  let β : Nat → ℚ := fun p => if p ∈ O then AW p * BW (L p) else BW p
  have hmem : ∀ p ∈ O ∪ T, 5 ≤ p := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (hO p hp).2
    · exact (hT p hp).2
  have hone : 1 ∉ O ∪ T := fun hh => by have := hmem 1 hh; omega
  have hf : ∀ p ∈ T, f p = g p := fun p hp => if_neg (hnot p hp)
  have hchild : ∀ p ∈ T, g p ≠ 1 → g p ∈ O ∪ T := by
    intro p hp hne
    obtain ⟨hpr,h2,h3⟩ := (hg p).2.2.1 hne
    exact hchildren p hp _ hpr h2 (by simpa using h3) (hg p).1
  have hβ : ∀ p ∈ O ∪ T, AW p ≤ β p := by
    intro p hp
    by_cases ho : p ∈ O
    · change AW p ≤ if p ∈ O then AW p * BW (L p) else BW p
      rw [if_pos ho]
      have hb := bw_ge (hL p ho)
      nlinarith [mul_nonneg (aw_pos p).le (sub_nonneg.mpr hb)]
    · simpa [β,ho,AW,BW] using (one_add_le_B (p := p) (by have := hmem p hp; omega))
  have hpath := path_bound f β (O ∪ T).card (O ∪ T) rfl
    (fun p hp => by have := hmem p hp; omega)
    (fun p hp hfp => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have hne : g p ≠ 1 := fun he => hone (by simpa [f,ho,he] using hfp)
      obtain ⟨hc,hc2,_⟩ := (hg p).2.2.1 hne
      rw [hf p ht]
      exact child_lt (hT p ht).1 (by have := hmem p hp; omega) hc hc2 (hg p).1)
    (fun p hp p' hp' hfp he => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ho' : p' ∉ O := by
        intro ho'
        have hfp' : f p' ∈ O ∪ T := he ▸ hfp
        exact hone (by simpa [f,ho'] using hfp')
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have ht' := (Finset.mem_union.mp hp').resolve_left ho'
      have hne : g p ≠ 1 := fun hh => hone (by simpa [f,ho,hh] using hfp)
      obtain ⟨hc,hc2,hc3⟩ := (hg p).2.2.1 hne
      have he' : g p = g p' := by simpa [f,ho,ho'] using he
      exact hunique p ht p' ht' _ hc hc2 (by simpa using hc3) (hg p).1 (by rw [he']; exact (hg p').1))
    (fun p hp => hβ p hp)
    (fun p hp hfp => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have hne : g p ≠ 1 := fun hh => hone (by simpa [f,ho,hh] using hfp)
      obtain ⟨hc,hc2,_⟩ := (hg p).2.2.1 hne
      have hd := two_mul_le hc hc2 (hT p ht).1 (by have := hmem p hp; omega) (hg p).1
      rw [hf p ht]
      change AW (g p) * β p ≤ β (g p)
      rw [show β p = BW p from if_neg ho]
      by_cases hco : g p ∈ O
      · rw [show β (g p) = AW (g p) * BW (L (g p)) from if_pos hco]
        have hmax : L (g p) ≤ p := hsupplier _ hco _ ht (hg p).1
        exact mul_le_mul_of_nonneg_left (B_anti (hL _ hco) hmax) (aw_pos _).le
      · rw [show β (g p) = BW (g p) from if_neg hco]
        exact B_step hc.two_le hd)
  let R := T.filter (fun p => g p = 1)
  have hroot : (O ∪ T).filter (fun p => f p ∉ O ∪ T) = O ∪ R := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp,hn⟩ := Finset.mem_filter.mp hp
      apply Finset.mem_union.mpr
      rcases Finset.mem_union.mp hp with ho | ht
      · exact Or.inl ho
      · right
        apply Finset.mem_filter.mpr
        refine ⟨ht,?_⟩
        by_contra he
        exact hn (by rw [hf p ht]; exact hchild p ht he)
    · intro hp
      apply Finset.mem_filter.mpr
      rcases Finset.mem_union.mp hp with ho | hr
      · exact ⟨Finset.mem_union.mpr (Or.inl ho),by simpa [f,ho] using hone⟩
      · obtain ⟨ht,hg1⟩ := Finset.mem_filter.mp hr
        exact ⟨Finset.mem_union.mpr (Or.inr ht),by rw [hf p ht,hg1]; exact hone⟩
  have hR : R ⊆ T := Finset.filter_subset _ _
  have hdisR : Disjoint O R := Finset.disjoint_left.mpr (fun p hp hr =>
    Finset.disjoint_left.mp hdis hp (hR hr))
  have hBO : (∏ p ∈ O, β p) =
      (∏ p ∈ O, AW p) * ∏ p ∈ O, BW (L p) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p hp => if_pos hp)
  have hBR : (∏ p ∈ R, β p) = ∏ p ∈ R, BW p := by
    exact Finset.prod_congr rfl (fun p hp => if_neg (hnot p (hR hp)))
  change (∏ p ∈ O ∪ T, AW p) ≤ ∏ p ∈ (O ∪ T).filter (fun p => f p ∉ O ∪ T), β p at hpath
  rw [hroot, Finset.prod_union hdis, Finset.prod_union hdisR, hBO,hBR] at hpath
  have hOpos : 0 < ∏ p ∈ O, AW p := Finset.prod_pos (fun p _ => aw_pos p)
  have hTbound : (∏ p ∈ T, AW p) ≤
      (∏ p ∈ O, BW (L p)) * ∏ p ∈ R, BW p := by
    apply le_of_mul_le_mul_left _ hOpos
    rwa [← mul_assoc]
  let R3 := R.filter (fun p => 3 ∣ p+1)
  let RM := R.filter (fun p => ¬ 3 ∣ p+1)
  have hR3 : R3 ⊆ T := (Finset.filter_subset _ _).trans hR
  have hRM : RM ⊆ T := (Finset.filter_subset _ _).trans hR

  have hb3 : (∏ p ∈ R3, BW p) ≤ smooth := by
    apply hsmooth R3 hR3
    intro p hp
    have hr := (Finset.mem_filter.mp hp).1
    have hg1 := (Finset.mem_filter.mp hr).2
    refine ⟨(Finset.mem_filter.mp hp).2, two_pow_mul_pow_of_odd_primes_eq (by omega) ?_⟩
    intro c hc hc2 hd
    simpa using (hg p).2.1 hg1 c hc hc2 hd
  have hbM : (∏ p ∈ RM, BW p) ≤ mers := by
    apply hmers RM hRM
    intro p hp
    have hr := (Finset.mem_filter.mp hp).1
    have hg1 := (Finset.mem_filter.mp hr).2
    have h3 := (Finset.mem_filter.mp hp).2
    apply two_pow_of_no_odd_prime
    intro c hc hc2 hd
    have hc3 : c = 3 := by simpa using (hg p).2.1 hg1 c hc hc2 hd
    exact h3 (hc3 ▸ hd)
  have hsplit : (∏ p ∈ R, BW p) =
      (∏ p ∈ R3, BW p) * ∏ p ∈ RM, BW p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => 3 ∣ p+1) BW).symm
  have hRMnonneg : 0 ≤ ∏ p ∈ RM, BW p :=
    Finset.prod_nonneg (fun p hp => (bw_pos (by have := (hT p (hRM hp)).2; omega)).le)
  have hsmoothnonneg : 0 ≤ smooth := by
    apply le_trans _ hb3
    exact Finset.prod_nonneg (fun p hp => (bw_pos (by have := (hT p (hR3 hp)).2; omega)).le)
  have hRcap : (∏ p ∈ R, BW p) ≤ smooth * mers := by
    rw [hsplit]
    exact mul_le_mul hb3 hbM hRMnonneg hsmoothnonneg
  exact hTbound.trans (mul_le_mul_of_nonneg_left hRcap
    (Finset.prod_nonneg (fun p hp => (bw_pos (hL p hp)).le)))

/-  Bound the contribution of at most this many distinct roots in one valuation class,
using its smallest eligible candidate values and a common bound for the rest. -/
def rootCap (floor : ℕ) : ℕ → List ℕ → ℚ
  | 0, _ => 1
  | b+1, [] => BW floor ^ (b+1)
  | b+1, y::ys => BW y * rootCap floor b ys

end ElevenForest

namespace ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem geometric_far_weight (O T : Finset ℕ) (C b : ℕ) (c4 : 4≤C)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p) (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∣ p'+1 → p=p')
    (hcost : (T.filter (fun p => 3 ∣ p+1)).card ≤ b) (far : ∀ p ∈ T, C<p) :
    (∏ p ∈ T, AW p) ≤ (((C:ℚ)+2)/(C:ℚ))^(O.card+b) * (((C:ℚ)+1)/((C:ℚ)-3)) := by
  classical
  let X := C+1
  let M := ((C:ℚ)+1)/((C:ℚ)-3)
  have x2 : 2≤X := by dsimp [X]; omega
  have graph := weight_by_roots O T (fun _ => X) ((BW X)^b) M hO hT hdis hchildren hunique
    (fun _ _ => x2) (fun _ _ p hp _ => by have := far p hp; dsimp [X]; omega) (by
      intro R hr smooth
      apply prod_le_pow_of_card (bw_ge x2)
      · intro p hp
        have hle : X≤p := by have := far p (hr hp); dsimp [X]; omega
        exact ⟨(bw_pos (x2.trans hle)).le,B_anti x2 hle⟩
      · refine (Finset.card_le_card ?_).trans hcost
        intro p hp
        exact Finset.mem_filter.mpr ⟨hr hp,(smooth p hp).1⟩) (by
      intro R hr mers
      apply tail_bound R.card R C rfl c4 (fun p hp => (far p (hr hp)).le)
      intro p hp q hq lt
      obtain ⟨k,hk⟩ := mers p hp
      obtain ⟨l,hl⟩ := mers q hq
      have kl : k<l := by
        by_contra! hn
        have := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hn
        omega
      have pw := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : k+1≤l)
      rw [pow_succ] at pw
      omega)
  have bval : BW X = ((C:ℚ)+2)/(C:ℚ) := by
    unfold BW X
    push_cast
    congr 1 <;> ring
  simpa only [Finset.prod_const, bval, ←mul_assoc, ←pow_add, M] using graph

end ElevenForest

/- The integer horizon in the exponent-eleven partition search. -/
namespace ElevenHorizon

def horizon (H D N h : ℕ) : ℕ :=
  let G := 2*H*D - (H+1)*N
  let A := (2*h+4)*(2*H*D)
  (A+G-1)/G+1

theorem horizon_mul (H D N h : ℕ) (hg : (H+1)*N < 2*H*D) :
    (2*h+4)*(2*H*D) < (horizon H D N h + 1)*(2*H*D - (H+1)*N) := by
  let G := 2*H*D - (H+1)*N
  let A := (2*h+4)*(2*H*D)
  have pos : 0<G := Nat.sub_pos_of_lt hg
  have hle : A ≤ A+G-1 := by omega
  have hdiv : A/G ≤ (A+G-1)/G := Nat.div_le_div_right hle
  have hlt : A < G*(A/G+1) := Nat.lt_mul_div_succ _ pos
  change A < ((A+G-1)/G+1+1)*G
  rw [Nat.mul_comm _ G]
  exact hlt.trans_le (Nat.mul_le_mul_left G (by omega))

theorem path_cap (X : ℚ) (h : ℕ) (hx : 4<X) :
    (X-(2*(h:ℚ)+4))*((X+1)/(X-1))^h ≤ X-4 := by
  have step (A : ℚ) (ha : 0≤A) : (X-A-2)*((X+1)/(X-1)) ≤ X-A := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by linarith : 0<X-1)).mpr
    nlinarith
  have hp : 0≤(X+1)/(X-1) := div_nonneg (by linarith) (by linarith)
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.cast_succ, pow_succ]
    calc
      _ = ((X-(2*(h:ℚ)+4)-2)*((X+1)/(X-1)))*((X+1)/(X-1))^h := by ring
      _ ≤ (X-(2*(h:ℚ)+4))*((X+1)/(X-1))^h :=
        mul_le_mul_of_nonneg_right (step _ (by positivity)) (pow_nonneg hp _)
      _ ≤ X-4 := ih

theorem no_solution_beyond (H D N h : ℕ) (hd : 0<D) (hH : 0<H) (hn : 0<N)
    (gap : (H+1)*N < 2*H*D) (W : ℚ)
    (hcap : let X : ℚ := horizon H D N h+1
        W ≤ ((X+1)/(X-1))^h * (X/(X-4))) :
    (N:ℚ)*W < 2*D*(H:ℚ)/((H:ℚ)+1) := by
  let X : ℚ := (horizon H D N h : ℚ)+1
  let A : ℚ := 2*(h:ℚ)+4
  let B : ℚ := 2*(H:ℚ)*(D:ℚ)
  let Y : ℚ := ((H:ℚ)+1)*(N:ℚ)
  have hx : 0<X := by dsimp [X]; positivity
  have hy : 0<Y := by dsimp [Y]; positivity
  have hb : 0<B := by dsimp [B]; positivity
  have hh := horizon_mul H D N h gap
  have cast : (2*(h:ℚ)+4)*(2*(H:ℚ)*D) < ((horizon H D N h:ℚ)+1)*((2*(H:ℚ)*D)-((H:ℚ)+1)*N) := by
    have hh' : (((2*h+4)*(2*H*D) : ℕ) : ℚ) <
      (((horizon H D N h+1)*(2*H*D-(H+1)*N) : ℕ) : ℚ) := by exact_mod_cast hh
    push_cast [Nat.cast_sub gap.le] at hh'
    exact hh'
  have gap' : A*B < X*(B-Y) := cast
  have xy : X*Y>0 := mul_pos hx hy
  have hab : A*B < X*B := by nlinarith only [gap',xy]
  have xa : A < X := (mul_lt_mul_iff_left₀ hb).mp hab
  have ax4 : 4≤A := by dsimp [A]; linarith [show (0:ℚ) ≤ (h:ℚ) by positivity]
  have x4 : 4<X := ax4.trans_lt xa
  have cp : (X-A)*((X+1)/(X-1))^h ≤ X-4 := path_cap X h x4
  have wpre : W ≤ ((X+1)/(X-1))^h * (X/(X-4)) := hcap
  have wp : (X-A)*W ≤ X := calc
    _ ≤ (X-A)*(((X+1)/(X-1))^h*(X/(X-4))) := mul_le_mul_of_nonneg_left wpre (sub_nonneg.mpr xa.le)
    _ = ((X-A)*((X+1)/(X-1))^h)*(X/(X-4)) := (mul_assoc _ _ _).symm
    _ ≤ (X-4)*(X/(X-4)) := mul_le_mul_of_nonneg_right cp (div_nonneg hx.le (by linarith))
    _ = X := by field_simp [ne_of_gt (sub_pos.mpr x4)]
  have help := mul_le_mul_of_nonneg_left wp hy.le
  have cmp : (Y*W)*(X-A) < B*(X-A) := by nlinarith only [gap',help]
  have final : Y*W < B := (mul_lt_mul_iff_left₀ (sub_pos.mpr xa)).mp cmp
  apply (lt_div_iff₀ (by positivity : 0<(H:ℚ)+1)).mpr
  dsimp [Y,B] at final
  linarith only [final,show (N:ℚ)*W*((H:ℚ)+1) = ((H:ℚ)+1)*N*W by ring,
    show 2*(D:ℚ)*(H:ℚ) = 2*(H:ℚ)*D by ring]

end ElevenHorizon

/- The dyadic Mersenne tail used in the whole-branch integer census. -/
namespace Core243Large
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def dyadicCeiling (x : ℕ) := 2^((x+1).log2+1)

def mtDynamic (x : ℕ) : Frac :=
  if x<2^61-1 then mt x else ⟨dyadicCeiling x,dyadicCeiling x-4⟩

private theorem ceiling_ge {x : ℕ} (h : ¬x<2^61-1) : 8≤dyadicCeiling x := by
  have hx : 2^3≤x+1 := by omega
  have ht : 3≤(x+1).log2 := (Nat.le_log2 (by omega)).mpr hx
  exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 3≤(x+1).log2+1)

theorem dynamic_tail {x : ℕ} (large : ¬x<2^61-1) {R : Finset ℕ}
    (mers : ∀ p∈R, ∃ k : ℕ, p+1=2^k) (future : ∀ p∈R, x<p) :
    ∏ p∈R, (((p:ℚ)+1)/((p:ℚ)-1)) ≤ (dyadicCeiling x : ℚ)/((dyadicCeiling x : ℚ)-4) := by
  let n := dyadicCeiling x
  have n8 : 8≤n := ceiling_ge large
  have ge (p : ℕ) (hp : p∈R) : n-1≤p := by
    obtain ⟨k,hk⟩ := mers p hp
    have lt : x+1<2^k := by have := future p hp; omega
    have kl := (Nat.log2_lt (by omega : x+1≠0)).mpr lt
    have dv : n ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have sparse (p : ℕ) (hp : p∈R) (q : ℕ) (hq : q∈R) (lt : p<q) : 2*p+1≤q := by
    obtain ⟨k,hk⟩ := mers p hp
    obtain ⟨l,hl⟩ := mers q hq
    have order : k<l := by
      by_contra! bo
      have := Nat.pow_le_pow_right (by decide : 0<2) bo
      omega
    have pw : 2^(k+1)≤2^l := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at pw
    omega
  have ht := tail_bound R.card R (n-1) rfl (by omega) ge sparse
  rw [Nat.cast_sub (by omega : 1≤n), Nat.cast_one] at ht
  convert ht using 1
  ring

theorem mersenne_dynamic (x : ℕ) (R : Finset ℕ) (hp : ∀p∈R,p.Prime)
    (hm : ∀p∈R,∃k : ℕ,p+1=2^k) (hx : ∀p∈R,x<p) :
    ∏p∈R, (((p:ℚ)+1)/((p:ℚ)-1)) ≤ (mtDynamic x).val := by
  by_cases h : x<2^61-1
  · rw [mtDynamic,if_pos h]
    exact mersenne_large x R hp hm hx
  · rw [mtDynamic,if_neg h]
    change _ ≤ (dyadicCeiling x : ℚ)/((dyadicCeiling x-4 : ℕ) : ℚ)
    rw [Nat.cast_sub (by have := ceiling_ge h; omega : 4≤dyadicCeiling x), Nat.cast_ofNat]
    exact dynamic_tail h hm hx

end Core243Large

/- A computational replay of the exponent-eleven census. No external primality oracle is used. -/
namespace OMA.ElevenCensusReplay

structure Node where
  openPrimes : List ℕ
  parts : List ℕ
  denominator : ℕ
  twos : ℕ
  first : ℕ
  deriving Repr

structure Ratio where
  numerator : ℕ
  denominator : ℕ
  deriving Repr

def threshold : ℕ := 2^262

def includePath (v : Ratio) (p : ℕ) : Ratio :=
  ⟨v.numerator*(p+1),v.denominator*(p-1)⟩

def mersennes : List ℕ := [3,7,31,127,8191,131071,524287,2147483647,2305843009213693951]

def mersenneTail (first : ℕ) : Ratio :=
  if first>2305843009213693951 then
    let z := 2^(first.log2+1)
    ⟨z,z-4⟩
  else
    (mersennes.filter (fun p => first≤p)).foldl includePath ⟨2^60,2^60-1⟩

def valuation (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => if n%p=0 then 1+valuation p k (n/p) else 0

theorem valuation_correct {p : ℕ} (hp : p.Prime) (fuel n : ℕ) (hn : 0<n)
    (bound : n<p^fuel) : valuation p fuel n = n.factorization p := by
  induction fuel generalizing n with
  | zero => simp at bound; omega
  | succ k ih =>
    by_cases h : n%p=0
    · have d : p∣n := Nat.dvd_of_mod_eq_zero h
      have pos : 0<n/p := Nat.div_pos (Nat.le_of_dvd hn d) hp.pos
      have smaller : n/p<p^k := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [pow_succ] using bound)
      have shape : p*(n/p)=n := Nat.mul_div_cancel' d
      have factor : n.factorization p = 1+(n/p).factorization p := by
        conv_lhs => rw [←shape,Nat.factorization_mul hp.ne_zero pos.ne',Finsupp.add_apply]
        simp [hp.factorization]
      rw [valuation,if_pos h,ih _ pos smaller,factor]
    · rw [valuation,if_neg h,Nat.factorization_eq_zero_of_not_dvd (fun d => h (Nat.mod_eq_zero_of_dvd d))]

def ceiling (s : Node) : ℕ :=
  let N := 2^s.twos
  let G := threshold*(2*s.denominator-N)-N
  let A := (2*(s.openPrimes.length+s.parts.length)+4)*2*threshold*s.denominator
  (A+G-1)/G+1

def floor (s : Node) : ℕ :=
  let N := 2^s.twos
  max s.first (N/(2*s.denominator-N)+1)

def excluded (present : Bool) : List ℕ :=
  [5,7,11,17,19,37,43,67,83,257,331,661] ++ (if present then [] else [23,31])

def validShape (parts : List ℕ) (p : ℕ) : Bool :=
  let j := valuation 3 128 (p+1)
  j==0 || parts.contains j

namespace PP77Admissibility
private def w0x13 (i : Nat) : Nat := if i<6 then if i<3 then if i<1 then 0xa800736b44244171f5a08e5a05e81800190005000181703418d02409005373f672ae6006ad700000c0000cfc00cb5408001f6380e00010f8180281302000027636000000d1da06c3e01d1f00000b0000 else if i<2 then 0x483d0881fa00c060786d02640c0800d80000024deb400a83b61b7cf8bf00080000794bdfc197801d000185818000311001c09540f4e0152801d230c0008b64b8ea002bc03fed3cb2006150200009a730 else 0x8503c009800f06c0b02c08ae740457d500029c1e80001bc7801707c00d0c0a05d802834000380020176f5090000a9112505512068a00536103b00901b606cff9bc0000020000500180000000 else if i<4 then 0x707f30000d3000c02bde80e07d45702680c000040040ec014d82476a7dcd802001ebff8060074010000003c00a0400001cac81c002c0cd5c12990000654f5500068013000008e809ed415037b9025e0 else if i<5 then 0xdb072d88141ae390000020017c0354d840051c00203b2f81c001e9c0000a0000000000003c06465bd033e9b3402000005300da0140326922ebb380976e00b0481e2021700270003b8f000cd4f6e401d6 else 0x52ead38320802a907191c82f107ba176a14001d559ea0008c0d8000500096e40e8a007801393cd14a8180019082c4003c00600066d0320a5384002600491a2800050000d83d85e000db715c020020145 else if i<9 then if i<7 then 0x3e4155a7a104320000002f00b0576058202d780010c08166a41a016e8182f141b031a088007c026f000e19007097818002e71900090b940392b00000de527303c800000000000580000802df81ae8002 else if i<8 then 0x49b71603d054440240019d2400000061800013373300bb40006400b8f207ca80002300481d600208801c057e0001ed903e50370503400fcf204801603a87900004341c03c15003006a41e001c0 else 0xf83c930220c0009077c004805dc40001b7a03b78008542c0e500040003009a90490014c02604d01fa0d39000040008040012c034e0224003000083609f5009ccf40005b002eb051e1002a3900a0c826e else if i<11 then if i<10 then 0xe81aa18b0921633e00000006d1a07111da0a800000e1800c089009ae9a84a80023b7f901973e60761fc00f8012b38200000800194ff40085ee8070e0c0027032e3e9cf605ca70018006ce0c028001091 else 0x8000009cb740e00a20481e902400203206c400672ab8e62a0068f044116640005706ba85d5038eb581bcd7a001c60065d5504000776404be00009078009000001800102e439ba1440060e56e002807 else if i<12 then 0x200000175de02e0eaec60441d581ae0101f5a317500006414a075ea78270b8940e800fc7ee178023440ca68000067a000000180091cc05db81b037ab0001c006e7580197815e29acc0001503c13000c0 else 0x39c08d61f2672c02ac00eb8160601c0280faea603e8002e811d800030120e64090180800011800000240001c0630000002b7868000000e41c60b00160100004c0700000e3641d00c7056403002210045
private def w13x27 (i : Nat) : Nat := if i<20 then if i<16 then if i<14 then 0x730024005c0005eec07400d8c15f18060650060d07038b3018f900140de41301a0100366d5150298001b80088175043a0580182038a3801202a1a080050500006620048000c0020582002b97036a0 else if i<15 then 0x38c0c001504888002850004701c00e601e880001b8020210fb01e050cec0000e5bdd5001e042000000587b560c057c501405e809000005134004c00901cbaa22b170154b60038080080170480888000 else 0x43d7600c806800020c00240807400dca60e8c05002e4de2200042006c0aa00069540004746d8000808002802f70011e60000354d012fa042a07034a968f2680000791f03ae6009a0010f9c0b6006e20 else if i<18 then if i<17 then 0x92413d4400198000000769c41a82e0080a0e0000013400000ce02456a0e04800350000004003033807c0bb800dd03ca21ce0019c0000100022004392e524aa0040000608b8e403400314177cc00e834c else 0xf22a9b7000c801708185100130008dd8ce6a0009000db00000047402813b00052f1000037c00780035c0e0010018260eb40007240039da002600006880008024a2b916e2880b801801240803e6b7d000 else if i<19 then 0xc7dfe06c173001f11c5d0081cdea80800c054000050a800000c05010341d07412047008f81d0001a0d000dcfe107797501a0df80005c000500030011900042000000313001b8c000faa52d0000700000 else 0xbbd2003472303c0843c0002c0001e06a0070740700000703e0f41e006d72001cb02fba40140001787694018f600502e002a0061a0ce8098c00e9bd7902410f00de00003001f23b26f6381200380a8340 else if i<23 then if i<21 then 0x654002de00201f05040200001501305240e8011056a9d00167801000007c22779020004409003548c3e07e016fec1407400100a07e900b357e07806ac1b600b1482ba00028ec84c0e2c0155c00002d4 else if i<22 then 0x97680f00030584098289dc00003a60d59400284d02300484bc21004580c00700005811014077c35104bc39513604faa403878d7aa455a580c000039d9154a038002b9f600000180c0480007180707808 else 0xc132006c05000131b1a0076800403583c18d680ec800f00010e0157ed7e0d7bfa000131fa4043278df1490410007dc6032ec8c2e50080b48320cfa6cc038008c03101200018004c05003ee044000354a else if i<25 then if i<24 then 0x200e70022074fca107e901000380130441a9013be0ac000000cda3296f600b62f2f520000d8ca2e00032a902730280f04f20009e0002809819ce0f8c92818024f1b61bc2fc0012bc0033158400005eef else 0x20f406c086002000303deab103c000000404f8f000076d40016d5cf801100229003344000d00000db0149519a20c1e202ba4808600018c38102a78000a37b1d75602d193618c00e00540b910002aa57 else if i<26 then 0xdf8070b2b501817002c0cc0150000002d002c400063408b41101309029c0b800000008c162097c002341bf38efb8008e3520729fe8a40b060e0b68edc800ba00bd5ac520281d530000220bee0f383800 else 0xa8077000e0044b12b7b9c03e704e201800006adc7837000080283600280c3cb46a7800053b797d408dec0d0138001cd440010200000280ea40f82c0a002609b917201a0001803b415d00160381905819
private def w27x41 (i : Nat) : Nat := if i<34 then if i<30 then if i<28 then 0x29fe823c12000150e81807a000000700000064fe572c01f27c21ed99c6c0fc7a3058952880011462a6d77dc8e202720f6080904020038900060252cb9fe607b80046c00000150579368016000f61a015 else if i<29 then 0x53f304b400d802002f2000001c03d5e000a500143c8161801977ac08dc00582f628007a4280555a0047e0a012001ab94251c58380603401801ed80061640a000084c40003018052b20000aa2284d1667 else 0xe54e00035e01418c640006e4a01c1de6011005280181d2cd4f1ec00057800101102c00077e0ef4100033f0012c013e06f75c031e00018005e8004c00801580000755c5dcc2603d9745801e858009b400 else if i<32 then if i<31 then 0xa5869d8c34d800a802660301d02246755500000038000980d1389aeeb400f02bd05c00000623aa599825815e6b600c097c100740000014003601801003897ef01704c14403aeba00048380078a010245 else 0x203001a6471e00e480060000002bcc040bfb002003d203827502700d82fad0220100a04c5a25380000380000000811ea84403e010b77c09dd0f003e4d4243000065038bfb2a0056e00000407c0200011 else if i<33 then 0x3450007d92005d78e831c495c16001988330fc73788017000026001ab0011182e00001d80340c27d3002e00680003a29300c96b80c078a0f25727821d6dfc80002210000981007d8180037408320 else 0x70ab069f60117838016df4a127d0064c1a04800cf80a002c6dc8e005c02fa240eccac0000907c00001e507ad401526211e0b8265000afe01d5036e0e0014780600036811c1e416000065fc005501019 else if i<37 then if i<35 then 0xb43e5000ee0000066c0098340035a3db413074600098d02c00582860180fa01c0b23600014002800b600074c125b96008009ec00006adc047a0100e5000182800005f60ced6000000a000aa8a3500000 else if i<36 then 0x7bce001207801d05c1c00800f0004024064031b282cd4297407fa070015403ace641906005033cff1f18b0335533e0eecff0455503da7299b7013e0a4de006adeaf320e801b4e530b8da00027379f40 else 0x88165c0280280f80022904800001e70316af82c00285b0087675003e99e0689c004000474c000000f012706c0826a809829a0113e00bbe50214d8040b680a365c0cd800ea0004741106c00983e01819e else if i<39 then if i<38 then 0x40002221e05400c6caa07808002c00752440120600e0c8006002a002c12980147001f669805a95e180403000d04aa2400a202a3d029c51804007b5f20006b800a003040709e9d980be41500000f1367 else 0x3ee002a02ce194088006419b085d00bae15be0c00c0a1c00ba806000189c81700002da2eb00014b36c0058089600857c005c4120001d96080767004e0000781f6dd2973decc5e408ae8074ae00080a else if i<40 then 0xba80002d75078c01838003413ca72afdc0005fb9981a0cadad04c0800009d651dbede400059556a20301a30c1200011d9c006828287c0601000011c0515bf9b0c0ef41b003d855c1db5320edda8c8015 else 0x882a0b710008040053b20e80b2700d90012d24140000700000dd4b4a82a0cdb2606f93c00050a000160205dd80ce4004063d0020015329e5000f1faa0234d000c0000050017c480006b0d3000da0000b
private def w41x55 (i : Nat) : Nat := if i<48 then if i<44 then if i<42 then 0x164c00015600018058150039200000c836004c003a0137608ee000a671c250a4b0038d68000dd00dd44004800090242064f86c240aa000f00005740000004060123924d4029c283dda019749240902c0 else if i<43 then 0x1787ba1903c00001006007980e800290dd3332484b147ce06700ea30066c000640000000b8000b3e5800240000141afb96b41f001f70304020360683400640004820dabc4000000000d06a58077ec else 0x5442a5820e0381c00340ae4e00028a3b8c5700a0070007fc18065b078000d01ca018000401e783540000090000a8283e3256e01800001a100003000a980001d4f906c1800000003ac0076000020d6000 else if i<46 then if i<45 then 0x3d160bb81fa8720060a00000fa4de0401a0063009e44090232bd765d6000b700cba800b180095c12054409800040000b7f200b300cf3a4e001d9000c000000000400b00023730001d48a62050373f800 else 0x300ecc00fab5cd8020ed9cd0993c835a09800003800b581b181a0a44d5039ab70192018bb680002e3e00531200b3180dc3c8375b02807ec0c0283f000067ec006822bcc2dd00c00e17c02dda9002d3 else if i<47 then 0xb800007009059400000006c6388eae3c126031b2eb416380000016b001769081cc801fc5018a34079a4660037ac036004800e0046000c0e1376f013706816001a001fecf55800640e3005279c20 else 0xe94150010bd8240c014a266e77157f982d295576af194967e09efe002280081005028079812077ee8015e06800ebd4080007892dbb0006e9c112600800011100000000030009b0dab0340005780 else if i<51 then if i<49 then 0xd019f004007f90d0a96a173b104404001c006cdf95a8002ad404a25c2415480003c80068c0012a590240b0401a00014503e049ef200000000040000000014eadc05800411fa002000001299f01702460 else if i<50 then 0x3d400000880c000a0080000e38000535ff23aa03d66100ce00226f3b0180000e05c1ab004b035dda7ec026001e8182a00000000400320bf78b003587eb2001c6205d8b0000505c009b4f170000b5220 else 0xef80004a603813f05b777fa60f2815e540b00000001a004400b800071ca503d1270000bac1c0480801400b801dcc8a0063e0483c00240060320f580f38000f801bf75600137790249ba8a0975e001d60 else if i<53 then if i<52 then 0x4839f167dddc2a006ce0383392a00018000f424038c0e7dd7a00140039e065320981006d420382a0000430680006400c2840a64de00000dede03301f01c1daf8164b4006801ec4413003c00441bcfaee else 0x781b0580106e910000031c0f48052e5c600400058ade7e9460005800000c032002016d73800001a02c0004dfc003804eb87274a00579a0001a8b412682c06c4001a000001d800d6000c4ada80093c1c else if i<54 then 0x54c08a800d008078880002760d800b8801404280f38020000d28201a013501b77b016f8781eef40c000121801f0001bfe788ea34f0680138002091200478000320003e7981bbaec1aad81a9800500424 else 0xb78000fc0be0a801f804061d6903a0a2b94683a0de000f8000dd8a0dc90007a8057a80c2c134668b00342d0011a580702014c5005ca16caa803897dc0000004780c8000b0296c81d30000a382da48014
private def w55x69 (i : Nat) : Nat := if i<62 then if i<58 then if i<56 then 0x7fb34064004025405e49fad7b8800500011007c405720480141f3e102e40780cb001eb58018fc340d5c0f902c6cefc00024045e2c080001edc80021c032c34568aa524df001b70019003f20019500000 else if i<57 then 0x6c2e03800007bea03f60001c027c080581b7cc1360840e803ddb55e0017ba800010000008077018000019d31e0f03a0c83885671b601f960017d80e0002000016405796802e000c600000c0645e83b40 else 0xd941650180a80e0180e030316000004c40066af9018e09f9180763a0200107fe2931a0148199019f07d00042730697d3016020013a0340001fcd72e20540eb00d704c133dc0075588014030801d00120 else if i<60 then if i<59 then 0x235b607200b82c205816983200300613bc000011f832258318e8000bc80007000321ebe48006001ac4401002acbdec00311a9cc0d0006be00b2003e0adb0142a017940c00002e46e0b09d60000d000f9 else 0x58200000058f71e201a00001b561606d65c90008a03531301ede400020f80000006446ca800000110014802804001860401633488440daaf0400680051bc06900002785d6b6006e51a0000041d620320 else if i<61 then 0x39550269a02186000002818a000005bc007c05483c09b408b6274003920035406c2003800f82ad00c00de5aa001fe20000603c2401e170356b800151c1792c1505456c3416e82c096820bec0b480af else 0x48396f68520601bb60a0003a1c804e0800000000186f506509b8000d00033a9a006f109000000014881202800001e107816057c000440053eb87de20403f205efa067e0000007b40900000bac0006620 else if i<65 then if i<63 then 0x3980a14009741164380001a006c0004c9603820b3ca0ef0001801c485807b566f000004ea0b4ec0003604e5003000b4e8fa00c1ba03710000000371a101e380d3d2e1a0000011826802fd05c1f05b6b else if i<64 then 0x5ea01800014c9528da006419e2b6268000d3eb6996d5e02e0702a002400074072c41700a00b0098c02c003f3c06813029d5000000441d0153c52c0c06c1b283a007eeb1241eb340006374a480f00ef3 else 0xa80e06f000cf400f00004ed200023e61e40a26a0002e936018000000000f6001a00ee0a040b30000f801d9dc4dff85f02a2d4eb8510000c4c1d401c01a800a836a03bfd88000de800a944f3036090000 else if i<67 then if i<66 then 0x16e0016036d4000181aa811e0000e04d6db80007401de8000a001e61c50002850cc0107e80583c70227105c0098040010d7980009e412009a00800055c070045d04c1e021c0c54180024c0400040016 else 0x4f32600933281f30279b03205c4070662006400e94e08822020116002f168019d80e00200020131002e06833680003b8000703400041b18a4094b430023900000001a06a000c8333017110040d60000 else if i<68 then 0xcbc003000000da0004000341002940040bc0000607c12003a04816c03ea007800000de0412288193180197e41d00319d01a8d8c8f10337a82fce01c400195409030000e79f5b05df004ac084002033e0 else 0x88094d3207026ed9d80c801e0001ecc9d2008a400040a8800400cc0072c000813054009fc13c8000380be26800001c00001c0000018ce05f0000657e5d69d001da0240000380000ff28000280007ebf1
private def w69x83 (i : Nat) : Nat := if i<76 then if i<72 then if i<70 then 0x5400ab801a00080037fe73f2b0ef39af8d16b37047f603ce005db410360703c31ec1203adb7eb32bd4060038003b88833c0b03a0aec00036a00000004c000016078900ac80022005002b9cc81e0000f else if i<71 then 0x72c1dae0a981501a4a3280041c80b008030018c81600004300d7900040063650000054a8c04f6d00f40002001e020606602f52672387d2f30d80110710f064fa80c0071d409f9b81809294c05a96c0 else 0xb22403b80101b800040d045b7b000000a8c000033636003c002d48661c000000005b6904411b12c505c000401d7c9c0282d0e10caea4bca83a1303c0c8f9c072ca2e0053800090001cac0a0000071413 else if i<74 then if i<73 then 0x6c0bc000400171030008031bdf800f531df0015e800005ba0f8140000f820000a00ed00319e2997b80c0f81e0700002800005ac00380005c000432005a022539b03a0b4cc065800d7801e03cf5001a0 else 0xbb5e0e02281038e00005802c55f400742d40040940308a0da0c88e0000190e8039241460288e037b2000004000352c07016000920002c61cc1286010000dbbd1200040000014041b402c16d934fbcac0 else if i<75 then 0x145bdec000a0074827700020f7807057155cebf002602cf0818000000e0064a0013910000a06c20800ee89b0e000090000de8000882201c21c012f8582800001200080002808defb6a80006331e02b9 else 0x1c219540001a006957d73403d000a580000280e773841c003b80d58009382e0a00166380b00c0c05f8ad740d054007d0000026103b2090c120584c50000102eb00ec0ab4c0003603800700060a64b7 else if i<79 then if i<77 then 0x6600616220c8010002009001901ab0d0260059600284008de00600de1043c8080282efb03cf034147800002240c2c0fc6210000199c740563a0608005ad64e4f806803e6200bd0000028a0303008607a else if i<78 then 0x50240076602e41b012b9a0000f69a0003800035b1101202800fb78f06401000f89010000400b800000015382294480eab1ee4300001d95001386c2ef014600c640b800000008e00008810edebc04cd80 else 0x40015e5800483e9b23b3581c0005500001c0000206c00200110000000180f0006583be00362029e4a36e00034ae02ff8001a042fce8160e80192856b5001efb4e076923a819fd85dcb2814505608033b else if i<81 then if i<80 then 0x20018281a0cc00098100e15ad78185c9000f7080838147ca8ef3c00015b1d981c6381500255fc80f00010df400558151800002c1e78240074c0b800af8122064004f9c026c0056c18d00006ad8deb400 else 0x58100c8040038000cced5301da81408d6b84835d8017903bcd000b1483e15380f0880c03db6ba659602a01448d002e0480003f80fc0d0073080045e000020cfa2002e7500007cc2e0a036097dde00000 else if i<82 then 0x3000db803f6f9160001900000040e053800781564f58e86c0069d43a2c1c00204a2c0ac1d6000b210070d078009d040483600001b03412f2400f03a002c14b816007a050018001e80a1417a2e6804400 else 0x313d0081500120df809602f506ec540120078a801200d75e0801e09800000320fd3f1d00041080074c00c88189952000338001c0070e000242939408229c05260000009e41206c01064000581c6a120
private def w83x97 (i : Nat) : Nat := if i<90 then if i<86 then if i<84 then 0x801baf7800003f9ca8800d86c1a811073de26800003f40501f5055c508172b7800297c0b08a3001e0b38400350b00001da0fd2d3a51d7402b020038160000050000e3f60000000580f0000002aa0 else if i<85 then 0x4ec00f1c1107fc001e400000d5b8178028e100001641d002a5065cb002c000343a80b5300290380050267201b2000130227015c02c80140000000000c03008b06000bc07cbe0b02ca044009ef2050000 else 0x54170000ec24006580090e60411be3801dd801603c400036080000ca93a680131026006400016c00740078302237500c8ab01c0058016381807801c60040041e3c80121f4030540007af5fb400c8379 else if i<88 then if i<87 then 0x2c001000300000948201cea0c94e8af320903b73c6e40547407813001b000009fb36026ba0001dc0500000380610006840d000007441c018066ab80bf04d0306004b9b00000f013787a10d000002c00 else 0x563150017205000054134e80e936e0203c06800010111094add835fec53805c0500140501f6026ce0480006131003609800000038e8000f8000782001741b31ec0681034837c45c000000000e9a182a0 else if i<89 then 0x7015d385c6e000b01400b814f020cc501e0004006a01d00120003600679b6838200801b801f458c205ca076ea0003ba0371f0181702f6aa61623aa7b0000c06520e801b650000800907f40d032513b20 else 0xa816259d05c83af25000e001cd02608c800077fc0560000000e8080001dbc680fc04de14d3f58c1800b80b2280054afe5408003e0002c9db00203e80005cb0c413003542001d034003ec11102e0882a5 else if i<93 then if i<91 then 0x1651416f38002581e5e8e02a0000001a01800acc00ae9dc012c03fa9103c1e0040ac9253002eae381e181e0d808005002048c00532000122d840505fa0a03d285fc2b806046b8056000003b800008 else if i<92 then 0xced670800250043c941a06400072a00027af0000b01e02ac0023000026fc9b80e5000502c00e8040070070101e28a400281601320ae580b8000c60abd1400280f2801e20020000ea040a800000001c06 else 0x6a1700010d04000001c0012d3ca600601d07000010177000e70000078048bda03f1fac56c50006a128037009b2cac0d800b07400048a00041089c042b7fe003c000800002480029e000000210006800 else if i<95 then if i<94 then 0xc02a80000083000a0140020075240640d1b97813602c00033960220200f80000a0000c0280cb80000008d9e80302c149280038002bd8e601220020bb4811000327680039ec606dc02980800486006f4d else 0x44e04026d5f414001e0c8250dbc0099f8df001c003210000f783cfc4c010fc000000ab5d60000a1da2e02c818e83a0002e000000e8a7a580000710013c405cb80001ac65806e1018e2800 else if i<96 then 0x3f40e301501c05676a00000085580d6f40c4c00f01204dc06035a205920b00a0000000ec00020404bfa0049e0000026340007a40382c0c8c000016a8800048720e001d0301221000ae818a4819 else 0x401548300001404801f04cc300340dec00d8000c2e7506f19bac19000b3068180006760340001a082806c0012014003681f03fe0b829706360f30080301b8800e35f03b6007ad809016205800ad0000
private def w97x111 (i : Nat) : Nat := if i<104 then if i<100 then if i<98 then 0x97b7800000000012095fed01eb37800978000ee31ba6405f05e0003b1301a01800f0522c80d7648080fa907070d90000f00cb100000ca40f0580025c1806ce262ae00040001c00701ffbf3600001b else if i<99 then 0x4d2000af302ee019ca700fe00024006a8005ea0480119556e03400068000001905c17a6a40001c0260006ac11dc817082a0001260380801fa088000100149b808060a506800c80030540604807cdbba else 0x606c21043a200d900007506c00f032c9d81f44c0b7010000000b025fa04092000a0003900800880d85000000e2000ddea80180421c5c75c7000918361001e00023d68000114002b8001832023b60 else if i<102 then if i<101 then 0x682c0857fed0240b94e003012cfc20074490ca8087407200350192088a8072016068790280c000109d40007c0f000e7c7400fc3af74400002f40101c183807836a00000ef2e0e9100e0356d001600060 else 0x51e140015607800c001c002d70680da80005ec029701ef001b4f68090040640c02dc0ad004500809002690640805d200031206fac7140097320f8000f28a0020606826b01c8b2810060100001303b814 else if i<103 then 0xb0140ef5c6002418446550763207ba741000a1c0f93c000000005d666c4001032abc012201ea06c1656006002205032002807053433832000073154582800c7000100080038087b000860e3c02c0 else 0x58331000581937b601edf80c1d011ac180bfa810d0010302e036c000300016c0920013383c0bb000055636b3040300e004c26c01cc9393d83698826e05c1b0000ec800005800100001827de5c00068fd else if i<107 then if i<105 then 0xa82400000002a600001aee150000108020d6ab93002e070360003a2a75f65da23038e4ce4020341f047780141a9bceb30cc0880025a400e900091dc001c04000f902208ec40c68a800019703ce00000e else if i<106 then 0x3c10000b3c7400c286040007503ca00015183a0f8000480002340003010f8000e800028008a816d05680eeab5622e0d03ac4e4001fc9b57c20b460080000a0280000e003a402ee1901c1a0001c002b4 else 0x700400581504860a80000019900f80000190000f07a4a017a1a0380edafb002c0b03c0780000000003c009817c0321d00260bce9ed81c0680000721a001e00280038c1d02400b81aae540f5e80005c9a else if i<109 then if i<108 then 0xcfb7603c04f73b901c00a5e3aca000030e044c1b001dfb8800cd3d901404fb08006400bee34000a09db00d81f3d02cef0016f480207312c3402880d6000149800a1c540160000004e028800026d483e0 else 0xb1b75b240091ed800b3a0795000c00a2c0001811e8efb03c0053c0b69f29002d24801d00000c101c2800e0600081c09081560000e02440098a021d10030363006c0026002dc000000f7f9b184f906ba0 else if i<110 then 0x5b3b90380d8a94f000e050000002c92e80002de0483690025de819302c00c81cef4f8400100cbc0e171a0000000240300249f8c1a20007001a00673907400ed00f0522205bae07d40a3600a4680f7000 else 0x57cf51000f00a3dd0190481503ae12fa20c180000011b080005bc04800098393054000440a048040025600c0d4440615403e83c0b82d200fc00000ce942600136800000140000c00462cf0781530018
private def w111x124 (i : Nat) : Nat := if i<117 then if i<114 then if i<112 then 0x31c06c6d003a59af87980007048e0480002c133820bdc42071013ff8000001e9ad000b70082e00d03a000000054d600000c0000b80006001053d4600820028190500824c00b33609100308a2398000 else if i<113 then 0x17610001608166909bc08052001384036a0004c0001800067001000018d4b80005de013cd10041acad2e00366a9be0d0000f0301ff312b803cd341020373045db53b7106f003d80100c197a71b8a800 else 0x512d8180600000020006b8000b37dc700084402b8000056800540003b60a0009000140306b7c40505e98dcc0a63790d67e0002790000000000003a17bc00958240001a00026002a829c29000160002c else if i<115 then 0x59c00580006000481fc98000002703b40000014b185b04de00704f30400b0013000e3002351bd899276a00263bd2b5003250000b0030fb8011fa3c01dbad0e5f6e03d50001800360008070f53b06c00 else if i<116 then 0x2000d25b587190014000641c37d8000000b0401d8c1f002ef00000043600284001cec20300000200000504c1ea80020001348c8f000003a81a0600218e50000174a26200380880ff0181bc0006d8289 else 0x6a1a7009f13bed70580ee480301800000000b2f7b3b10a03d68a060156a04001c00010003f5d0237b0b93e846b00000a800065c130974206e1efc411580070200960120067977940004c1700260003c0 else if i<120 then if i<118 then 0x50016eb7206adde0000000300acc00a3a000501e5e30e0012ec81d90383276ac6033460ec19ac404000000440739c63000e102a2e8000f1d3b820bc01f980f8459e0800000125e000ec65c6d2e0e0000 else if i<119 then 0x2c87d0410d281870192078012384800400062c100540e000209801d02ca0600028001c000005801d054620180f6c80c0000020000058156a5406771904e00cf7cf1801a9c40bd0280c02a1b43efd0019 else 0xa26adf400c0000007607d54048b8140058004d4457116f00c001ca0e32405b00000800c03a20181de01a11c660e3c3dde38bacc77038600024403141c803520240afc00001cbb03400008a000a006f00 else if i<122 then if i<121 then 0x190181b000000081cc801a003e3002e9f99dd30320700f81d400b01e30027f4d6d6c0f8b07f800212006c02805a3000004dd7e880e020060b8000a8003802760000004c0430000058f601b200c774 else 0xd44460b4c17da16005a23501140001bbd0000c0029000906400f96a08fc1de8e58800000800df180fd70602b80807c007ab00003a0847805ac409a80006eea380007bec09801a05c9404fd402813 else if i<123 then 0x1001c0000066f9000013df778002af05c00400537e81defc05ea41d003e333de036aa0a81600001f8341fb7f60c800b5640170000ed796c7c130000302199d21032cd80901c0000a0003a30700015419 else 0x6ae33812f8806001000dc58038813c54005610039d5bf0360000bd000e086c00b80130001ca01d1c7d5e56b21d8140280120000d73f63a00001c62f91780781db150fb0510f300152a7400141200000
private def w124x138 (i : Nat) : Nat := if i<131 then if i<127 then if i<125 then 0x371bb528de0cdc0c5018000000044b19004972000081030720307780048020336036c00f8000f4580b3a0b780089489e0200070000001abb85bc039c1003b30241c2c400f962fe01c00540003b40 else if i<126 then 0x5801f688180580e00200064f9dba400003b357e47207703807c0c000001fa80100610fd837702415f0060d801e4c59a31ee0063e014440003e01f809cadcde3c29de879e835e38703080006f228b0000 else 0x566c040980bb80206353901200000703cbec8008053038834800138c00a0016e060014068a0028006000028012a7008d8060e000031860801ba1f80006c0b044080000261808f034603360b1c6038000 else if i<129 then if i<128 then 0x481b003ee0029a3aae0000127416ef80190001208800824000010f0001e06c0c00020da011724e00009180131c7ec000040c00a4746c000000382333d140d500306580444150001a02812e980a512e0 else 0x28200015f01c9d98036a5cc0246000134b0038ac9d9603070680d0020a0001947c07000c005937db80104b60038094b47b00000bb81e28000000000147c003c300200da39903c0074eb02580030060 else if i<130 then 0x380004804bb0c00c00000340b0001ca8379c9d400013200d4006a40c80ec065607b3cfe659b38245001a08000080c6905340e01809820632760066638012000000a2019000590014003c000015738346 else 0x2d01000780c0a000c000000d3680b1c1d034354018001f8000006c83f1ee01c380609e800380000200402c00282c0014008062f11fd61e417068600011407d7a0010006a20f991682dfad001b0001e else if i<134 then if i<132 then 0xd82080601b06c1806ed8b3c4007412043ae3f01a0341b001c0041ade001b001b890175c2241251e5c027dac70019c0b025a02fc17b8292e5c005380d06c0f001f201c00880009801727c00a501999013 else if i<133 then 0xb28009cf2001ae067c131801407384e8beed1740052f31800435800002de3cc800000d7a9000035793db107120d03a0057b44840061099056b638369016119e809bf8007ecf000168900190019840007 else 0x181e088000900194a003038070601603805282c0001900001800f4800aae0328500000071e00780110006e57340482048060002000300a28000ccce1b0000e0166b240080120003ff9026003f1ab8003 else if i<136 then if i<135 then 0x1824402860000af8ac8006820f53009ae4056e47002c003d604e6230517005c5a06810364000080eebf57002103dc022241201f1c554005832fb01cb4a81f1000728a207541f8680a024000818078242 else 0xa24004e800002335000dbe8009097d34740000032e96004c4000262a0de000012003a0a37a548c10d80d9d8130063a0000c1380080665506f66d24000022060380e601ee02297f8050241518000a0013 else if i<137 then 0x7700902411301130018baac000037c046a0000008801898013044602001e15000b83c0c1bca77bc08940000016001cb02e750000052817b5ced07c000401a0030091e780026a0031c8b41800000d7800 else 0x46001a8d000085abf00002201e01676c134004012c0793905e7f58200880160454e000000000bede9d05014b56a0d806000e20a16e007ac078238003c10674a0739ec02c9000000afe000b60c8014
private def w138x152 (i : Nat) : Nat := if i<145 then if i<141 then if i<139 then 0xbc00000093200606f8b0429edd01e3bfaf654114480900360002404756002c65e930a483ba020000628db540e60108ae5ee2000269d68b701600080fa81d001dcd069bf8000001001680000368b8280 else if i<140 then 0x3a011ccdef01100154001730834006f52b803b001925800000020000e00001ea5e6600380ef4002440c001ba000b3b813b074200000000017008176818b0013cc101ae33cd6ca7400000000120038e else 0x6681780817205d295a382002fb0141006ac006154b00057881ce000b023607284f9efa000261c800006eeb068003801a55100000000fbd85153958015962a1280c50034f025a00026c4279f180f0 else if i<143 then if i<142 then 0xd300d7680a2c81c03fc00540006f88f98a5003c062a2b0541c5a64040000048140429300193383e0b8008c51a07801ad801138e9cd80a0903e9071f0680165000606c0941d40a600001a204001de0000 else 0x4c00498075641288000497481549a043001800004c00380a07000039e4000004d676c64e6d070004224079860000e0000cc223bf010c000000300140e3ef0659920018b28001e61206400aa40075479 else if i<144 then 0x403cbd4c06f00000008400e600116fecc00f0002209969301b000930568b98000b37602f0090100b0084044723a4b19000030600c000c057815040033df465aca07000b03c1e02c13001e6a03c259b00 else 0x620664c0edec1d0000024d9601ef7c740000380004041800093d23b839a0140e07409572800700b430147000096624182d010000f4c1b3d51a502352b81a0000001c807e5a005800003e0a46d6a03a1 else if i<148 then if i<146 then 0x7340058340280f00640603680973180181bd8040842c0c1c173c0103b40c000040609900357a8147a83c0981912a87204da0b01e0d4125064086010040014052b5e001518008c2dc007ec0de48f00010 else if i<147 then 0x1f348017c81800012007e471ab5909c14e01b2a815304d572964000255069900014e029c0aadf907ca00188a043e0883e07d525f50070000c30229a31604016000008dba7c07b25e8000424009c410 else 0x103c0e1c000641ab40660341a04b4080019033c0070040481606d40d0000680800481e18282482d13301cb0300f81f0003a0280133818c283ded6c20501a00637819c007000005c195f8c003c1ef02c0 else if i<150 then if i<149 then 0x78016c801c07c2560120c8014d8c004b5d2000078d6a0001ac70000464000000aa6e00480004326000c000027601766790200601ed83e02017c90c0000000b0425001c073b331b8fc01017d64a0f0160 else 0xe64202c363c3320070190037c1a000ce1e00000b004170296b00347dac0a0501803c00900006bc0105e883b0c0d1818480020000a10c00da81e00340074878640b0000f98004c800000180e8ea704000 else if i<151 then 0x2728ed4000081006e80e8800d5818d380002f380000b04800be8600001203f00a80fb01b7c014000000058000f020e80b5d0000cb84ddd80dd02220abc1b06460001a0afae0008e0980071034800378 else 0x1800024000430020019c8280a4bd6001a02c400047c05801205aa040031001a0004dd05c000512f0000000000403a3cf800602400400000000c800004800057205c53300373001710c408a93b102c00
private def w152x166 (i : Nat) : Nat := if i<159 then if i<155 then if i<153 then 0x38017802f60001b000e00010000c0905c00b8011601c000008070006833903200a00b423d9c0701a0601000008b3c37980009bc0cf0140048008b0000000a0021a651487470050b592801a6fc1d47000 else if i<154 then 0x33e00036c2800a05080660140480bec800e02aa006f402801f06811000050001b00360500000080af47c0dec0001800058007575d6e9825f800440c0a03073dc00dc00d00c1200015b835301b14a8000 else 0xc82dc98380063020a400ef6800032a0006005807881473cc0058800c00159d814cc560c34009b40007c000580011a600c160ee81c032405d59b9941500a4701c1e28aa0180130096004805002509581e else if i<157 then if i<156 then 0x380bd000f00609800a0591ddf9e00501b680000003be830d017ab382a00392f010040031c000e0fae5bf801600006485e004380d0264005e50557000272b4728052d6001d274d52003a4582540001a else 0x2bcdfbe200ecc00a50042fd4f00000d7d0800000bfcced340e03900d80e5644bf000370881d1b666cdc0acf358002d00481a218f4d8010c7815002e8001800340c02d806fac0682c06800505d0000000 else if i<158 then 0x261028009813ca83206801074400e818ccc00036c6002300d039ab8322f0095c33b3f823dd82f2029d7000c00001c0464200158002c000057ddc0543400cdc00054000181306c14000af5823e14020 else 0x2801dc1a0d340d31ec000060032350000e70200dcf00001100000d39008040070014007017a3822470080038b02b40000005a9362bb7801fa096ec18002b29000a8080601808fa00581aef836a38349 else if i<162 then if i<160 then 0x641cdfc000114b056450017b04feb601ffca81a9ec0d019790014039c00e0000720000400075aa405b80ad5383dcbaaa5a0aa800a4000e6e8d00014a3600000136480086c127548003800ec4141701a else if i<161 then 0x2a0002600032c42c17281c0018118574b0000002c00ac80002414880009801f00013ad006a81a0f801207ed6a3de00000c18000f001bdfb240210d09c0c3002906c0f9031a24014e81c0c008a30c0b else 0x3214e800001ec0d05a2e85f84c800dee860b800c98065011b20780212adb28c01cb8167bce77012001a23083203ce402a70804400304030185c0032700000db80001f38ddc000580078303d82860453b else if i<164 then if i<163 then 0x5f599a013021cad0800000001028d880184b97394fc09bdc0020063032003400c00a09212d01fc0dc80c2000aef720021b7b0700a801e0036c12ec506d20f3ae008000034000541406d8b0013107800 else 0x7034200003000c70038b05dc0073fc0581e0651207520064120000003009002d400160d5966c81073b81304c03000d4a00001a8a002800000000780302aefd030c8904000380002807a540068097e40e else if i<165 then 0xcf00a091e601940907c1b60c0d8803700000a000f9f893033a0a83c041d38020600240aaa408100120001c000f603c0827e203497020000920c03de310022075a800801c81c036001df100e15000 else 0xd8042f3006e8f8081c60a2417a000f0051f1038d280001015040000000e83c2cb11dead4800003e49880b00018e300007817e01604781f000a00360fc80000394000242a76ea00000e01b3070a4
private def w166x180 (i : Nat) : Nat := if i<173 then if i<169 then if i<167 then 0xf8920f8ce178002b82eb00211038400041100000b803a00800702207804000320f0000b680049400025a0a5d40e8200a00a0b880098007a80400740070000426b640000276460038090200eec0b0029b else if i<168 then 0x50360003009a41ec80000001605c000001800fc003800e0280081fbcf5c000100b601064ec048013a800db8011c010e702a01009400077002790037de831a66f8e8ec00003d9dbfc15800504c00b841a else 0xd29081a5480c00a80013c500000000011a82e0b521bd3817b800401810382cc900156015b0281b02c0f03c00500000001e000120000b8ae60f0360b4b396d877f900023c0080000f800c00000f3000 else if i<171 then if i<170 then 0x394e0164170500f1830007004a0c12060147806000296d800d00000014134a815b3e6c00004c2000ff0a06381a02f93073c027003cc64001c08083ec0000b9800302d60b8a60030002000200b0001f20 else 0x5418a2002c000000001a207370000011073c00000d2ff4d5a1c0783600541f003c0000ea03204001f2c831910a9f4a44000086d98436001f000060020000005a809cb5800902ff04c4f01c15283c0 else if i<172 then 0xe38008058a00e0e0082efa49a05942035c19d67fca55500000801c1a382d90781bd3415074df00812000dd6a80091060f361e180120000933f0709800a7ae0068101de8e80220000ec68000b42c0 else 0xc21c00701f5440f034e0ea880000009dc0b08060001372831eb4f4321060000e000340a001ce801503df630011083a01af3a055d97280003000f6bf8fa05f00f16d2c059d1a6ca41370100b101e581c0 else if i<176 then if i<174 then 0x57a006403001e1ecc09802e080370934103100d4025192000c011aeb0004839ced4382380502d5900003680858801300251f36e0076b4d7c0607b200818097acd0001a003aeb1805adc00f000300817 else if i<175 then 0x6eba02f689654f4100500000898004f7a0000005836033813049e00000005c1769400e83d298256df00091c0d5021c002ab38000aa800250fad60f3f81e2a800000380c8e9d2804101f8603940c881f else 0xa8218bc8abc81c003c560340465f2606815d80003e00035a72b28e004000f29e09cc1a002f900b47043bcb4c007800097803001fcca00d06e9c0360099800900090027700000eb9600340100320783e0 else if i<178 then if i<177 then 0x545904c006f2be03898c800c0001f302e00700600960018a03ef80002f30028d1a0190300a02c09783b0113e05001701d6006800016570000fb0000dd1b0300e0003e0be36005800380000724ce8017 else 0xa8003040170001811c1c901500001e062c0d21d800000638148c01907f620000b0740070000c8000f795870000003f86c8809834a50009000360380000013002605038446a92060022415328017000e0 else if i<179 then 0x53c8e28000001f20001f400008036005ad3882c0056600020e00007dd4000175d103603e38200012603b20480c000234b4e000d602180104d454b01f5dd000000002ae004c00701a008000341003ec28 else 0x261205418d0209051ad4be9bd000f8c00c0520250020e8003a20009240840000028020002a0024004405f24e3070609b5e0c80004100000000ef51f022c004c00001207d80607ac00748084a20b000a
private def w180x194 (i : Nat) : Nat := if i<187 then if i<183 then if i<181 then 0xf03c0030000024d7033a0000056812dd01438000200150038002c00f0c18078150740c000e02c800c82806819a381a004000bc406373407ca00005a0c9402c5c000037c0440001fc67d9a0d680030000 else if i<182 then 0xf80002f400f00d520000ea90c00004101c000018048000024d18016378002a2d3051c006046018000000000007003b56475b3801ae80a0f180ee601e703604cc00001e0b000000320080000727e298da else 0x5000cf02cb67c03030138b8710640003a776b17b07800db3e005000502ea00040201409001a7000001c0028c08ff7df790000272d7031b00c027b807ab0123920075f1b00018983600001d07000 else if i<185 then if i<184 then 0x75000e800018000b00df381e05d2a00340e34c18000c08001a102609e800381202db272c807c01602400003ea016fe100000900800000058382000008f41b98004000a004c00a833962eef0000d02800 else 0x301174cc21ef1d603f3a9f015037825f85b38300063a0000000028080110080e2301320c4a606c60cd33bb06c68000cc834d5001403050b000080385000f1680000601d0541a07c0c5c1fbf6603008c2 else if i<186 then 0xa1b200001a0759b681c0b810004d004812168214e36b60034ef800bced001480003fc0a7c18cd780b103450360b500001c00ebc00d000a0001e001c00028000340a000f0240001c00177e006c069f401 else 0x309da10e0008a72840e82a5044000000b0080c701b9000e007e825020f12800060008000c00389064055cc205dfa0502400018f7800000014103e107400053318d060e001002c1b2300a0180040f96 else if i<190 then if i<188 then 0xa9b00fac0001420d741804806055e4ea40059133004000022006819882dc3800ce001302ad9ca4007b2af682610012000236e44200430200012a80000622006e7cdcac03bc0b04f40f300ad96aee8300 else if i<189 then 0x817f06c1901bbd103a0d817d06ba0801d5d900006b80000000001f501723000903019020004bc140200272922d80a0208b9b70098e3609e8809801500c20d8000ba00d07b75c2ad7a1c00040e0602c0 else 0xa7b409c000003e04800a882000000001eb4c23a688313046a407800a28608000d56ae0003200001e8ec00fa01a0488001c1c283bb02d000600048003c800007823000026cf40d000100149cbfac38280 else if i<192 then if i<191 then 0x4920001b6034000000b05000d168ad0386e000000173200000680bb00c000000f0000b83d576665680060585a002ce00018383cdc3c9a03c0002525800600010000000035e02001712415f6440626a7 else 0x1705640000000d84006eba007060f91e0008e0aa4120006000000f9157bcb60ead14b00a0ae8600018005c0402ea0cc800d80106cc07583f50037b71b4000340a54296f780c800a3ec003018cc8000 else if i<193 then 0x4683e44000f8602d00c0c5600000002d0084400e56a535400ab416c0360b080d00010001bb002805825e260350000003c0018001001a43bca301008c680168368e018003760003400066dce7c5a0000 else 0x320582ba800004840028000a3728e39c00092018f5f01c0030180828062d40018320074006032002ae7073a0ae4809afe0b1800058e0a41640000500000bf800001a0003dbfa400f5800063e064000
private def w194x208 (i : Nat) : Nat := if i<201 then if i<197 then if i<195 then 0x19182f0801bba0180b000b000003c0000001e000720039c00006781e273aa005c1b07290001a1902c03829000c00d0400388f33d4000037101815f81d50364002c004832cd8400003bb80357783e0 else if i<196 then 0x5006d00016eec03027d20080091cd64000d0037b0001b0022b69e9e2b4e0000e0d82ce830a2e11ea902492d0057001500000f80f8028002806000000002e001c800ac1ea8000ba000063c07bc4062440 else 0x6d400bd920e82a302fc00000ab02104eae0b5f64ba660008117738b9ec0001d201a6a302a5a00211703389c1c0e801c001cd02c0f000002800f01c0016a60f140039b6ca01e00000000000300e200000 else if i<199 then if i<198 then 0x28604800600150380c0035c02412004c707560062024d300c03d600005001e688000cac030001b09c00a020005ca05501b612401f3d17772888d8000f8b000007bc0c003d6b812006f6e0026006a2a else 0x3804481c000022b26007540e0337cf018a735a079b6059808eb5004c00da7616800002c0012b36f021300f8098000068008f6e80746f050020000000016000015040a057672d819f8379025017114b else if i<200 then 0xd90009080700009198cb0002900400401bf2d39a9a80805400060a00001e3fa60567db82800e032028801b7dd10641300240040980573e57406588050018d3f4000381095e1d009e2b81605800562f20 else 0x1028d8d0002efa0f734400000c800d04b40d81cf0039bd0042c83205800f75880f5e60a004000060002c600c1e900120523c7ac046017b0001722a2038526072728800007f49077e004c0000ca806800 else if i<204 then if i<202 then 0xb64b290000038004a0e45d0083686001de847bc000ca01007960013600a0db94006577003a000333e0cb1fb41018000062ca3833c00220f000089100c8bdbe9bd9428001ed40000000000e00004069de else if i<203 then 0x5c0a0642002000000000395a042675301791755000ac6e6d900000000023825b57c000741adb00066c093bdaa79040981c0403426a40001a20d80166300f0408050004861600001ec82e2036a448000 else 0x699e1a07607dac040130000adc40000907054038afa59f440ef000d00e00000805da8e800057c000341500000e81806812464de0039bfe0017aa41c0203d00000008df048000723403017e6000004e0 else if i<206 then if i<205 then 0x8070180303470421f03cc0cb400021e0e800085010989e00380c02800000960281a01bcde020080a79dea6fee80a000196001202710003c0c9c080008048300f3f20000c078196617c5bc7a000300 else 0x78165c5e00b6320d001318234070140022d00de6f800aa8000d80000000c9b84ec03a2001e0000007ad2304c00003383800007c1b60020000b4481003900038869001ab06f46070028f0003de62b8300 else if i<207 then 0xa005b7800007f00b80001d17a9c0000091fc030000186c818468113944005b01db000363b544c3f098090ec5000004089800e00a07b8e00254119f40200030340002fae06c0000008d80040317e04800 else 0x1c000000e002bb00018b8132f0000000600001c05240002100700012c000000505817bbddd00400101b6f817f00c26060a70000000200b80082032003a370005403860744a482b20982106684700000
private def w208x222 (i : Nat) : Nat := if i<215 then if i<211 then if i<209 then 0x7801b9d4a0000e0e01370039702e670032020000f0029503a300009bd940d80000000301cd4aa58f000b3020c00000050000a7c1ef0000510a040336000f56f003000041800002f3e52b600582068000 else if i<210 then 0x38020000088fe0520000030001340000400009bf29e4a80a002de34801c07c7f4435bb004068000abc00361c0fe6600446a479400180b480169818a003800681a000582ec0770000d8019c83d3186c0 else 0x340a05454b800ac83a805140cb8008ac00a033ae801c001bb281e0002a35a000edd5b31b21a8000000157005164edb1f408003200565d0000c0019ba901d0721404364901e01ca80041a20036090015 else if i<213 then if i<212 then 0x182800014016b2af800001800e56afea800c0140d1bcc001e700000c0000e5c20ff007003c09c69a375047ffb36006101c0b026e9023a0938000301b6009848a84076e08ec0f40000c8017322420781b else 0x1404000008252000010002f8024000000000002e42bcf0d146800000012003f60000000300e810002e0006800480005a8116ef6606ee004900016a0d424000040a000ce001d5c80f001e00002e92b20 else if i<214 then 0x81e680004181004c00caced07b800000a480134ebc932cca0000e07340a8000d930e28000630dd02a40ab80203fe100c0068000002560aa196802a05000002695cc10681ce4dd89740015edd803c0a else 0x7d31048f3a0011000150180e052e90140c05008039005804ab000a458006ac040180005043da800d001ebbc1a0cab7044005bd80060430685a1dc0400018030097c26c6ce40001c00000e0000013a80 else if i<218 then if i<216 then 0xfda0001c00172073eca001c5e00003c00c00e3c51fa02b40002ec04500875180000600000d83b4d8360b84607b81506bc02c912044d88001278280da05d00000a5000002e0002e7002c09250200000 else if i<217 then 0x54000440006240901804408805cc0301ffdec00001220658003819b82310522a2246000004000000040018017beea0f8030480002d700c8001000200700002879e00e0002173812000400047a000018 else 0x2d74eb80d427c3d90806612705000000000000030009301606833d01280c48005e3630001c6eb80703ca001dd7b40601407d0169003b21d7fbd0b20024a006c60a02e039e20dcc5e097b8000c890044 else if i<220 then if i<219 then 0x900c60f7800002e0e941c46b9aa02b90000047a3ace40000017060aa383dc001202fc1d2780d000006800188380834024011001000002e0783a000800001f20001707000031d999d2e7880000000 else 0xeb9ba680b0039006580c2b2001c80a807f06414b00080223b003680401b081a09800000012004180281b6be60663600501a06531434150000e4000bd800e020e000750034008181526e401000200040 else if i<221 then 0xbe0005e400bc002981406e40002d6000c0098133e0017b5dc0ccb05000029016c9810000019526b006fe032c02210132001b6240006d0000a020000080c009800001007cc01a497e79d4c5000007a877 else 0xb000c00000a8080f0360002b18ac07180e000014a80400501d5440088000d2d0d7c300e91408e412000030080002c1fd007105f20
private def w0x222 (i : Nat) : Nat := if i<111 then if i<55 then if i<27 then if i<13 then w0x13 i else w13x27 i else if i<41 then w27x41 i else w41x55 i else if i<83 then if i<69 then w55x69 i else w69x83 i else if i<97 then w83x97 i else w97x111 i else if i<166 then if i<138 then if i<124 then w111x124 i else w124x138 i else if i<152 then w138x152 i else w152x166 i else if i<194 then if i<180 then w166x180 i else w180x194 i else if i<208 then w194x208 i else w208x222 i
private def word (i : Nat) : Nat := w0x222 i
private def cell (i : Nat) : Nat := (word (i/128) >>> (5*(i%128)))%32
def keep (p : Nat) : Bool :=
  (cell (0+((p*778336783)%1000000007)%9458) ^^^ cell (9458+((p*22341340)%1000000009)%9458) ^^^ cell (18916+((p*146625205)%998244353)%9458)) == p%31+1
def wheel : Nat := 5116497880918837022610

def trial (p : Nat) : Bool :=
  let g:=p.gcd wheel
  if g≤1 then false else if g<p then true else Core243Event.trialReject p

theorem trial_sound {p : Nat} (yes : trial p=true) : ¬p.Prime := by
  simp only [trial] at yes
  split at yes
  · cases yes
  · rename_i nontrivial
    split at yes
    · rename_i small
      intro prime
      have eq := (prime.dvd_iff_eq (by omega : p.gcd wheel≠1)).mp (Nat.gcd_dvd_left p wheel)
      omega
    · exact Core243Event.trialReject_sound yes

def extraWheel : Nat := 0xa9a891421dd5a3f39d171178a15bcf6503b82f90b682ba79bef31f5e13c6e28951a3df58eabd19f7c4a7acc59049c59dd6f40032ba3305868341a423e8973c33ea31bc45a1720b274fd568a8f646676f56900dae411cb0369b97f92ac8145b993ce8a07cff629b7a480c063fdffcff94c0f1a201c40f0cea2f679231cc6c0be03a2fa2c1f356b843837d9d89023e517d229a34f37ad23c7a7ab33eb286bc0a3d0ee9af51397f7cbd1

def extended (p : Nat) : Bool :=
  let g:=p.gcd extraWheel
  decide (1<g ∧ g<p)

theorem extended_sound {p : Nat} (yes : extended p=true) : ¬p.Prime := by
  obtain ⟨h1,h2⟩:=of_decide_eq_true yes
  intro prime
  have eq := (prime.dvd_iff_eq (by omega : p.gcd extraWheel≠1)).mp (Nat.gcd_dvd_left p extraWheel)
  omega
/-  These divisors come from the archived factor witnesses. A strict proper gcd
    certifies compositeness for every input. -/
def storedFactors : Nat := 0x33255af2142372201ef3b5b982864fc648c7fc1421a2a7fd1ff06a80d5b4fa62e888c79468656673ea7f4beaaba25ebca8bc0c4343d1870c48b29173b5132b83860eb480d4c6e4ba5f37e65413a5394d62eec21d35136bd4c92c57f484db8bc16b9c03173f0f6f68c1224f7aa6ca4fd26e69806e7e74a6701902345d63e4adaff57007fc4e9bc96f6f811d96fde50663be45d2d3b86e06f7f9dc25b4e8e101193297c4805757ed454d619cef19fe3e185cbccfeac216de107ee6b34d7a44ac45d12e9effc39d8beb0c67064ce3545b255ede6354fbe6b8a916a86ce7168bc1027c6955085630a553efb8b80fbc46fddf85ec2e7b7891aab0fd6afae1b038f11ddf9343e06f35b1fa6c1d6d3b6e1fa8ee3a28fb4496e890ae0f164fe57e131222c6b8aa6efe7a7151cb9ce953e53ce07c14205d3c8e5db80503377190e0cb3ffe61d1570a571f932ec6b69394f96e1992d622d74bf6c9680c97a97ab6adf7133ca8c421b5de7802bb6703841a025f15522d4aa63b7eac73def498952b4ab73cd90b3e7640aab4912e54e5855605d554b66976323f35cce8ea0ee52fe91f314c7eb7eef789e949f093c6437889cbef4388a0637a1beff20d053d2a4a023b6c722a318b8d37902bedab8640a747570aa7c35a7eec7c04eec50df77d8e2031065776ad6bc9b03ea99ce7ce5313f2df53089d5aea4ea6ab2b5a7d92cb6903745e8d52de9e65db2f21ffc0070386b7c3ceff3c80bdf3cc88a381bbd3c74122cfe424c37c3c833587892a78cb9c426e84029a888a7f1e2e8416dd1b95a67a1c7c6551ebf6ba798f4aa3fc46b470e41d584dfb780af5f85422d7c60cfb48d45813fa760ad5f34067376fedfce91fef7393955a2163dbfa67cf02de7d662dfb4341c70f0022a722b1e4f52628a90364eae97e0bb0ad42086f96254475202fad074ca73ea85a74159fd8a595d20baf86fd3a351813accfdfe33d9c7997abc18b977a0c146d8da418af9edfc8483fe6693756118d5200607a92b1d77145852023d6f714dc71f3ef6646b510fbb2cad354aa304c6dc9690c9a3216c0be8e40d311608bc9b55d2c37ab8bcecb765734134f8346a719e2b9d9a068f7a67bfe8ce967f1c437c48baa1aff7b33dc5b08d17ae276a19f6175c730b3ecce60110f79fec0f43b17874a9cdd71003f816c27fe901d7ca2afef5c533c306e465ea9de16cc589ac2e6ac9d599c2a1b19baa228bada0323294535f47dcc6093ab15f3ea5ded7840ef3811235e1d9eb8162369d6939d4168f0125c34231d2cf33bc12fcf0925c26e804778df19b9f045ce3087a52b9cc558a617d24ecfd28b9171860b9e6b144446b3a74f06b0275b653352e8b704d84f28e6ce7401693aa032cdf3c5837de2ddc949b257215dd35eb5e0a67050e8c6d8cfa565f40491b980a05b9aba5a17e63478a98c65b82244d7dc60d69cdba29ee17b1410fa5239274217972e24879756e8f2a7d2d8465daf1ca82e146738ed9036b16ee1f11de43eec727493cc7a8b0f0b46c1597907213426e84e5c64bb5e2af7b5a2117d47fa2ada7dfb6131013ff3e681e0253b8b31dbb6c6f50e041f063946a71a3514d43d04fb4d80e97e0ad09b8ac80def916e9fd8917b6096f416b67211ef2fcb011bea662e974c8bde511564c226ce2c321e9f7234d6c900ec9d7207fc30371cc19170cb5d2b8bda60aaa8ce3dc213d26c32f45a024ec3ec78fabaa4cdd07868ec29c9db71c947c541845c1e792a4ce0d5e01defc949abdf0d0e622ab91792b9fd2f60e9fa8a3b1537e06e651cd7af2e0f98485c768b9ad25b4927238f9b020d2bd1643c897ed74befcea5d13fea885a57c191aaaf1abb675920a74d741b3d22e0377483de539ec59e3bace15b7a11efdc80b24189ce42326cee5508660ff8c6ddf289a14167fa238f65f0730e233aba431744b546648905c2de6dd5c45000537e408ad3b700b0b7a14163c83c4d2e913b95646ba066d9b9b0036f1187aeccde438e9d1806d25c324d73252b62cd861a60f424c96eb97f9cff3d54fc95a5554fb57f2c5b20dec122919f0c16b85ef8f6d642c4ae7df5169df3d2ad427fea8691330e742dce494edc5dc5c5dadaeb131babe2210898e311fd16ed0a209353eb2ad5885a2e8f82735fddca1745d67a69e8acc24d13a152d16fefdf9e8341173f25bba5113144b0d66b49c5492d2109105637a5f019a9acea435cc9daca2913a3e200fa16fe56cdbe008940389fe2776dac7110dc04573d8c3b43fee0d4557d051908b6ba694e1f5bc5f2d19076d471847dc6443b0a2315df74bc6925c29a59490f115230e352c6cc23117d454389fc3ded238d5af8e57e710aefac58a8d198986f5ce17b0fd9e0d5390bcbfa33c6748be04d2159943be8ac56f718f8471aa9edb2f600e2220f5a992f559acdcc1140c9ee2c53ce8e74a2fc36956fcd0a06b8e3583bed804904166330702752c1e1763e72513c61357a0586f3bb3b05373b65878b170abae193cdb79f2987686669fd3dd3a5a9996a35770473f2b475d3b8b1d7ee9f4761be5b1afeb54e42f0c4c6337c06561512351c8c7c35a6e4484dde92f68679a55de5b42e9cc81af369d6a71299a9f4e8a07e2d61a4825585ab8d16521675dae8be541798caf6d9cb3d1ff6fd629c2be244a059fc1c6a32251c4f6f85719c23a10ec055fd46706cc79b09b3ba29eba271

def hasFactor (p : Nat) : Bool :=
  let d := p.gcd storedFactors
  decide (1 < d ∧ d < p)

theorem hasFactor_sound {p : Nat} (h : hasFactor p = true) : ¬ p.Prime := by
  obtain ⟨large,small⟩ := of_decide_eq_true h
  intro hp
  have eq := (hp.dvd_iff_eq (by omega : p.gcd storedFactors ≠ 1)).mp (Nat.gcd_dvd_left p storedFactors)
  omega
end PP77Admissibility

def excludesComposite (p : Nat) : Bool :=
  if PP77Admissibility.trial p then true else
  if PP77Admissibility.keep p then false else
  if PP77Admissibility.extended p then true else
  if PP77Admissibility.hasFactor p then true else
  Core243Event.fermatReject 32 p 2 || Core243Event.fermatReject 32 p 3

theorem excludesComposite_sound {p : Nat} (h : excludesComposite p=true) : ¬p.Prime := by
  unfold excludesComposite at h
  split at h
  · exact PP77Admissibility.trial_sound (by assumption)
  · split at h
    · cases h
    · split at h
      · exact PP77Admissibility.extended_sound (by assumption)
      · split at h
        · exact PP77Admissibility.hasFactor_sound (by assumption)
        · rcases Bool.or_eq_true_iff.mp h with h | h <;> exact Core243Event.fermatReject_sound h


def choices (present : Bool) (s : Node) (lo hi : ℕ) : List ℕ :=
  let ps := Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes
  (ps.filter (fun p => !(excluded present).contains p && validShape s.parts p && !excludesComposite p)).insertionSort (· ≤ ·)

def slotFloor (choices : List ℕ) (first hi child : ℕ) : ℕ :=
  let known := (choices.find? (fun p => (p+1)%child==0)).getD (max (2*child-1) (hi+1))
  min known (2*child*first-1)

def smoothList (choices : List ℕ) (openPrimes : List ℕ) (j : ℕ) : List ℕ :=
  choices.filter (fun p => valuation 3 128 (p+1)==j && !openPrimes.any (fun r => (p+1)%r==0))

def smoothCap (choices : List ℕ) (s : Node) (hi : ℕ) (v : Ratio) (j : ℕ) : Ratio :=
  let needed := s.parts.count j
  if needed==0 then v else
    let used := (smoothList choices s.openPrimes j).take needed
    let far := max (hi+1) (2*3^j-1)
    let after := used.foldl includePath v
    (List.replicate (needed-used.length) far).foldl includePath after

def cap (ps : List ℕ) (s : Node) (first hi : ℕ) : Ratio :=
  let start := mersenneTail first
  let slots := s.openPrimes.foldl (fun v r => includePath v (slotFloor ps first hi r)) start
  [1,2,3,4,5].foldl (smoothCap ps s hi) slots

def after (s : Node) (p : ℕ) : Node :=
  let k := valuation 2 128 (p+1)
  let j := valuation 3 128 (p+1)
  let d := (p+1)/2^k
  ⟨(s.openPrimes.filter (fun r => (p+1)%r != 0)) ++ [p], s.parts.erase j,
    s.denominator/d*p, s.twos+k, p+1⟩

def run (present : Bool) : ℕ → Node → Bool
  | 0, _ => false
  | fuel+1, s =>
    let N := 2^s.twos
    let D := s.denominator
    if 2*D≤N then true else
    if threshold*(2*D-N)≤N then false else
    let hi := ceiling s
    let lo := floor s
    if hi+1 ≥ 2^128 then false else
    if hi<lo then true else
    let ps := choices present s lo hi
    match ps with
    | [] => true
    | first::_ =>
      let v := cap ps s first hi
      if N*v.numerator*(threshold+1) < D*v.denominator*(2*threshold) then true else
      ps.all (fun p => run present fuel (after s p))

def start (present : Bool) (parts : List ℕ) : Node :=
  if present then ⟨[37],parts,2310687,22,4⟩ else ⟨[19,23,31],parts,282007899,29,4⟩

end OMA.ElevenCensusReplay

/- The exact C++ finite search interval for any genuine remaining set.

The horizon and its analytic proof are the census team's geometric forest
bound, based on the path method in PR #42675.
The final theorem specializes it to the integer state invariant and proves
the lower endpoint from the same state equation.
-/

namespace OMA.ElevenPartitionWindow
open ElevenHorizon
open ElevenForest

theorem next_prime_le_horizon (H D N b : ℕ) (O T : Finset ℕ)
    (hd : 0<D) (hH : 0<H) (hn : 0<N) (gap : (H+1)*N < 2*H*D)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p) (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∣ p'+1 → p=p')
    (hcost : (T.filter (fun p => 3 ∣ p+1)).card ≤ b)
    (weight : 2*(D:ℚ)*(H:ℚ)/((H:ℚ)+1) ≤ N*∏ p∈T, AW p) :
    ∃ p∈T, p ≤ horizon H D N (O.card+b) := by
  classical
  let h := O.card+b
  let C := horizon H D N h
  let G := 2*H*D-(H+1)*N
  have big : 4*G < (C+1)*G := calc
    _ ≤ 4*(2*H*D) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ ≤ (2*h+4)*(2*H*D) := Nat.mul_le_mul_right _ (by omega)
    _ < (C+1)*G := horizon_mul H D N h gap
  have bound : 4<C+1 := Nat.lt_of_mul_lt_mul_right big
  by_contra! none
  have cap := geometric_far_weight O T C b (by omega) hO hT hdis hchildren hunique hcost none
  apply (not_lt_of_ge weight) (no_solution_beyond H D N h hd hH hn gap _ ?_)
  change _ ≤ (((C:ℚ)+1+1)/((C:ℚ)+1-1))^h * (((C:ℚ)+1)/((C:ℚ)+1-4))
  rw [show (C:ℚ)+1-1 = C by ring,show (C:ℚ)+1+1 = C+2 by ring,
    show (C:ℚ)+1-4 = C-3 by ring]
  exact cap

end OMA.ElevenPartitionWindow

namespace OMA.ElevenPartitionBridge
open Finset

theorem least_in_window {a z b H : ℕ} {O S : Finset ℕ} (state : State a z b O S)
    (Hpos : 0<H) (Hle : H≤2^a) (small : b≤5)
    (gap : (H+1)*2^z < 2*H*denominator b O) :
    ∃ p∈S, (∀ q∈S,p≤q) ∧ 2^z/(2*denominator b O-2^z) < p ∧
    p ≤ ElevenHorizon.horizon H (denominator b O) (2^z) (O.card + recipients (partition S)) := by
  let D := denominator b O
  let N := 2^z
  have hd : 0<D := by
    exact Nat.mul_pos (by positivity) (Finset.prod_pos fun q hq => (state.old q hq).1.pos)
  have hn : 0<N := by dsimp [N]; positivity
  have nexp : (2:ℕ)^(a+1)=2*2^a := by rw [pow_succ,Nat.mul_comm]
  have E : (2^a+1)*N*(∏ q∈S,(q+1)) = 2*2^a*D*(∏ q∈S,q) := by
    simpa only [nexp] using state.balance
  obtain ⟨lo,hi⟩ := ElevenCensusState.from_integer_balance H (2^a) N D S Hle hd
    (fun q hq => (state.future q hq).1.pos) E
  have same : ∏ q∈S,ElevenCensusState.W q = ∏ q∈S,ElevenForest.AW q := by
    apply Finset.prod_congr rfl
    intro q hq
    have qpos : (0:ℚ)<q := by exact_mod_cast (state.future q hq).1.pos
    unfold ElevenCensusState.W ElevenForest.AW
    field_simp
  have costs := recipient_count S (bounded_cost (state.total.le.trans small))
  have gr := graph state
  rw [same] at lo
  obtain ⟨q,hq,qhi⟩ := OMA.ElevenPartitionWindow.next_prime_le_horizon H D N (recipients (partition S)) O S
    hd Hpos hn gap state.old state.future state.disjoint gr.1 gr.2.1 costs.symm.le lo
  have nonempty : S.Nonempty := ⟨q,hq⟩
  let p := S.min' nonempty
  have hp : p∈S := S.min'_mem nonempty
  have lq : ∀r∈S,p≤r := fun _ hr => S.min'_le _ hr
  refine ⟨p,hp,lq,?_,(lq q hq).trans qhi⟩
  have wp (r : ℕ) (hr : r∈S) : 1≤ElevenCensusState.W r := by
    have rp : (0:ℚ)<r := by exact_mod_cast (state.future r hr).1.pos
    unfold ElevenCensusState.W
    apply (le_div_iff₀ rp).mpr
    linarith
  have tail : 1 ≤ ∏r∈S.erase p,ElevenCensusState.W r :=
    Finset.one_le_prod fun r hr => wp r (mem_of_mem_erase hr)
  have N0 : 0≤(N:ℚ) := by positivity
  have weight : (N:ℚ)*ElevenCensusState.W p < 2*D := by
    rw [← Finset.mul_prod_erase S ElevenCensusState.W hp,←mul_assoc] at hi
    exact (le_mul_of_one_le_right (mul_nonneg N0 (by linarith [wp p hp])) tail).trans_lt hi
  have pp : (0:ℚ)<p := by exact_mod_cast (state.future p hp).1.pos
  unfold ElevenCensusState.W at weight
  rw [←mul_div_assoc] at weight
  have bound := (div_lt_iff₀ pp).mp weight
  apply ElevenCensusState.lower_prime
  exact_mod_cast bound

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

/-  Every genuine state with positive gap has a genuine next choice. It passes the
interval, fixed-prime, exact partition, factorization, and exact-division tests.
The final conjunct preserves the lower endpoint for the recursive call. -/
theorem next_choice {a z b H first : ℕ} {O S fixed : Finset ℕ} (state : State a z b O S)
    (Hpos : 0<H) (Hle : H≤2^a) (small : b≤5) (gap : (H+1)*2^z < 2*H*denominator b O)
    (floor : ∀p∈S, first≤p) (exc : Disjoint fixed S) :
    ∃ p∈S, p.Prime ∧ p∉fixed ∧
      max first (2^z/(2*denominator b O-2^z)+1) ≤ p ∧
      p ≤ ElevenHorizon.horizon H (denominator b O) (2^z) (O.card+recipients (partition S)) ∧
      0<(p+1).factorization 2 ∧ used p ⊆ O ∧
      p+1=2^(p+1).factorization 2 * oddPart p ∧ cost p≤5 ∧
      (cost p=0 ∨ 0<count S (cost p)) ∧
      (∀ j, count (S.erase p) j = count S j - if cost p=j then 1 else 0) ∧
      oddPart p∣denominator b O ∧
      (denominator b O/oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) ∧
      State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) ∧
      Disjoint fixed (S.erase p) ∧ (∀ q∈S.erase p,p+1≤q) := by
  obtain ⟨p,hp,least,lo,hi⟩ := least_in_window state Hpos Hle small gap
  obtain ⟨two,sub,shape,div,den,next⟩ := advance state hp least
  refine ⟨p,hp,(state.future p hp).1,fun hh => Finset.disjoint_left.mp exc hh hp,
    max_le (floor p hp) (by omega),hi,two,sub,shape,bounded_cost (state.total.le.trans small) p hp,
    Or.inr (count_pos hp),erase_count hp,div,den,next,?_,?_⟩
  · exact Finset.disjoint_left.mpr fun _ hf hs => Finset.disjoint_left.mp exc hf (mem_of_mem_erase hs)
  · intro q hq
    obtain ⟨ne,hqs⟩ := mem_erase.mp hq
    have := least q hqs
    omega

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

/-  The finite supplier list contains the least genuine remaining prime.
The list may use any duplicate-free enumeration of the open set. -/
theorem mem_candidates {a z b p lo hi K : ℕ} {O S : Finset ℕ}
    (state : State a z b O S) (hp : p∈S) (least : ∀q∈S,p≤q)
    (opens : List ℕ) (nd : opens.Nodup) (rep : opens.toFinset=O)
    (low : lo≤p) (high : p≤hi) (hk : hi+1≤2^K) :
    p∈Core243Event.candidates K b (lo-1) hi opens := by
  obtain ⟨two,sub,shape,_,_,_⟩ := advance state hp least
  let choose := fun c => decide (c∈used p)
  have selected : (opens.filter choose).toFinset=used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,choose,decide_eq_true_eq]
    refine ⟨And.right,fun hc => ⟨?_,hc⟩⟩
    exact List.mem_toFinset.mp (rep ▸ sub hc)
  have prodEq : (opens.filter choose).prod = ∏c∈used p,c := by
    have h := List.prod_toFinset id (List.Nodup.filter choose nd)
    simpa only [selected,List.map_id_fun,id_eq] using h.symm
  have p5 := (state.future p hp).2
  have max2 : (p+1).factorization 2≤K :=
    Nat.factorization_le_of_le_pow ((Nat.succ_le_succ high).trans hk)
  have max3 := (Finset.single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hp).trans state.total.le
  have positive (c : ℕ) (hc : c∈opens) : 0<c := by
    have ho : c∈O := rep ▸ List.mem_toFinset.mpr hc
    exact (state.old c ho).1.pos
  apply Core243Event.candidate_of_form choose positive two max2 max3 (by omega) high
  simpa only [oddPart,mul_assoc,prodEq] using shape

/-  Interface for a finite certificate at the C++ floor and horizon. A
genuine successor survives fixed-prime exclusions, has a valid updated state,
and gives the lower endpoint for the next recursive call. -/
theorem next_listed {a z b H first K lo hi : ℕ} {O S fixed : Finset ℕ}
    (state : State a z b O S) (Hpos : 0<H) (Hle : H≤2^a) (small : b≤5)
    (gap : (H+1)*2^z < 2*H*denominator b O) (floor : ∀p∈S,first≤p)
    (exc : Disjoint fixed S) (opens : List ℕ) (nd : opens.Nodup) (rep : opens.toFinset=O)
    (lower : lo=max first (2^z/(2*denominator b O-2^z)+1))
    (upper : hi=ElevenHorizon.horizon H (denominator b O) (2^z) (O.card+recipients (partition S)))
    (hk : hi+1≤2^K) :
    ∃ p ∈ Core243Event.candidates K b (lo-1) hi opens, p∈S ∧ p.Prime ∧ p∉fixed ∧
      (cost p=0 ∨ 0<count S (cost p)) ∧
      State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) ∧
      Disjoint fixed (S.erase p) ∧ (∀ q∈S.erase p,p+1≤q) := by
  obtain ⟨p,hp,pr,allowed,loP,hiP,_,_,_,_,slot,_,_,_,step,still,ordered⟩ :=
    next_choice state Hpos Hle small gap floor exc
  have least (q : ℕ) (hq : q∈S) : p≤q := by
    by_cases e : q=p
    · omega
    · have := ordered q (mem_erase.mpr ⟨e,hq⟩)
      omega
  refine ⟨p,mem_candidates state hp least opens nd rep (lower ▸ loP) (upper ▸ hiP) hk,
    hp,pr,allowed,slot,step,still,ordered⟩

end OMA.ElevenPartitionBridge

/- Per-node soundness of the numerical remaining-weight test in the two exponent-eleven
censuses. Candidate records retain the successor's exact power of three and spent ordinary
primes. The primality filter may admit composites. -/
namespace OMA.ElevenRemainingWeight
open Finset ElevenForest ElevenPartitionBridge
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

structure Entry where
  p : ℕ
  j : ℕ
  spent : Finset ℕ
deriving DecidableEq

def entry (p : ℕ) : Entry := ⟨p,cost p,used p⟩
def ordered (es : List Entry) := es.Pairwise fun e f => e.p ≤ f.p

/-  Sorting and interval facts plus completeness only for future primes with no future child. -/
structure Catalog (O S : Finset ℕ) (es : List Entry) (C : ℕ) : Prop where
  order : ordered es
  bounds : ∀ e∈es, 2≤e.p ∧ e.p≤C
  cover : ∀ p∈S, p≤C → used p ⊆ O → entry p ∈ es

def smoothList (es : List Entry) (j : ℕ) :=
  (es.filter fun e => decide (e.spent=∅ ∧ e.j=j)).map Entry.p

def smoothFloor (C j : ℕ) := max (C+1) (2*3^j-1)

/-  The smallest retained entry is a lower bound for every future prime: the actual
least prime has only old children and the global horizon places it in the catalog. -/
theorem first_lower {a z b : ℕ} {O S : Finset ℕ} {e : Entry} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S (e::es) C) (within : ∃p∈S,p≤C) :
    ∀q∈S,e.p≤q := by
  obtain ⟨p,hp,hi⟩ := within
  let u := S.min' ⟨p,hp⟩
  have hu : u∈S := S.min'_mem _
  have least (q) (hq : q∈S) : u≤q := S.min'_le _ hq
  obtain ⟨pr,p5⟩ := st.future _ hu
  have listed := cat.cover _ hu ((least _ hp).trans hi) (least_consumes_open hu least pr p5 (graph st).1)
  have eu : e.p≤u := by
    rcases List.mem_cons.mp listed with eq|mem
    · exact le_of_eq (congrArg Entry.p eq.symm)
    · exact (List.pairwise_cons.mp cat.order).1 _ mem
  exact fun q hq => eu.trans (least _ hq)

/-  The exact three factors in the C++ per-node comparison, with the real multiplicities,
including missing recipients and suppliers beyond the horizon. -/
end OMA.ElevenRemainingWeight

/- Equality of the executable per-node rational weight and the graph bound. -/
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge
open ElevenCensusReplay
abbrev E := ElevenRemainingWeight.Entry
abbrev Cata := ElevenRemainingWeight.Catalog

def tag (s : Node) (p : ℕ) : E :=
  ⟨p,valuation 3 128 (p+1),(s.openPrimes.filter (fun r => (p+1)%r==0)).toFinset⟩

def val (v : Ratio) : ℚ := (v.numerator:ℚ)/v.denominator
private theorem cap_take (f n : ℕ) (l : List ℕ) :
    ((l.take n).map BW).prod * BW f^(n-(l.take n).length)=rootCap f n l := by
  induction n generalizing l with
  | zero => simp [rootCap]
  | succ n ih =>
    cases l with
    | nil => simp [rootCap]
    | cons x l => simpa [rootCap,mul_assoc] using congrArg (BW x * ·) (ih l)

end OMA.ElevenReplayCap

/- Soundness of the sorted candidate catalog at every admissible search node. -/
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay

private theorem old_shape {a z b : ℕ} {s : Node} {S : Finset ℕ}
    {p lo hi : ℕ} (st : State a z b s.openPrimes.toFinset S)
    (nd : s.openPrimes.Nodup) (hp : p∈S) (old : used p ⊆ s.openPrimes.toFinset)
    (lp : lo≤p) (high : p≤hi) (limit : hi+1<2^128) :
    p∈Core243Event.candidates 128 b (lo-1) hi s.openPrimes := by
  let choose := fun c => decide (c∈used p)
  have selected : (s.openPrimes.filter choose).toFinset=used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,choose,decide_eq_true_eq]
    exact ⟨And.right,fun hc => ⟨List.mem_toFinset.mp (old hc),hc⟩⟩
  have prodEq : (s.openPrimes.filter choose).prod = ∏c∈used p,c := by
    have h := List.prod_toFinset id (List.Nodup.filter choose nd)
    simpa only [selected,List.map_id_fun,id_eq] using h.symm
  obtain ⟨pr,p5⟩ := st.future p hp
  have odd := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have twos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
  have max2 : (p+1).factorization 2≤128 :=
    Nat.factorization_le_of_le_pow ((Nat.succ_le_succ high).trans limit.le)
  have max3 := (Finset.single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hp).trans st.total.le
  apply Core243Event.candidate_of_form choose (fun c hc => (st.old c (List.mem_toFinset.mpr hc)).1.pos)
    twos max2 max3 (by omega) high
  simpa only [prodEq] using candidate_shape ((graph st).2.2 p hp)

private theorem true_tag {a z b : ℕ} {s : Node} {S : Finset ℕ} {p : ℕ}
    (st : State a z b s.openPrimes.toFinset S) (limit : p+1<2^128)
    (old : used p ⊆ s.openPrimes.toFinset) : tag s p = ElevenRemainingWeight.entry p := by
  have k : valuation 3 128 (p+1) = cost p :=
    valuation_correct Nat.prime_three _ _ (by omega) (limit.trans_le (Nat.pow_le_pow_left (by decide) 128))
  have spent : (s.openPrimes.filter (fun r => (p+1)%r==0)).toFinset = used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,beq_iff_eq]
    constructor
    · rintro ⟨ho,d⟩
      obtain ⟨pr,c5⟩ := st.old c (List.mem_toFinset.mpr ho)
      exact used_iff.mpr ⟨pr,by omega,by omega,Nat.dvd_of_mod_eq_zero d⟩
    · intro hc
      exact ⟨List.mem_toFinset.mp (old hc),Nat.mod_eq_zero_of_dvd (used_iff.mp hc).2.2.2⟩
  simp [tag,ElevenRemainingWeight.entry,k,spent]

theorem choices_catalog {present : Bool} {a z lo hi : ℕ} {s : Node} {S : Finset ℕ}
    (st : State a z s.parts.sum s.openPrimes.toFinset S) (nd : s.openPrimes.Nodup)
    (lo2 : 2≤lo) (lower : ∀p∈S,lo≤p) (limit : hi+1<2^128)
    (survives : ∀p∈S, p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes →
      p+1<2^128 → p∈choices present s lo hi) :
    Cata s.openPrimes.toFinset S ((choices present s lo hi).map (tag s)) hi := by
  constructor
  · apply List.pairwise_map.mpr
    apply List.pairwise_insertionSort
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    simp only [choices,List.mem_insertionSort,List.mem_filter] at hp
    have range := of_decide_eq_true (List.mem_filter.mp hp.1).2
    change 2≤p ∧ p≤hi
    omega
  · intro p hp hhi old
    have short : p+1<2^128 := by omega
    rw [←true_tag st short old]
    exact List.mem_map_of_mem (survives p hp (old_shape st nd hp old (lower _ hp) hhi limit) short)

end OMA.ElevenReplayCap

/- Soundness of the exact integer replay for the exponent-eleven balance. -/
namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-  Connect the executable node to the actual finite set of unexpanded primes. -/
structure Realizes (present : Bool) (a : ℕ) (s : Node) (S : Finset ℕ) : Prop where
  state : State a s.twos s.parts.sum s.openPrimes.toFinset S
  den : s.denominator = denominator s.parts.sum s.openPrimes.toFinset
  nodup : s.openPrimes.Nodup
  noZero : 0∉s.parts
  counts : ∀ j, 0<j → s.parts.count j = count S j
  small : s.parts.sum≤5
  lower : ∀p∈S,s.first≤p
  fixed : Disjoint (excluded present).toFinset S
  first_two : 2 ≤ s.first

private theorem parts_length (l : List ℕ) (noZero : 0∉l) (small : l.sum≤5) :
    l.length = l.count 1 + l.count 2 + l.count 3 + l.count 4 + l.count 5 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have hit : p∈p::l := by simp
    have pos : p≠0 := fun h => noZero (h ▸ hit)
    have le := (List.le_sum_of_mem hit).trans small
    have rest := ih (fun h => noZero (List.mem_cons_of_mem _ h)) (by simpa using
      (show p+l.sum≤5 from small) |> fun h => (by omega : l.sum≤5))
    have cases : p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl <;> simp [rest] <;> omega

theorem length_eq {present a s S} (r : Realizes present a s S) :
    s.parts.length = recipients (partition S) := by
  rw [parts_length s.parts r.noZero r.small]
  simp only [recipients,partition]
  rw [r.counts 1 (by decide),r.counts 2 (by decide),r.counts 3 (by decide),r.counts 4 (by decide),
      r.counts 5 (by decide)]

private theorem open_length {xs : List ℕ} (h : xs.Nodup) : xs.toFinset.card = xs.length := by
  rw [List.card_toFinset,List.Nodup.dedup h]

theorem cap_gap {N D : ℕ} (gap : N<threshold*(2*D-N)) :
    (threshold+1)*N<2*threshold*D := by
  have eq : threshold*(2*D-N) = threshold*(2*D)-threshold*N := Nat.mul_sub _ _ _
  rw [eq] at gap
  have same : 2*threshold*D=threshold*(2*D) := by ring
  rw [same, Nat.add_mul, one_mul]
  omega

theorem interval_ceiling {present a s S} (r : Realizes present a s S) :
    ceiling s = ElevenHorizon.horizon threshold (denominator s.parts.sum s.openPrimes.toFinset)
      (2^s.twos) (s.openPrimes.toFinset.card + recipients (partition S)) := by
  have balance : threshold*(2*s.denominator-2^s.twos)-2^s.twos =
      2*threshold*s.denominator-(threshold+1)*2^s.twos := by
    rw [Nat.mul_sub,Nat.add_mul,one_mul]
    have eq : 2*threshold*s.denominator=threshold*(2*s.denominator) := by ring
    omega
  rw [← r.den,open_length r.nodup,←length_eq r]
  simp only [ceiling,ElevenHorizon.horizon,balance]
  ac_rfl

private theorem shape_ok {present a s S p} (r : Realizes present a s S) (hp : p∈S)
    (limit : p+1<2^128) : validShape s.parts p=true := by
  have large : p+1<3^128 := limit.trans_le (Nat.pow_le_pow_left (by decide : 2≤3) _)
  have v := valuation_correct Nat.prime_three 128 (p+1) (by omega) large
  simp only [validShape,v]
  by_cases e : cost p=0
  · simp [cost] at e
    simp [e]
  · have n := count_pos hp
    have mem := List.count_pos_iff.mp (by rw [r.counts (cost p) (by omega)]; exact n)
    simp [show (p+1).factorization 3 ∈ s.parts from mem]

theorem choice_mem {present a s S p lo hi} (r : Realizes present a s S) (hp : p∈S)
    (raw : p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes)
    (limit : p+1<2^128) : p∈choices present s lo hi := by
  have excludedP : p∉excluded present := fun hx => Finset.disjoint_left.mp r.fixed (List.mem_toFinset.mpr hx) hp
  have composite : excludesComposite p=false := Bool.eq_false_iff.mpr fun bad =>
    excludesComposite_sound bad (r.state.future p hp).1
  have ef : (excluded present).contains p=false := by simpa using excludedP
  simpa only [choices,List.mem_insertionSort,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] using
    (show p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes ∧
      ((excluded present).contains p=false ∧ validShape s.parts p=true) ∧ excludesComposite p=false from
      ⟨raw,⟨ef,shape_ok r hp limit⟩,composite⟩)

theorem next_live {present a s S} (r : Realizes present a s S) (ha : 262≤a)
    (_upper : 2^s.twos<2*s.denominator) (gap : 2^s.twos<threshold*(2*s.denominator-2^s.twos))
    (limit : ceiling s+1<2^128) :
    ∃p∈choices present s (floor s) (ceiling s), p∈S ∧ (∀q∈S,p≤q) ∧ p+1<2^128 := by
  have Hle : threshold≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha
  obtain ⟨p,raw,hp,_,_,_,_,_,ordered⟩ := next_listed r.state (Nat.two_pow_pos _ : 0<threshold) Hle r.small
    (r.den ▸ cap_gap gap) r.lower r.fixed s.openPrimes r.nodup rfl
    (show floor s = _ by simp only [floor,r.den]) (interval_ceiling r) limit.le
  have high : p≤ceiling s := (of_decide_eq_true (List.mem_filter.mp raw).2).2
  have short : p+1<2^128 := by omega
  refine ⟨p,choice_mem r hp raw short,hp,?_,short⟩
  intro q hq
  by_cases e : q=p
  · omega
  · have := ordered q (mem_erase.mpr ⟨e,hq⟩)
    omega

end OMA.ElevenReplaySound

namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-  The only analytic pruning input to the recursive soundness theorem.
The cap ratio is cross-multiplied to allow a zero denominator. -/
private theorem erase_sum {present a s S p} (r : Realizes present a s S) (hp : p∈S) :
    (s.parts.erase (cost p)).sum = s.parts.sum-cost p := by
  by_cases z : cost p=0
  · simp [z,List.erase_of_not_mem r.noZero]
  · have mem := List.count_pos_iff.mp (by rw [r.counts (cost p) (by omega)]; exact count_pos hp)
    have h := (List.perm_cons_erase mem).sum_eq
    simp only [List.sum_cons] at h
    omega

theorem after_realizes {present a s S p} (r : Realizes present a s S) (hp : p∈S)
    (least : ∀q∈S,p≤q) (limit : p+1<2^128) :
    Realizes present a (after s p) (S.erase p) := by
  have v2 := valuation_correct Nat.prime_two 128 (p+1) (by omega) limit
  have v3 := valuation_correct Nat.prime_three 128 (p+1) (by omega)
    (limit.trans_le (Nat.pow_le_pow_left (by decide : 2≤3) _))
  obtain ⟨_,_,shape,_,denStep,step⟩ := advance r.state hp least
  have dEq : (p+1)/2^((p+1).factorization 2) = oddPart p :=
    Nat.div_eq_of_eq_mul_right (by positivity) shape
  let keep := fun q => (p+1)%q != 0
  have openSet :
      ((s.openPrimes.filter keep) ++ [p]).toFinset = insert p (s.openPrimes.toFinset \ used p) := by
    ext q
    simp only [List.mem_toFinset,List.mem_append,List.mem_filter,List.mem_singleton,
      mem_insert,mem_sdiff,keep,bne_iff_ne]
    by_cases hq : q∈s.openPrimes
    · obtain ⟨pr,q5⟩ := r.state.old q (List.mem_toFinset.mpr hq)
      have eq : q∈used p ↔ (p+1)%q=0 := by
        rw [used_iff]
        exact ⟨fun h => Nat.mod_eq_zero_of_dvd h.2.2.2,
          fun h => ⟨pr,by omega,by omega,Nat.dvd_of_mod_eq_zero h⟩⟩
      simp [hq,eq,or_comm]
    · simp [hq]
  have nextSum : ((after s p).parts).sum = s.parts.sum-cost p := by
    simpa only [after,v3] using erase_sum r hp
  have nextOpens : (after s p).openPrimes.toFinset = insert p (s.openPrimes.toFinset \ used p) := openSet
  have nextTwos : (after s p).twos = s.twos+(p+1).factorization 2 := by simp only [after,v2]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [nextTwos,nextSum,nextOpens] using step
  · rw [nextSum,nextOpens]
    simpa only [after,v2,dEq,r.den] using denStep
  · change (s.openPrimes.filter keep ++ [p]).Nodup
    rw [List.nodup_append_comm]
    simp only [List.singleton_append,List.nodup_cons,List.mem_filter,not_and]
    exact ⟨fun hx => (Finset.disjoint_left.mp r.state.disjoint (List.mem_toFinset.mpr hx) hp).elim,
      r.nodup.filter keep⟩
  · exact fun h => r.noZero (List.mem_of_mem_erase h)
  · intro j hj
    simp only [after,v3,List.count_erase,beq_iff_eq,r.counts j hj,erase_count hp]
  · rw [nextSum]
    exact (Nat.sub_le _ _).trans r.small
  · intro q hq
    change p+1≤q
    obtain ⟨ne,mem⟩ := mem_erase.mp hq
    have := least q mem
    omega
  · exact Finset.disjoint_left.mpr fun _ hf hs => Finset.disjoint_left.mp r.fixed hf (mem_of_mem_erase hs)
  · change 2≤p+1
    have := (r.state.future p hp).2
    omega

end OMA.ElevenReplaySound

namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

theorem weight_bounds {present a s S} (r : Realizes present a s S) (ha : 262≤a) :
    2*(s.denominator:ℚ)*threshold/((threshold:ℚ)+1) ≤
        (2^s.twos:ℕ)*(∏p∈S,ElevenForest.AW p) ∧
    (2^s.twos:ℕ)*(∏p∈S,ElevenForest.AW p) < 2*s.denominator := by
  have Hle : threshold≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha
  have Dpos : 0<s.denominator := by
    rw [r.den]
    exact Nat.mul_pos (by positivity) (Finset.prod_pos (fun c hc => (r.state.old c hc).1.pos))
  have nexp : (2:ℕ)^(a+1)=2*2^a := by rw [pow_succ,Nat.mul_comm]
  have E : (2^a+1)*2^s.twos*(∏q∈S,(q+1))=2*2^a*s.denominator*(∏q∈S,q) := by
    simpa only [r.den,nexp] using r.state.balance
  have w := ElevenCensusState.from_integer_balance threshold (2^a) (2^s.twos) s.denominator S Hle Dpos
    (fun q hq => (r.state.future q hq).1.pos) E
  have same : ∏q∈S,ElevenCensusState.W q = ∏q∈S,ElevenForest.AW q := by
    apply Finset.prod_congr rfl
    intro q hq
    have qpos : (0:ℚ)<q := by exact_mod_cast (r.state.future q hq).1.pos
    unfold ElevenCensusState.W ElevenForest.AW
    field_simp
  simpa only [same] using w

theorem below_two {present a s S} (r : Realizes present a s S) (ha : 262≤a) :
    2^s.twos<2*s.denominator := by
  have weight : (1:ℚ)≤∏p∈S,ElevenForest.AW p := by
    apply Finset.one_le_prod
    intro p _
    unfold ElevenForest.AW
    exact le_add_of_nonneg_right (by positivity)
  have h := (le_mul_of_one_le_right (show (0:ℚ)≤((2^s.twos:ℕ):ℚ) by positivity) weight).trans_lt
    (weight_bounds r ha).2
  exact_mod_cast h

end OMA.ElevenReplaySound

/-  A faster rational upper bound for each of the four remaining distributions. -/
namespace OMA.ElevenRemainingWeight
open Finset ElevenForest ElevenPartitionBridge
end OMA.ElevenRemainingWeight
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay
private theorem rapid_inc_val (v : Ratio) {p : ℕ} (hp : 1≤p) :
    val (includePath v p)=val v * BW p := by
  simp [val,includePath,BW,Nat.cast_sub hp,div_mul_div_comm]

private theorem rapid_fold_factor {α : Type} (xs : List α) (step : Ratio → α → Ratio) (f : α → ℚ)
    (h : ∀v,∀x∈xs,val (step v x)=val v*f x) (v : Ratio) :
    val (xs.foldl step v)=val v*(xs.map f).prod := by
  induction xs generalizing v with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih (fun v y hy => h v y (by simp [hy])),h v x (by simp)]
    simp [mul_assoc]

private theorem rapid_smooth_tags (xs : List ℕ) (s : Node) (j : ℕ) :
    ElevenRemainingWeight.smoothList (xs.map (tag s)) j = smoothList xs s.openPrimes j := by
  simp only [ElevenRemainingWeight.smoothList,List.filter_map,List.map_map]
  change (List.map id _)=_
  rw [List.map_id]
  apply List.filter_congr
  intro p hp
  simp only [Function.comp_apply,tag,List.toFinset_eq_empty_iff,List.filter_eq_nil_iff,beq_iff_eq]
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_false, and_comm]

end OMA.ElevenReplayCap

/- Adapted from the 23-and-47 estimate. Each minimal future prime is charged to one ordinary open child. When every
ordinary prime is at least 23 and the ternary budget is spent, only the five
dyadic multipliers below 23 can lead to another future prime. The exact
integer effective floor applies @studer's Graham path bound to this restricted
set of multipliers. The full forest decomposition uses the earlier path
inequality and ordinary-prime uniqueness from the accepted reductions. -/
namespace OMA.ElevenParentRapid
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

/-  If some ternary factors remain, any multiplier smaller than 23 is 3-smooth.
When none remain the multiplier is dyadic. -/
def factors (remaining : Bool) : List Nat :=
  if remaining then [1,2,3,4,6,8,9,12,16,18] else [1,2,4,8,16]
def parentReject (p : Nat) := (excluded true).contains p || excludesComposite p
def shifted (p t : Nat) := 1 + 2*(t*p-1)/(t+1)
def enabled (s : Node) : Bool := 23 ≤ s.first && s.openPrimes.all (fun p=>23 ≤ p)
end OMA.ElevenParentRapid

namespace ElevenMinimalRoots
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def roots (T : Finset ℕ) := T.filter (fun p => ∀ c ∈ T, ¬ c ∣ p+1)
def W (p : ℕ) : ℚ := 1+1/(p:ℚ)
def B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

/-  Use a child in T whenever possible. Every starting vertex then has all its
ordinary children in the already open set, independent of the first-prime cutoff. -/
theorem path_roots (T : Finset ℕ) (β : ℕ → ℚ)
    (hp : ∀ r ∈ T, r.Prime ∧ 5≤r)
    (uniq : ∀ r ∈ T, ∀ p ∈ T, ∀ q ∈ T, r∣p+1 → r∣q+1 → p=q)
    (solo : ∀ p ∈ T, W p ≤ β p)
    (step : ∀ r ∈ T, ∀ p ∈ T, r∣p+1 → W r * β p ≤ β r) :
    (∏ p ∈ T, W p) ≤ ∏ p ∈ roots T, β p := by
  classical
  let g : ℕ → ℕ := fun p =>
    if h : ∃ c ∈ T, c∣p+1 then h.choose else 1
  have one : 1 ∉ T := fun h => by have := (hp _ h).2; omega
  have ga (p : ℕ) (hg : g p ∈ T) : g p ∣ p+1 := by
    by_cases h : ∃ c ∈ T, c∣p+1
    · simpa [g,h] using h.choose_spec.2
    · exact (one (by simpa [g,h] using hg)).elim
  have hf : T.filter (fun q => g q ∉ T) = roots T := by
    ext p
    simp only [roots,Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    by_cases h : ∃ c ∈ T, c∣p+1
    · have hg : g p ∈ T := by simpa [g,h] using h.choose_spec.1
      obtain ⟨c,hc,hd⟩ := h
      exact ⟨fun h => (h hg).elim, fun h => (h c hc hd).elim⟩
    · have hg : g p ∉ T := by simpa [g,h] using one
      exact ⟨fun _ c hc hd => h ⟨c,hc,hd⟩,fun _ => hg⟩
  rw [← hf]
  apply path_bound g β T.card T rfl
  · intro p h; have := (hp _ h).2; omega
  · intro p h hg
    have le := two_mul_le (hp _ hg).1 (by have := (hp _ hg).2; omega)
      (hp _ h).1 (by have := (hp _ h).2; omega) (ga p hg)
    have := (hp _ hg).2
    omega
  · intro p hp' q hq hg he
    exact uniq _ hg p hp' q hq (ga p hg) (by rw [he]; exact ga q (he ▸ hg))
  · exact solo
  · intro p h hg; exact step _ hg _ h (ga p hg)

end ElevenMinimalRoots

namespace OMA.ElevenParentRapid
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

private theorem apos (p : Nat) : 0 < AW p := by unfold AW; positivity
private theorem bpos {n : Nat} (h : 2 ≤ n) : 0 < BW n :=
  (apos n).trans_le (one_add_le_B h)
private theorem bone {n : Nat} (hn : 2 ≤ n) : 1  ≤  BW n :=
  (le_add_of_nonneg_right (by positivity : 0  ≤  1/(n:ℚ))).trans (one_add_le_B hn)

theorem root_old {a s S} (st : Realizes side a s S) {p} (hp : p∈ElevenMinimalRoots.roots S) :
    used p ⊆ s.openPrimes.toFinset := by
  obtain ⟨mem,leaf⟩ := mem_filter.mp hp
  intro c hc
  obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
  exact (mem_union.mp ((graph st.state).1 p mem _ pr c2 c3 dv)).resolve_right fun hh => leaf _ hh dv

end OMA.ElevenParentRapid

/-  Bounds for one edge with a certified lower bound on the height of its parent. -/
namespace PP77DeepHeight
open ElevenForest OMA.ElevenParentRapid
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def liftHeight (p y : Nat) : Nat := 1+2*p*(y-1)/(y+2*p+1)

private theorem quotient_le (p y : Nat) : 2*p*(y-1)/(y+2*p+1) ≤ 2*p := by
  have m : y-1 ≤ y+2*p+1 := by omega
  have le := Nat.div_le_div_right (c:=y+2*p+1) (Nat.mul_le_mul_left (2*p) m)
  simpa [Nat.mul_div_cancel (2*p) (by omega : 0<y+2*p+1)] using le

theorem lift_ge {p y : Nat} (hp : 2≤p) (hy : 2*p≤y+1) : p≤liftHeight p y := by
  have py : (p-1)*(y+2*p+1)≤2*p*(y-1) := by
    have pr : p-1+1=p := by omega
    have yr : y-1+1=y := by omega
    have h := Nat.mul_le_mul_left (p+1) hy
    nlinarith only [pr,yr,h]
  have h:=(Nat.le_div_iff_mul_le (by omega : 0<y+2*p+1)).mpr py
  unfold liftHeight
  omega

theorem lift_mono {p y z : Nat} (hy : 1≤y) (yz : y≤z) : liftHeight p y≤liftHeight p z := by
  obtain ⟨b,rfl⟩:=Nat.exists_eq_add_of_le yz
  let k:=2*p*(y-1)/(y+2*p+1)
  have h : k*(y+2*p+1) ≤ 2*p*(y-1) := Nat.div_mul_le_self _ _
  have u : k*b ≤ (2*p)*b := Nat.mul_le_mul_right b (quotient_le p y)
  have ds : y+b-1=y-1+b := by omega
  have bound : k*(y+b+2*p+1) ≤ 2*p*(y+b-1) := by
    rw [ds]; nlinarith only [h,u]
  have out:=(Nat.le_div_iff_mul_le (by omega : 0<y+b+2*p+1)).mpr bound
  exact Nat.add_le_add_left out 1

theorem lift_step {p y : Nat} (hp : 2≤p) (hy : 2*p≤y+1) :
    AW p*BW y ≤ BW (liftHeight p y) := by
  let E:=liftHeight p y
  have hE:2≤E := hp.trans (lift_ge hp hy)
  have hN : (E-1)*(y+2*p+1) ≤ 2*p*(y-1) := by
    simpa only [E,liftHeight,Nat.add_sub_cancel_left] using Nat.div_mul_le_self (2*p*(y-1)) (y+2*p+1)
  have hQ : ((E:ℚ)-1)*(y+2*p+1) ≤ 2*p*(y-1) := by
    have hh : (((E-1)*(y+2*p+1):Nat):ℚ) ≤ ((2*p*(y-1):Nat):ℚ) := by exact_mod_cast hN
    push_cast [Nat.cast_sub (show 1≤E by omega),Nat.cast_sub (show 1≤y by omega)] at hh
    exact hh
  have p0 : (0:ℚ)<p := by exact_mod_cast (show 0<p by omega)
  have q1 : (1:ℚ)<y := by exact_mod_cast (show 1<y by omega)
  have e1 : (1:ℚ)<E := by exact_mod_cast (show 1<E by omega)
  change (1+1/(p:ℚ))*(((y:ℚ)+1)/((y:ℚ)-1)) ≤ ((E:ℚ)+1)/((E:ℚ)-1)
  have ap : (1+1/(p:ℚ))=((p:ℚ)+1)/p := by field_simp
  rw [ap,div_mul_div_comm]
  apply (div_le_div_iff₀ (mul_pos p0 (by linarith)) (by linarith)).mpr
  nlinarith only [hQ]

theorem lift_solo {p y : Nat} (hp : 2≤p) (hy : 2*p≤y+1) : AW p≤BW (liftHeight p y) := by
  have positive : 0≤AW p := by unfold AW; positivity
  have b : 1≤BW y := (le_add_of_nonneg_right (by positivity : 0≤1/(y:ℚ))).trans (one_add_le_B (by omega))
  exact (le_mul_of_one_le_right positive b).trans (lift_step hp hy)
end PP77DeepHeight

namespace PP77DeepHeight
open Finset ElevenForest OMA.ElevenCensusReplay OMA.ElevenPartitionBridge OMA.ElevenReplaySound OMA.ElevenParentRapid
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
private theorem deepFactors (remaining : Bool) : ∀ k : Fin 23, k.val=0 ∨ k.val∈factors remaining ∨
    ∃c : Fin 23, 3 ≤ c.val ∧ c.val.Prime ∧ c.val ∣ k.val ∧ (c.val ≠ 3 ∨ remaining=false) := by
  cases remaining <;> decide

private theorem deepAllowed {a s S p} (r : Realizes side a s S) (hp : p∈S) :
    parentReject p=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rcases Bool.or_eq_true_iff.mp h with fixed|bad
  · have incl : (excluded true).toFinset ⊆ (excluded side).toFinset := by cases side <;> decide
    exact Finset.disjoint_left.mp r.fixed (incl (List.mem_toFinset.mpr (List.contains_iff_mem.mp fixed))) hp
  · exact excludesComposite_sound bad (r.state.future _ hp).1


def options (remaining : Bool) (p : Nat) : List Nat :=
  ((factors remaining).map (fun k=>2*k*p-1)).filter (fun q=> !parentReject q)

theorem possible_edge {a s S r p} (st : Realizes side a s S) (en : enabled s=true)
    (hr : r∈S) (hp : p∈S) (dv : r∣p+1) :
    46*r-1≤p ∨ p∈options (!s.parts.isEmpty) r := by
  simp only [enabled,Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq,List.all_eq_true] at en
  obtain ⟨lower,old⟩ := en
  obtain ⟨rpr,r5⟩ := st.state.future _ hr
  obtain ⟨ppr,p5⟩ := st.state.future _ hp
  have odd := Nat.odd_iff.mp (ppr.odd_of_ne_two (by omega))
  have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have co := (Nat.coprime_primes Nat.prime_two rpr).mpr (by omega)
  obtain ⟨k,form⟩ := co.mul_dvd_of_dvd_of_dvd even dv
  have kpos : 0  <  k := by by_contra! no; simp [Nat.eq_zero_of_le_zero no] at form
  have e : 2*k*r-1=p := by rw [mul_right_comm,←form]; omega
  by_cases kbig : 23≤k
  · left
    have h : 2*23*r≤2*k*r := Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 kbig)
    omega
  rcases deepFactors (!s.parts.isEmpty) ⟨k,by omega⟩ with zer|good|⟨c,lc,prime,dc,ternary⟩
  · exact False.elim (kpos.ne' zer)
  · right
    apply List.mem_filter.mpr
    exact ⟨List.mem_map.mpr ⟨k,good,e⟩,by simp [deepAllowed st hp]⟩
  · have dp : c.val∣p+1 := form ▸ dvd_trans dc (dvd_mul_left k (2*r))
    have small := c.isLt
    by_cases c3 : c.val=3
    · have none := ternary.resolve_left (fun h => h c3)
      have zero : s.parts=[] := by
        cases e : s.parts with
        | nil => rfl
        | cons x xs => simp [e] at none
      rw [c3] at dp
      have costpos := Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) dp
      have limit := (Finset.single_le_sum (f:=cost) (fun _ _=>Nat.zero_le _) hp).trans st.state.total.le
      simp [zero,cost] at limit
      omega
    · have live := (graph st.state).1 p hp _ prime (by omega) c3 dp
      rcases Finset.mem_union.mp live with ho|hs
      · have h := old c.val (List.mem_toFinset.mp ho); omega
      · have h := st.lower _ hs; omega

def cap (f : Nat → Nat) (z : Nat) : List Nat → Nat
  | [] => z
  | x::xs => min (f x) (cap f z xs)

private theorem cap_le0 (f : Nat→Nat) (z : Nat) (xs : List Nat) : cap f z xs≤z := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact (min_le_right _ _).trans ih

private theorem cap_mem (f : Nat→Nat) (z : Nat) {x : Nat} (xs : List Nat) (m : x∈xs) : cap f z xs≤f x := by
  induction xs with
  | nil => simp at m
  | cons y xs ih =>
    rcases List.mem_cons.mp m with rfl|h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)

private theorem cap_ge (f : Nat→Nat) (z h : Nat) (xs : List Nat) (lo : h≤z)
    (hs : ∀x∈xs,h≤f x) : h≤cap f z xs := by
  induction xs with
  | nil => exact lo
  | cons y xs ih =>
    exact le_min (hs y (by simp)) (ih fun x hx=>hs x (by simp [hx]))

private theorem cap_mono (f g : Nat→Nat) (z : Nat) (xs : List Nat)
    (h : ∀x∈xs,f x≤g x) : cap f z xs ≤ cap g z xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact min_le_min (h x (by simp)) (ih fun y hy=>h y (by simp [hy]))

private theorem options_low {r p : Nat} {rem : Bool} (h : p∈options rem r) (hr : 2≤r) : 2*r-1≤p := by
  obtain ⟨k,hk,rfl⟩:=List.mem_map.mp (List.mem_filter.mp h).1
  have k1 : 1≤k := by cases rem <;> simp [factors] at hk <;> omega
  have q := Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 k1)
  omega

def height (rem : Bool) : Nat → Nat → Nat
  | 0,p => p
  | k+1,p => liftHeight p (cap (height rem k) (46*p-1) (options rem p))

theorem height_ge (rem : Bool) (d : Nat) (p : Nat) (hp : 2≤p) : p≤height rem d p := by
  induction d generalizing p with
  | zero => rfl
  | succ k ih =>
    apply lift_ge hp
    have lo := cap_ge (height rem k) (46*p-1) (2*p-1) (options rem p) (by omega) (fun q hq=>by
      have h := options_low hq hp
      exact h.trans (ih q (by omega)))
    omega

private theorem window_ge (rem : Bool) (d p : Nat) (hp : 2≤p) :
    2*p≤cap (height rem d) (46*p-1) (options rem p)+1 := by
  have lo := cap_ge (height rem d) (46*p-1) (2*p-1) (options rem p) (by omega) (fun q hq=>by
    have z:=options_low hq hp
    exact z.trans (height_ge rem d q (by omega)))
  omega

theorem height_succ (rem : Bool) (d p : Nat) (hp : 2≤p) : height rem d p≤height rem (d+1) p := by
  induction d generalizing p with
  | zero => exact height_ge rem 1 p hp
  | succ k ih =>
    apply lift_mono
    · have low:=window_ge rem k p hp; omega
    · apply cap_mono
      intro q hq;have lo:=options_low hq hp;exact ih q (by omega)

theorem edges {a s S p q} (real : Realizes side a s S) (en : enabled s=true)
    (hp : p∈S) (hq : q∈S) (dv : p∣q+1) (d : Nat) :
    AW p * BW (height (!s.parts.isEmpty) d q) ≤ BW (height (!s.parts.isEmpty) d p) := by
  let rem:=!s.parts.isEmpty
  obtain ⟨pp,p5⟩:=real.state.future _ hp
  obtain ⟨qp,q5⟩:=real.state.future _ hq
  have p2 : 2≤p := by omega
  have q2 : 2≤q := by omega
  cases d with
  | zero =>
    change AW p * BW q ≤ BW p
    have ordering : 2*p≤q+1 := two_mul_le pp (by omega : p≠2) qp (by omega : q≠2) dv
    exact B_step p2 ordering
  | succ k =>
    let y:=cap (height rem k) (46*p-1) (options rem p)
    have wy : 2*p≤y+1 := window_ge rem k p p2
    have bound : y≤height rem (k+1) q := by
      rcases possible_edge real en hp hq dv with far|small
      · exact (cap_le0 _ _ _).trans (far.trans (height_ge _ _ _ q2))
      · exact (cap_mem _ _ _ small).trans (height_succ _ _ _ q2)
    have pos : 0≤AW p := by unfold AW; positivity
    exact (mul_le_mul_of_nonneg_left (B_anti (by omega : 2≤y) bound) pos).trans (lift_step p2 wy)

theorem solo (rem : Bool) (d p : Nat) (hp : 2≤p) : AW p≤BW (height rem d p) := by
  cases d with
  | zero => exact one_add_le_B hp
  | succ k => exact lift_solo hp (window_ge rem k p hp)

end PP77DeepHeight

namespace PP77DeepHeight
open Finset ElevenForest OMA.ElevenCensusReplay OMA.ElevenPartitionBridge OMA.ElevenReplaySound OMA.ElevenParentRapid
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def effective (d : Nat) (s : Node) (p : Nat) :=
  if enabled s then height (!s.parts.isEmpty) d p else p

theorem effective_ge (d : Nat) (s : Node) {p : Nat} (hp : 2≤p) : p≤effective d s p := by
  unfold effective
  split
  · exact height_ge _ _ _ hp
  · exact le_rfl

theorem forest {a s S} (st : Realizes side a s S) (d : Nat) :
    (∏p∈S,AW p) ≤ ∏p∈ElevenMinimalRoots.roots S,BW (effective d s p) := by
  apply ElevenMinimalRoots.path_roots S (fun p=>BW (effective d s p)) st.state.future
  · intro r hr p hp q hq vp vq
    obtain ⟨pr,ge⟩:=st.state.future _ hr
    exact (graph st.state).2.1 p hp q hq r pr (by omega) (by omega) vp vq
  · intro p hp
    obtain ⟨pr,ge⟩:=st.state.future _ hp
    unfold effective
    split
    · exact solo _ _ _ (by omega)
    · exact one_add_le_B (p:=p) (by omega)
  · intro p hp q hq div
    change AW p * BW (effective d s q) ≤ BW (effective d s p)
    by_cases en : enabled s=true
    · simpa only [effective,en,if_true] using edges st en hp hq div d
    · simp only [effective,en,if_false]
      obtain ⟨pp,p5⟩:=st.state.future _ hp
      obtain ⟨qp,q5⟩:=st.state.future _ hq
      have low : 2*p≤q+1 := two_mul_le pp (by omega : p≠2) qp (by omega : q≠2) div
      exact B_step (by omega) low

end PP77DeepHeight

namespace PP77DeepHeight
open OMA.ElevenParentRapid

private theorem cap_start (f : Nat→Nat) (x z : Nat) (xs : List Nat) :
    cap f (min x z) xs=min x (cap f z xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [cap,ih,min_left_comm]

def scan (eval : Nat→Nat) (p : Nat) : List Nat → Nat → Nat
  | [], z => z
  | t::ts,z =>
    let q:=2*t*p-1
    if z≤q then scan eval p ts z else
    if parentReject q then scan eval p ts z else
    scan eval p ts (min (eval q) z)

private theorem scan_correct (f g : Nat→Nat) (p : Nat) (ts : List Nat) (z : Nat)
    (eq : ∀t∈ts, f (2*t*p-1)=g (2*t*p-1))
    (lo : ∀t∈ts, 2*t*p-1≤g (2*t*p-1)) :
    scan f p ts z = cap g z ((ts.map (fun t=>2*t*p-1)).filter (fun q=> !parentReject q)) := by
  induction ts generalizing z with
  | nil => rfl
  | cons t ts ih =>
    let q:=2*t*p-1
    have e : f q=g q := eq _ (by simp)
    have low : q≤g q := lo _ (by simp)
    have step (a : Nat) := ih a (fun k h=>eq k (by simp [h])) (fun k h=>lo k (by simp [h]))
    cases bad : parentReject q
    · simp only [List.map_cons,List.filter_cons,show parentReject (2*t*p-1)=false from bad,Bool.not_false,if_true,cap]
      change (if z≤q then scan f p ts z else if parentReject q then scan f p ts z else scan f p ts (min (f q) z))=_
      by_cases already : z≤q
      · rw [if_pos already,step,min_eq_right]
        exact (cap_le0 _ _ _).trans (already.trans low)
      · rw [if_neg already,bad]; simp only [Bool.false_eq_true,if_false,e,step,cap_start] <;> rfl
    · simp only [List.map_cons,List.filter_cons,show parentReject (2*t*p-1)=true from bad,Bool.not_true,Bool.false_eq_true,if_false]
      change (if z≤q then scan f p ts z else if parentReject q then scan f p ts z else scan f p ts (min (f q) z))=_
      simp only [bad,if_true,ite_self,step]

def efficient (rem : Bool) : Nat → Nat → Nat
  | 0,p => p
  | k+1,p => liftHeight p (scan (efficient rem k) p (factors rem) (46*p-1))

theorem efficient_eq (rem : Bool) (k p : Nat) (hp : 2≤p) : efficient rem k p=height rem k p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    unfold efficient height
    congr 1
    have low (t : Nat) (ht : t∈factors rem) : 2≤2*t*p-1 := by
      have pos : 1≤t := by cases rem <;> simp [factors] at ht <;> omega
      have h:=Nat.mul_le_mul_right p (Nat.mul_le_mul_left 2 pos)
      omega
    exact scan_correct (efficient rem k) (height rem k) p _ _
      (fun t h=>ih _ (low t h)) (fun t h=>height_ge _ _ _ (low t h))
end PP77DeepHeight

namespace PP77DeepHeight
open OMA.ElevenParentRapid OMA.ElevenCensusReplay OMA.ElevenReplaySound
open ElevenForest
namespace Memo
inductive Tree where
  | nil
  | branch (p plain ternary : Nat) (left right : Tree)

def lookup (p : Nat) : Tree → Option (Nat×Nat)
  | .nil => none
  | .branch q a b l r => if p<q then lookup p l else if q<p then lookup p r else some (a,b)

def checked : Tree → Bool
  | .nil => true
  | .branch p a b l r =>
    (a==efficient false 3 p && b==efficient true 3 p) && checked l && checked r

theorem branch_ok {p a b l r}
    (v : (a==efficient false 3 p && b==efficient true 3 p)=true)
    (hl : checked l=true) (hr : checked r=true) : checked (.branch p a b l r)=true := by
  simp only [checked,v,hl,hr,Bool.true_and]

theorem found (p : Nat) (t : Tree) (good : checked t=true) {a b} (hit : lookup p t=some (a,b)) :
    a=efficient false 3 p ∧ b=efficient true 3 p := by
  induction t with
  | nil => simp [lookup] at hit
  | branch q u v l r il ir =>
    simp only [checked,Bool.and_eq_true,beq_iff_eq] at good
    unfold lookup at hit
    split at hit
    · exact il good.1.2 hit
    · split at hit
      · exact ir good.2 hit
      · have eq : p=q := by omega
        cases eq; cases hit; exact good.1.1
private def table64 : Tree := (.branch 8191 10765 10765 (.branch 31 39 39 (.branch 7 9 9 (.branch 3 6 5 .nil .nil) .nil) (.branch 127 244 215 .nil .nil)) (.branch 24571 47095 47095 (.branch 18047 33885 33885 .nil .nil) (.branch 35327 56036 56036 .nil .nil)))
private def table65 : Tree := (.branch 131071 251220 251220 (.branch 94207 180564 160501 (.branch 83471 159987 159987 (.branch 56767 108804 96121 .nil .nil) .nil) (.branch 113647 217824 217824 .nil .nil)) (.branch 144383 209185 206877 (.branch 141311 270847 270847 .nil .nil) (.branch 190207 364564 324057 .nil .nil)))
private def table32 : Tree := (.branch 36857 65524 65524 table64 table65)
private def table66 : Tree := (.branch 288383 457435 452612 (.branch 262111 344488 340036 (.branch 253951 333764 331691 (.branch 207551 397807 397807 .nil .nil) .nil) (.branch 282577 541606 541606 .nil .nil)) (.branch 288767 553471 553471 (.branch 288751 553440 553440 .nil .nil) (.branch 393143 753525 753525 .nil .nil)))
private def table67 : Tree := (.branch 565183 1083268 1083268 (.branch 524287 689063 660745 (.branch 524221 1004757 976136 .nil .nil) (.branch 553471 1060820 1060820 .nil .nil)) (.branch 565247 1083391 1083391 (.branch 565241 1083379 1083379 .nil .nil) (.branch 576671 1105287 1086288 .nil .nil)))
private def table33 : Tree := (.branch 445183 853268 853268 table66 table67)
private def table16 : Tree := (.branch 196583 369095 369095 table32 table33)
private def table68 : Tree := (.branch 745231 1422802 1371225 (.branch 681931 1307035 1307035 (.branch 589711 650715 650715 (.branch 577531 759040 748350 .nil .nil) .nil) (.branch 730111 1399380 1399380 .nil .nil)) (.branch 761623 1459778 1459778 (.branch 761087 1207242 1159752 .nil .nil) (.branch 770047 1475924 1311932 .nil .nil)))
private def table69 : Tree := (.branch 909247 1742724 1549088 (.branch 908287 1740884 1547452 (.branch 830111 1591047 1588518 (.branch 786431 1507327 1442226 .nil .nil) .nil) (.branch 909151 1742540 1742540 .nil .nil)) (.branch 1048447 1377959 1321330 (.branch 1015423 1796518 1796518 .nil .nil) (.branch 1048573 2009765 1786458 .nil .nil)))
private def table34 : Tree := (.branch 786271 1507020 1486376 table68 table69)
private def table70 : Tree := (.branch 1173343 2056144 2056144 (.branch 1155061 2213867 2125313 (.branch 1153531 2210935 2113788 (.branch 1153343 2210575 2210575 .nil .nil) .nil) (.branch 1155071 1832182 1781314 .nil .nil)) (.branch 1362407 2611281 2611281 (.branch 1179421 1507038 1504643 .nil .nil) (.branch 1363727 2613811 2509258 .nil .nil)))
private def table71 : Tree := (.branch 1572607 3014164 2667669 (.branch 1491967 2859604 2441401 (.branch 1491403 2638636 2540909 .nil .nil) (.branch 1521983 2414180 2414180 .nil .nil)) (.branch 1694207 3247231 3247231 (.branch 1660367 3182371 2737704 .nil .nil) (.branch 1695467 2456425 2393600 .nil .nil)))
private def table35 : Tree := (.branch 1363847 2614041 2614041 table70 table71)
private def table17 : Tree := (.branch 1117471 2141820 2141820 table34 table35)
private def table8 : Tree := (.branch 576703 1105348 922725 table16 table17)
private def table72 : Tree := (.branch 2259967 4331604 3850314 (.branch 2031103 3593490 3593490 (.branch 2029567 3890004 3457781 (.branch 1816543 3481708 3094851 .nil .nil) .nil) (.branch 2096893 4019045 3572485 .nil .nil)) (.branch 2282207 3620053 3477649 (.branch 2260967 4333521 4333521 .nil .nil) (.branch 2282303 4374415 3888368 .nil .nil)))
private def table73 : Tree := (.branch 2727727 5228144 5228144 (.branch 2613901 5009977 5009977 (.branch 2610583 4574736 4574736 (.branch 2358911 4521247 4340397 .nil .nil) .nil) (.branch 2727407 3951519 3927466 .nil .nil)) (.branch 3042943 5832308 5832308 (.branch 2979967 5711604 5711604 .nil .nil) (.branch 3043063 5832538 5184478 .nil .nil)))
private def table36 : Tree := (.branch 2306671 4421120 4421120 table72 table73)
private def table74 : Tree := (.branch 3145327 6028544 6028544 (.branch 3047423 5840895 5840895 (.branch 3047411 5840872 5760860 (.branch 3047167 5840404 5840404 .nil .nil) .nil) (.branch 3079627 5902619 5902619 .nil .nil)) (.branch 3389951 6497407 6497407 (.branch 3145721 6029299 5693240 .nil .nil) (.branch 3391103 6499615 5672391 .nil .nil)))
private def table75 : Tree := (.branch 3519553 6745810 6745810 (.branch 3518551 4624381 4578355 (.branch 3460217 5013228 5013228 .nil .nil) (.branch 3518623 6744028 6744028 .nil .nil)) (.branch 3633151 6963540 6868149 (.branch 3523087 4630343 4570491 .nil .nil) (.branch 3636991 6970900 6970900 .nil .nil)))
private def table37 : Tree := (.branch 3460207 6632064 6632064 table74 table75)
private def table18 : Tree := (.branch 3044347 5834999 5024481 table36 table37)
private def table76 : Tree := (.branch 4469951 8567407 8567407 (.branch 4424767 8480804 8480804 (.branch 4194271 7420634 7254955 (.branch 4000883 5796555 5796555 .nil .nil) .nil) (.branch 4427263 8485588 8274885 .nil .nil)) (.branch 4564607 8526779 8526779 (.branch 4521343 8665908 8665908 .nil .nil) (.branch 4619441 8853929 8853929 .nil .nil)))
private def table77 : Tree := (.branch 5449721 10445299 10445299 (.branch 4717631 9042127 9042127 (.branch 4696261 6172228 6172228 (.branch 4620283 8855543 7781529 .nil .nil) .nil) (.branch 5228543 10021375 8745927 .nil .nil)) (.branch 5455481 10456339 10456339 (.branch 5449727 10445311 10445311 .nil .nil) (.branch 5840767 11194804 10714274 .nil .nil)))
private def table38 : Tree := (.branch 4620281 8855539 8855539 table76 table77)
private def table78 : Tree := (.branch 6638591 12723967 12723967 (.branch 6290681 12057139 12057139 (.branch 6152191 10337928 10316338 (.branch 6087931 11668535 11668535 .nil .nil) .nil) (.branch 6291437 12058588 12058588 .nil .nil)) (.branch 6920383 13264068 11790282 (.branch 6640511 10533224 10529757 .nil .nil) (.branch 6930023 13282545 13282545 .nil .nil)))
private def table79 : Tree := (.branch 7273087 13940084 13940084 (.branch 7036807 13487214 13413792 (.branch 6971317 13361691 11856728 .nil .nil) (.branch 7040063 13493455 13493455 .nil .nil)) (.branch 7841711 12438576 12341053 (.branch 7839263 14316868 14199420 .nil .nil) (.branch 8123383 15569818 15569818 .nil .nil)))
private def table39 : Tree := (.branch 6930047 13282591 11806747 table78 table79)
private def table19 : Tree := (.branch 6086623 11666028 11666028 table38 table39)
private def table9 : Tree := (.branch 3915887 6211407 6211407 table18 table19)
private def table4 : Tree := (.branch 1816063 3480788 3480788 table8 table9)
private def table80 : Tree := (.branch 9043871 17334087 17334087 (.branch 9037663 17322188 17322188 (.branch 8748463 16767888 16767888 (.branch 8126431 10680452 10680452 .nil .nil) .nil) (.branch 9042127 17330744 17330744 .nil .nil)) (.branch 9128831 17496927 17496927 (.branch 9043967 17334271 16640900 .nil .nil) (.branch 9226687 17684484 15719541 .nil .nil)))
private def table81 : Tree := (.branch 9437171 18087912 17364395 (.branch 9435263 18084255 18084255 (.branch 9386743 16607315 16607315 (.branch 9239071 17708220 17708220 .nil .nil) .nil) (.branch 9435641 18084979 17715898 .nil .nil)) (.branch 10456063 20040788 20003407 (.branch 10238863 18114912 18114912 .nil .nil) (.branch 10456351 18499698 18195946 .nil .nil)))
private def table40 : Tree := (.branch 9228287 17687551 17687551 table80 table81)
private def table82 : Tree := (.branch 10899257 20890243 20890243 (.branch 10684391 20478417 20478417 (.branch 10684031 16947084 16947084 (.branch 10682911 20475580 19309697 .nil .nil) .nil) (.branch 10897681 20887222 20885837 .nil .nil)) (.branch 10909823 20910495 20910495 (.branch 10899443 20890600 20890600 .nil .nil) (.branch 10909967 20910771 20910771 .nil .nil)))
private def table83 : Tree := (.branch 12187463 19331838 19268011 (.branch 12177343 23339908 23339908 (.branch 12058531 23112185 22698412 .nil .nil) (.branch 12177401 23340019 23340019 .nil .nil)) (.branch 12189623 19335264 19335264 (.branch 12189503 23363215 20357727 .nil .nil) (.branch 12189647 22861170 22861170 .nil .nil)))
private def table41 : Tree := (.branch 12050431 15837709 15632991 table82 table83)
private def table20 : Tree := (.branch 10555211 20230822 20230822 table40 table41)
private def table84 : Tree := (.branch 13283327 24940125 24940125 (.branch 13281823 25456828 25456828 (.branch 13265663 25425855 25425855 (.branch 13265617 17434811 16326913 .nil .nil) .nil) (.branch 13282943 24258675 24250318 .nil .nil)) (.branch 13559801 25989619 25989619 (.branch 13551457 25973626 25971904 .nil .nil) (.branch 13565471 26000487 25643638 .nil .nil)))
private def table85 : Tree := (.branch 16003387 30673159 30619999 (.branch 15663503 30021715 30021715 (.branch 14080127 26986911 26986911 (.branch 13942783 26723668 23754371 .nil .nil) .nil) (.branch 15678527 30050511 26711565 .nil .nil)) (.branch 16248823 31143578 31143578 (.branch 16248703 31143348 31143348 .nil .nil) (.branch 16249951 31145740 31145740 .nil .nil)))
private def table42 : Tree := (.branch 13860047 26565091 26565091 table84 table85)
private def table86 : Tree := (.branch 18075391 34644500 34644500 (.branch 17497663 33537188 33537188 (.branch 17138353 32848510 32398531 (.branch 16777183 32156268 28583349 .nil .nil) .nil) (.branch 17710591 31334123 30850707 .nil .nil)) (.branch 18480127 35420244 35420244 (.branch 18087743 34668175 34668175 .nil .nil) (.branch 18785047 36004674 36004674 .nil .nil)))
private def table87 : Tree := (.branch 20478463 39250388 39250388 (.branch 18874343 36175825 32101245 (.branch 18871967 35433081 35433081 .nil .nil) (.branch 19396213 37176075 32827283 .nil .nil)) (.branch 20914027 40085219 38481810 (.branch 20884663 36949789 36949789 .nil .nil) (.branch 21110423 33485499 33485499 .nil .nil)))
private def table43 : Tree := (.branch 18792373 33248045 32016636 table86 table87)
private def table21 : Tree := (.branch 16252861 31151317 31151317 table42 table43)
private def table10 : Tree := (.branch 12581357 24114268 24114268 table20 table21)
private def table88 : Tree := (.branch 23363551 44468915 42284198 (.branch 21821567 41824671 35809751 (.branch 21819647 41820991 41820991 (.branch 21798911 41781247 41208901 .nil .nil) .nil) (.branch 21821927 40971782 40971782 .nil .nil)) (.branch 24351727 46674144 46674144 (.branch 23847391 31342285 31307344 .nil .nil) (.branch 24373247 38661013 38661013 .nil .nil)))
private def table89 : Tree := (.branch 26563583 50913535 50913535 (.branch 25161727 48226644 48226644 (.branch 24379391 46727167 44808293 (.branch 24379247 46726891 46726891 .nil .nil) .nil) (.branch 26531327 50851711 50851711 .nil .nil)) (.branch 26566373 50918882 44830755 (.branch 26565887 50917951 50917951 .nil .nil) (.branch 26566607 50919331 50919331 .nil .nil)))
private def table44 : Tree := (.branch 24374927 45765169 45765169 table88 table89)
private def table90 : Tree := (.branch 29092351 55760340 53529926 (.branch 29061667 55701529 55701529 (.branch 28156703 53967015 47970679 (.branch 27720191 53130367 53130367 .nil .nil) .nil) (.branch 29064703 55707348 55707348 .nil .nil)) (.branch 29094431 55764327 55715962 (.branch 29094283 55764043 55764043 .nil .nil) (.branch 31327007 60043431 60043431 .nil .nil)))
private def table91 : Tree := (.branch 33554167 64312154 55454791 (.branch 32505793 62302770 62302770 (.branch 32505727 62302644 62302644 .nil .nil) (.branch 33548287 64300884 64300884 .nil .nil)) (.branch 35416063 67880788 67880788 (.branch 34994191 67072200 66724675 .nil .nil) (.branch 35422207 45261709 45261709 .nil .nil)))
private def table45 : Tree := (.branch 31366847 60119791 60119791 table90 table91)
private def table22 : Tree := (.branch 27681743 51973885 51579147 table44 table45)
private def table92 : Tree := (.branch 37741007 59865046 59865046 (.branch 36175871 69337087 67615398 (.branch 36169247 69324391 69324391 (.branch 36138691 69265825 68211533 .nil .nil) .nil) (.branch 36962047 70843924 70843924 .nil .nil)) (.branch 37741567 72338004 72338004 (.branch 37741471 72337820 70429009 .nil .nil) (.branch 40937983 78464468 69746193 .nil .nil)))
private def table93 : Tree := (.branch 48228331 92437635 88740129 (.branch 43638527 83640511 83640511 (.branch 42676021 48471530 48471530 .nil .nil) (.branch 43643647 83650324 78887262 .nil .nil)) (.branch 48689023 93320628 93320628 (.branch 48687103 85318352 84895373 .nil .nil) (.branch 48709567 93360004 82986670 .nil .nil)))
private def table46 : Tree := (.branch 41826871 54972459 54425326 table92 table93)
private def table94 : Tree := (.branch 53084671 101745620 100351844 (.branch 49211527 94322094 94322094 (.branch 49209343 94317908 94317908 (.branch 48758783 93454335 82814918 .nil .nil) .nil) (.branch 49217527 64685892 64685892 .nil .nil)) (.branch 53132747 101837766 90522458 (.branch 53127167 101827071 101827071 .nil .nil) (.branch 55363471 106113320 106113320 .nil .nil)))
private def table95 : Tree := (.branch 56983477 109218331 109218331 (.branch 56320463 107947555 95953382 (.branch 56296831 107902260 107902260 .nil .nil) (.branch 56369407 108041364 108041364 .nil .nil)) (.branch 65011447 124605274 119351693 (.branch 64946143 124480108 124480108 .nil .nil) (.branch 67108351 118730160 118730160 .nil .nil)))
private def table47 : Tree := (.branch 55363487 106113351 94322978 table94 table95)
private def table23 : Tree := (.branch 48746111 77321418 77278238 table46 table47)
private def table11 : Tree := (.branch 35805151 68626540 68626540 table22 table23)
private def table5 : Tree := (.branch 21344767 40910804 36255332 table10 table11)
private def table2 : Tree := (.branch 8126401 10680412 10680412 table4 table5)
private def table96 : Tree := (.branch 73924511 141688647 141688647 (.branch 72349183 138669268 138669268 (.branch 72343423 138658228 123251758 (.branch 72342911 138657247 138657247 .nil .nil) .nil) (.branch 73814287 97013063 96047506 .nil .nil)) (.branch 77585077 148704731 148704731 (.branch 75093943 143930058 143930058 .nil .nil) (.branch 83644543 160318708 160318708 .nil .nil)))
private def table97 : Tree := (.branch 97419103 186719948 186719948 (.branch 93355543 178931458 178931458 (.branch 87194111 167122047 160437165 (.branch 87171023 163668044 163668044 .nil .nil) .nil) (.branch 97385983 186656468 186656468 .nil .nil)) (.branch 97517183 186907935 184051849 (.branch 97509343 186892908 186892908 .nil .nil) (.branch 98435053 188667185 188667185 .nil .nil)))
private def table48 : Tree := (.branch 85361663 163609855 163609855 table96 table97)
private def table98 : Tree := (.branch 106170367 203493204 203493204 (.branch 100663097 192937603 192937603 (.branch 100650623 188976680 188976680 (.branch 100646911 192906580 190264024 .nil .nil) .nil) (.branch 106125311 168336700 168336700 .nil .nil)) (.branch 106254311 203654097 203654097 (.branch 106217471 203583487 203583487 .nil .nil) (.branch 108527477 208010998 179362776 .nil .nil)))
private def table99 : Tree := (.branch 116391713 223084117 194691593 (.branch 116372917 223048091 223048091 (.branch 113967103 218436948 194166176 .nil .nil) (.branch 116391047 223082841 223082841 .nil .nil)) (.branch 141684727 271562394 240659772 (.branch 129860113 248898550 242069337 .nil .nil) (.branch 141688831 238088995 238088995 .nil .nil)))
private def table49 : Tree := (.branch 112738783 216082668 191482487 table98 table99)
private def table24 : Tree := (.branch 98554111 129528260 129528260 table48 table49)
private def table100 : Tree := (.branch 147848191 283375700 279493841 (.branch 147847807 283374964 251888857 (.branch 144703073 277347557 277347557 (.branch 144702463 277346388 277346388 .nil .nil) .nil) (.branch 147848087 274268915 274268915 .nil .nil)) (.branch 150964031 289347727 289347727 (.branch 150187903 263186421 263042895 .nil .nil) (.branch 150964223 289348095 257198306 .nil .nil)))
private def table101 : Tree := (.branch 174342143 334155775 334155775 (.branch 167311631 320680627 320680627 (.branch 167307487 320672684 283160958 (.branch 155170303 297409748 297409748 .nil .nil) .nil) (.branch 170723327 320541757 320541757 .nil .nil)) (.branch 186908671 358241620 358241620 (.branch 174554111 334562047 326203501 .nil .nil) (.branch 194999423 373748895 373748895 .nil .nil)))
private def table50 : Tree := (.branch 150966271 289352020 289352020 table100 table101)
private def table102 : Tree := (.branch 201325001 319343105 319343105 (.branch 196870111 377334380 356302627 (.branch 195033983 373815135 325307647 (.branch 195033647 309363716 309363716 .nil .nil) .nil) (.branch 197096191 377767700 377767700 .nil .nil)) (.branch 212508671 337082720 337082720 (.branch 201326143 385875108 385875108 .nil .nil) (.branch 212533247 407355391 407355391 .nil .nil)))
private def table103 : Tree := (.branch 259979263 498293588 498293588 (.branch 232783871 446169087 446169087 (.branch 232479151 445585040 427761638 .nil .nil) (.branch 250616693 480348662 426976588 .nil .nil)) (.branch 260046847 498423124 498423124 (.branch 260045791 496481718 496481718 .nil .nil) (.branch 283293013 542978275 477125075 .nil .nil)))
private def table51 : Tree := (.branch 225187327 295960487 283797727 table102 table103)
private def table25 : Tree := (.branch 195032063 373811455 373811455 table50 table51)
private def table12 : Tree := (.branch 144685823 277314495 277314495 table24 table25)
private def table104 : Tree := (.branch 301989503 578813215 578813215 (.branch 295644287 566651551 503690267 (.branch 295644191 566651367 552581017 (.branch 295305161 566001559 565310914 .nil .nil) .nil) (.branch 301928447 566886064 566886064 .nil .nil)) (.branch 310377607 594890414 594890414 (.branch 310339423 594817228 594817228 .nil .nil) (.branch 334475263 641077588 641077588 .nil .nil)))
private def table105 : Tree := (.branch 381434401 731082602 731082602 (.branch 349150847 553825482 539863495 (.branch 349145087 669194751 669194751 (.branch 341901311 655310847 654269619 .nil .nil) .nil) (.branch 373816831 716482260 716482260 .nil .nil)) (.branch 390068663 747631605 747631605 (.branch 389496823 689109764 663587180 .nil .nil) (.branch 402603647 771656991 685917325 .nil .nil)))
private def table52 : Tree := (.branch 334579711 641277780 614943398 table104 table105)
private def table106 : Tree := (.branch 455262133 872585755 872585755 (.branch 425017343 814616575 814616575 (.branch 424930873 814450840 811808235 (.branch 402651967 771749604 681791061 .nil .nil) .nil) (.branch 425041471 558625933 558625933 .nil .nil)) (.branch 465534463 892274388 892274388 (.branch 465042943 891332308 891332308 .nil .nil) (.branch 465564191 725964501 725260241 .nil .nil)))
private def table107 : Tree := (.branch 536866807 1028994714 1028994714 (.branch 501233387 726196403 726196403 (.branch 465567743 892338175 892338175 .nil .nil) (.branch 519962623 919933872 919933872 .nil .nil)) (.branch 578809397 1109384678 1109384678 (.branch 578807743 1109381508 1109381508 .nil .nil) (.branch 578813951 1109393407 1109393407 .nil .nil)))
private def table53 : Tree := (.branch 465566707 892336189 892336189 table106 table107)
private def table26 : Tree := (.branch 402650111 771746047 771746047 table52 table53)
private def table108 : Tree := (.branch 697451647 1336782324 1336782324 (.branch 669158911 757985315 746968086 (.branch 620677663 1098122019 1053825597 (.branch 591291907 1133309489 1133309489 .nil .nil) .nil) (.branch 682840063 1208101650 1208101650 .nil .nil)) (.branch 698302271 1338412687 1284876179 (.branch 698111251 917517644 917517644 .nil .nil) (.branch 698302463 1107652183 1090033113 .nil .nil)))
private def table109 : Tree := (.branch 805300211 1543492072 1543492072 (.branch 805300003 1543491673 1543491673 (.branch 805203967 1543307604 1543307604 .nil .nil) (.branch 805300007 1543491681 1368297357 .nil .nil)) (.branch 900767743 1726471508 1726471508 (.branch 805304831 1543500927 1543500927 .nil .nil) (.branch 930955231 1564344863 1561077767 .nil .nil)))
private def table54 : Tree := (.branch 779024383 1493130068 1454777523 table108 table109)
private def table110 : Tree := (.branch 1133509183 2005439324 1976925969 (.branch 1073733343 2057988908 2057988908 (.branch 1039917313 1993174850 1993174850 (.branch 931135487 1784676351 1574366068 .nil .nil) .nil) (.branch 1133477887 2172499284 2172499284 .nil .nil)) (.branch 1182728191 2266895700 2266895700 (.branch 1133510647 1489756850 1489756850 .nil .nil) (.branch 1394736383 2673244735 2632555402 .nil .nil)))
private def table111 : Tree := (.branch 1560279103 2990534948 2990534948 (.branch 1543221247 2028233639 2028233639 (.branch 1396594687 2676806484 2569734224 .nil .nil) (.branch 1560271871 2474914002 2412521212 .nil .nil)) (.branch 1574961151 3018675540 3016384449 (.branch 1560281087 2260564724 2260564724 .nil .nil) (.branch 1576865791 3010566076 3010566076 .nil .nil)))
private def table55 : Tree := (.branch 1395130367 2673999871 2567039876 table110 table111)
private def table27 : Tree := (.branch 931021823 1346562637 1346562637 table54 table55)
private def table13 : Tree := (.branch 590610431 936830339 936830339 table26 table27)
private def table6 : Tree := (.branch 289404767 554692471 554692471 table12 table13)
private def table112 : Tree := (.branch 1699694383 3257747568 3257747568 (.branch 1610416127 2554453167 2484642025 (.branch 1610407423 3086614228 3086614228 (.branch 1610283007 3086375764 3086375764 .nil .nil) .nil) (.branch 1610600063 3086983455 3086983455 .nil .nil)) (.branch 1862268607 3569348164 3569348164 (.branch 1862267423 3569345895 3153287170 .nil .nil) (.branch 2077761823 3982376828 3982376828 .nil .nil)))
private def table113 : Tree := (.branch 2314993663 4056750800 4056750800 (.branch 2147477503 4115998548 4115998548 (.branch 2147205121 4115476482 4115476482 (.branch 2080366303 3987368748 3932747258 .nil .nil) .nil) (.branch 2147483647 4116010324 4116010324 .nil .nil)) (.branch 2315231231 3672435746 3672435746 (.branch 2315230207 4437524564 4437524564 .nil .nil) (.branch 2315251711 4096214566 4096214566 .nil .nil)))
private def table56 : Tree := (.branch 2079833983 3986348468 3839693507 table112 table113)
private def table114 : Tree := (.branch 3086983363 5916718113 5916718113 (.branch 2415916031 4630505727 4590656280 (.branch 2362441727 4528013311 4016636037 (.branch 2362441271 4528012437 4528012437 .nil .nil) .nil) (.branch 2789472767 5346489471 4752435085 .nil .nil)) (.branch 3153539071 5579338357 5579338357 (.branch 3086984191 5916719700 5916719700 .nil .nil) (.branch 3153731551 5579678898 5579678898 .nil .nil)))
private def table115 : Tree := (.branch 3221219327 5109520312 5109520312 (.branch 3220827647 5882206323 5870875711 (.branch 3220676611 4115309003 4115309003 .nil .nil) (.branch 3221200127 6173966911 6173966911 .nil .nil)) (.branch 3720347647 7130666324 7130666324 (.branch 3646942591 6989973300 6869822090 .nil .nil) (.branch 3724530703 7138683848 7138683848 .nil .nil)))
private def table57 : Tree := (.branch 3154110403 6045378273 5347365981 table114 table115)
private def table28 : Tree := (.branch 2362179583 4527510868 4527510868 table56 table57)
private def table116 : Tree := (.branch 4528012483 8678690593 8678690593 (.branch 4160741383 7974754318 7088670505 (.branch 4160716831 7974707260 7974707260 (.branch 4159700983 7972760218 7972760218 .nil .nil) .nil) (.branch 4294148101 8198425428 8198425428 .nil .nil)) (.branch 4730212351 9066240340 9066240340 (.branch 4531945471 8018057372 8018057372 .nil .nil) (.branch 4731168703 9068073348 9068073348 .nil .nil)))
private def table117 : Tree := (.branch 6442431487 8467195668 8467195668 (.branch 6441271103 12345769615 12176649483 (.branch 6299826583 12074667618 11828245830 (.branch 5578948607 10692984831 10692984831 .nil .nil) .nil) (.branch 6441664507 12346523639 10927221468 .nil .nil)) (.branch 7206139903 13811768148 13811768148 (.branch 6442432511 10219030880 10219030880 .nil .nil) (.branch 7440687103 14261316948 14261316948 .nil .nil)))
private def table58 : Tree := (.branch 4966041727 9518246644 9518246644 table116 table117)
private def table118 : Tree := (.branch 8588877823 16462015828 16462015828 (.branch 8312046097 15931421686 15931421686 (.branch 7449083903 14277410815 14277410815 (.branch 7448428543 14276154708 14080590945 .nil .nil) .nil) (.branch 8321465311 10936782980 10936782980 .nil .nil)) (.branch 9259710463 16382564666 16382564666 (.branch 9068084863 17380495988 16948926110 .nil .nil) (.branch 9260908543 17750074708 17750074708 .nil .nil)))
private def table119 : Tree := (.branch 9663663103 18522020948 18522020948 (.branch 9260924927 17387859047 17387859047 (.branch 9260924923 17750106103 17750106103 .nil .nil) (.branch 9261022207 17750292564 17750292564 .nil .nil)) (.branch 12599687167 24149400404 24149400404 (.branch 12482248703 19799428977 19680041751 .nil .nil) (.branch 12614156287 24177132884 23170089890 .nil .nil)))
private def table59 : Tree := (.branch 9260920831 17750098260 17750098260 table118 table119)
private def table29 : Tree := (.branch 7447641847 9788329284 9782991343 table58 table59)
private def table14 : Tree := (.branch 4159668223 7972697428 7972697428 table28 table29)
private def table120 : Tree := (.branch 14881390591 28522665300 28522665300 (.branch 12883310591 24693011967 24693011967 (.branch 12882804607 24692042164 24670626689 (.branch 12882796543 24692026708 21948468185 .nil .nil) .nil) (.branch 14568387991 27922743650 27352891739 .nil .nil)) (.branch 14898167743 26358296776 26358296776 (.branch 14897119231 28552811860 28552811860 .nil .nil) (.branch 16624123903 31862904148 31862904148 .nil .nil)))
private def table121 : Tree := (.branch 25769730043 49391982583 49391982583 (.branch 24964496383 47848618068 47848618068 (.branch 19864184671 38073020620 38073020620 (.branch 19861779967 26104053671 26104053671 .nil .nil) .nil) (.branch 25229852671 33159234939 33159234939 .nil .nil)) (.branch 25769752831 49199839387 48715423160 (.branch 25769730047 36650282733 36650282733 .nil .nil) (.branch 29790568447 39153318530 39153318530 .nil .nil)))
private def table60 : Tree := (.branch 18134073343 34756973908 34730594333 table120 table121)
private def table122 : Tree := (.branch 37043830783 71000675668 71000675668 (.branch 33285865471 63797908820 63797908820 (.branch 33285860863 58329508560 58098957143 (.branch 33277345663 63781579188 56694737056 .nil .nil) .nil) (.branch 37037244427 70988051819 70988051819 .nil .nil)) (.branch 38654656511 74088091647 71124567981 (.branch 37044092927 71001178111 71001178111 .nil .nil) (.branch 39723540991 76136786900 76063194219 .nil .nil)))
private def table123 : Tree := (.branch 59592595423 114219141228 112624139509 (.branch 51539200463 98783467555 98783467555 (.branch 50465480671 89285081187 89285081187 .nil .nil) (.branch 51539607551 98784247807 98784247807 .nil .nil)) (.branch 68718952447 131711325524 131711325524 (.branch 59592671231 114219286527 109650515065 .nil .nil) (.branch 72532097023 139019852628 139019852628 .nil .nil)))
private def table61 : Tree := (.branch 50456625151 96708531540 96708531540 table122 table123)
private def table30 : Tree := (.branch 29796335551 57109643140 57109643140 table60 table61)
private def table124 : Tree := (.branch 103078428671 197566988287 197566988287 (.branch 100931600383 176870614005 176706996415 (.branch 100797496831 193195202260 193195202260 (.branch 79456738687 152292082484 135370739985 .nil .nil) .nil) (.branch 103058112511 182333583674 182333583674 .nil .nil)) (.branch 137422045183 240815774416 240815774416 (.branch 119017570303 228117009748 202770675331 .nil .nil) (.branch 137437872127 263422588244 227142830581 .nil .nil)))
private def table125 : Tree := (.branch 206156857343 387070017869 387070017869 (.branch 206116487167 395056600404 395056600404 (.branch 201595027327 386390469044 386390469044 .nil .nil) (.branch 206156853887 395133969951 395133969951 .nil .nil)) (.branch 206158430111 395136991047 395136991047 (.branch 206157807103 395135796948 395135796948 .nil .nil) (.branch 238370684927 456877146111 456877146111 .nil .nil)))
private def table62 : Tree := (.branch 148176109567 284004210004 284004210004 table124 table125)
private def table126 : Tree := (.branch 635655159511 1218339055730 1169605493501 (.branch 412249747423 790145349228 790145349228 (.branch 274842779647 526781994324 505710714551 (.branch 266287972351 510385280340 510385280340 .nil .nil) .nil) (.branch 412316045311 790272420180 758661523373 .nil .nil)) (.branch 953481526783 1827506259668 1827506259668 (.branch 824633720831 1580547964927 1580547964927 .nil .nil) (.branch 1099503239167 2107381208404 2107381208404 .nil .nil)))
private def table127 : Tree := (.branch 8796067856383 16859130058068 16859130058068 (.branch 2199006445567 4214762354004 4214762354004 (.branch 2127887859703 3764724674859 3764724674859 .nil .nil) (.branch 3298534881791 6322191856767 6322191856767 .nil .nil)) (.branch 70359751589887 134856190547284 134856190547284 (.branch 26388279066623 50577534877695 44957808780173 .nil .nil) (.branch 2305843009213693951 4419532434326246740 4358990894129996784 .nil .nil)))
private def table63 : Tree := (.branch 1614905606143 3095235745108 3093445556707 table126 table127)
private def table31 : Tree := (.branch 265985982463 466108769269 466108769269 table62 table63)
private def table15 : Tree := (.branch 74077683703 141982227098 141982227098 table30 table31)
private def table7 : Tree := (.branch 12879921631 24686516460 24672238544 table14 table15)
private def table3 : Tree := (.branch 1577046271 2015114679 2011912850 table6 table7)
private def table1 : Tree := (.branch 72336931 138645785 138645785 table2 table3)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok64 : checked table64=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok65 : checked table65=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok32 : checked table32=true := branch_ok (by decide +kernel) ok64 ok65
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok66 : checked table66=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok67 : checked table67=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok33 : checked table33=true := branch_ok (by decide +kernel) ok66 ok67
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok16 : checked table16=true := branch_ok (by decide +kernel) ok32 ok33
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok68 : checked table68=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok69 : checked table69=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok34 : checked table34=true := branch_ok (by decide +kernel) ok68 ok69
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok70 : checked table70=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok71 : checked table71=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok35 : checked table35=true := branch_ok (by decide +kernel) ok70 ok71
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok17 : checked table17=true := branch_ok (by decide +kernel) ok34 ok35
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok8 : checked table8=true := branch_ok (by decide +kernel) ok16 ok17
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok72 : checked table72=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok73 : checked table73=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok36 : checked table36=true := branch_ok (by decide +kernel) ok72 ok73
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok74 : checked table74=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok75 : checked table75=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok37 : checked table37=true := branch_ok (by decide +kernel) ok74 ok75
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok18 : checked table18=true := branch_ok (by decide +kernel) ok36 ok37
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok76 : checked table76=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok77 : checked table77=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok38 : checked table38=true := branch_ok (by decide +kernel) ok76 ok77
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok78 : checked table78=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok79 : checked table79=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok39 : checked table39=true := branch_ok (by decide +kernel) ok78 ok79
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok19 : checked table19=true := branch_ok (by decide +kernel) ok38 ok39
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok9 : checked table9=true := branch_ok (by decide +kernel) ok18 ok19
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok4 : checked table4=true := branch_ok (by decide +kernel) ok8 ok9
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok80 : checked table80=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok81 : checked table81=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok40 : checked table40=true := branch_ok (by decide +kernel) ok80 ok81
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok82 : checked table82=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok83 : checked table83=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok41 : checked table41=true := branch_ok (by decide +kernel) ok82 ok83
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok20 : checked table20=true := branch_ok (by decide +kernel) ok40 ok41
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok84 : checked table84=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok85 : checked table85=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok42 : checked table42=true := branch_ok (by decide +kernel) ok84 ok85
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok86 : checked table86=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok87 : checked table87=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok43 : checked table43=true := branch_ok (by decide +kernel) ok86 ok87
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok21 : checked table21=true := branch_ok (by decide +kernel) ok42 ok43
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok10 : checked table10=true := branch_ok (by decide +kernel) ok20 ok21
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok88 : checked table88=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok89 : checked table89=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok44 : checked table44=true := branch_ok (by decide +kernel) ok88 ok89
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok90 : checked table90=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok91 : checked table91=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok45 : checked table45=true := branch_ok (by decide +kernel) ok90 ok91
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok22 : checked table22=true := branch_ok (by decide +kernel) ok44 ok45
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok92 : checked table92=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok93 : checked table93=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok46 : checked table46=true := branch_ok (by decide +kernel) ok92 ok93
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok94 : checked table94=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok95 : checked table95=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok47 : checked table47=true := branch_ok (by decide +kernel) ok94 ok95
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok23 : checked table23=true := branch_ok (by decide +kernel) ok46 ok47
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok11 : checked table11=true := branch_ok (by decide +kernel) ok22 ok23
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok5 : checked table5=true := branch_ok (by decide +kernel) ok10 ok11
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok2 : checked table2=true := branch_ok (by decide +kernel) ok4 ok5
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok96 : checked table96=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok97 : checked table97=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok48 : checked table48=true := branch_ok (by decide +kernel) ok96 ok97
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok98 : checked table98=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok99 : checked table99=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok49 : checked table49=true := branch_ok (by decide +kernel) ok98 ok99
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok24 : checked table24=true := branch_ok (by decide +kernel) ok48 ok49
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok100 : checked table100=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok101 : checked table101=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok50 : checked table50=true := branch_ok (by decide +kernel) ok100 ok101
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok102 : checked table102=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok103 : checked table103=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok51 : checked table51=true := branch_ok (by decide +kernel) ok102 ok103
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok25 : checked table25=true := branch_ok (by decide +kernel) ok50 ok51
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok12 : checked table12=true := branch_ok (by decide +kernel) ok24 ok25
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok104 : checked table104=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok105 : checked table105=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok52 : checked table52=true := branch_ok (by decide +kernel) ok104 ok105
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok106 : checked table106=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok107 : checked table107=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok53 : checked table53=true := branch_ok (by decide +kernel) ok106 ok107
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok26 : checked table26=true := branch_ok (by decide +kernel) ok52 ok53
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok108 : checked table108=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok109 : checked table109=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok54 : checked table54=true := branch_ok (by decide +kernel) ok108 ok109
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok110 : checked table110=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok111 : checked table111=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok55 : checked table55=true := branch_ok (by decide +kernel) ok110 ok111
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok27 : checked table27=true := branch_ok (by decide +kernel) ok54 ok55
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok13 : checked table13=true := branch_ok (by decide +kernel) ok26 ok27
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok6 : checked table6=true := branch_ok (by decide +kernel) ok12 ok13
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok112 : checked table112=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok113 : checked table113=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok56 : checked table56=true := branch_ok (by decide +kernel) ok112 ok113
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok114 : checked table114=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok115 : checked table115=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok57 : checked table57=true := branch_ok (by decide +kernel) ok114 ok115
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok28 : checked table28=true := branch_ok (by decide +kernel) ok56 ok57
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok116 : checked table116=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok117 : checked table117=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok58 : checked table58=true := branch_ok (by decide +kernel) ok116 ok117
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok118 : checked table118=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok119 : checked table119=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok59 : checked table59=true := branch_ok (by decide +kernel) ok118 ok119
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok29 : checked table29=true := branch_ok (by decide +kernel) ok58 ok59
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok14 : checked table14=true := branch_ok (by decide +kernel) ok28 ok29
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok120 : checked table120=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok121 : checked table121=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok60 : checked table60=true := branch_ok (by decide +kernel) ok120 ok121
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok122 : checked table122=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok123 : checked table123=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok61 : checked table61=true := branch_ok (by decide +kernel) ok122 ok123
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok30 : checked table30=true := branch_ok (by decide +kernel) ok60 ok61
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok124 : checked table124=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok125 : checked table125=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok62 : checked table62=true := branch_ok (by decide +kernel) ok124 ok125
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok126 : checked table126=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok127 : checked table127=true := branch_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok63 : checked table63=true := branch_ok (by decide +kernel) ok126 ok127
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok31 : checked table31=true := branch_ok (by decide +kernel) ok62 ok63
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok15 : checked table15=true := branch_ok (by decide +kernel) ok30 ok31
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok7 : checked table7=true := branch_ok (by decide +kernel) ok14 ok15
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok3 : checked table3=true := branch_ok (by decide +kernel) ok6 ok7
set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem ok1 : checked table1=true := branch_ok (by decide +kernel) ok2 ok3
def table := table1
theorem correct : checked table=true := ok1
end Memo

def fast (s : Node) (p : Nat) : Nat :=
  if enabled s then
    if p<2 then effective 3 s p else
    match Memo.lookup p Memo.table with
    | none => efficient (!s.parts.isEmpty) 3 p
    | some (u,v) => if s.parts.isEmpty then u else v
  else p

theorem fast_eq (s : Node) (p : Nat) : fast s p=effective 3 s p := by
  unfold fast
  by_cases e : enabled s=true
  · rw [if_pos e]
    by_cases h : p<2
    · rw [if_pos h]
    · rw [if_neg h]; unfold effective; rw [if_pos e]
      cases z : Memo.lookup p Memo.table with
      | none => exact efficient_eq _ _ _ (by omega)
      | some ab =>
        obtain ⟨u,v⟩:=ab
        obtain ⟨hu,hv⟩:=Memo.found p _ Memo.correct z
        cases empt : s.parts.isEmpty <;> simp [hu,hv,efficient_eq _ _ _ (by omega : 2≤p)]
  · rw [if_neg e]; simp [effective,e]

theorem fast_ge (s : Node) {p : Nat} (hp : 2≤p) : p≤fast s p := by
  rw [fast_eq]; exact effective_ge _ _ hp

theorem fast_forest {a s S} (st : Realizes side a s S) :
    (∏p∈S,AW p) ≤ ∏p∈ElevenMinimalRoots.roots S,BW (fast s p) := by
  simpa only [fast_eq] using forest st 3
end PP77DeepHeight

namespace OMA.ElevenParentRapid
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplayCap ElevenReplaySound
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
set_option maxHeartbeats 1000000 in
theorem owned_forest {a s S} (st : Realizes side a s S) (F : Nat→Nat) (smooth mers : ℚ)
    (hf : ∀r∈s.openPrimes.toFinset, 2 ≤ F r)
    (charge : ∀p∈ElevenMinimalRoots.roots S,(used p).Nonempty →
      ∃r∈used p,F r ≤ PP77DeepHeight.fast s p)
    (hsmooth : ∀R⊆S,(∀p∈R,3∣p+1 ∧ ∃k j:Nat,p+1=2^k*3^j)→(∏p∈R,BW (PP77DeepHeight.fast s p)) ≤ smooth)
    (hmers : ∀R⊆S,(∀p∈R,∃k:Nat,p+1=2^k)→(∏p∈R,BW (PP77DeepHeight.fast s p)) ≤ mers) :
    (∏p∈S,AW p)  ≤  (∏r∈s.openPrimes.toFinset,BW (F r))*(smooth*mers) := by
  classical
  let roots:=ElevenMinimalRoots.roots S
  let A:=roots.filter (fun p=>(used p).Nonempty)
  let E:=roots.filter (fun p=>¬(used p).Nonempty)
  let E3:=E.filter (fun p=>3∣p+1)
  let EM:=E.filter (fun p=>¬3∣p+1)
  let wt:=fun p=>BW (PP77DeepHeight.fast s p)
  have rootmem : ∀p∈roots,p∈S := fun p h=>(Finset.mem_filter.mp h).1
  have eb : ∀p∈E,used p=∅ := fun p h=>Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp h).2
  have esub : E⊆S := fun p h=>rootmem _ (Finset.mem_filter.mp h).1
  have e3sub : E3⊆S := fun p h=>esub (Finset.mem_filter.mp h).1
  have emsub : EM⊆S := fun p h=>esub (Finset.mem_filter.mp h).1
  have eform : ∀p∈E,p+1=2^(p+1).factorization 2*3^(cost p) := by
    intro p hp
    simpa [eb p hp] using candidate_shape ((graph st.state).2.2 p (esub hp))
  have bound3 := hsmooth E3 e3sub (by
    intro p hp
    exact ⟨(mem_filter.mp hp).2,_,_,eform p (mem_filter.mp hp).1⟩)
  have boundM := hmers EM emsub (by
    intro p hp
    obtain ⟨he,n⟩:=mem_filter.mp hp
    use (p+1).factorization 2
    have zero : cost p=0 := Nat.factorization_eq_zero_of_not_dvd n
    simpa [zero] using eform p he)
  have effnonneg {p} (h : p∈S) : 0  ≤  wt p := by
    have p5:=(st.state.future _ h).2
    apply (bpos _).le
    exact (show 2 ≤ p by omega).trans (PP77DeepHeight.fast_ge s (by omega))
  have effle {p} (h : p∈S) : wt p ≤ BW p := by
    have p5:=(st.state.future _ h).2
    exact B_anti (by omega : 2 ≤ p) (PP77DeepHeight.fast_ge s (by omega))
  have e_bound : (∏p∈E,wt p)  ≤  smooth*mers := by
    have decomp := (Finset.prod_filter_mul_prod_filter_not E (fun p=>3∣p+1) wt).symm
    change (∏p∈E,wt p)=(∏p∈E3,wt p)*(∏p∈EM,wt p) at decomp
    rw [decomp]
    have le3 := bound3
    have leM := boundM
    exact mul_le_mul le3 leM (Finset.prod_nonneg fun p hp=>effnonneg (emsub hp))
      ((Finset.prod_nonneg fun p hp=>effnonneg (e3sub hp)).trans le3)
  have assign : ∀p∈A,∃r∈used p,F r ≤ PP77DeepHeight.fast s p := fun p h=>
    charge p (mem_filter.mp h).1 (mem_filter.mp h).2
  let g:=fun p=>if h:p∈A then (assign p h).choose else 0
  have info (p) (hp : p∈A) : g p∈used p ∧ F (g p) ≤ PP77DeepHeight.fast s p := by
    simpa [g,hp] using (assign p hp).choose_spec
  have gold (p) (hp : p∈A) : g p∈s.openPrimes.toFinset :=
    root_old st (mem_filter.mp hp).1 (info p hp).1
  have inj : Set.InjOn g (A:Set Nat) := by
    intro p hp q hq same
    obtain ⟨pr,nt,nh,dv⟩ := used_iff.mp (info p hp).1
    have eq2 := (used_iff.mp (info q hq).1).2.2.2
    exact (graph st.state).2.1 p (rootmem _ (mem_filter.mp hp).1) q (rootmem _ (mem_filter.mp hq).1)
      _ pr nt nh dv (same ▸ eq2)
  have hA : (∏p∈A,wt p) ≤ ∏r∈s.openPrimes.toFinset,BW (F r) := by
    calc _  ≤  ∏p∈A,BW (F (g p)) := Finset.prod_le_prod (fun p hp=>effnonneg (rootmem _ (mem_filter.mp hp).1))
           (fun p hp=>B_anti (hf _ (gold p hp)) (info p hp).2)
         _ = ∏r∈A.image g,BW (F r) := (Finset.prod_image (f:=fun r=>BW (F r)) (s:=A) (g:=g) inj).symm
         _  ≤  _ := by
           apply Finset.prod_le_prod_of_subset_of_one_le
           · intro z hz
             obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
             exact gold p hp
           · intro z hz
             obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
             exact (bpos (hf _ (gold _ hp))).le
           · exact fun z hz _=>bone (hf _ hz)
  have first := PP77DeepHeight.fast_forest st
  change (∏p∈S, AW p)  ≤  ∏p∈roots,wt p at first
  apply first.trans
  rw [←Finset.prod_filter_mul_prod_filter_not roots (fun p=>(used p).Nonempty) wt]
  exact mul_le_mul hA e_bound (Finset.prod_nonneg (fun p hp=>effnonneg (esub hp)))
    (Finset.prod_nonneg (fun p hp=>(bpos (hf _ hp)).le))

end OMA.ElevenParentRapid


/-  The charge is attached to the root prime. Distinct roots can have the same certified path bound. -/
namespace PP77RootHeight
open Finset ElevenForest OMA.ElevenParentRapid
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

private theorem one_le_weight {n : Nat} (h : 2≤n) : 1 ≤ ElevenForest.BW n := by
  unfold ElevenForest.BW
  have hn : (1:ℚ)<n := by exact_mod_cast (show 1<n by omega)
  exact (le_div_iff₀ (by linarith)).mpr (by linarith)

private theorem one_le_cap {F : Nat} (h : 2 ≤ F) (b : Nat) (xs : List Nat)
    (hs : ∀ n∈xs,2≤n) : 1 ≤ rootCap F b xs := by
  induction b generalizing xs with
  | zero => simp [rootCap]
  | succ k ih =>
    cases xs with
    | nil => exact one_le_pow₀ (one_le_weight h)
    | cons y ys =>
      exact one_le_mul_of_one_le_of_one_le (one_le_weight (hs y (by simp)))
        (ih ys (fun q hq=>hs q (by simp [hq])))

theorem indexed_cap (value price : Nat → Nat) {F : Nat} (hf : 2 ≤ F)
    (b : Nat) (keys : List Nat) (R : Finset Nat)
    (bounds : ∀ p∈keys, 2≤price p ∧ price p≤F ∧ price p≤value p)
    (ordered : keys.Pairwise (fun p q=>price p≤price q)) (card : R.card≤b)
    (cover : ∀ p∈R, p∈keys ∨ F≤value p) :
    (∏p∈R,ElevenForest.BW (value p)) ≤ rootCap F b (keys.map price) := by
  classical
  induction b generalizing keys R with
  | zero =>
    have empty : R=∅ := Finset.card_eq_zero.mp (by omega)
    simp [empty,rootCap]
  | succ b ih =>
    cases keys with
    | nil =>
      apply prod_le_pow_of_card (one_le_weight hf) _ card
      intro p hp
      have low : F≤value p := by simpa using cover p hp
      exact ⟨zero_le_one.trans (one_le_weight (hf.trans low)),B_anti hf low⟩
    | cons y ys =>
      obtain ⟨ord,tail⟩ := List.pairwise_cons.mp ordered
      have hy := bounds y (by simp)
      have inTail : ∀p∈ys,2≤price p ∧ price p≤F ∧ price p≤value p :=
        fun p hp => bounds p (List.mem_cons_of_mem _ hp)
      by_cases nonempty : R.Nonempty
      · obtain ⟨q,hq,pick⟩ : ∃q∈R,y∈R → q=y := by
          by_cases yes : y∈R
          · exact ⟨y,yes,fun _=>rfl⟩
          · obtain ⟨q,hq⟩:=nonempty; exact ⟨q,hq,fun h=>(yes h).elim⟩
        have low : price y≤value q := by
          rcases cover q hq with eq|far
          · rcases List.mem_cons.mp eq with eq|tail
            · exact eq ▸ hy.2.2
            · exact (ord q tail).trans (inTail q tail).2.2
          · exact hy.2.1.trans far
        have rest := ih ys (R.erase q) inTail tail (by rw [Finset.card_erase_of_mem hq]; omega)
          (by
            intro p hp
            obtain ⟨ne,hr⟩:=Finset.mem_erase.mp hp
            rcases cover p hr with found|far
            · rcases List.mem_cons.mp found with eq|mem
              · subst p; exact (ne (pick hr).symm).elim
              · exact Or.inl mem
            · exact Or.inr far)
        rw [←Finset.mul_prod_erase R (fun p=>ElevenForest.BW (value p)) hq]
        apply mul_le_mul (B_anti hy.1 low) rest _ (zero_le_one.trans (one_le_weight hy.1))
        apply Finset.prod_nonneg
        intro p hp
        rcases cover p (Finset.mem_of_mem_erase hp) with mem|far
        · exact zero_le_one.trans (one_le_weight ((bounds p mem).1.trans (bounds p mem).2.2))
        · exact zero_le_one.trans (one_le_weight (hf.trans far))
      · have empty := Finset.not_nonempty_iff_eq_empty.mp nonempty
        rw [empty,Finset.prod_empty]
        apply one_le_cap hf
        intro p hp
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
        exact (bounds q hq).1
end PP77RootHeight

namespace PP77RootHeight
open Finset ElevenForest OMA.ElevenParentRapid Core243Large
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

/- Finite Mersenne classification from the existing Core243Large census. -/
private theorem mCheck_all : (List.range 62).all mCheck = true := by decide
private theorem mExp_allowed {q k : Nat} (hq : q.Prime)
    (hk : q+1=2^k) (h62 : k<62) : k ∈ mExponents := by
  have hm := (List.all_eq_true.mp mCheck_all) k (List.mem_range.mpr h62)
  have heq : 2^k-1=q := by omega
  simp only [mCheck, Bool.or_eq_true, decide_eq_true_eq, or_assoc] at hm
  rcases hm with hlt | hmem | h
  · have hp := hq.two_le
    interval_cases k <;> norm_num at hk <;> omega
  · simpa using hmem
  · rw [heq] at h
    exact False.elim (Core243Event.divisorReject_sound h hq)
private theorem mValues_map :
    mExponents.map (fun k => 2^k-1) = mValues := by decide
private theorem mValues_nodup : mValues.Nodup := by decide
private theorem mValues_ge (p : Nat) (hp : p ∈ mValues) : 2 ≤ p := by
  simp only [mValues,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with h|h|h|h|h|h|h|h|h <;> omega
private theorem mSmall {q k : Nat} (hq : q.Prime) (hk : q+1=2^k)
    (hsmall : q<2^62-1) : q ∈ mValues := by
  have hk62 : k<62 := by
    by_contra! hn
    have hp : 2^62 ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hn
    omega
  rw [← mValues_map]
  exact List.mem_map.mpr ⟨k,mExp_allowed hq hk hk62,by omega⟩

theorem shifted_mersennes (s : OMA.ElevenCensusReplay.Node) (L : Nat) (R : Finset Nat)
    (prime : ∀ p∈R,p.Prime) (shape : ∀ p∈R,∃ k : Nat,p+1=2^k) (least : ∀ p∈R,L≤p) :
    (∏p∈R,ElevenForest.BW (PP77DeepHeight.fast s p)) ≤
      (∏p∈mValues.toFinset.filter (fun p=>L≤p),ElevenForest.BW (PP77DeepHeight.fast s p)) * ((2^60 : ℚ)/(2^60-1)) := by
  classical
  let S := R.filter (fun p=>p<2^62-1)
  let Q := R.filter (fun p=>¬p<2^62-1)
  have ss : S⊆R := Finset.filter_subset _ _
  have qs : Q⊆R := Finset.filter_subset _ _
  have sub : S⊆mValues.toFinset.filter (fun p=>L≤p) := by
    intro p hp
    obtain ⟨k,eq⟩ := shape p (ss hp)
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mSmall (prime p (ss hp)) eq
       (Finset.mem_filter.mp hp).2),least p (ss hp)⟩
  have small : (∏p∈S,ElevenForest.BW (PP77DeepHeight.fast s p)) ≤
      ∏p∈mValues.toFinset.filter (fun p=>L≤p), ElevenForest.BW (PP77DeepHeight.fast s p) := by
    apply Finset.prod_le_prod_of_subset_of_one_le sub
    · intro p hp
      have h:= (prime p (ss hp)).two_le
      exact zero_le_one.trans (one_le_weight (h.trans (PP77DeepHeight.fast_ge s h)))
    · intro p hp _
      have h:=mValues_ge _ (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1)
      exact one_le_weight (h.trans (PP77DeepHeight.fast_ge s h))
  have far (p : Nat) (hp : p∈Q) : 2^62-2 < p := by
    have h := (Finset.mem_filter.mp hp).2
    omega
  have tail := Core243Large.dynamic_tail (x:=2^62-2) (R:=Q) (by decide)
    (fun p hp=>shape p (qs hp)) far
  have cv : (Core243Large.dyadicCeiling (2^62-2) : ℚ) /
      ((Core243Large.dyadicCeiling (2^62-2) : ℚ)-4) = (2^60 : ℚ)/(2^60-1) := by
    rw [show Core243Large.dyadicCeiling (2^62-2)=2^62 by decide +kernel]
    norm_num
  rw [cv] at tail
  have large : (∏p∈Q,ElevenForest.BW (PP77DeepHeight.fast s p)) ≤ ((2^60 : ℚ)/(2^60-1)) := by
    apply le_trans _ tail
    apply Finset.prod_le_prod
    · intro p hp
      have h := (prime p (qs hp)).two_le
      exact zero_le_one.trans (one_le_weight (h.trans (PP77DeepHeight.fast_ge s h)))
    · intro p hp
      have h := (prime p (qs hp)).two_le
      exact B_anti h (PP77DeepHeight.fast_ge s h)
  rw [←Finset.prod_filter_mul_prod_filter_not R (fun p=>p<2^62-1) (fun p=>ElevenForest.BW (PP77DeepHeight.fast s p))]
  apply mul_le_mul small large
  · apply Finset.prod_nonneg
    intro p hp
    have h := (prime p (qs hp)).two_le
    exact zero_le_one.trans (one_le_weight (h.trans (PP77DeepHeight.fast_ge s h)))
  · apply Finset.prod_nonneg
    intro p hp
    have h:=mValues_ge _ (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1)
    exact zero_le_one.trans (one_le_weight (h.trans (PP77DeepHeight.fast_ge s h)))
end PP77RootHeight

namespace PP77RootHeight
open Finset ElevenForest OMA.ElevenPartitionBridge OMA.ElevenRemainingWeight OMA.ElevenCensusReplay
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
private theorem empty_support {p k j : ℕ} (h : p+1=2^k*3^j) : used p=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
  rw [h] at dv
  rcases pr.dvd_mul.mp dv with d|d
  · exact c2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow d))
  · exact c3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow d))


def boundPrice (F : Nat) (E : Nat → Nat) (p : Nat) : Nat := min F (E p)
def sortedKeys (F : Nat) (E : Nat → Nat) (keys : List Nat) : List Nat :=
  keys.insertionSort (fun p q=>decide (boundPrice F E p ≤ boundPrice F E q))
def heights (F : Nat) (E : Nat → Nat) (keys : List Nat) : List Nat :=
  (sortedKeys F E keys).map (boundPrice F E)

theorem shifted_smooth {a z b : Nat} {O S R : Finset Nat} {es : List Entry} {C : Nat}
    (st : State a z b O S) (cat : Catalog O S es C) (C1 : 1≤C)
    (small : ∀p∈S,cost p≤5) (sub : R⊆S)
    (smooth : ∀p∈R, 3∣p+1 ∧ ∃ k j : Nat, p+1=2^k*3^j)
    (E : Nat → Nat) (major : ∀p,2≤p → p≤E p) :
    (∏p∈R,ElevenForest.BW (E p)) ≤ ∏j∈Icc 1 5,
      rootCap (smoothFloor C j) (count S j) (heights (smoothFloor C j) E (smoothList es j)) := by
  classical
  have maps (p : ℕ) (hp : p∈R) : cost p∈Icc 1 5 :=
    mem_Icc.mpr ⟨Nat.prime_three.factorization_pos_of_dvd (by omega) (smooth _ hp).1,small _ (sub hp)⟩
  rw [← Finset.prod_fiberwise_of_maps_to maps (fun p=>ElevenForest.BW (E p))]
  apply Finset.prod_le_prod
  · intro j hj
    apply Finset.prod_nonneg
    intro p hp
    have hp5 := (st.future _ (sub (mem_filter.mp hp).1)).2
    have h:=major p (by omega)
    exact zero_le_one.trans (one_le_weight (by omega))
  · intro j hj
    let F:=smoothFloor C j
    have hf : 2≤F := ((by omega : 2≤C+1).trans (le_max_left _ _))
    let ks:=smoothList es j
    let sorted:=sortedKeys F E ks
    change _ ≤ rootCap F (count S j) (sorted.map (boundPrice F E))
    apply indexed_cap E (boundPrice F E) hf
    · intro p hp
      have raw : p∈ks := by simpa [sorted,sortedKeys] using hp
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp raw
      have lo := (cat.bounds _ (List.mem_filter.mp he).1).1
      exact ⟨le_min hf (lo.trans (major _ lo)), min_le_left _ _,min_le_right _ _⟩
    · unfold sorted sortedKeys
      simpa only [decide_eq_true_eq] using List.pairwise_insertionSort
        (r:=fun p q : Nat=>decide (boundPrice F E p≤boundPrice F E q)) ks
    · apply Finset.card_le_card
      intro p hp
      obtain ⟨hr,eq⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨sub hr,eq⟩
    · intro p hp
      obtain ⟨hr,hj'⟩ := mem_filter.mp hp
      obtain ⟨_,k,t,shape⟩ := smooth _ hr
      have empty := empty_support shape
      by_cases hi : p≤C
      · left
        suffices mem : p∈ks by simpa [sorted,sortedKeys] using mem
        apply List.mem_map.mpr
        refine ⟨entry p,List.mem_filter.mpr ⟨cat.cover _ (sub hr) hi (by simp [empty]),?_⟩,rfl⟩
        simp [entry,empty,hj']
      · right
        have odd := Nat.odd_iff.mp ((st.future p (sub hr)).1.odd_of_ne_two (by have := (st.future p (sub hr)).2; omega))
        have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
        have twos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
        have two : 2≤2^(p+1).factorization 2 := Nat.pow_le_pow_right (n:=2) (by decide) twos
        have form := candidate_shape ((graph st).2.2 _ (sub hr))
        rw [empty,Finset.prod_empty,mul_one,hj'] at form
        have bound := Nat.mul_le_mul_right (3^j) two
        apply le_trans (b:=p) (max_le (by omega) (by omega))
        exact major _ ((st.future _ (sub hr)).1.two_le)

end PP77RootHeight

namespace PP77RootHeight
open Finset ElevenForest OMA.ElevenCensusReplay OMA.ElevenParentRapid OMA.ElevenReplayCap
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def finiteTail (s : Node) (L : Nat) : Ratio :=
  let ps := Core243Large.mValues.filter (fun p=>L≤p)
  ps.foldl (fun v p=>includePath v (PP77DeepHeight.fast s p)) ⟨2^60,2^60-1⟩

def tail (s : Node) (L : Nat) : Ratio :=
  if L>2305843009213693951 then
    let v:=Core243Large.mtDynamic (L-1)
    ⟨v.n,v.d⟩
  else finiteTail s L

private theorem path_value (v : Ratio) {p : ℕ} (hp : 1≤p) :
    val (includePath v p)=val v * ElevenForest.BW p := by
  simp [OMA.ElevenReplayCap.val,includePath,ElevenForest.BW,Nat.cast_sub hp,div_mul_div_comm]

private theorem fold_value {α : Type} (xs : List α) (step : Ratio → α → Ratio) (f : α → ℚ)
    (h : ∀v,∀x∈xs,val (step v x)=val v*f x) (v : Ratio) :
    val (xs.foldl step v)=val v*(xs.map f).prod := by
  induction xs generalizing v with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih (fun v y hy => h v y (by simp [hy])),h v x (by simp)]
    simp [mul_assoc]

set_option maxHeartbeats 1000000 in
theorem tail_bound (s : Node) (L : Nat) (R : Finset Nat)
    (prime : ∀p∈R,p.Prime) (shape : ∀p∈R,∃ k : Nat,p+1=2^k)
    (least : ∀p∈R,L≤p) :
    (∏p∈R,ElevenForest.BW (PP77DeepHeight.fast s p)) ≤ val (tail s L) := by
  unfold tail
  split
  · rename_i h
    change _ ≤ (Core243Large.mtDynamic (L-1)).val
    apply le_trans _ (Core243Large.mersenne_dynamic (L-1) R prime shape (fun p hp=>by have := least p hp; omega))
    apply Finset.prod_le_prod
    · intro p hp; exact zero_le_one.trans (one_le_weight ((prime p hp).two_le.trans (PP77DeepHeight.fast_ge _ (prime p hp).two_le)))
    · intro p hp; exact B_anti (prime p hp).two_le (PP77DeepHeight.fast_ge _ (prime p hp).two_le)
  · unfold finiteTail
    let xs:=Core243Large.mValues.filter (fun p=>decide (L≤p))
    change _ ≤ OMA.ElevenReplayCap.val (xs.foldl (fun v p=>includePath v (PP77DeepHeight.fast s p)) ⟨2^60,2^60-1⟩)
    rw [fold_value xs _ (fun p=>ElevenForest.BW (PP77DeepHeight.fast s p)) (by
      intro v p hp
      have gt:=mValues_ge p (List.mem_filter.mp hp).1
      exact path_value _ ((show 1≤p by omega).trans (PP77DeepHeight.fast_ge s gt)))]
    have nd : xs.Nodup := mValues_nodup.filter _
    rw [← List.prod_toFinset _ nd]
    have members : xs.toFinset=Core243Large.mValues.toFinset.filter (fun p=>L≤p) := by
      ext p; simp [xs]
    rw [members,mul_comm]
    have c : OMA.ElevenReplayCap.val (⟨2^60,2^60-1⟩ : Ratio) = (2^60 : ℚ)/(2^60-1) := by norm_num [OMA.ElevenReplayCap.val]
    rw [c]
    exact shifted_mersennes s _ _ prime shape least

def heightCap (ps : List Nat) (s : Node) (C : Nat) (v : Ratio) (j : Nat) : Ratio :=
  let b:=s.parts.count j
  if b=0 then v else
    let F:=max (C+1) (2*3^j-1)
    let keys:=OMA.ElevenCensusReplay.smoothList ps s.openPrimes j
    let hs:=heights F (PP77DeepHeight.fast s) keys
    let us:=hs.take b
    (List.replicate (b-us.length) F).foldl includePath (us.foldl includePath v)

private theorem cap_take (f n : ℕ) (l : List ℕ) :
    ((l.take n).map ElevenForest.BW).prod * ElevenForest.BW f^(n-(l.take n).length)=rootCap f n l := by
  induction n generalizing l with
  | zero => simp [rootCap]
  | succ n ih =>
    cases l with
    | nil => simp [rootCap]
    | cons x l => simpa [rootCap,mul_assoc] using congrArg (ElevenForest.BW x * ·) (ih l)

theorem height_value (ps : List Nat) (s : Node) (C j : Nat) (v : Ratio)
    (bound : ∀p∈ps,2≤p) (c1 : 1≤C) :
    val (heightCap ps s C v j)=val v * rootCap (max (C+1) (2*3^j-1)) (s.parts.count j)
        (heights (max (C+1) (2*3^j-1)) (PP77DeepHeight.fast s) (OMA.ElevenCensusReplay.smoothList ps s.openPrimes j)) := by
  let b:=s.parts.count j
  let F:=max (C+1) (2*3^j-1)
  let ks:=OMA.ElevenCensusReplay.smoothList ps s.openPrimes j
  let hs:=heights F (PP77DeepHeight.fast s) ks
  have f2 : 2≤F := (by omega : 2≤C+1).trans (le_max_left _ _)
  by_cases zero : b=0
  · simp [heightCap,show s.parts.count j=0 from zero,rootCap]
  · have nonzero : s.parts.count j≠0 := zero
    simp only [heightCap,nonzero,if_false]
    change val ((List.replicate (b-(hs.take b).length) F).foldl includePath
         ((hs.take b).foldl includePath v)) = val v*rootCap F b hs
    rw [fold_value _ includePath ElevenForest.BW (by
      intro a p hp
      have eq := (List.mem_replicate.mp hp).2
      exact path_value a (eq ▸ (by omega : 1≤F)))]
    rw [fold_value _ includePath ElevenForest.BW (by
      intro a p hp
      have m : p∈hs := List.mem_of_mem_take hp
      obtain ⟨key,hk,rfl⟩:=List.mem_map.mp m
      have raw : key∈ks := by simpa [sortedKeys] using hk
      have lo := bound key (List.mem_filter.mp raw).1
      exact path_value a ((show 1≤2 by decide).trans (le_min f2 (lo.trans (PP77DeepHeight.fast_ge s lo)))))]
    rw [List.map_replicate,List.prod_replicate,mul_assoc,cap_take]

end PP77RootHeight

namespace OMA.ElevenParentRapid
open ElevenCensusReplay

abbrev Prices := List (Nat×Nat)

def spent (s : Node) (p : Nat) := s.openPrimes.filter (fun r => (p+1)%r==0)

def lowerAt (xs : Prices) (r n : Nat) :=
  xs.map (fun (q,L)=>if r==q then (q,min L n) else (q,L))

def bestSlot (D : List Nat) (xs : Prices) : Option (Nat×Nat) :=
  xs.foldl (fun best x => if D.contains x.1 then
    match best with
    | none => some x
    | some y => if x.2 < y.2 then some x else best
    else best) none

def prices (s : Node) (ps : List Nat) (C : Nat) : Prices :=
  let rs:=ps.map (fun p=>(spent s p,PP77DeepHeight.fast s p))
  let base:=s.openPrimes.map (fun r=>(r,C+1))
  let unary:=rs.foldl (fun acc x=>match x.1 with
    | [r]=>lowerAt acc r x.2 | _=>acc) base
  rs.foldl (fun acc x=>match x.1 with
    | _::_::_ => match bestSlot x.1 acc with
                  | some (r,_)=>lowerAt acc r x.2
                  | none=>acc
    | _=>acc) unary

def coverage (s : Node) (ps : List Nat) (C : Nat) (P : Prices) : Bool :=
  P.map Prod.fst==s.openPrimes && P.all (fun (_,L)=>2 ≤ L && L ≤ C+1) &&
  ps.all (fun p=> (spent s p).isEmpty ||
    P.any (fun (r,L)=>(p+1)%r==0 && L ≤ PP77DeepHeight.fast s p))

def upper (s : Node) (ps : List Nat) (first C : Nat) (P : Prices) : Ratio :=
  let start:=P.foldl (fun v x=>includePath v x.2) (PP77RootHeight.tail s first)
  [1,2,3,4,5].foldl (PP77RootHeight.heightCap ps s C) start

def cut (s : Node) (x C : Nat) (xs : List Nat) : Bool :=
  let ps:=x::xs
  let P:=prices s ps C
  let v:=upper s ps x C P
  2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold) &&
    coverage s ps C P

def keep (s : Node) (hi C : Nat) : List Nat→List Nat
  | []=>[]
  | x::xs=>if hi < x || cut s x C xs then [] else x::keep s hi C xs

def run (side : Bool) (scale : Nat) : Nat→Node→Bool
  | 0,_=>false
  | k+1,s=>
    let N:=2^s.twos
    let hi:=ceiling s
    let C:=max hi (scale*hi)
    if 2*s.denominator ≤ N then true else
    if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ C+1 then false else
    (keep s hi C (ElevenCensusReplay.choices side s (floor s) C)).all (fun p=>run side scale k (after s p))

end OMA.ElevenParentRapid

namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenParentRapid
theorem rapid_upper_value {a s S x xs C} (r : ElevenReplaySound.Realizes side a s S)
    (cat : Cata s.openPrimes.toFinset S ((x::xs).map (tag s)) C)
    (P : Prices) (F : Nat→Nat) (hP : P.map Prod.fst=s.openPrimes)
    (hF : ∀w∈P,F w.1=w.2) (pos : ∀w∈P,2 ≤ w.2) :
    val (upper s (x::xs) x C P)=(∏r∈s.openPrimes.toFinset,BW (F r))*
      ((∏ j ∈ Icc 1 5,rootCap (ElevenRemainingWeight.smoothFloor C j) (ElevenPartitionBridge.count S j)
        (PP77RootHeight.heights (ElevenRemainingWeight.smoothFloor C j) (PP77DeepHeight.fast s) (ElevenRemainingWeight.smoothList ((x::xs).map (tag s)) j)))*val (PP77RootHeight.tail s x)) := by
  let vs:=x::xs
  let rs:=vs.map (tag s)
  have bounds (p : Nat) (hp : p∈vs) : 2 ≤ p ∧ p ≤ C := cat.bounds _ (List.mem_map_of_mem (f:=tag s) hp)
  have hh := bounds x (by simp [vs])
  let sm:=fun j=>rootCap (ElevenRemainingWeight.smoothFloor C j) (ElevenPartitionBridge.count S j)
    (PP77RootHeight.heights (ElevenRemainingWeight.smoothFloor C j) (PP77DeepHeight.fast s) (ElevenRemainingWeight.smoothList rs j))
  have jset : ([1,2,3,4,5]:List Nat).toFinset=Icc 1 5 := by decide
  have valJ (j : Nat) (hj : j∈([1,2,3,4,5]:List Nat)) (v : Ratio) :
      val (PP77RootHeight.heightCap vs s C v j)=val v*sm j := by
    have jmem : j∈Icc 1 5 := jset ▸ List.mem_toFinset.mpr hj
    rw [PP77RootHeight.height_value vs s C j v (fun p hp=>(bounds _ hp).1) (by omega)]
    simp only [sm,rs,rapid_smooth_tags,r.counts j (mem_Icc.mp jmem).1,ElevenRemainingWeight.smoothFloor]
  have jint:=List.prod_toFinset sm (l:=[1,2,3,4,5]) (by decide)
  rw [jset] at jint
  have ws : P.map (fun q=>BW q.2)=s.openPrimes.map (fun r=>BW (F r)) := by
    rw [←hP,List.map_map]
    apply List.map_congr_left
    intro q hq
    simp [hF q hq]
  have sint:=List.prod_toFinset (fun r=>BW (F r)) r.nodup
  unfold upper
  rw [rapid_fold_factor _ (PP77RootHeight.heightCap vs s C) sm (fun v j hj=>valJ j hj v),←jint]
  rw [rapid_fold_factor _ _ (fun w : Nat×Nat => BW w.2) (fun v w hw=>rapid_inc_val v (by have h:=pos w hw; omega)),
    ws,←sint]
  change _ = (∏r∈s.openPrimes.toFinset,BW (F r))*((∏j∈Icc 1 5,sm j)*_)
  ring
end OMA.ElevenReplayCap

namespace OMA.ElevenParentRapid
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplayCap ElevenReplaySound

private theorem lift_prices (xs : List (Nat×Nat)) (nd : (xs.map Prod.fst).Nodup) :
    ∃F : Nat→Nat, ∀x ∈ xs,F x.1=x.2 := by
  induction xs with
  | nil => exact ⟨fun _=>0,by simp⟩
  | cons x xs ih =>
    have hh := List.nodup_cons.mp nd
    obtain ⟨F,H⟩ := ih hh.2
    refine ⟨fun r => if r=x.1 then x.2 else F r,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · simp
    · have ne : y.1≠x.1 := fun h=> hh.1 (List.mem_map.mpr ⟨y,hy,h⟩)
      simpa [ne] using H y hy

theorem coverage_bound {a s S x xs C} (r : Realizes side a s S)
    (cat : Cata s.openPrimes.toFinset S ((x::xs).map (tag s)) C)
    (within : ∃p∈S,p ≤ C) (P : Prices) (guard : coverage s (x::xs) C P=true) :
    (∏p∈S,AW p)  ≤  ElevenReplayCap.val (upper s (x::xs) x C P) := by
  classical
  simp only [coverage,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at guard
  obtain ⟨⟨rep,good⟩,cover⟩:=guard
  obtain ⟨F,desc⟩:=lift_prices P (rep ▸ r.nodup)
  have pos (w) (hw : w∈P) : 2 ≤ w.2 ∧ w.2 ≤ C+1 := by simpa using good w hw
  have get {t} (ht : t∈s.openPrimes.toFinset) : ∃w∈P,w.1=t :=
    List.mem_map.mp (rep ▸ List.mem_toFinset.mp ht)
  have lower (t) (ht : t∈s.openPrimes.toFinset) : 2 ≤ F t := by
    obtain ⟨w,hw,rfl⟩:=get ht
    rw [desc _ hw]; exact (pos _ hw).1
  have ch {p} (hp : p∈ElevenMinimalRoots.roots S) (hn : (used p).Nonempty) :
      ∃t∈used p,F t ≤ PP77DeepHeight.fast s p := by
    have mem := (mem_filter.mp hp).1
    have old := root_old r hp
    obtain ⟨t,ht⟩:=hn
    have ot := old ht
    obtain ⟨w,hw,wt⟩:=get ot
    by_cases hi : p ≤ C
    · have v:=cat.cover _ mem hi old
      obtain ⟨q,hq,eq⟩:=List.mem_map.mp v
      have equ : q=p := congrArg ElevenRemainingWeight.Entry.p eq
      subst q
      have ok := cover p hq
      have spentt : t∈spent s p := List.mem_filter.mpr ⟨List.mem_toFinset.mp ot,
        beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd (used_iff.mp ht).2.2.2)⟩
      have ne : ¬(spent s p).isEmpty=true := by
        intro hh
        rw [List.isEmpty_iff.mp hh] at spentt
        simp at spentt
      have alt := (Bool.or_eq_true_iff.mp ok).resolve_left ne
      obtain ⟨u,hu,check⟩:=List.any_eq_true.mp alt
      have ck : (p+1)%u.1=0 ∧ u.2 ≤ PP77DeepHeight.fast s p := by simpa using check
      have ho : u.1∈s.openPrimes.toFinset := List.mem_toFinset.mpr (rep ▸ List.mem_map.mpr ⟨u,hu,rfl⟩)
      obtain ⟨prime,gt⟩:=r.state.old _ ho
      exact ⟨u.1,used_iff.mpr ⟨prime,by omega,by omega,Nat.dvd_of_mod_eq_zero ck.1⟩,
        (desc _ hu).trans_le ck.2⟩
    · have eq := desc _ hw
      have large:= (r.state.future _ mem).2
      have ef:=PP77DeepHeight.fast_ge s (p:=p) (by omega)
      exact ⟨t,ht,by rw [←wt,desc _ hw]; have h:=(pos _ hw).2; omega⟩
  have hh:=cat.bounds (tag s x) (List.mem_map.mpr ⟨x,by simp,rfl⟩)
  have lo := ElevenRemainingWeight.first_lower r.state cat within
  rw [rapid_upper_value r cat P F rep desc (fun _ h=>(pos _ h).1)]
  apply owned_forest r F _ _ lower (fun _ hp use=>ch hp use)
  · intro R sub sm
    exact PP77RootHeight.shifted_smooth r.state cat (by omega)
      (bounded_cost (r.state.total.le.trans r.small)) sub sm (PP77DeepHeight.fast s) (fun _ hp=>PP77DeepHeight.fast_ge s hp)
  · intro R sub h
    apply PP77RootHeight.tail_bound s x R (fun p hp=>(r.state.future _ (sub hp)).1) h
    intro p hp
    exact lo p (sub hp)

end OMA.ElevenParentRapid

/-  The guided prefix and chunk proofs are adapted from the registered
37/23/31 two-and-two certificate. The candidate catalogue may retain
composites, and any rejected candidate must pass a sound compositeness check.
The original cut uses the unshifted weight when the parent estimate is
disabled, including states with an open 19. -/



/-  Bound all dyadic rows formed by adjoining any subset of later prime suppliers. -/
/- The complete dyadic row enumerator and its equivalence proof are from the merged two-and-two prime-forest certificate, PR 67114. Each row below has been recomputed for the new residual state. -/
namespace OMA.ElevenCensusReplay
def choicesReference (present : Bool) (s : Node) (lo hi : ℕ) : List ℕ :=
  let ps := Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes
  (ps.filter (fun p => !(excluded present).contains p && validShape s.parts p && !excludesComposite p)).insertionSort (· ≤ ·)

section
open Core243Event

def scan (lo hi : ℕ) (accept : ℕ → Bool) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1,z =>
    if z≤hi+1 then
      let tail := scan lo hi accept k (2*z)
      let p := z-1
      if lo<p && accept p then p::tail else tail
    else []

private theorem scan_eq (lo hi : ℕ) (accept : ℕ → Bool) (k z : ℕ) :
    scan lo hi accept k z = ((doubles (hi+1) k z).map (fun z=>z-1)).filter
      (fun p=>decide (lo<p ∧ p≤hi) && accept p) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    by_cases h : z≤hi+1
    · have hle : z-1≤hi := by omega
      simp only [scan,doubles,h,if_true,List.map_cons,List.filter_cons,hle,and_true,ih]
    · simp only [scan,doubles,h,if_false,List.map_nil,List.filter_nil]

def baseline (present : Bool) (s : Node) (lo hi : ℕ) : List ℕ :=
  let accept := fun p=> !(excluded present).contains p && validShape s.parts p && !excludesComposite p
  let all := (products (hi+1) s.openPrimes).flatMap (fun d=>(List.range (s.parts.sum+1)).flatMap
    (fun j=>scan (lo-1) hi accept 128 (2*(3^j*d))))
  all.insertionSort (·≤·)

theorem baseline_eq_reference (present : Bool) (s : Node) (lo hi : ℕ) :
    baseline present s lo hi=choicesReference present s lo hi := by
  simp only [baseline,choicesReference,candidates,shifts,List.filter_filter,List.map_flatMap,List.filter_flatMap,scan_eq,Bool.and_comm]

/- Check common finite rows of dyadic multiples once. The cached list equals the
unmodified compositeness filter on its certified range. All other rows and
larger bounds use the original scan. -/
namespace RowCache
inductive Cache where
  | nil
  | node (d hi : Nat) (keep : List Nat) (left right : Cache)

def lookup (d : Nat) : Cache → Option (Nat×List Nat)
  | .nil => none
  | .node v hi ps left right =>
    if d < v then lookup d left else if v < d then lookup d right else some (hi,ps)

private def row (d k : Nat) (exps : List Nat) (left right : Cache) : Cache :=
  .node d (2^(k+1)*d-2) (exps.map (fun j => 2^j*d-1)) left right

private def leaf (d k : Nat) (exps : List Nat) : Cache := row d k exps .nil .nil

private def B0 : Cache := (row 127 75 [25] (row 47 50 [4,14] (leaf 1 66 [1,2,3,5,7,13,17,19,31,61]) (row 73 63 [7,11,19] (leaf 61 54 [3,5,9,13,17,19,25,39]) .nil)) (row 431 48 [2,6] (leaf 383 49 [2,8,12,16,38,46]) (row 751 62 [3,13,21,31,39,57] (leaf 487 46 [5,29]) .nil)))
private def B1 : Cache := (row 4453 43 [7,35] (row 1951 40 [3,7,11,17,21,23,27,29,33] (row 1531 49 [1,5,7,11,21,25] .nil (leaf 1723 42 [7,35])) (row 3061 41 [1,33] (leaf 2867 33 [2,6,14,18,20,32]) (leaf 3431 31 [2]))) (row 6007 41 [13,29] (leaf 5969 42 [28,36]) (row 6121 43 [1,7,11,19,33,35,37] .nil (leaf 6857 31 [2,6,30]))))
private def B2 : Cache := (row 6911 39 [10] B1 (row 8191 58 [1,5,7,37,41] (leaf 7747 41 [1,13,37]) (leaf 9271 45 [1,3,15,31,37])))
private def B3 : Cache := (row 15607 41 [5] (row 13807 50 [21,33] (row 12241 49 [1,3,5,7,13,17,19,37] (leaf 11467 44 []) (leaf 13723 39 [35,39])) (row 15493 41 [7] .nil (leaf 15583 38 [7,31]))) (row 16381 49 [11,43,47] .nil (row 18541 50 [7,9,13,15,17,23,27,29,37,49] .nil (leaf 20257 32 [9,13,17]))))
private def B4 : Cache := (row 9343 53 [15] B2 B3)
private def B5 : Cache := (row 863 56 [4,24] B0 B4)
private def B6 : Cache := (row 31231 42 [] (row 27583 53 [3,7,39] (row 24481 34 [9,13,15] .nil (leaf 26291 40 [18,22])) (leaf 27959 41 [8])) (row 45811 40 [1,7,11,21,37] (leaf 31463 37 [4,14]) (row 48991 37 [9,21] (leaf 48641 36 []) (leaf 52643 38 [28,32,34]))))
private def B7 : Cache := (row 91621 41 [3,25] (row 62999 42 [8,28] (row 54823 39 [39] .nil (leaf 61849 31 [])) (row 74167 40 [13,21] (leaf 71957 26 [6,8,24]) (leaf 80981 36 [2,14]))) (row 98047 57 [49] (row 95377 43 [1] .nil (leaf 97927 31 [9,21])) .nil))
private def B8 : Cache := (row 54737 35 [2,14,18] B6 B7)
private def B9 : Cache := (row 218947 42 [5,13,17,25] (row 190753 33 [23] (row 165073 39 [7] .nil (row 186521 31 [22] (leaf 183487 26 [1,9,17,21]) (leaf 186721 29 [5,21]))) (row 195967 32 [] (leaf 194437 32 [9]) (leaf 218821 26 [1]))) (row 220663 40 [] (leaf 220543 36 []) (row 249727 42 [9,13] (row 223453 35 [7,27] (leaf 221173 30 [11]) (leaf 247777 28 [5,25])) .nil)))
private def B10 : Cache := (row 149503 45 [23] (row 131071 47 [5,9,19,23,45] (row 110587 33 [1,17] .nil (leaf 111763 29 [])) (leaf 142423 33 [])) B9)
private def B11 : Cache := (row 109601 49 [] B8 B10)
private def B12 : Cache := (row 373381 24 [11,19] (row 323681 36 [2,26] (leaf 287633 36 [2,8,20,30]) (row 366427 33 [5] (leaf 364109 25 [8,12]) .nil)) (row 391711 33 [1,11,17,27] (row 388747 33 [] (leaf 384977 28 [8,12,16,24]) .nil) (row 438511 34 [25] (leaf 437641 34 [25]) .nil)))
private def B13 : Cache := (row 439121 36 [2,18] B12 (row 499711 51 [7,27,31,33] (row 499423 53 [7] (leaf 446833 27 [15,27]) (leaf 499651 33 [13,17,25,27,29])) (leaf 503407 32 [])))
private def B14 : Cache := (row 524221 54 [19,27] B13 (row 524287 52 [1,5,29] .nil (row 597943 40 [] (row 569923 26 [] (leaf 565531 32 []) (row 569983 29 [] .nil (leaf 575327 32 [8,20]))) .nil)))
private def B15 : Cache := (row 769907 34 [2,8,12,14,16,20,34] (row 746701 22 [21] (row 732967 30 [] (leaf 728171 31 [2,26,30]) (leaf 733529 25 [20])) (leaf 762889 32 [5,7,13,23])) (row 770047 36 [17,21] .nil (row 783421 37 [3,19,25] (leaf 777367 30 [1,9]) .nil)))
private def B16 : Cache := (row 783487 44 [33] B15 (row 999241 35 [5,9] (row 842227 37 [5,17,25] (row 837103 33 [11,19] (leaf 837091 28 [1,11,25,27]) .nil) (row 893593 37 [] (leaf 877697 31 [28]) .nil)) (row 1040257 49 [17] (leaf 1007911 28 [15]) .nil)))
private def B17 : Cache := (row 1048447 42 [1,13,17] B16 (row 1048573 46 [11,23] .nil (row 1186561 35 [13,17,23,25] (row 1149781 27 [5,15] (row 1130989 29 [3,5] .nil (leaf 1131001 25 [15])) (row 1150531 27 [5] .nil (leaf 1150607 23 [12,22]))) .nil)))
private def B18 : Cache := (row 648113 31 [12,26] B14 B17)
private def B19 : Cache := (row 262111 47 [1,21,31] B11 B18)
private def B20 : Cache := (row 23363 40 [6,18,26] B5 B19)
private def B21 : Cache := (row 1554607 36 [1] (row 1321253 38 [8,20,22] (row 1296401 27 [10,26] (leaf 1294723 30 []) .nil) (row 1465201 21 [1,3,19] (leaf 1456309 37 [1]) (leaf 1467857 32 [14,18,20]))) (row 1568767 35 [5,17] (row 1566847 38 [] (leaf 1554733 32 [7]) .nil) (leaf 1682563 32 [])))
private def B22 : Cache := (row 1756483 43 [23,35] (row 1753489 43 [9,11,17,21,27,35] (row 1742821 22 [1,9] (leaf 1705499 27 [4,12,16]) .nil) .nil) (row 1983103 31 [] (row 1979041 30 [23] (leaf 1787113 28 [3,11]) (leaf 1982089 30 [])) (row 1994623 30 [7,11] .nil (leaf 2013559 25 [3,9,15]))))
private def B23 : Cache := (row 1683713 29 [6,22] B21 B22)
private def B24 : Cache := (row 3338957 29 [8,20,28] (row 3109213 36 [] (row 3109087 23 [] (row 2986981 26 [3,9] .nil (leaf 3079627 22 [])) .nil) (row 3135487 35 [5] .nil (leaf 3137153 35 [6,10,14,20,24]))) (row 3530321 34 [6,18] (row 3485641 30 [9,11,17,27] (row 3344203 26 [] .nil (leaf 3365657 19 [])) (leaf 3503041 26 [5])) (leaf 3530623 41 [23])))
private def B25 : Cache := (row 2925409 28 [23] (row 2096893 50 [] .nil (row 2373247 35 [1] (row 2300681 28 [18] (leaf 2279863 25 [3,23]) (leaf 2302577 24 [12,14,24])) (leaf 2572639 23 [5,13]))) B24)
private def B26 : Cache := (row 2080387 35 [5,13] B23 B25)
private def B27 : Cache := (row 5817997 31 [1,21,29] (row 4596871 23 [1,5,13] (row 4524187 30 [29] .nil (leaf 4550041 26 [3,9,15,25])) (row 4746493 44 [7,43] .nil (leaf 5275871 25 [6]))) (row 5980867 30 [] (row 5933819 23 [8,12] (leaf 5863807 32 [13]) (leaf 5968289 25 [4,8,16,24])) (leaf 6151441 29 [3])))
private def B28 : Cache := (row 4194271 41 [3,15] (row 3995647 36 [] (leaf 3966337 29 [9]) (row 4026833 29 [2,16] (leaf 3995801 28 [2]) .nil)) B27)
private def B29 : Cache := (row 7995391 37 [1,5,11,19,21] (row 7991171 27 [2,18] (row 7157503 33 [3] (row 7157431 27 [7] (leaf 7101203 24 [6,12]) .nil) (row 7977547 32 [] (leaf 7928863 31 [19]) .nil)) (leaf 7995331 31 [5,23])) (row 8000873 34 [] .nil (leaf 8063009 23 [12])))
private def B30 : Cache := (row 7068833 43 [10] (row 6677483 24 [14] (row 6267367 29 [5] (row 6221857 22 [13,17,21] (leaf 6160337 25 [8]) .nil) (leaf 6273923 35 [4,12,22])) (row 7060211 32 [26] (row 7006303 37 [31] (leaf 6962521 23 [5,7,11]) .nil) .nil)) B29)
private def B31 : Cache := (row 6152191 37 [3,5,11,17,23,27] B28 B30)
private def B32 : Cache := (row 3842939 30 [] B26 B31)
private def B33 : Cache := (row 10369057 36 [13] (row 9492991 33 [15,23] (leaf 9119683 37 [3,7,11]) (leaf 9568183 32 [])) (row 11635243 26 [] (row 10563983 39 [8,22] (row 10371161 21 [2] .nil (leaf 10371583 24 [3])) .nil) (row 12302131 36 [] .nil (row 12436729 24 [15,23] (leaf 12319217 29 [8]) .nil))))
private def B34 : Cache := (row 15990781 35 [] (row 13924969 27 [3,9,13] (row 13355767 24 [21] (leaf 12534271 32 [13,17,25]) (leaf 13924291 21 [5,11,17])) (row 15983131 29 [13,17] (leaf 14136803 26 [16]) .nil)) (row 16108399 23 [1] (row 16000883 40 [2,14,28] .nil (row 16107331 26 [1,3,9,15] (leaf 16097989 22 [7]) .nil)) (leaf 16127743 33 [3,19])))
private def B35 : Cache := (row 12451969 27 [3,13,17,23] B33 B34)
private def B36 : Cache := (row 24887809 23 [3,15] (row 18986881 34 [3] (leaf 18410417 26 [8]) (row 20997209 23 [] (row 19134103 32 [7] .nil (leaf 19744541 30 [])) (row 23472881 27 [10,14] .nil (leaf 24412447 23 [9])))) (row 25100287 39 [1] (row 25079311 21 [13] (leaf 25072651 22 [1,3,21]) (leaf 25083391 40 [5])) (row 28008961 26 [1,13] (row 26952353 27 [14,20] (leaf 26951263 23 []) .nil) (leaf 28024201 24 [7]))))
private def B37 : Cache := (row 18387427 28 [9] (row 16777183 58 [] .nil (row 18095821 28 [1,7,9] (leaf 17545613 30 []) .nil)) B36)
private def B38 : Cache := (row 16646017 27 [1,9] B35 B37)
private def B39 : Cache := (row 31981567 33 [] (row 31975711 31 [7,19,29] (row 28598923 23 [] (leaf 28386271 31 [11,23]) (leaf 31965977 24 [])) (leaf 31981507 31 [5])) (row 33288097 40 [] (leaf 32214661 28 [9,13]) (leaf 33292033 47 [23])))
private def B40 : Cache := (row 33548287 33 [] B39 (row 36478903 44 [11] (leaf 33554167 40 [5]) (row 38273023 37 [19,23] (row 38272951 32 [5,7,15,21,25,27] (leaf 36792991 35 [15,33]) .nil) (leaf 39488651 27 [2,14]))))
private def B41 : Cache := (row 49217527 33 [1] (row 47748889 18 [] (leaf 42263227 27 [13]) (row 49209343 25 [] (leaf 47792707 31 []) (leaf 49211527 30 []))) (row 50200193 29 [2,8] (row 49282931 25 [18] (leaf 49277009 28 []) (leaf 49747297 26 [13])) (row 50200573 29 [] (leaf 50200543 32 []) (row 55699417 22 [9,17] (leaf 53811013 27 []) .nil))))
private def B42 : Cache := (row 63463297 30 [21] (row 56491601 31 [22] (leaf 56213431 21 [1,11]) (row 57259649 29 [] .nil (leaf 63426721 26 []))) (row 63932689 22 [9,21] (row 63463423 35 [3,15,31] .nil (leaf 63926143 29 [7])) (row 63962953 31 [3] (leaf 63955267 31 []) .nil)))
private def B43 : Cache := (row 63963007 39 [1,5,21,29] B42 (row 66576067 25 [5] (row 66572383 30 [] (leaf 64435793 28 [12]) .nil) (leaf 66584449 33 [23])))
private def B44 : Cache := (row 55768367 29 [2,8,14,20] B41 B43)
private def B45 : Cache := (row 42258257 28 [4,6,8,16,20] B40 B44)
private def B46 : Cache := (row 28378531 23 [3,11,17] B38 B45)
private def B47 : Cache := (row 9047911 26 [1,7,9,15] B32 B46)
private def B48 : Cache := (row 82972663 30 [] (row 75938761 31 [9,25] (row 73633297 31 [21] (row 72957463 38 [] (leaf 72944593 22 []) .nil) .nil) (row 76545829 40 [3,15,19,29] (leaf 76528513 40 [3,19]) (row 82938649 25 [7,11,13,17,25] (leaf 82310351 24 []) .nil))) (row 97795969 23 [1,7,15] (row 83856701 27 [2] .nil (row 84512647 23 [1,13] .nil (leaf 93086809 21 [3]))) (leaf 98434321 33 [7,27,31])))
private def B49 : Cache := (row 112276753 32 [] (row 100278271 36 [9,19,25] (row 99615751 22 [3,21] (leaf 99502849 37 [5,13,15,25]) (leaf 100266031 30 [])) (row 100382767 38 [21,33] (leaf 100335583 30 [11]) (row 106962829 28 [17] .nil (leaf 107694113 25 [6,10])))) (row 127860223 36 [7,19] (row 113114273 33 [14,24] (leaf 113093137 21 []) (row 126903163 20 [3] (leaf 113486311 30 [1,25]) .nil)) (row 127926013 26 [7,23] (leaf 127910473 29 [7]) (leaf 128998801 25 []))))
private def B50 : Cache := (row 98435053 46 [] B48 B49)
private def B51 : Cache := (row 165939281 28 [] (row 153073189 28 [5,23,25] (row 153047683 29 [] (leaf 151895047 44 [29]) (leaf 153064063 24 [3,7,11,15])) (row 164429197 32 [] .nil (leaf 164619839 19 []))) (row 169119521 22 [] (row 168827441 19 [2,6,14,18] .nil (leaf 169025293 25 [11,19,23])) (row 189261151 17 [] (leaf 186417839 24 [4]) (leaf 196845361 31 [9,25]))))
private def B52 : Cache := (row 151887871 30 [1,19] (row 133168771 31 [11] (row 133152769 29 [5,11,23,25] (leaf 129021943 25 []) .nil) (row 145591969 25 [7,17] (leaf 144751099 20 [5,15]) (leaf 151868251 29 []))) B51)
private def B53 : Cache := (row 215514401 32 [] (row 200801921 30 [14,18] (row 198989569 25 [7,9] (leaf 197130737 27 []) (leaf 200555743 25 [3])) (leaf 215375441 22 [22])) (row 225967697 26 [6,8,14,20] (row 223073341 23 [1,7] .nil (leaf 225939251 17 [])) .nil))
private def B54 : Cache := (row 266305411 31 [1,17,19] (row 255813121 22 [5] (row 255721471 36 [1,33] (row 226972549 25 [11,25] .nil (leaf 255295627 17 [1])) .nil) (row 255852511 29 [1,25] (leaf 255850591 27 [1,5,17,21]) .nil)) (row 303775741 29 [3,7,11,17] (leaf 291791233 23 []) (leaf 303792127 27 [])))
private def B55 : Cache := (row 226201793 28 [22] B53 B54)
private def B56 : Cache := (row 196870111 46 [9,15,39,45] B52 B55)
private def B57 : Cache := (row 129021089 24 [8,16] B50 B56)
private def B58 : Cache := (row 393739537 27 [25] (row 335426803 25 [] (row 306181783 27 [] .nil (leaf 331890257 23 [8,16])) (row 375283651 22 [13] (leaf 338240767 30 [29]) (leaf 382709303 26 [2,18]))) (row 401603459 28 [16,24] (row 401208331 23 [5,11,17] (leaf 401162407 29 [1]) .nil) (row 431002049 22 [4] (leaf 427384483 24 []) (leaf 448389121 34 [3,25]))))
private def B59 : Cache := (row 449109943 27 [7] B58 (row 452402723 35 [4,8,14,26,34] (row 451934963 27 [8] (leaf 451880657 22 [6,14]) .nil) (leaf 452459681 28 [])))
private def B60 : Cache := (row 771170759 27 [24] (row 607551487 34 [] (leaf 588398737 32 [1]) (row 751566707 22 [6,18] (leaf 632512477 24 [13]) (leaf 757044173 22 [18]))) (row 787343497 22 [9,17] (leaf 781328257 27 []) (leaf 787383697 29 [1,13,21])))
private def B61 : Cache := (row 536866807 41 [17] (row 516024809 29 [] (row 511595011 24 [] (row 507447169 22 [3] (leaf 457996379 27 []) (leaf 511460119 21 [7,9,13,15])) (leaf 511705021 28 [1,9])) (leaf 532672417 29 [])) B60)
private def B62 : Cache := (row 457628683 17 [] B59 B61)
private def B63 : Cache := (row 861444673 23 [3,23] (row 802582351 29 [3,29] (row 802224127 27 [] (leaf 788527601 26 [2]) (leaf 802321771 23 [9])) (row 802683397 24 [13] (leaf 802668511 33 [5]) (leaf 803102977 24 [17]))) (row 897741791 36 [] (leaf 896646797 21 [2]) (row 897786367 39 [21] .nil (leaf 898064521 22 [5]))))
private def B64 : Cache := (row 903760883 24 [24] B63 (row 1023408163 27 [] (row 904918499 30 [] (leaf 904809761 26 [10,18]) (row 1015414657 23 [5] .nil (leaf 1022869457 20 []))) (row 1023410041 35 [5,7,9] (leaf 1023408223 26 [3]) (leaf 1073602561 18 [1]))))
private def B65 : Cache := (row 1604452351 37 [17,31] (row 1574766643 27 [3,27] (row 1527866401 21 [5] (leaf 1514089067 21 [4,8,16]) (leaf 1574500777 22 [])) (leaf 1574961151 28 [7])) (row 1793613823 25 [] (row 1605165697 19 [1,9] .nil (leaf 1723277221 19 [])) (row 1807730801 23 [18,22] (leaf 1807450633 27 [27]) .nil)))
private def B66 : Cache := (row 1352188961 23 [] (row 1224734359 30 [] (row 1176797473 34 [3,7,27] (row 1158199741 24 [7,13] .nil (leaf 1167319423 29 [15,23])) (leaf 1224579073 22 [3])) (row 1316870239 28 [15] (leaf 1224734431 24 []) (leaf 1341625841 26 []))) B65)
private def B67 : Cache := (row 1073733343 32 [15] B64 B66)
private def B68 : Cache := (row 787478323 29 [3] B62 B67)
private def B69 : Cache := (row 306151423 41 [35] B57 B68)
private def B70 : Cache := (row 2064187921 27 [9] (row 2046816223 29 [11] (row 1832320951 24 [1,21] (leaf 1809697297 25 []) (leaf 2030829187 24 [1])) (row 2048112161 22 [2,6] (leaf 2046820351 27 [13]) (leaf 2048223361 25 [3,9,21]))) (row 2147074051 29 [1,25] (leaf 2130702241 51 [21,31]) (leaf 2147477503 43 [15])))
private def B71 : Cache := (row 2449454191 27 [1,13,19] (row 2449008643 23 [23] (row 2430205927 29 [] (row 2334654391 20 [7,11,13] .nil (leaf 2356289153 21 [])) (leaf 2430205951 24 [1])) (leaf 2449024951 24 [1])) (row 2683250819 21 [] (row 2651594321 21 [] (leaf 2633726671 17 []) .nil) (row 2704430401 37 [1,13,25] (row 2683414049 18 [] .nil (leaf 2704060813 23 [3,7,19])) (leaf 2704528447 31 [1,21,25]))))
private def B72 : Cache := (row 2147483647 41 [] B70 B71)
private def B73 : Cache := (row 3618966577 32 [9,25] (row 3586570807 28 [5] (row 3448243361 22 [] (leaf 3001763977 21 []) .nil) (row 3591145471 31 [3,9,11,21,29] .nil (leaf 3592879471 21 [7,21]))) (row 4091479121 18 [] (row 3619655873 24 [16,22] .nil (leaf 4090773793 37 [7])) (row 4093609411 27 [1,19] .nil (leaf 4261379209 33 [1,11,27,31,33]))))
private def B74 : Cache := (row 5309340833 26 [2,20,24] (row 4294434817 39 [] .nil (leaf 4898909623 23 [])) (row 6425661089 23 [] (row 6417809407 25 [] (leaf 6307454977 23 [1,21]) (leaf 6421428901 27 [1,13,19,21])) (row 6848881933 22 [] .nil (leaf 6891526153 17 []))))
private def B75 : Cache := (row 4261412863 37 [] B73 B74)
private def B76 : Cache := (row 8187218821 40 [] (row 7237919347 19 [] (row 7185758869 25 [1,3,13,25] .nil (leaf 7230965873 20 [2])) (row 8185765891 30 [13,15] (row 7238830609 18 [] .nil (leaf 8168935843 19 [])) (leaf 8185988641 23 [5,23]))) (row 8588345347 25 [] (leaf 8522760577 30 []) (row 8588877823 31 [] (leaf 8588861443 25 []) (leaf 9414362623 41 [7]))))
private def B77 : Cache := (row 12599687167 47 [29] (row 10817605009 30 [5,7,13] .nil (row 12501251731 23 [] (row 10818223697 21 [2] .nil (leaf 12248940161 18 [])) (leaf 12599664433 26 [19,23]))) (row 14371518103 22 [] (row 12848993921 19 [] (leaf 12614139907 20 []) (leaf 12851118337 19 [])) (row 14461408321 31 [9] (leaf 14459311697 19 []) (leaf 14475907729 28 [11]))))
private def B78 : Cache := (row 9419004421 26 [5,11] B76 B77)
private def B79 : Cache := (row 6899509777 21 [] B75 B78)
private def B80 : Cache := (row 2705925281 20 [6,14] B72 B79)
private def B81 : Cache := (row 16366108543 37 [] (row 14478737407 37 [1,25] (leaf 14478708929 32 [8]) (row 14658320641 20 [5] .nil (leaf 14658567809 24 [12]))) (row 19439266177 19 [1] (row 16374007297 18 [] (leaf 16371946051 23 [1,13,21]) (leaf 18850312841 22 [2,6])) (row 19595507713 22 [] .nil (leaf 21240206401 21 [7]))))
private def B82 : Cache := (row 28957474813 24 [] (row 25467563683 19 [7] (leaf 24049337857 19 [9]) (row 25702498433 17 [2,4] (leaf 25699197217 17 [1,17]) (row 28957246121 31 [6,14] (leaf 28772948023 29 [23]) .nil))) (row 34355273761 21 [] (row 32989780489 19 [7] (leaf 31735951007 19 []) (leaf 34355150881 21 [21])) .nil))
private def B83 : Cache := (row 21635345161 19 [] B81 B82)
private def B84 : Cache := (row 51404767489 32 [1,11,21,23] (row 50398371601 25 [9,17] (row 42425507843 18 [16] (leaf 39191276911 34 [17]) (leaf 50392596481 21 [1,15])) (leaf 51398296387 38 [29])) (row 68718952447 26 [] (row 65538404791 33 [1,21] (row 54695263253 17 [2,14] .nil (leaf 65497620481 21 [])) (leaf 68706353251 19 [])) (row 74708293633 21 [19] .nil (leaf 74708932993 23 [15]))))
private def B85 : Cache := (row 117133656961 24 [1,13,15] (row 110264886913 17 [11,15] (row 100780538281 17 [5] (leaf 78382534039 23 [7]) (leaf 100797496831 28 [])) (row 115690742281 21 [] (leaf 114770249443 17 []) (leaf 117125021623 22 []))) (row 130996502467 23 [17] (row 130996485247 45 [1,5,9,21,29,45] (leaf 130980487171 19 [3]) .nil) (row 132102342913 20 [7] .nil (leaf 136364134561 19 [9,17]))))
private def B86 : Cache := (row 78382479361 22 [21] B84 B85)
private def B87 : Cache := (row 39186380833 18 [7] B83 B86)
private def B88 : Cache := (row 231389593817 18 [2,8,14] (row 205594067971 20 [3,17] (row 203765448577 29 [25] .nil (leaf 205369497103 25 [])) (leaf 205619987081 21 [])) (row 261944983561 20 [1,19] (row 259928896219 17 [] .nil (leaf 261840986401 28 [17])) (leaf 261961015297 17 [])))
private def B89 : Cache := (row 156766306231 29 [1] (row 156745971841 23 [5] (row 137437872127 33 [13] (leaf 137422045183 29 [3]) (leaf 155541263593 21 [15])) (row 156764809219 25 [21] (leaf 156749220769 18 [13]) .nil)) B88)
private def B90 : Cache := (row 462779070833 17 [] (row 274842181897 27 [5,13] (leaf 274827034723 22 []) (row 313494331393 17 [] (leaf 313491794179 20 [17]) (leaf 403140763657 20 [1]))) (row 626950389763 18 [11] (row 523968202273 17 [] (leaf 523890049027 17 []) (leaf 626949210331 17 [3])) (row 806281519123 17 [] (leaf 627065224921 43 [9]) .nil)))
private def B91 : Cache := (row 272730423169 27 [25] B89 B90)
private def B92 : Cache := (row 3673313580961 17 [13] (row 1853278387361 23 [] (row 1642888405891 17 [] .nil (leaf 1644952461601 17 [])) (leaf 3285510506371 17 [])) (row 8383758598147 17 [9] (row 4825630869769 17 [13] .nil (leaf 8383742894113 17 [15])) (leaf 8794949812513 17 [])))
private def B93 : Cache := (row 1099373740291 19 [13] (row 937970310269 17 [] (row 926565002257 21 [] (leaf 925565451857 17 [2,14]) .nil) (row 1047463317409 17 [1,3,5] .nil (leaf 1099373216131 22 [1]))) B92)
private def B94 : Cache := (row 35177929621507 18 [] (row 17590038552577 17 [] (row 13142069207041 23 [7] (leaf 10031799134569 17 [3]) (leaf 17588930746369 17 [3,13,15])) (row 25804109578249 17 [] (leaf 17592013553929 17 [9]) (leaf 34905232760833 17 []))) (row 70359497903131 17 [15] (row 35179957592419 26 [1,7,17,25] .nil (leaf 51608218632211 17 [9])) (row 4503043427008771 17 [] (leaf 562944400171561 17 []) (leaf 36028726135226401 17 [1,11]))))
private def B95 : Cache := (row 9651261641491 17 [13] B93 B94)
private def B96 : Cache := (row 821543314051 24 [] B91 B95)
private def B97 : Cache := (row 137421905953 32 [23] B87 B96)
private def B98 : Cache := (row 14477647411 28 [9,21] B80 B97)
private def B99 : Cache := (row 1809618659 26 [12] B69 B98)
private def B100 : Cache := (row 67108351 38 [3,15] B47 B99)
private def B101 : Cache := (row 1195813 36 [7,23] B20 B100)
def table : Cache := B101
def cached (present : Bool) (s : Node) (lo hi d : Nat) : List Nat :=
  let ok := fun p => !(excluded present).contains p && validShape s.parts p
  let fallback := fun _ : Unit=>scan (lo-1) hi (fun p=>ok p && !excludesComposite p) 128 (2*d)
  if hi+1 < 2*d then [] else
  match lookup d table with
  | some (H,ps) => if hi≤H then ps.filter (fun p=>lo-1 < p && p ≤ hi && ok p) else fallback ()
  | none => fallback ()

def choicesRow (present : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  let all := (Core243Event.products (hi+1) s.openPrimes).flatMap (fun d=>(List.range (s.parts.sum+1)).flatMap
    (fun j=>cached present s lo hi (3^j*d)))
  all.insertionSort (·≤·)

def validate : Cache → Bool
 | .nil => true
 | .node d hi ps l r =>
   (0 < d && ps==scan 0 hi (fun p => !excludesComposite p) 128 (2*d)) && validate l && validate r

theorem lookup_sound (d : Nat) (t : Cache) (yes : validate t=true) {hi ps} :
    lookup d t=some (hi,ps) → 0 < d ∧ ps=scan 0 hi (fun p=> !excludesComposite p) 128 (2*d) := by
  induction t with
  | nil => simp [lookup]
  | node v H qs l r il ir =>
    simp only [validate,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at yes
    unfold lookup
    split <;> rename_i h
    · exact il yes.1.2
    · split <;> rename_i h2
      · exact ir yes.2
      · have eq : v=d := by omega
        rintro e
        cases e
        simpa [←eq] using yes.1.1

theorem scan_filter {lo hi H : Nat} (le : hi  ≤  H) (ok : Nat → Bool) (k z : Nat)
    (pos : 2  ≤  z) :
    scan lo hi (fun p=>ok p && !excludesComposite p) k z =
     (scan 0 H (fun p=> !excludesComposite p) k z).filter (fun p=>lo < p && p  ≤  hi && ok p) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    have pos' : 2 ≤ 2*z := by omega
    have posp : 0 < z-1 := by omega
    by_cases hz : z ≤ hi+1
    · have hzH : z ≤ H+1 := by omega
      have top : z-1 ≤ hi := by omega
      cases he : excludesComposite (z-1) <;> cases ho : ok (z-1) <;> by_cases hl : lo < z-1 <;>
        simp [scan,hz,hzH,posp,he,ho,hl,top,ih _ pos']
    · by_cases hzH : z ≤ H+1
      · have n : ¬z-1 ≤ hi := by omega
        have nz : ¬2*z ≤ hi+1 := by omega
        have stay : scan lo hi (fun p=>ok p && !excludesComposite p) k (2*z)=[] := by
          cases k <;> simp [scan,nz]
        cases he : excludesComposite (z-1) <;>
          simp [scan,hz,hzH,posp,he,n,←ih _ pos',stay]
      · simp [scan,hz,hzH]

theorem cached_eq (valid : validate table=true) (present : Bool) (s : Node) (lo hi d : Nat) :
    cached present s lo hi d=scan (lo-1) hi
      (fun p=>(!(excluded present).contains p && validShape s.parts p) && !excludesComposite p)
      128 (2*d) := by
  let ok := fun p => !(excluded present).contains p && validShape s.parts p
  by_cases outside : hi+1 < 2*d
  · unfold cached
    rw [if_pos outside]
    rw [scan,if_neg (by omega)]
  · unfold cached
    rw [if_neg outside]
    cases h : lookup d table with
    | none => rfl
    | some entry =>
      obtain ⟨H,ps⟩ := entry
      obtain ⟨pos,eq⟩ := lookup_sound d table valid h
      by_cases fit : hi ≤ H
      · simp only [fit,if_true,eq]
        exact (scan_filter (lo:=lo-1) fit ok 128 (2*d) (by omega)).symm
      · simp only [fit,if_false]

private theorem checked_row {d k : Nat} {es : List Nat} {l r : Cache}
    (ok : (0 < d && es.map (fun j => 2^j*d-1) ==
      scan 0 (2^(k+1)*d-2) (fun p => !excludesComposite p) 128 (2*d)) = true)
    (left : validate l = true) (right : validate r = true) : validate (row d k es l r) = true := by
  simp only [row, validate, ok, left, right, Bool.true_and]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v0 : validate B0=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v1 : validate B1=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v2 : validate B2=true := checked_row (by decide +kernel) v1 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v3 : validate B3=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v4 : validate B4=true := checked_row (by decide +kernel) v2 v3
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v5 : validate B5=true := checked_row (by decide +kernel) v0 v4
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v6 : validate B6=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v7 : validate B7=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v8 : validate B8=true := checked_row (by decide +kernel) v6 v7
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v9 : validate B9=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v10 : validate B10=true := checked_row (by decide +kernel) (by decide +kernel) v9
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v11 : validate B11=true := checked_row (by decide +kernel) v8 v10
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v12 : validate B12=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v13 : validate B13=true := checked_row (by decide +kernel) v12 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v14 : validate B14=true := checked_row (by decide +kernel) v13 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v15 : validate B15=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v16 : validate B16=true := checked_row (by decide +kernel) v15 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v17 : validate B17=true := checked_row (by decide +kernel) v16 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v18 : validate B18=true := checked_row (by decide +kernel) v14 v17
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v19 : validate B19=true := checked_row (by decide +kernel) v11 v18
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v20 : validate B20=true := checked_row (by decide +kernel) v5 v19
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v21 : validate B21=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v22 : validate B22=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v23 : validate B23=true := checked_row (by decide +kernel) v21 v22
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v24 : validate B24=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v25 : validate B25=true := checked_row (by decide +kernel) (by decide +kernel) v24
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v26 : validate B26=true := checked_row (by decide +kernel) v23 v25
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v27 : validate B27=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v28 : validate B28=true := checked_row (by decide +kernel) (by decide +kernel) v27
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v29 : validate B29=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v30 : validate B30=true := checked_row (by decide +kernel) (by decide +kernel) v29
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v31 : validate B31=true := checked_row (by decide +kernel) v28 v30
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v32 : validate B32=true := checked_row (by decide +kernel) v26 v31
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v33 : validate B33=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v34 : validate B34=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v35 : validate B35=true := checked_row (by decide +kernel) v33 v34
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v36 : validate B36=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v37 : validate B37=true := checked_row (by decide +kernel) (by decide +kernel) v36
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v38 : validate B38=true := checked_row (by decide +kernel) v35 v37
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v39 : validate B39=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v40 : validate B40=true := checked_row (by decide +kernel) v39 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v41 : validate B41=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v42 : validate B42=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v43 : validate B43=true := checked_row (by decide +kernel) v42 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v44 : validate B44=true := checked_row (by decide +kernel) v41 v43
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v45 : validate B45=true := checked_row (by decide +kernel) v40 v44
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v46 : validate B46=true := checked_row (by decide +kernel) v38 v45
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v47 : validate B47=true := checked_row (by decide +kernel) v32 v46
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v48 : validate B48=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v49 : validate B49=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v50 : validate B50=true := checked_row (by decide +kernel) v48 v49
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v51 : validate B51=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v52 : validate B52=true := checked_row (by decide +kernel) (by decide +kernel) v51
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v53 : validate B53=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v54 : validate B54=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v55 : validate B55=true := checked_row (by decide +kernel) v53 v54
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v56 : validate B56=true := checked_row (by decide +kernel) v52 v55
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v57 : validate B57=true := checked_row (by decide +kernel) v50 v56
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v58 : validate B58=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v59 : validate B59=true := checked_row (by decide +kernel) v58 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v60 : validate B60=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v61 : validate B61=true := checked_row (by decide +kernel) (by decide +kernel) v60
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v62 : validate B62=true := checked_row (by decide +kernel) v59 v61
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v63 : validate B63=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v64 : validate B64=true := checked_row (by decide +kernel) v63 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v65 : validate B65=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v66 : validate B66=true := checked_row (by decide +kernel) (by decide +kernel) v65
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v67 : validate B67=true := checked_row (by decide +kernel) v64 v66
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v68 : validate B68=true := checked_row (by decide +kernel) v62 v67
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v69 : validate B69=true := checked_row (by decide +kernel) v57 v68
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v70 : validate B70=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v71 : validate B71=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v72 : validate B72=true := checked_row (by decide +kernel) v70 v71
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v73 : validate B73=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v74 : validate B74=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v75 : validate B75=true := checked_row (by decide +kernel) v73 v74
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v76 : validate B76=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v77 : validate B77=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v78 : validate B78=true := checked_row (by decide +kernel) v76 v77
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v79 : validate B79=true := checked_row (by decide +kernel) v75 v78
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v80 : validate B80=true := checked_row (by decide +kernel) v72 v79
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v81 : validate B81=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v82 : validate B82=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v83 : validate B83=true := checked_row (by decide +kernel) v81 v82
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v84 : validate B84=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v85 : validate B85=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v86 : validate B86=true := checked_row (by decide +kernel) v84 v85
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v87 : validate B87=true := checked_row (by decide +kernel) v83 v86
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v88 : validate B88=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v89 : validate B89=true := checked_row (by decide +kernel) (by decide +kernel) v88
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v90 : validate B90=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v91 : validate B91=true := checked_row (by decide +kernel) v89 v90
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v92 : validate B92=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v93 : validate B93=true := checked_row (by decide +kernel) (by decide +kernel) v92
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v94 : validate B94=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v95 : validate B95=true := checked_row (by decide +kernel) v93 v94
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v96 : validate B96=true := checked_row (by decide +kernel) v91 v95
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v97 : validate B97=true := checked_row (by decide +kernel) v87 v96
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v98 : validate B98=true := checked_row (by decide +kernel) v80 v97
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v99 : validate B99=true := checked_row (by decide +kernel) v69 v98
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v100 : validate B100=true := checked_row (by decide +kernel) v47 v99
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v101 : validate B101=true := checked_row (by decide +kernel) v20 v100
theorem all_checked : validate table = true := v101
namespace Fast
open Core243Event

def window (lo hi : Nat) (ps : List Nat) : List Nat :=
  ps.filter (fun p=>lo-1<p && p≤hi)

def rowShape (parts : List Nat) (d : Nat) : Bool :=
  match parts with
  | [] => d%3!=0
  | _::_ => validShape parts (2*d-1)

def row (present : Bool) (s : Node) (lo hi d : Nat) : List Nat :=
  if hi+1<2*d then [] else
  if d=0 then cached present s lo hi d else
  let shape := rowShape s.parts d
  if !shape then [] else
  let fixedOK := fun p=> !(excluded present).contains p
  let fallback := fun (_ : Unit) =>
    if 661<lo then scan (lo-1) hi (fun p=> !excludesComposite p) 128 (2*d)
    else scan (lo-1) hi (fun p=> fixedOK p && !excludesComposite p) 128 (2*d)
  match lookup d table with
  | some (H,ps) =>
    if hi≤H then
      if 661<lo then window lo hi ps
      else ps.filter (fun p=>lo-1<p && p≤hi && fixedOK p)
    else fallback ()
  | none => fallback ()

def walk (emitRow : Nat → List Nat) (H : Nat) : List Nat → Nat → List Nat
  | [],d => emitRow d
  | c::cs,d =>
    let left := walk emitRow H cs d
    let z := c*d
    if z≤H then left ++ walk emitRow H cs z else left

private theorem val_double (k n : Nat) : valuation 3 k (2*n)=valuation 3 k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [valuation]
    by_cases e : n%3=0
    · have f : (2*n)%3=0 := by omega
      simp only [e,f,if_pos,show 2*n/3=2*(n/3) by omega,ih]
    · have f : (2*n)%3≠0 := by omega
      simp only [e,f,if_false]

private theorem shape_double (parts : List Nat) (z : Nat) :
    validShape parts (2*z-1) = validShape parts (z-1) := by
  by_cases h : z=0
  · simp [h]
  · simp only [validShape,Nat.sub_add_cancel (by omega : 1≤2*z),Nat.sub_add_cancel (by omega : 1≤z),val_double]

private theorem row_shape {lo hi z k : Nat} {test : Nat → Bool} {p : Nat}
    (parts : List Nat) (mem : p∈scan lo hi test k z) :
    validShape parts p = validShape parts (z-1) := by
  induction k generalizing z with
  | zero => simp [scan] at mem
  | succ k ih =>
    rw [scan] at mem
    split at mem
    · dsimp only at mem
      split at mem
      · rcases List.mem_cons.mp mem with h | h
        · rw [h]
        · exact (ih h).trans (shape_double _ _)
      · exact (ih mem).trans (shape_double _ _)
    · simp at mem

private theorem far_fixed (present : Bool) {p : Nat} (large : 661<p) :
    (excluded present).contains p = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hm := List.contains_iff_mem.mp h
  have all : ((excluded present).all (fun r => decide (r≤661)))=true := by
    cases present <;> decide
  have hs := of_decide_eq_true (List.all_eq_true.mp all p hm)
  omega

private theorem shape_at (d : Nat) (pos : d≠0) (parts : List Nat) :
    rowShape parts d = validShape parts (2*d-1) := by
  unfold rowShape
  cases parts with
  | cons => rfl
  | nil =>
    simp only [validShape,Nat.sub_add_cancel (by omega : 1≤2*d),val_double]
    change (d%3!=0)=(valuation 3 (127+1) d == 0 || ([] : List Nat).contains (valuation 3 (127+1) d))
    rw [valuation]
    by_cases e : d%3=0 <;> simp [e]

private theorem filter_rows (present : Bool) (parts : List Nat) (lo hi H k z : Nat)
    (shape : validShape parts (z-1)=true) :
    let ps := scan 0 H (fun p=> !excludesComposite p) k z
    (if 661<lo then window lo hi ps else ps.filter (fun p=>lo-1<p && p≤hi && !(excluded present).contains p)) =
    ps.filter (fun p=>lo-1<p && p≤hi && ((!(excluded present).contains p) && validShape parts p)) := by
  dsimp only
  split
  · rename_i far
    unfold window
    apply List.filter_congr
    intro p hp
    rw [row_shape parts hp,shape]
    by_cases le : lo-1<p
    · rw [far_fixed present (by omega : 661<p)]
      simp
    · simp [le]
  · apply List.filter_congr
    intro p hp
    rw [row_shape parts hp,shape]
    simp

private theorem no_rows (present : Bool) (parts : List Nat) (lo hi H k z : Nat)
    (shape : validShape parts (z-1)=false) :
    (scan 0 H (fun p=> !excludesComposite p) k z).filter
      (fun p=>lo-1<p && p≤hi && ((!(excluded present).contains p) && validShape parts p))=[] := by
  apply List.filter_eq_nil_iff.mpr
  intro p hp
  simp [row_shape parts hp,shape]

private theorem fallback (present : Bool) (parts : List Nat) (lo hi d : Nat) (pos : 0<d)
    (shape : validShape parts (2*d-1)=true) :
    (if 661<lo then scan (lo-1) hi (fun p=> !excludesComposite p) 128 (2*d)
    else scan (lo-1) hi (fun p=> !(excluded present).contains p && !excludesComposite p) 128 (2*d)) =
    scan (lo-1) hi (fun p=> (!(excluded present).contains p && validShape parts p) && !excludesComposite p) 128 (2*d) := by
  rw [scan_filter (lo:=lo-1) (H:=hi) le_rfl (fun p=> !(excluded present).contains p && validShape parts p) 128 (2*d) (by omega)]
  rw [← filter_rows present parts lo hi hi 128 (2*d) shape]
  split
  · simpa only [window,Bool.and_true,Bool.true_and] using
      (scan_filter (lo:=lo-1) (H:=hi) le_rfl (fun _=>true) 128 (2*d) (by omega))
  · exact scan_filter (lo:=lo-1) (H:=hi) le_rfl (fun p=> !(excluded present).contains p) 128 (2*d) (by omega)

theorem row_eq (present : Bool) (s : Node) (lo hi d : Nat) :
    row present s lo hi d=cached present s lo hi d := by
  unfold row
  by_cases out : hi+1<2*d
  · simp only [out,if_true,cached]
  simp only [out,if_false]
  by_cases zd : d=0
  · simp [zd]
  rw [if_neg zd,shape_at d zd s.parts]
  cases hs : validShape s.parts (2*d-1) with
  | false =>
    simp only [Bool.not_false,if_true]
    rw [cached_eq all_checked,scan_filter (lo:=lo-1) (H:=hi) le_rfl _ 128 (2*d) (by omega)]
    exact (no_rows present s.parts lo hi hi 128 (2*d) hs).symm
  | true =>
    simp only [Bool.not_true,Bool.false_eq_true,if_false]
    cases h : lookup d table with
    | none => rw [cached_eq all_checked]; exact fallback present s.parts lo hi d (by omega) hs
    | some ent =>
      obtain ⟨H,ps⟩ := ent
      by_cases inside : hi≤H
      · have he := (lookup_sound d table all_checked h).2
        simp only [inside,if_true,cached,out,if_false,h]
        rw [he]
        exact filter_rows present s.parts lo hi H 128 (2*d) hs
      · simp only [inside,if_false]
        rw [cached_eq all_checked]
        exact fallback present s.parts lo hi d (by omega) hs

private theorem products_pos {U : Nat} {xs : List Nat} (positive : ∀c∈xs,0<c) {u : Nat} (mem : u∈products U xs) : 0<u := by
  induction xs generalizing u with
  | nil =>
    by_cases hu : 1≤U
    · simp [products,hu] at mem
      omega
    · simp [products,hu] at mem
  | cons c cs ih =>
    rw [products,List.mem_append] at mem
    have tail : ∀r∈cs,0<r := fun r hr=>positive r (List.mem_cons_of_mem _ hr)
    rcases mem with left|right
    · exact ih tail left
    · obtain ⟨v,hv,eq⟩ := List.mem_map.mp (List.mem_filter.mp right).1
      rw [←eq]
      exact Nat.mul_pos (positive c (by simp)) (ih tail hv)

private theorem flat_filter {α β : Type} (xs : List α) (check : α → Bool) (f : α → List β)
    (empty : ∀x,check x=false → f x=[]) :
    (xs.filter check).flatMap f=xs.flatMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : check x <;> simp [h,ih,empty]

private theorem walk_eq (emitRow : Nat → List Nat) (H U : Nat) (upper : H≤U) (up : 0<U)
    (dead : ∀k,H<k → emitRow k=[]) (xs : List Nat) (positive : ∀c∈xs,0<c)
    (d : Nat) (dpos : 0<d) :
    walk emitRow H xs d=(products U xs).flatMap (fun u=>emitRow (d*u)) := by
  induction xs generalizing d with
  | nil => simp [walk,products,show 1≤U by omega]
  | cons c cs ih =>
    have tail : ∀r∈cs,0<r := fun r hr=>positive r (List.mem_cons_of_mem _ hr)
    have cp := positive c (by simp)
    rw [walk,products,List.flatMap_append,ih tail d dpos]
    have ignored (x : Nat) (no : decide (x≤U)=false) : emitRow (d*x)=[] := by
      apply dead
      have big := of_decide_eq_false no
      have le : x≤d*x := by simpa only [one_mul] using Nat.mul_le_mul_right x (show 1≤d by omega)
      omega
    rw [flat_filter _ _ _ ignored,List.flatMap_map]
    by_cases yes : c*d≤H
    · rw [if_pos yes,ih tail (c*d) (Nat.mul_pos cp dpos)]
      simp only [Nat.mul_left_comm,Nat.mul_comm]
    · rw [if_neg yes]
      have empty : (products U cs).flatMap (fun x=>emitRow (d*(c*x)))=[] := by
        apply List.flatMap_eq_nil_iff.mpr
        intro x hx
        apply dead
        have xp := products_pos tail hx
        have le := Nat.mul_le_mul_left (c*d) (show 1≤x by omega)
        calc
          H < c*d := Nat.lt_of_not_ge yes
          _ ≤ (c*d)*x := by simpa only [mul_one] using le
          _ = d*(c*x) := by ac_rfl
      rw [empty,List.append_nil]

def emit (present : Bool) (s : Node) (lo hi d : Nat) : List Nat :=
  match s.parts with
  | [] => row present s lo hi d
  | _::_ => (List.range (s.parts.sum+1)).flatMap (fun j=>row present s lo hi (3^j*d))

private theorem emit_eq (present : Bool) (s : Node) (lo hi d : Nat) :
    emit present s lo hi d=(List.range (s.parts.sum+1)).flatMap (fun j=>cached present s lo hi (3^j*d)) := by
  unfold emit
  cases hp : s.parts with
  | nil => simp [row_eq]
  | cons j js => simp only [row_eq]

private theorem emit_dead (present : Bool) (s : Node) (lo hi d : Nat) (large : (hi+1)/2<d) :
    emit present s lo hi d=[] := by
  have out : hi+1<2*d := by omega
  unfold emit
  split
  · simp only [row,out,if_true]
  · apply List.flatMap_eq_nil_iff.mpr
    intro x _
    have positive : 1≤3^x := Nat.one_le_pow x 3 (by decide)
    have le : d≤3^x*d := by simpa only [one_mul] using Nat.mul_le_mul_right d positive
    simp only [row,show hi+1<2*(3^x*d) by omega,if_true]

def choices (present : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  if s.openPrimes.contains 0 then choicesRow present s lo hi else
  (walk (emit present s lo hi) ((hi+1)/2) s.openPrimes 1).insertionSort (·≤·)

theorem choices_eq (present : Bool) (s : Node) (lo hi : Nat) :
    choices present s lo hi=choicesRow present s lo hi := by
  unfold choices
  split
  · rfl
  · rename_i h
    have positive : ∀r∈s.openPrimes,0<r := by
      intro r hr
      by_contra! no
      have eq : r=0 := by omega
      exact h (List.contains_iff_mem.mpr (eq ▸ hr))
    rw [walk_eq _ _ (hi+1) (by omega) (by omega) (emit_dead _ _ _ _) _ positive 1 (by decide)]
    simp only [one_mul,choicesRow,emit_eq]

end Fast


end RowCache
def tableChoices (present : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  RowCache.Fast.choices present s lo hi

theorem tableChoices_correct (present : Bool) (s : Node) (lo hi : Nat) :
    tableChoices present s lo hi=choicesReference present s lo hi := by
  rw [←baseline_eq_reference]
  simp only [tableChoices,RowCache.Fast.choices_eq,RowCache.choicesRow,baseline,RowCache.cached_eq RowCache.all_checked]

end

end OMA.ElevenCensusReplay


namespace PP77DyadicGroups
def against (price : Nat→Nat) (reject : Nat→Bool) : Nat→Nat→Nat→Nat
  | 0,z,cap => min cap (z-1)
  | n+1,z,cap =>
    if cap≤z-1 then cap else
    if reject (z-1) then against price reject n (2*z) cap
    else min cap (min (price (z-1)) (2*z-1))

theorem against_le (price : Nat→Nat) (reject : Nat→Bool) (n z c : Nat) :
    against price reject n z c≤c := by
  induction n generalizing z with
  | zero => exact min_le_left _ _
  | succ n ih => unfold against; split; · exact le_rfl
                 split; · exact ih _
                 exact min_le_left _ _

theorem against_good (price : Nat→Nat) (reject : Nat→Bool) {p}
    (ok : reject p=false) (he : p≤price p) (n z c k : Nat) (form : p+1=2^k*z) :
    against price reject n z c≤price p := by
  have low : z≤p+1 := by rw [form]; exact Nat.le_mul_of_pos_left _ (by positivity)
  induction n generalizing z k with
  | zero => exact (min_le_right _ _).trans (by omega)
  | succ n ih =>
    unfold against
    split
    · omega
    · cases k with
      | zero =>
        have eq : z-1=p := by simpa using congrArg (fun t:Nat=>t-1) form.symm
        rw [eq,ok]; exact (min_le_right _ _).trans (min_le_left _ _)
      | succ k =>
        have eq : p+1=2^k*(2*z) := by simpa [pow_succ,Nat.mul_assoc] using form
        have more : 2*z≤p+1 := by rw [eq]; exact Nat.le_mul_of_pos_left _ (by positivity)
        split
        · exact ih (2*z) k eq more
        · exact (min_le_right _ _).trans ((min_le_right _ _).trans (by omega))

def group (row : Nat→Nat→Nat) (x : Nat) : List Nat→Nat→Nat→Nat
  | [],d,c => row d c
  | q::qs,d,c =>
    if c ≤ max x (2*d-1) then c else
    group row x qs (d*q) (group row x qs d c)

theorem group_le (row : Nat→Nat→Nat) (h : ∀d c,row d c≤c) (x : Nat)
    (qs : List Nat) (d c : Nat) : group row x qs d c≤c := by
  induction qs generalizing d c with
  | nil => exact h _ _
  | cons q qs ih =>
    unfold group
    split
    · exact le_rfl
    · exact (ih _ _).trans (ih _ _)

theorem group_good {row : Nat→Nat→Nat} (h : ∀d c,row d c≤c) {x p v}
    (lo : x≤p) (large : p≤v)
    (good : ∀d c k,1≤k → p+1=2^k*d → row d c≤v)
    {us qs : List Nat} (sub : us.Sublist qs) (positive : ∀q∈us,0<q)
    (d c k : Nat) (hk : 1≤k) (form : p+1=2^k*(d*us.prod)) :
    group row x qs d c≤v := by
  have up : 2*d≤p+1 := by
    have positiveProd := List.prod_pos positive
    have h2 : 2≤2^k := by simpa using Nat.pow_le_pow_right (by decide : 0<2) hk
    rw [form,←Nat.mul_assoc]
    exact (Nat.mul_le_mul_right d h2).trans (Nat.le_mul_of_pos_right _ positiveProd)
  induction sub generalizing d c with
  | slnil => exact good d c k hk (by simpa using form)
  | cons q hsub ih =>
    unfold group
    split
    · omega
    · exact (group_le row h x _ _ _).trans (ih positive d c form up)
  | @cons_cons us qs q hsub ih =>
    unfold group
    split
    · omega
    · have tail : ∀ i ∈ us, 0 < i := fun i hi=>positive i (List.mem_cons_of_mem q hi)
      have eq := form
      rw [List.prod_cons,←Nat.mul_assoc d] at eq
      have z : 2*(d*q)≤p+1 := by
        rw [eq]
        have h2 : 2≤2^k := by simpa using Nat.pow_le_pow_right (by decide : 0<2) hk
        simpa only [Nat.mul_assoc] using (Nat.mul_le_mul_right (d*q) h2).trans (Nat.le_mul_of_pos_right _ (List.prod_pos tail))
      exact ih tail _ _ eq z

def limits (row : Nat→Nat→Nat) (x : Nat) (seed : Nat→Nat) : List Nat→List (Nat×Nat)
  | [] => []
  | r::rs => (r, max 2 (group row x rs r (seed r))) :: limits row x seed rs

theorem keys (row : Nat→Nat→Nat) (x : Nat) (seed : Nat→Nat) (rs : List Nat) :
    (limits row x seed rs).map Prod.fst=rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [limits,ih]

theorem charge {row : Nat→Nat→Nat} (h : ∀d c,row d c≤c) {x p v}
    (lo : x≤p) (large : p≤v) (v2 : 2≤v)
    (good : ∀d c k,1≤k → p+1=2^k*d → row d c≤v)
    (seed : Nat→Nat) {us qs : List Nat} (sub : us.Sublist qs)
    (pos : ∀ q ∈ us, 0<q) (ne : us≠[]) (k : Nat) (hk : 1≤k)
    (form : p+1=2^k*us.prod) :
    ∃ pair∈limits row x seed qs,pair.1∈us ∧ pair.2≤v := by
  induction sub with
  | slnil => exact (ne rfl).elim
  | cons q sub ih =>
    obtain ⟨e,mem,inside,le⟩:=ih pos ne form
    exact ⟨e,List.mem_cons_of_mem _ mem,inside,le⟩
  | @cons_cons us qs r sub ih =>
    refine ⟨_,List.mem_cons_self, List.mem_cons_self, max_le v2 ?_⟩
    exact group_good h lo large good sub (fun q hq=>pos q (List.mem_cons_of_mem r hq))
      r (seed r) k hk (by simpa using form)

theorem lookup_of_member {P : List (Nat×Nat)} (nd : (P.map Prod.fst).Nodup)
    {r v : Nat} (mem : (r,v)∈P) : P.lookup r=some v := by
  induction P with
  | nil => simp at mem
  | cons e es ih =>
    rcases e with ⟨q,u⟩
    rcases List.mem_cons.mp mem with eq|tail
    · cases eq; simp
    · have diff : r≠q := by
        intro eq
        have bad : r∈es.map Prod.fst := List.mem_map_of_mem (f:=Prod.fst) tail
        exact (List.nodup_cons.mp nd).1 (eq ▸ bad)
      rw [List.lookup_cons,beq_eq_false_iff_ne.mpr diff]
      exact ih (List.nodup_cons.mp nd).2 tail

end PP77DyadicGroups
namespace PP77ZeroBudget
open Finset ElevenForest OMA.ElevenCensusReplay OMA.ElevenPartitionBridge
open OMA.ElevenReplaySound OMA.ElevenParentRapid
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

open PP77DyadicGroups

theorem grouped {a s S x} {side : Bool} (st : Realizes side a s S)
    (empty : s.parts=[]) (least : ∀p∈S,x≤p)
    (os : List Nat) (perm : os.Perm s.openPrimes) (row : Nat→Nat→Nat) (seed : Nat→Nat)
    (low : ∀d c,row d c≤c)
    (sound : ∀p∈S,∀d c k,1≤k → p+1=2^k*d → row d c≤PP77DeepHeight.fast s p) :
    let P := limits row x seed os
    let F := fun r=>max 2 ((P.lookup r).getD 2)
    (∏p∈S,AW p) ≤ (∏r∈s.openPrimes.toFinset,BW (F r))*
      OMA.ElevenReplayCap.val (PP77RootHeight.tail s x) := by
  intro P F
  have none {p} (h : p∈S) : cost p=0 := by
    have b := (Finset.single_le_sum (f:=cost) (fun _ _=>Nat.zero_le _) h).trans st.state.total.le
    simpa [empty] using b
  have moved : os.toFinset=s.openPrimes.toFinset := by
    ext r
    simpa only [List.mem_toFinset] using perm.mem_iff (a:=r)
  have nd : os.Nodup := perm.nodup_iff.mpr st.nodup
  have hbound := owned_forest st F 1 (OMA.ElevenReplayCap.val (PP77RootHeight.tail s x))
    (fun _ _=>le_max_left _ _)
  rw [one_mul] at hbound
  apply hbound
  · intro p root nonempty
    classical
    let us := os.filter (fun r=>decide (r∈used p))
    have incl := root_old st root
    have mem := (Finset.mem_filter.mp root).1
    have pp := (st.state.future _ mem).1
    have h5 := (st.state.future _ mem).2
    have eq : us.toFinset=used p := by
      ext r
      simp only [us,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
      intro hr
      exact List.mem_toFinset.mp (moved.symm ▸ incl hr)
    have val : us.prod = ∏r∈used p,r := by
      have ndus : us.Nodup := nd.filter _
      have h := List.prod_toFinset id ndus
      simpa only [eq,List.map_id_fun,id_eq] using h.symm
    have ne : us≠[] := by
      intro e
      rw [e,List.toFinset_nil] at eq
      exact nonempty.ne_empty eq.symm
    have shape := candidate_shape ((graph st.state).2.2 p mem)
    rw [none mem,pow_zero,mul_one,←val] at shape
    have even : 2∣p+1 := by
      obtain ⟨k,hk⟩:=pp.odd_of_ne_two (by omega)
      exact ⟨k+1,by omega⟩
    have p2 := pp.two_le
    have fast := PP77DeepHeight.fast_ge s p2
    obtain ⟨v,hv,inU,le⟩ := charge low (least p mem) fast (p2.trans fast) (sound p mem)
      seed (List.filter_sublist (l:=os) (p:=fun r=>decide (r∈used p)))
      (fun q h=>((used_iff.mp (eq ▸ List.mem_toFinset.mpr h)).1).pos) ne _
      (Nat.prime_two.factorization_pos_of_dvd (by omega) even) shape
    have inP : (v.1,v.2)∈P := hv
    have lookup := lookup_of_member (P:=P) (by rw [show P.map Prod.fst=os from keys _ _ _ _]; exact nd) inP
    exact ⟨v.1,eq ▸ List.mem_toFinset.mpr inU,by simpa [F,lookup] using max_le (p2.trans fast) le⟩
  · intro R sub ternary
    have e : R=∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro p hp
      have z := Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) (ternary p hp).1
      have zn := none (sub hp)
      exact (Nat.ne_of_gt z) zn)
    simp [e]
  · intro R sub shape
    exact PP77RootHeight.tail_bound s x R (fun p h=>(st.state.future p (sub h)).1) shape
      (fun p h=>least p (sub h))

theorem dyadic_start {p d x k : Nat} (hd : 0<d) (hx : x≤p) (hk : 1≤k)
    (form : p+1=2^k*d) : max 1 (Nat.log2 (x/d)+1) ≤ k := by
  apply max_le hk
  by_cases h0 : x/d=0
  · simpa [h0] using hk
  have less : x/d < 2^k := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
  exact (Nat.log2_lt (by omega)).mpr less


open OMA.ElevenReplayCap
private theorem rapid_inc_val (v : Ratio) {p : ℕ} (hp : 1≤p) :
    val (includePath v p)=val v * BW p := by
  simp [OMA.ElevenReplayCap.val,includePath,BW,Nat.cast_sub hp,div_mul_div_comm]

private theorem rapid_fold_factor {α : Type} (xs : List α) (step : Ratio → α → Ratio) (f : α → ℚ)
    (h : ∀v,∀x∈xs,val (step v x)=val v*f x) (v : Ratio) :
    val (xs.foldl step v)=val v*(xs.map f).prod := by
  induction xs generalizing v with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih (fun v y hy => h v y (by simp [hy])),h v x (by simp)]
    simp [mul_assoc]


def reject (side : Bool) (p : Nat) := (excluded side).contains p || excludesComposite p
def row (side : Bool) (s : Node) (x d c : Nat) :=
  against (PP77DeepHeight.fast s) (reject side) 17 (2^(max 1 (Nat.log2 (x/d)+1))*d) c
theorem row_sound {a s S x} {side : Bool} (st : Realizes side a s S)
    (least : ∀p∈S,x≤p) {p} (mem : p∈S) (d c k : Nat) (one : 1≤k)
    (form : p+1=2^k*d) : row side s x d c≤PP77DeepHeight.fast s p := by
  have hd : 0<d := by by_contra! z; simp [show d=0 by omega] at form
  obtain ⟨n,e⟩:=Nat.exists_eq_add_of_le (dyadic_start hd (least p mem) one form)
  have free : p∉excluded side := fun h=>Finset.disjoint_left.mp st.fixed (List.mem_toFinset.mpr h) mem
  have composite : excludesComposite p=false := Bool.eq_false_iff.mpr
    (fun h=>excludesComposite_sound h (st.state.future p mem).1)
  have ok : reject side p=false := by simp [reject,free,composite]
  apply against_good _ _ ok (PP77DeepHeight.fast_ge _ (st.state.future p mem).1.two_le) _ _ _ n
  rw [form,e,pow_add]
  ring


end PP77ZeroBudget

/-  Use one table of checked dyadic primality tests for the catalogue and the root weights. -/
namespace PP77SharedRows
open OMA.ElevenCensusReplay OMA.ElevenReplaySound PP77DyadicGroups
open OMA.ElevenCensusReplay.RowCache
open PP77ZeroBudget

theorem listed (accept : Nat→Bool) (n z H p j : Nat) (jlt : j<n)
    (pos : 0<p) (high : p ≤ H) (yes : accept p=true) (form : p+1=2^j*z) :
    p∈scan 0 H accept n z := by
  have fits : z ≤ H+1 := by
    have u : z ≤ p+1 := by rw [form]; exact Nat.le_mul_of_pos_left _ (by positivity)
    omega
  induction n generalizing z j with
  | zero => omega
  | succ n ih =>
    rw [scan,if_pos fits]
    cases j with
    | zero =>
      have eq : z-1=p := by simpa using congrArg (fun t:Nat=>t-1) form.symm
      simp [eq,pos,yes]
    | succ j =>
      have eq : p+1=2^j*(2*z) := by simpa [pow_succ,Nat.mul_assoc] using form
      have f : 2*z ≤ H+1 := by
        have h : 2*z ≤ p+1 := by rw [eq]; exact Nat.le_mul_of_pos_left _ (by positivity)
        omega
      have mem:=ih (2*z) j (by omega) eq f
      dsimp only
      split <;> first | exact mem | exact List.mem_cons_of_mem _ mem

def improve (s : Node) (x q cap : Nat) : Nat :=
  if x ≤ q && q<cap then min cap (PP77DeepHeight.fast s q) else cap

def scanned (s : Node) (x : Nat) : List Nat→Nat→Nat
  | [],c => c
  | q::qs,c => scanned s x qs (improve s x q c)

theorem improves (s : Node) (x q cap : Nat) : improve s x q cap ≤ cap := by
  unfold improve; split <;> first | exact min_le_left _ _ | exact le_rfl

theorem scanned_le (s : Node) (x : Nat) (qs : List Nat) (c : Nat) : scanned s x qs c ≤ c := by
  induction qs generalizing c with
  | nil => exact le_rfl
  | cons q qs ih => exact (ih _).trans (improves _ _ _ _)

theorem price_mem (s : Node) {x p} (least : x ≤ p) (p2 : 2 ≤ p) (qs : List Nat) (c : Nat)
    (mem : p∈qs) : scanned s x qs c ≤ PP77DeepHeight.fast s p := by
  induction qs generalizing c with
  | nil => simp at mem
  | cons q qs ih =>
    rcases List.mem_cons.mp mem with eq|tail
    · subst q
      apply (scanned_le s x qs (improve s x p c)).trans
      unfold improve
      split
      · exact min_le_right _ _
      · have large := PP77DeepHeight.fast_ge s p2
        simp_all
        omega
    · exact ih _ tail

def shared (side : Bool) (s : Node) (x d c : Nat) :=
  match lookup d table with
  | none => PP77ZeroBudget.row side s x d c
  | some (H,ps) =>
    let maxP:=min H (2^128-1)
    if maxP<x then PP77ZeroBudget.row side s x d c else
    let v:=scanned s x ps c
    if v ≤ maxP+1 then v else PP77ZeroBudget.row side s (maxP+1) d v

theorem shared_le (side : Bool) (s : Node) (x d c : Nat) : shared side s x d c ≤ c := by
  unfold shared
  split
  · exact against_le _ _ _ _ _
  · dsimp only
    split
    · exact against_le _ _ _ _ _
    · split
      · exact scanned_le _ _ _ _
      · exact (against_le _ _ _ _ _).trans (scanned_le _ _ _ _)

theorem shared_good {side : Bool} {a s S x} (st : Realizes side a s S) (least : ∀p∈S,x ≤ p)
    {p} (mem : p∈S) (d c k : Nat) (one : 1 ≤ k) (form : p+1=2^k*d) :
    shared side s x d c  ≤  PP77DeepHeight.fast s p := by
  unfold shared
  cases e : lookup d table with
  | none => exact PP77ZeroBudget.row_sound st least mem d c k one form
  | some ent =>
    obtain ⟨H,ps⟩:=ent
    let m:=min H (2^128-1)
    change (if m<x then _ else _) ≤ _
    split
    · exact PP77ZeroBudget.row_sound st least mem d c k one form
    · obtain ⟨hd,eq⟩:=lookup_sound d table all_checked e
      have p2 := (st.state.future _ mem).1.two_le
      by_cases ph : p ≤ m
      · have ksmall : k ≤ 128 := by
          have h : 2^k ≤ p+1 := by rw [form]; exact Nat.le_mul_of_pos_right _ hd
          have upper := ph.trans (min_le_right H _)
          have ulim : 2^k ≤ 2^128 := by omega
          exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ulim
        have present : p∈ps := by
          rw [eq]
          cases k with
          | zero => omega
          | succ j =>
            apply listed _ 128 (2*d) H p j (by omega) (by omega) (ph.trans (min_le_left _ _))
            · have c0 : excludesComposite p=false := Bool.eq_false_iff.mpr (fun h=>excludesComposite_sound h (st.state.future _ mem).1)
              simp [c0]
            · simpa [pow_succ,Nat.mul_assoc] using form
        have ub := price_mem s (least p mem) p2 ps c present
        dsimp only
        split
        · exact ub
        · exact (against_le _ _ _ _ _).trans ub
      · have pbound : m+1 ≤ p := by omega
        dsimp only
        split
        · exact le_trans (by assumption) (pbound.trans (PP77DeepHeight.fast_ge s p2))
        · have raw : 0<d := hd
          obtain ⟨n,ee⟩:=Nat.exists_eq_add_of_le (PP77ZeroBudget.dyadic_start hd pbound one form)
          have free : p∉excluded side := fun t=>Finset.disjoint_left.mp st.fixed (List.mem_toFinset.mpr t) mem
          have comp : excludesComposite p=false := Bool.eq_false_iff.mpr (fun h=>excludesComposite_sound h (st.state.future p mem).1)
          have ok : PP77ZeroBudget.reject side p=false := by simp [PP77ZeroBudget.reject,free,comp]
          apply against_good _ _ ok (PP77DeepHeight.fast_ge s p2) _ _ _ n
          rw [form,ee,pow_add]; ring

end PP77SharedRows

namespace PP77ZeroBudget
open Finset ElevenForest OMA.ElevenCensusReplay OMA.ElevenPartitionBridge
open OMA.ElevenReplaySound OMA.ElevenParentRapid OMA.ElevenReplayCap PP77DyadicGroups
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
def initial (side : Bool) (s : Node) (x d : Nat) := PP77SharedRows.shared side s x d (2^180)
def ordered (side : Bool) (s : Node) (x : Nat) :=
  s.openPrimes.insertionSort (fun a b=>initial side s x a ≤ initial side s x b)
def weights (side : Bool) (s : Node) (x : Nat) :=
  limits (PP77SharedRows.shared side s x) x (initial side s x) (ordered side s x)
def upper (side : Bool) (s : Node) (x : Nat) :=
  (weights side s x).foldl (fun v u=>includePath v u.2) (PP77RootHeight.tail s x)
def kills (side : Bool) (s : Node) (x : Nat) :=
  let v:=upper side s x
  decide (2^s.twos*v.numerator*(threshold+1)<s.denominator*v.denominator*(2*threshold))

theorem limits_two {row : Nat→Nat→Nat} {x : Nat} {seed : Nat→Nat} (xs : List Nat)
    {u : Nat×Nat} (h : u∈limits row x seed xs) : 2≤u.2 := by
  induction xs with
  | nil => simp [limits] at h
  | cons r rs ih =>
    rcases List.mem_cons.mp h with e|t
    · subst u; exact le_max_left _ _
    · exact ih t

theorem upper_sound {a s S x} {side : Bool} (st : Realizes side a s S)
    (empty : s.parts=[]) (least : ∀p∈S,x≤p) :
    (∏p∈S,AW p) ≤ val (upper side s x) := by
  let os:=ordered side s x
  let P:=weights side s x
  let F:=fun r=>max 2 ((P.lookup r).getD 2)
  have perm : os.Perm s.openPrimes := List.perm_insertionSort _ _
  have key : P.map Prod.fst=os := keys _ _ _ _
  have nd := perm.nodup_iff.mpr st.nodup
  have initialBound := grouped st empty least os perm (PP77SharedRows.shared side s x) (initial side s x)
    (PP77SharedRows.shared_le side s x) (fun _ hp=>PP77SharedRows.shared_good st least hp)
  change (∏p∈S,AW p) ≤ (∏r∈s.openPrimes.toFinset,BW (F r))*val (PP77RootHeight.tail s x) at initialBound
  have vals (u) (h : u∈P) : F u.1=u.2 := by
    have eq := lookup_of_member (P:=P) (key ▸ nd) (show (u.1,u.2)∈P from h)
    simp [F,eq,max_eq_right (limits_two os h)]
  have mp : P.map (fun u=>BW u.2)=os.map (fun r=>BW (F r)) := by
    rw [←key,List.map_map]
    apply List.map_congr_left
    intro p h
    simp [vals p h]
  have same : os.toFinset=s.openPrimes.toFinset := by
    ext r
    simpa only [List.mem_toFinset] using perm.mem_iff (a:=r)
  unfold upper
  rw [rapid_fold_factor P _ (fun u=>BW u.2) (fun v u h=>rapid_inc_val v (by have := limits_two os h; omega)),mp,
    ←List.prod_toFinset (fun r=>BW (F r)) nd,same,mul_comm]
  exact initialBound

theorem no_kill {a s S x} {side : Bool} (st : Realizes side a s S) (ha : 262≤a)
    (empty : s.parts=[]) (least : ∀p∈S,x≤p) : kills side s x=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  let v:=upper side s x
  let W:=(∏p∈S,ElevenForest.AW p)
  have h:=upper_sound st empty least
  change W    ≤    (v.numerator:ℚ)/v.denominator at h
  have hQ : (v.denominator:ℚ)*W    ≤    v.numerator := by
    by_cases zero : v.denominator=0
    · simp [zero]
    · exact (mul_comm _ _).trans_le ((le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero zero)).mp h)
  have low := (div_le_iff₀ (by positivity : 0 < (threshold:ℚ)+1)).mp (weight_bounds st ha).1
  let N : ℚ := ((2^s.twos:ℕ):ℚ)
  change 2*(s.denominator:ℚ)*threshold    ≤    N*W*((threshold:ℚ)+1) at low
  have rat : (s.denominator:ℚ)*v.denominator*(2*threshold)    ≤    N*v.numerator*((threshold:ℚ)+1) := calc
    _ = (v.denominator:ℚ)*(2*s.denominator*threshold) := by ring
    _    ≤    (v.denominator:ℚ)*(N*W*((threshold:ℚ)+1)) :=
      mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _)
    _ = (N*((threshold:ℚ)+1))*((v.denominator:ℚ)*W) := by ring
    _    ≤    (N*((threshold:ℚ)+1))*v.numerator :=
      mul_le_mul_of_nonneg_left hQ (by dsimp [N]; positivity)
    _ = _ := by ring
  have natural : s.denominator*v.denominator*(2*threshold)   ≤   2^s.twos*v.numerator*(threshold+1) := by
    dsimp only [N] at rat
    exact_mod_cast rat
  exact (not_lt_of_ge natural) (of_decide_eq_true yes)
end PP77ZeroBudget

namespace PP77PairFloor
open Finset ElevenForest OMA.ElevenCensusReplay OMA.ElevenPartitionBridge OMA.ElevenReplaySound
open OMA.ElevenParentRapid OMA.ElevenReplayCap
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

/-  The first possible successor at or above x when d divides p+1. -/
def multipleFloor (x d : Nat) := (x/d+1)*d-1

theorem multipleFloor_le {x p d : Nat} (least : x≤p) (positive : 0<d) (divides : d∣p+1) :
    multipleFloor x d ≤ p := by
  obtain ⟨k,hk⟩ := divides
  have h : x/d < k := (Nat.div_lt_iff_lt_mul positive).mpr (by simpa [Nat.mul_comm] using least.trans_lt (Nat.lt_succ_self p) |>.trans_eq hk)
  have z := Nat.mul_le_mul_right d (show x/d+1≤k by omega)
  have eq : k*d = p+1 := by simpa [Nat.mul_comm] using hk.symm
  unfold multipleFloor
  omega

/-  A root with several old prime divisors is charged to the least one. -/
def mixed (x r : Nat) (single : Nat) : List Nat → Nat
  | [] => single
  | q::qs =>
    if r<q then min (multipleFloor x (2*r*q)) (mixed x r single qs)
    else mixed x r single qs

theorem mixed_le_single (x r single : Nat) (qs : List Nat) : mixed x r single qs ≤ single := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [mixed]
    split
    · exact (min_le_right _ _).trans ih
    · exact ih

theorem mixed_le_pair (x r single : Nat) (qs : List Nat) {q} (h : q∈qs) (hr : r<q) :
    mixed x r single qs ≤ multipleFloor x (2*r*q) := by
  induction qs with
  | nil => simp at h
  | cons t ts ih =>
    rcases List.mem_cons.mp h with eq | hit
    · subst t
      simp only [mixed,if_pos hr,min_le_left]
    · simp only [mixed]
      split
      · exact (min_le_right _ _).trans (ih hit)
      · exact ih hit

def price (side : Bool) (s : Node) (x r : Nat) :=
  max 2 (mixed x r (PP77ZeroBudget.initial side s x r) s.openPrimes)

def product (f : Nat→Nat) (base : Ratio) : List Nat → Ratio
  | [] => base
  | r::rs => includePath (product f base rs) (f r)

theorem product_val (f : Nat→Nat) (hf : ∀r,2≤f r) (base : Ratio) (rs : List Nat) :
    val (product f base rs) = (rs.map (fun r=>BW (f r))).prod * val base := by
  induction rs with
  | nil => simp [product]
  | cons r rs ih =>
    have inc (v : Ratio) : val (includePath v (f r)) = val v * BW (f r) := by
      have pos : 1≤f r := (by have := hf r; omega)
      simp [OMA.ElevenReplayCap.val,includePath,BW,Nat.cast_sub pos,div_mul_div_comm]
    simp only [product,inc,ih,List.map_cons,List.prod_cons]
    ring

def bound (side : Bool) (s : Node) (x : Nat) :=
  product (price side s x) (PP77RootHeight.tail s x) s.openPrimes

theorem bound_sound {side a s S x} (st : Realizes side a s S) (empty : s.parts=[])
    (least : ∀p∈S,x≤p) : (∏p∈S,AW p) ≤ val (bound side s x) := by
  classical
  let f := price side s x
  have hf (r) : 2≤f r := le_max_left _ _
  have none {p} (h : p∈S) : cost p=0 := by
    have b := (Finset.single_le_sum (f:=cost) (fun _ _=>Nat.zero_le _) h).trans st.state.total.le
    simpa [empty] using b
  unfold bound
  rw [product_val f hf, ← List.prod_toFinset (fun r=>BW (f r)) st.nodup]
  have bound := owned_forest st f 1 (val (PP77RootHeight.tail s x)) (fun r _=>hf r)
  rw [one_mul] at bound
  apply bound
  · intro p root nonempty
    have mem := (Finset.mem_filter.mp root).1
    have pp := (st.state.future _ mem).1
    have h5 := (st.state.future _ mem).2
    have even : 2∣p+1 := by
      obtain ⟨k,hk⟩ := pp.odd_of_ne_two (by omega)
      exact ⟨k+1,by omega⟩
    let r := (used p).min' nonempty
    have hr : r∈used p := Finset.min'_mem _ _
    have hp2 := pp.two_le
    have deep := PP77DeepHeight.fast_ge s hp2
    refine ⟨r,hr,max_le (hp2.trans deep) ?_⟩
    by_cases single : used p={r}
    · have form := candidate_shape ((graph st.state).2.2 p mem)
      rw [none mem,pow_zero,mul_one,single,Finset.prod_singleton] at form
      refine (mixed_le_single x r _ _).trans ?_
      exact PP77SharedRows.shared_good st least mem r (2^180) _
        (Nat.prime_two.factorization_pos_of_dvd (by omega) even) form
    · have ex : ∃q∈used p,q≠r := by
        by_contra! h
        exact single (Finset.eq_singleton_iff_unique_mem.mpr ⟨hr,h⟩)
      obtain ⟨q,hq,ne⟩ := ex
      have lt : r<q := lt_of_le_of_ne (Finset.min'_le _ _ hq) ne.symm
      have inc := List.mem_toFinset.mp (root_old st root hq)
      rcases used_iff.mp hr with ⟨rp,r2,_,rd⟩
      rcases used_iff.mp hq with ⟨qp,q2,_,qd⟩
      have cr := (Nat.coprime_primes Nat.prime_two rp).mpr r2.symm
      have cq := (Nat.coprime_primes Nat.prime_two qp).mpr q2.symm
      have rq := (Nat.coprime_primes rp qp).mpr ne.symm
      have div := (Nat.coprime_mul_iff_left.mpr ⟨cq,rq⟩).mul_dvd_of_dvd_of_dvd (cr.mul_dvd_of_dvd_of_dvd even rd) qd
      exact ((mixed_le_pair x r _ _ inc lt).trans (multipleFloor_le (least p mem) (by have := rp.pos; have := qp.pos; positivity) div)).trans deep
  · intro R sub ternary
    have e : R=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have pos := Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) (ternary p hp).1
      exact (none (sub hp)).not_gt pos
    simp [e]
  · intro R sub shape
    exact PP77RootHeight.tail_bound s x R (fun p hp=>(st.state.future p (sub hp)).1) shape
      (fun p hp=>least p (sub hp))
def enough (side : Bool) (s : Node) (x : Nat) : Bool :=
  let v := bound side s x
  2^s.twos*v.numerator*(threshold+1)<s.denominator*v.denominator*(2*threshold)

theorem no_cut {a s S x} {side : Bool} (st : Realizes side a s S) (ha : 262≤a)
    (empty : s.parts=[]) (least : ∀p∈S,x≤p) : enough side s x=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  let v:=bound side s x
  let W:=(∏p∈S,ElevenForest.AW p)
  have h:=bound_sound st empty least
  change W    ≤    (v.numerator:ℚ)/v.denominator at h
  have hQ : (v.denominator:ℚ)*W    ≤    v.numerator := by
    by_cases zero : v.denominator=0
    · simp [zero]
    · exact (mul_comm _ _).trans_le ((le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero zero)).mp h)
  have low := (div_le_iff₀ (by positivity : 0 < (threshold:ℚ)+1)).mp (weight_bounds st ha).1
  let N : ℚ := ((2^s.twos:ℕ):ℚ)
  change 2*(s.denominator:ℚ)*threshold    ≤    N*W*((threshold:ℚ)+1) at low
  have rat : (s.denominator:ℚ)*v.denominator*(2*threshold)    ≤    N*v.numerator*((threshold:ℚ)+1) := calc
    _ = (v.denominator:ℚ)*(2*s.denominator*threshold) := by ring
    _    ≤    (v.denominator:ℚ)*(N*W*((threshold:ℚ)+1)) :=
      mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _)
    _ = (N*((threshold:ℚ)+1))*((v.denominator:ℚ)*W) := by ring
    _    ≤    (N*((threshold:ℚ)+1))*v.numerator :=
      mul_le_mul_of_nonneg_left hQ (by dsimp [N]; positivity)
    _ = _ := by ring
  have natural : s.denominator*v.denominator*(2*threshold)   ≤   2^s.twos*v.numerator*(threshold+1) := by
    dsimp only [N] at rat
    exact_mod_cast rat
  exact (not_lt_of_ge natural) (of_decide_eq_true yes)
end PP77PairFloor

namespace PP77Pruned
open OMA.ElevenCensusReplay OMA.ElevenReplaySound

def kills (side : Bool) (s : Node) (x : Nat) : Bool :=
  PP77PairFloor.enough side s x || PP77ZeroBudget.kills side s x

theorem no_kill {a s S x} {side : Bool} (st : Realizes side a s S) (ha : 262≤a)
    (empty : s.parts=[]) (least : ∀p∈S,x≤p) : kills side s x=false := by
  simp only [kills, PP77PairFloor.no_cut st ha empty least,
    PP77ZeroBudget.no_kill st ha empty least, Bool.false_or]
end PP77Pruned


namespace OMA.ElevenParentRapid.GuidedFull
open Finset ElevenCensusReplay ElevenReplayCap ElevenReplaySound

private theorem choice_bounds {present s lo hi p} (h : p∈choices present s lo hi) :
    lo ≤ p ∧ p ≤ hi := by
  have raw := (List.mem_filter.mp ((List.mem_insertionSort _).mp h)).1
  have limits : lo-1<p ∧ p≤hi := of_decide_eq_true (List.mem_filter.mp raw).2
  omega

/-  Zero requests the reference test, one keeps the candidate, and a larger
value proposes a proper divisor. Keeping an extra number merely adds a case. -/
def hintedReject (hint : Nat → Nat) (p : Nat) : Bool :=
  match hint p with
  | 0 => excludesComposite p
  | 1 => false
  | d+2 => Core243Event.divisorReject p (d+2)

theorem hintedReject_sound (hint : Nat → Nat) {p : Nat} (hp : p.Prime) :
    hintedReject hint p = false := by
  unfold hintedReject
  split
  · exact Bool.eq_false_iff.mpr (fun h => excludesComposite_sound h hp)
  · rfl
  · exact Bool.eq_false_iff.mpr (fun h => Core243Event.divisorReject_sound h hp)

/-  A certificate can replace this lookup with numeric hints. The proof of
catalogue completeness holds for every possible lookup function. -/
def hints (_p : Nat) : Nat := 0

def choicesWith (hint : Nat → Nat) (side : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  let ps := Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes
  (ps.filter (fun p => !(excluded side).contains p && validShape s.parts p &&
    !hintedReject hint p)).insertionSort (· ≤ ·)

private theorem transfer_mem (hint : Nat → Nat) {side a s S p lo hi}
    (r : Realizes side a s S) (hp : p ∈ S) (old : p ∈ choices side s lo hi) :
    p ∈ choicesWith hint side s lo hi := by
  simp only [choices, List.mem_insertionSort, List.mem_filter, Bool.and_eq_true] at old
  simp only [choicesWith, List.mem_insertionSort, List.mem_filter, Bool.and_eq_true]
  exact ⟨old.1, old.2.1, by simp [hintedReject_sound hint (r.state.future _ hp).1]⟩

private theorem transfer_catalog (hint : Nat → Nat) {side a s S lo hi}
    (r : Realizes side a s S) (lo2 : 2 ≤ lo)
    (old : Cata s.openPrimes.toFinset S ((choices side s lo hi).map (tag s)) hi) :
    Cata s.openPrimes.toFinset S ((choicesWith hint side s lo hi).map (tag s)) hi := by
  constructor
  · apply List.pairwise_map.mpr
    apply List.pairwise_insertionSort
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    simp only [choicesWith,List.mem_insertionSort,List.mem_filter] at hp
    have range := of_decide_eq_true (List.mem_filter.mp hp.1).2
    change 2 ≤ p ∧ p ≤ hi
    omega
  · intro p hp small used
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp (old.cover p hp small used)
    have same : q=p := congrArg ElevenRemainingWeight.Entry.p eq
    subst q
    exact List.mem_map.mpr ⟨p,transfer_mem hint r hp hq,eq⟩

inductive Plan where
  | node (scale : Nat) (rich : Bool) (codes : List Nat) (kids : List Plan)

def decode (C : Nat) (suff : List Nat) (x : Nat) : Nat :=
  if x==0 then C+1 else
  let v:=x-1
  let p:=suff[v/6]?.getD 0
  let t:=[1,2,4,8,16,23][v%6]?.getD 1
  shifted p t
def getPrices (s : Node) (xs : List Nat) (C : Nat) (codes : List Nat) : Prices :=
  if codes.isEmpty then prices s xs C else s.openPrimes.zip (codes.map (decode C xs))

def valid (s : Node) (xs : List Nat) (C : Nat) (P : Prices) (rich : Bool) : Bool :=
  P.map Prod.fst==s.openPrimes && P.all (fun (_,L)=>2 ≤ L && L ≤ C+1) &&
  xs.all (fun p=>(spent s p).isEmpty ||
    P.any (fun (r,L)=>(p+1)%r==0 && (L ≤ p || (rich && L ≤ PP77DeepHeight.fast s p))))

def failure (s : Node) (scan : Nat) (rich : Bool) (codes : List Nat) (x : Nat) (xs : List Nat) : Bool :=
  if s.parts=[] then PP77Pruned.kills true s x else
  let ps:=x::xs
  let P:=getPrices s ps scan codes
  let v:=upper s ps x scan P
  2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold) &&
    valid s ps scan P rich

def leafCut (side : Bool) (s : Node) (count : Nat) : Bool :=
  if s.parts=[] then PP77PairFloor.enough side s (floor s) ||
    (count == 0 && PP77ZeroBudget.kills side s (floor s)) else false

def run (side : Bool) : Nat→Node→Plan→Bool
  | 0,_,_=>false
  | k+1,s,.node scale rich codes kids=>
    let N:=2^s.twos
    let hi:=ceiling s
    let scan:=max hi (scale*hi)
    if 2*s.denominator ≤ N then true else
    if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ scan+1 then false else
    if leafCut side s kids.length then true else
    let ps:=choicesWith hints side s (floor s) scan
    let n:=kids.length
    let suff:=ps.drop n
    (match suff with | []=>true | q::qs=>hi < q || failure s scan rich codes q qs) &&
      n ≤ ps.length && (kids.zip ps).all (fun (t,p)=>run side k (after s p) t)
end OMA.ElevenParentRapid.GuidedFull
namespace OMA.ElevenParentRapid.GuidedFull
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenReplayCap

private theorem checked {s ps C P rich} (pos : ∀p∈ps,2  ≤  p) (h : valid s ps C P rich=true) :
    coverage s ps C P=true := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true] at h
  simp only [coverage,Bool.and_eq_true,List.all_eq_true]
  refine ⟨h.1,?_⟩
  intro p hp
  rcases Bool.or_eq_true_iff.mp (h.2 _ hp) with e|a
  · exact Bool.or_eq_true_iff.mpr (.inl e)
  · apply Bool.or_eq_true_iff.mpr ∘ Or.inr
    obtain ⟨x,hx,hc⟩:=List.any_eq_true.mp a
    obtain ⟨d,room⟩:=Bool.and_eq_true_iff.mp hc
    apply List.any_eq_true.mpr
    refine ⟨x,hx,Bool.and_eq_true_iff.mpr ⟨d,?_⟩⟩
    rcases Bool.or_eq_true_iff.mp room with small|eff
    · exact decide_eq_true ((of_decide_eq_true small).trans (PP77DeepHeight.fast_ge s (pos _ hp)))
    · exact (Bool.and_eq_true_iff.mp eff).2

private theorem no_failure {side : Bool} {a s S x xs scan rich codes} (r : Realizes side a s S)
    (ha : 262   ≤   a) (cat : Cata s.openPrimes.toFinset S ((x::xs).map (tag s)) scan)
    (within : ∃p∈S,p   ≤   scan) : failure s scan rich codes x xs=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  unfold failure at yes
  split at yes
  · rename_i empty
    have inc : (excluded true).toFinset⊆(excluded side).toFinset := by
      cases side <;> decide
    have rt : Realizes true a s S := {r with fixed:=r.fixed.mono_left inc}
    have lo := ElevenRemainingWeight.first_lower r.state cat within
    exact Bool.false_ne_true ((PP77Pruned.no_kill rt ha empty lo).symm.trans yes)
  have yesParts:=Bool.and_eq_true_iff.mp yes
  let P:=getPrices s (x::xs) scan codes
  let v:=upper s (x::xs) x scan P
  let W:=(∏p∈S,ElevenForest.AW p)
  have h:=coverage_bound r cat within P (checked (fun p hp=>(cat.bounds _ (List.mem_map_of_mem (f:=tag s) hp)).1) yesParts.2)
  change W    ≤    (v.numerator:ℚ)/v.denominator at h
  have hQ : (v.denominator:ℚ)*W    ≤    v.numerator := by
    by_cases zero : v.denominator=0
    · simp [zero]
    · exact (mul_comm _ _).trans_le ((le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero zero)).mp h)
  have low := (div_le_iff₀ (by positivity : 0 < (threshold:ℚ)+1)).mp (weight_bounds r ha).1
  let N : ℚ := ((2^s.twos:ℕ):ℚ)
  change 2*(s.denominator:ℚ)*threshold    ≤    N*W*((threshold:ℚ)+1) at low
  have rat : (s.denominator:ℚ)*v.denominator*(2*threshold)    ≤    N*v.numerator*((threshold:ℚ)+1) := calc
    _ = (v.denominator:ℚ)*(2*s.denominator*threshold) := by ring
    _    ≤    (v.denominator:ℚ)*(N*W*((threshold:ℚ)+1)) :=
      mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _)
    _ = (N*((threshold:ℚ)+1))*((v.denominator:ℚ)*W) := by ring
    _    ≤    (N*((threshold:ℚ)+1))*v.numerator :=
      mul_le_mul_of_nonneg_left hQ (by dsimp [N]; positivity)
    _ = _ := by ring
  have natural : s.denominator*v.denominator*(2*threshold)   ≤   2^s.twos*v.numerator*(threshold+1) := by
    dsimp only [N] at rat
    exact_mod_cast rat
  exact (not_lt_of_ge natural) (of_decide_eq_true yesParts.1)

private theorem take_covers {side : Bool} {a s S hi C p rich codes} (r : Realizes side a s S)
    (ha : 262  ≤  a) (hp : p∈S) (least : ∀q∈S,p ≤ q) (hhi : p ≤ hi) (wide : hi ≤ C)
    (n : Nat) (xs : List Nat) (mem : p∈xs)
    (cat : Cata s.openPrimes.toFinset S (xs.map (tag s)) C)
    (ok : (match xs.drop n with | []=>true | x::rest=>hi < x || failure s C rich codes x rest)=true) :
    p∈xs.take n := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at mem
    | cons x xs =>
      have ord := (List.pairwise_cons.mp cat.order).1
      have xp : x ≤ p := by
        rcases List.mem_cons.mp mem with eq|tl
        · exact eq.ge
        · exact ord _ (List.mem_map_of_mem tl)
      have no := no_failure (rich:=rich) (codes:=codes) r ha cat ⟨p,hp,hhi.trans wide⟩
      simp only [List.drop_zero,no,Bool.or_false,decide_eq_true_eq] at ok
      omega
  | succ n ih =>
    cases xs with
    | nil => simp at mem
    | cons x xs =>
      by_cases eq : p=x
      · exact List.mem_cons.mpr (.inl eq)
      have tail := (List.mem_cons.mp mem).resolve_left eq
      have ord:=List.pairwise_cons.mp cat.order
      have subcat : Cata s.openPrimes.toFinset S (xs.map (tag s)) C := by
        refine ⟨ord.2,fun e he=>cat.bounds e (List.mem_cons_of_mem _ he),?_⟩
        intro q hq upper old
        apply (List.mem_cons.mp (cat.cover q hq upper old)).resolve_left
        intro eqtag
        have qx : q=x := congrArg ElevenRemainingWeight.Entry.p eqtag
        have xp : x ≤ p := ord.1 _ (List.mem_map_of_mem tail)
        have := least q hq
        omega
      exact List.mem_cons_of_mem _ (ih xs tail subcat ok)

private theorem zip_cover {α : Type} (xs : List α) (ps : List Nat) {p} (h : p∈ps.take xs.length) :
    ∃x∈xs.zip ps,x.2=p := by
  induction xs generalizing ps with
  | nil => simp at h
  | cons x xs ih =>
    cases ps with
    | nil => simp at h
    | cons q qs =>
      rcases List.mem_cons.mp h with eq|h
      · exact ⟨(x,q),List.mem_cons_self,eq.symm⟩
      · obtain ⟨z,hz,e⟩:=ih qs h
        exact ⟨z,List.mem_cons_of_mem _ hz,e⟩

theorem run_sound {side : Bool} {a} (ha : 262 ≤ a) (fuel : Nat) (s : Node) (t : Plan) (S : Finset Nat)
    (real : Realizes side a s S) : run side fuel s t≠true := by
  induction fuel generalizing s S t with
  | zero => rintro e; cases e
  | succ k ih =>
    obtain ⟨scale,rich,codes,kids⟩:=t
    intro h
    have below:=below_two real ha
    simp only [run,not_le_of_gt below,if_false] at h
    let hi:=ceiling s
    let C:=max hi (scale*hi)
    have wide : hi ≤ C := le_max_left _ _
    let ps:=choicesWith hints side s (floor s) C
    change (if decide (threshold*(2*s.denominator-2^s.twos)  ≤  2^s.twos) || decide (2^128  ≤  C+1)
      then false else if leafCut side s kids.length then true else
        (((match ps.drop kids.length with | []=>true | q::qs=>hi < q || failure s C rich codes q qs) &&
        kids.length ≤ ps.length) && (kids.zip ps).all (fun (t,p)=>run side k (after s p) t)))=true at h
    split at h
    · cases h
    rename_i good
    simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at good
    have gap:=Nat.lt_of_not_ge good.1
    have limit:=Nat.lt_of_not_ge good.2
    obtain ⟨p,hchoice,hp,least,short⟩:=next_live real ha below gap (show hi+1 < 2^128 by omega)
    obtain ⟨low,top⟩:=choice_bounds hchoice
    have noLeaf : leafCut side s kids.length=false := by
      unfold leafCut
      split
      · rename_i empty
        have lower (q) (hq : q∈S) := low.trans (least q hq)
        simp [PP77PairFloor.no_cut real ha empty lower, PP77ZeroBudget.no_kill real ha empty lower]
      · rfl
    simp only [noLeaf,Bool.false_eq_true,if_false] at h
    have raw:=mem_candidates real.state hp least s.openPrimes real.nodup rfl low (top.trans wide) limit.le
    have mem:=choice_mem real hp raw short
    have cat:=choices_catalog (present:=side) real.state real.nodup (real.first_two.trans (le_max_left _ _))
      (fun q hq=>low.trans (least q hq)) limit (fun q hq rw lim=>choice_mem real hq rw lim)
    obtain ⟨pair,next⟩:=Bool.and_eq_true_iff.mp h
    have cover:=(Bool.and_eq_true_iff.mp pair).1
    have member := take_covers real ha hp least top wide kids.length ps (transfer_mem hints real hp mem)
      (transfer_catalog hints real (real.first_two.trans (le_max_left _ _)) cat) cover
    obtain ⟨⟨t,q⟩,mq,e⟩:=zip_cover kids ps member
    change q=p at e
    subst q
    exact ih _ t (S.erase p) (after_realizes real hp least short) (List.all_eq_true.mp next _ mq)

end OMA.ElevenParentRapid.GuidedFull

namespace OMA.ElevenGuidedFullChunks
open ElevenCensusReplay ElevenParentRapid ElevenParentRapid.GuidedFull

abbrev Point := Nat × Node

inductive Tree where
  | ref (index : Nat)
  | step (scale : Nat) (rich : Bool) (codes : List Nat) (kids : List Tree)

def decodeCodes : Nat → Nat → List Nat × Nat
  | 0,b => ([],b)
  | k+1,b =>
    let digit := b%16
    let (x,t) := if b%2==0 then (0,b/2) else if digit==15 then ((b/16)%256,b/4096)
      else (([1,7,6,13,12,18,19][digit/2]?).getD 0,b/16)
    let (xs,tail) := decodeCodes k t
    (x::xs,tail)

def decodeNodes : Nat → Nat → List Tree → List Tree
  | 0,_,stack => stack
  | k+1,b,stack =>
    let n:=b%32
    if n==31 then decodeNodes k (b/8192) (.ref ((b/32)%256)::stack) else
    let mode:=(b/32)%16
    let scale:=([0,1,2,4,8,16,32,64][mode%8]?).getD 0
    let (codes,t):=decodeCodes ((b/512)%16) (b/8192)
    decodeNodes k t (.step scale (8 ≤ mode) codes (stack.take n)::stack.drop n)

def unpack (n b : Nat) : Tree := (decodeNodes n b []).headD (.ref 0)

def same (p q : Point) : Bool :=
  p.1==q.1 && p.2.first==q.2.first && p.2.twos==q.2.twos &&
  p.2.denominator==q.2.denominator && p.2.parts==q.2.parts && p.2.openPrimes==q.2.openPrimes

private theorem same_sound {p q : Point} (eq : same p q=true) : p=q := by
  rcases p with ⟨k,⟨O,ps,D,z,f⟩⟩
  rcases q with ⟨k',⟨O',ps',D',z',f'⟩⟩
  simp only [same,Bool.and_eq_true,beq_iff_eq] at eq
  obtain ⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := eq
  rfl

def refMatch (refs : List Point) (i : Nat) (p : Point) : Bool :=
  match refs[i]? with | some q=>same p q | none=>false

def fill (witness : Nat → Plan) : Nat → Tree → Plan
  | 0,.ref i => witness i
  | 0,.step _ _ _ _ => .node 0 false [] []
  | _+1,.ref i => witness i
  | k+1,.step scale rich codes kids => .node scale rich codes (kids.map (fill witness k))

abbrev Pool := Bool → Node → Nat → Nat → List Nat

def checkWith (pool : Pool) (side : Bool) (refs : List Point) : Nat → Node → Tree → Bool
  | 0,s,.ref i => refMatch refs i (0,s)
  | 0,_,.step _ _ _ _ => false
  | k+1,s,.ref i => refMatch refs i (k+1,s)
  | k+1,s,.step scale rich codes kids =>
    let N:=2^s.twos
    let hi:=ceiling s
    let scan:=max hi (scale*hi)
    if 2*s.denominator ≤ N then true else
    if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ scan+1 then false else
    if leafCut side s kids.length then true else
    let ps:=pool side s (floor s) scan
    let n:=kids.length
    let suff:=ps.drop n
    (match suff with | []=>true | q::qs=>hi < q || failure s scan rich codes q qs) &&
      n ≤ ps.length && (kids.zip ps).all (fun (t,p)=>checkWith pool side refs k (after s p) t)

abbrev check := checkWith (choicesWith hints)

/-  A table or specialized enumerator can prove the same subtree claim by
agreeing with the reference catalogue on every input. -/
theorem useExact {pool : Pool}
    (same : ∀ side s lo hi, pool side s lo hi = choicesWith hints side s lo hi)
    {side refs k s t} (ok : checkWith pool side refs k s t = true) :
    check side refs k s t = true := by
  have eq : pool = choicesWith hints := funext fun side => funext fun s =>
    funext fun lo => funext fun hi => same side s lo hi
  subst pool
  exact ok

private theorem all_zip {α β γ : Type} (f : α→β) (a : α→γ→Bool) (b : β→γ→Bool)
    (step : ∀x y,a x y=true → b (f x) y=true) (xs : List α) (ys : List γ)
    (yes : (xs.zip ys).all (fun (x,y)=>a x y)=true) :
    ((xs.map f).zip ys).all (fun (x,y)=>b x y)=true := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at yes
      simpa only [List.map_cons,List.zip_cons_cons,List.all_cons,Bool.and_eq_true]
        using And.intro (step x y yes.1) (ih ys yes.2)

theorem sound {side : Bool} (refs : List Point) (witness : Nat→Plan)
    (known : ∀i q,refs[i]?=some q → ElevenParentRapid.GuidedFull.run side q.1 q.2 (witness i)=true) :
    ∀k s t,check side refs k s t=true → ElevenParentRapid.GuidedFull.run side k s (fill witness k t)=true := by
  have hit (i k s) (h : refMatch refs i (k,s)=true) :
      ElevenParentRapid.GuidedFull.run side k s (witness i)=true := by
    unfold refMatch at h
    cases e : refs[i]? with
    | none => simp [e] at h
    | some q =>
      rw [e] at h
      have eq := same_sound h
      subst q
      exact known i (k,s) e
  intro k
  induction k with
  | zero =>
    intro s t h
    cases t with
    | ref i => exact hit i 0 s h
    | step => simp [check,checkWith] at h
  | succ k ih =>
    intro s t h
    cases t with
    | ref i => exact hit i (k+1) s h
    | step scale rich codes kids =>
      simp only [check,checkWith] at h
      simp only [fill,ElevenParentRapid.GuidedFull.run,List.length_map]
      split
      · rfl
      · rename_i alive
        simp only [alive,if_false] at h
        split
        · rename_i bad
          simp only [bad,if_true,Bool.false_eq_true] at h
        · rename_i good
          simp only [good,Bool.false_eq_true,if_false] at h
          split
          · rfl
          · rename_i later
            simp only [later,Bool.false_eq_true,if_false,Bool.and_eq_true] at h
            apply Bool.and_eq_true_iff.mpr
            refine ⟨Bool.and_eq_true_iff.mpr h.1,?_⟩
            apply all_zip (fill witness k) (fun t p=>check side refs k (after s p) t)
              (fun t p=>ElevenParentRapid.GuidedFull.run side k (after s p) t) (fun t p=>ih (after s p) t)
            exact h.2

abbrev Closed (side : Bool) (p : Point) := ∃t,ElevenParentRapid.GuidedFull.run side p.1 p.2 t=true

theorem join {side : Bool} (p : Point) (refs : List {q : Point // Closed side q}) (tree : Tree)
    (yes : check side (refs.map Subtype.val) p.1 p.2 tree=true) : Closed side p := by
  classical
  let witness : Nat → Plan := fun (i : Nat) => match refs[i]? with
    | some q=>Classical.choose q.property
    | none=>Plan.node 0 false [] []
  refine ⟨fill witness p.1 tree,sound _ witness ?_ p.1 p.2 tree yes⟩
  intro i q h
  cases e : refs[i]? with
  | none => simp [List.getElem?_map,e] at h
  | some r =>
    have eq : r.val=q := by simpa [List.getElem?_map,e] using h
    subst q
    simpa only [witness,e] using Classical.choose_spec r.property

end OMA.ElevenGuidedFullChunks


namespace OMA.ElevenGuidedFullChunks
open Finset ElevenCensusReplay ElevenReplaySound
theorem close {side : Bool} {fuel : Nat} {s : Node} (done : Closed side (fuel,s)) :
    ∀ (a : Nat) (S : Finset Nat), 262 ≤ a → ¬Realizes side a s S := by
  obtain ⟨plan,hplan⟩ := done
  intro a S ha real
  exact ElevenParentRapid.GuidedFull.run_sound ha fuel s plan S real hplan

abbrev Box := Point × Tree
abbrev Ticket (side : Bool) := {x : Box // Closed side x.1}
abbrev good (side : Bool) (x : Box) (rs : List Box) := check side (rs.map Prod.fst) x.1.1 x.1.2 x.2=true
def give {side : Bool} (x : Box) (rs : List (Ticket side)) (ok : good side x (rs.map Subtype.val)) : Ticket side := by
  refine ⟨x,join x.1 (rs.map (fun r=>⟨r.val.1,r.property⟩)) x.2 ?_⟩
  simpa only [good,List.map_map,Function.comp_def] using ok
end OMA.ElevenGuidedFullChunks

/-  Extract a short, exhaustive list of possible minima after a verified tail cut. -/
namespace OMA.ElevenGuidedFullChunks
open ElevenCensusReplay ElevenParentRapid.GuidedFull
theorem samePool (side : Bool) (s : Node) (lo hi : Nat) :
    tableChoices side s lo hi = choicesWith hints side s lo hi := by
  rw [tableChoices_correct]
  rfl

abbrev rowGood (side : Bool) (x : Box) (rs : List Box) :=
  checkWith tableChoices side (rs.map Prod.fst) x.1.1 x.1.2 x.2 = true

def giveRows {side : Bool} (x : Box) (rs : List (Ticket side))
    (ok : rowGood side x (rs.map Subtype.val)) : Ticket side :=
  give x rs (useExact samePool ok)
end OMA.ElevenGuidedFullChunks

/- Short prefix codes store subtree shapes. The verified enumerator checks the reconstructed trees. -/
namespace PP77Packing
open OMA.ElevenGuidedFullChunks

private def readCount (b : ℕ) : ℕ × ℕ :=
  if b%2=0 then (0,b/2) else
  if b%4=1 then (1,b/4) else
  if b%8=3 then (2,b/8) else
  ((b/8)%32,b/256)

private def readScale (b : ℕ) : ℕ × ℕ := (2^(b%8),b/8)

private def decode : ℕ → ℕ → List Tree → List Tree
  | 0, _, stack => stack
  | fuel+1, b, stack =>
      let (n,tail) := readCount b
      if n=31 then decode fuel (tail/256) (.ref (tail%256)::stack) else
      let (scale,rest) := readScale tail
      decode fuel rest (.step scale true [] (stack.take n)::stack.drop n)

def unpack (fuel bits : ℕ) : Tree := (decode fuel bits []).headD (.ref 0)
end PP77Packing

namespace PP77Single383
open Finset OMA.ElevenCensusReplay OMA.ElevenPartitionBridge OMA.ElevenReplaySound
open OMA.ElevenGuidedFullChunks

def residual : Node := ⟨[47,61,73,127,383],[3],70639877181609,47,384⟩

private theorem single_cost {U : Finset Nat} (total : ∑r∈U,cost r=3)
    (unique : (U.filter (fun r=>3∣r+1)).card≤1) (j : Nat) (pos : 0<j) :
    ([3]:List Nat).count j=count U j := by
  have witness : ∃q∈U,0<cost q := by
    by_contra! none
    have zero := Finset.sum_eq_zero (s:=U) (f:=cost) (fun r hr=>Nat.eq_zero_of_le_zero (none r hr))
    omega
  obtain ⟨q,hq,qpos⟩:=witness
  have dvd {r : Nat} (v : 0<cost r) : 3∣r+1 := by
    by_contra no
    exact v.ne' (Nat.factorization_eq_zero_of_not_dvd no)
  have uniq {r : Nat} (hr : r∈U) (h : 0<cost r) : r=q :=
    Finset.card_le_one.mp unique r (Finset.mem_filter.mpr ⟨hr,dvd h⟩) q (Finset.mem_filter.mpr ⟨hq,dvd qpos⟩)
  have single : (∑r∈U,cost r)=cost q := by
    apply Finset.sum_eq_single q
    · intro r hr hn
      by_contra! nonzero
      exact hn (uniq hr (by omega))
    · exact fun n=>False.elim (n hq)
  have qval : cost q=3 := by omega
  by_cases eq : j=3
  · subst j
    have seteq : U.filter (fun p=>cost p=3)={q} := by
      ext r
      simp only [Finset.mem_filter,Finset.mem_singleton]
      constructor
      · rintro ⟨hr,h⟩;exact uniq hr (by omega)
      · rintro rfl;exact ⟨hq,qval⟩
    simp [count,seteq]
  · have empty : U.filter (fun p=>cost p=j)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r h
      obtain ⟨hr,hj⟩:=Finset.mem_filter.mp h
      have id:=uniq hr (by omega : 0<cost r)
      subst r;omega
    simp [count,empty,Ne.symm eq]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem uniform (closed : Closed true (81,residual)) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1.H1 := by
  refine ⟨0,?_⟩
  intro p U prime large pr bal no total unique
  have hp : Odd p := prime.odd_of_ne_two (by omega)
  have dvd : 257 ∣ (2:Nat)^(8*p)+1 := by
    have h := hp.nat_add_dvd_pow_add_pow (256:Nat) 1
    rw [one_pow] at h
    rw [pow_mul,show (2:Nat)^8=256 by decide]
    exact h
  have restored : (2^(8*p)+1)*2^47*(∏ r∈U,(r+1)) =
      2^(8*p+1)*70639877181609*(∏r∈U,r) := by
    calc
      _ = ((2^(8*p)+1)/257*257)*2^47*(∏r∈U,(r+1)) := by rw [Nat.div_mul_cancel dvd]
      _ = 257*(((2^(8*p)+1)/257)*2^47*(∏r∈U,(r+1))) := by ring
      _ = _ := by rw [bal];ring
  let O := ([47,61,73,127,383] : List Nat).toFinset
  have disj : Disjoint O U := by
    apply Finset.disjoint_left.mpr
    intro r slot mem
    have h : ∀q∈O,q≤383 := by decide
    exact (h r slot).not_gt (pr r mem).1
  have den : denominator 3 O=70639877181609 := by decide
  have state : State (8*p) 47 3 O U :=
    ⟨by decide,fun r h=>⟨(pr r h).2.1,by have := (pr r h).1;omega⟩,
     disj,no,total,by simpa only [den] using restored⟩
  have st : Realizes true (8*p) residual U := by
    refine ⟨state,den.symm,by decide,by decide,single_cost total unique,by decide,
      fun r h=>(pr r h).1,?_,by decide⟩
    apply Finset.disjoint_left.mpr
    intro r old mem
    have h : ∀q∈(excluded true).toFinset,q≤383 ∨ q=661 := by decide
    rcases h r old with low | eq
    · exact low.not_gt (pr r mem).1
    · exact (pr r mem).2.2 (by simp [eq])
  exact (close closed (8*p) U (by omega) st).elim
end PP77Single383

namespace PP77Single383
open OMA.ElevenGuidedFullChunks OMA.ElevenCensusReplay
private abbrev G := rowGood true
private abbrev T := Ticket true

private def b0 : Box := ((74,⟨[73, 383, 431, 751, 8191, 15493, 131071, 1048573],[],40564833245859752556605301779687,106,1048574⟩),PP77Packing.unpack 53 0x3e18430003e07c000201080618610008421003e184303e100840030840201008061000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t0 : T := giveRows b0 [] (show G b0 [] from by decide +kernel)

private def b1 : Box := ((74,⟨[73, 383, 431, 751, 15493, 131071, 524287, 1048447],[],2596149327437477799480145191594701,112,1048448⟩),PP77Packing.unpack 44 0xf81f03e10008042010c000f8430004e0108402018006100c2108042100)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t1 : T := giveRows b1 [] (show G b1 [] from by decide +kernel)

private def b2 : Box := ((75,⟨[73, 383, 431, 751, 8191, 15493, 131071, 524287],[],20282435965805024627417379480653,105,524288⟩),PP77Packing.unpack 60 0xbc03fc07fc2103e0010840308421800601086010860100c0210c207c30c30800043000804210804210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t2 : T := giveRows b2 [t1,t0] (show G b2 [b1,b0] from by decide +kernel)

private def b3 : Box := ((72,⟨[73, 127, 431, 98047, 499711, 524287, 6152191, 33548287],[],5444518062695736802240865964287943867751,133,33548288⟩),PP77Packing.unpack 29 0x1f00c138400020100c30c3080421000804300)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t3 : T := giveRows b3 [] (show G b3 [] from by decide +kernel)

private def b4 : Box := ((74,⟨[61, 127, 383, 431, 751, 16381, 149503, 67108351],[],40564819293335864967241575123881,106,67108352⟩),PP77Packing.unpack 37 0x47005e07c00020180000401780040201080601008420010)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t4 : T := giveRows b4 [] (show G b4 [] from by decide +kernel)

private def b5 : Box := ((72,⟨[61, 73, 383, 131071, 218947, 524287, 6152191, 33548287],[],1361129520525348778145754555541798883089,131,33548288⟩),PP77Packing.unpack 38 0xc30c020018609c0200007c3080403000c218006001840210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t5 : T := giveRows b5 [] (show G b5 [] from by decide +kernel)

private def b6 : Box := ((72,⟨[61, 73, 16381, 131071, 218947, 524287, 6152191, 25100287],[],43556144219838483764391438076113526796723,136,25100288⟩),PP77Packing.unpack 36 0x13842010c3080042018610804210084201081f00840210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t6 : T := giveRows b6 [] (show G b6 [] from by decide +kernel)

private def b7 : Box := ((72,⟨[73, 383, 16381, 131071, 218947, 524287, 6152191, 31981567],[],348449156745673352629884564160398926962129,139,31981568⟩),PP77Packing.unpack 25 0x138600180421004e1084030084200010)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t7 : T := giveRows b7 [] (show G b7 [] from by decide +kernel)

private def b8 : Box := ((72,⟨[61, 73, 751, 16381, 131071, 524287, 7006303, 25100287],[],170141191730106937233958810871403070847,128,25100288⟩),PP77Packing.unpack 44 0xbc218601080042100c207c30c201008042018430008006100084210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t8 : T := giveRows b8 [] (show G b8 [] from by decide +kernel)

private def b9 : Box := ((72,⟨[73, 383, 751, 16381, 131071, 218947, 7995391, 16777183],[],340282382742894287913463754652178424833,129,16777184⟩),PP77Packing.unpack 48 0xbc303e01008420103e0100861003e01000c21084210003e1842010084200100)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t9 : T := giveRows b9 [] (show G b9 [] from by decide +kernel)

private def b10 : Box := ((73,⟨[61, 73, 383, 16381, 131071, 218947, 524287, 6152191],[],664614043504687387907633119220966707,120,6152192⟩),PP77Packing.unpack 61 0x23827084210806100840021000ff0c020184210806184021008421001ff02ff081f0842100c21080004210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t10 : T := giveRows b10 [t6,t7,t5] (show G b10 [b6,b7,b5] from by decide +kernel)

private def b11 : Box := ((73,⟨[73, 383, 751, 16381, 131071, 218947, 524287, 7995391],[],10633825094542022789361370829377415137,124,7995392⟩),PP77Packing.unpack 42 0x3e09c02007c21842108400002001fe1860103e18006100804201084210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t11 : T := giveRows b11 [t9] (show G b11 [b9] from by decide +kernel)

private def b12 : Box := ((73,⟨[61, 73, 383, 751, 16381, 131071, 524287, 7006303],[],2596148658883101892843146556999423,112,7006304⟩),PP77Packing.unpack 32 0x1b82f08400f8000040003fc021084201860010804210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t12 : T := giveRows b12 [t8] (show G b12 [b8] from by decide +kernel)

private def b13 : Box := ((75,⟨[61, 73, 383, 751, 16381, 131071, 218947],[],154742835831557469400203421,88,218948⟩),PP77Packing.unpack 67 0xf84210c20108421006e07c21080607c2100804002001fe03fe07c13860108060010840200108017f8061008607c020100)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t13 : T := giveRows b13 [t10,t12,t11] (show G b13 [b10,b12,b11] from by decide +kernel)

private def b14 : Box := ((73,⟨[61, 383, 751, 16381, 149503, 218947, 1048573],[],2535301753440663071573497251553,102,1048574⟩),PP77Packing.unpack 45 0x4e1005e1008421008402108042108400f827000080042100c207c000210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t14 : T := giveRows b14 [] (show G b14 [] from by decide +kernel)

private def b15 : Box := ((76,⟨[61, 73, 127, 431, 751, 16381, 98047],[],75558176242515166573489,77,98048⟩),PP77Packing.unpack 70 0x7c30082f004e07c200000001fe181f0c0000308420108040f840f8000618402100840210081f080270c02001008402010)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t15 : T := giveRows b15 [t3] (show G b15 [b3] from by decide +kernel)

private def b16 : Box := ((76,⟨[61, 127, 383, 431, 751, 16381, 149503],[],604467531817848794515031,80,149504⟩),PP77Packing.unpack 56 0x30c0030843080421004e01fe1861840210806010804210084210c020180421860100c0210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t16 : T := giveRows b16 [t14] (show G b16 [b14] from by decide +kernel)

private def b17 : Box := ((76,⟨[61, 73, 127, 383, 431, 751, 16381, 131071],[],38685885647722787718301391,86,131072⟩),PP77Packing.unpack 53 0x6e11c300806180042001fe100c2001080610c021084021804020003fe18421008600010)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t17 : T := giveRows b17 [t4,t13] (show G b17 [b4,b13] from by decide +kernel)

private def b18 : Box := ((74,⟨[383, 431, 8191, 18541, 91621, 131071, 524287],[],40564859586006154942425313507247,106,524288⟩),PP77Packing.unpack 53 0x270c21842001003e07c030c02010840210806001804021806010c2010804210c0210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t18 : T := giveRows b18 [] (show G b18 [] from by decide +kernel)

private def b19 : Box := ((70,⟨[61, 431, 751, 18541, 98047, 524287, 2096893, 33554167],[],340282370947107656154690227758942204003,129,33554168⟩),PP77Packing.unpack 68 0x303e010804210082f0c20180027000c201084021800270801f08060001827000008402100c300804201084210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t19 : T := giveRows b19 [] (show G b19 [] from by decide +kernel)

private def b20 : Box := ((72,⟨[61, 431, 751, 18541, 98047, 131071, 524287, 2096893],[],1329228368041690547700123291470544139,121,2096894⟩),PP77Packing.unpack 53 0x2703e01081f0c20010000ff0c02018421003e1084030086010084210c0f800402100c0210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t20 : T := giveRows b20 [t19] (show G b20 [b19] from by decide +kernel)

private def b21 : Box := ((73,⟨[61, 431, 751, 18541, 98047, 131071, 524287, 1048447],[],664614500972727902503633311080926681,120,1048448⟩),PP77Packing.unpack 43 0x7c03fc13843000008421086184002100c0210c30084210084210c0210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t21 : T := giveRows b21 [t20] (show G b21 [b20] from by decide +kernel)

private def b22 : Box := ((74,⟨[431, 751, 8191, 18541, 98047, 131071, 499711],[],81129769596288507395804112288589,107,499712⟩),PP77Packing.unpack 52 0x61840f842007c210806010806108420108403080618000601081f00842108040210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t22 : T := giveRows b22 [] (show G b22 [] from by decide +kernel)

private def b23 : Box := ((76,⟨[61, 431, 751, 8191, 18541, 98047],[],75558713568979418251609,77,98048⟩),PP77Packing.unpack 53 0x61807f81f01ff0c1380004210c218402010843000c021084210840210c201084021084210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t23 : T := giveRows b23 [t22,t21] (show G b23 [b22,b21] from by decide +kernel)

private def b24 : Box := ((73,⟨[61, 751, 8191, 74167, 98047, 131071, 220663],[],20282476187310649189890727172189,105,220664⟩),PP77Packing.unpack 38 0x18420181f03e0100008420103e0103e10804020108421860010)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t24 : T := giveRows b24 [] (show G b24 [] from by decide +kernel)

private def b25 : Box := ((75,⟨[61, 751, 8191, 27583, 74167, 98047],[],19343111847188366427268619,85,98048⟩),PP77Packing.unpack 43 0x30c03fc30c02108600103e018610840210804300c207c0021008004210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t25 : T := giveRows b25 [t24] (show G b25 [b24] from by decide +kernel)

private def b26 : Box := ((76,⟨[73, 127, 383, 8191, 27583, 91621],[],18889998842888055273613,75,91622⟩),PP77Packing.unpack 47 0x30c0f84308042100c300861000842100842108042180042108430842010)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t26 : T := giveRows b26 [] (show G b26 [] from by decide +kernel)

private def b27 : Box := ((76,⟨[61, 383, 751, 8191, 27583, 74167],[],75559801294003328420491,77,74168⟩),PP77Packing.unpack 40 0x607c300c30800420186108430c002010806100c020108421000ff)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t27 : T := giveRows b27 [t25] (show G b27 [b25] from by decide +kernel)

private def b28 : Box := ((77,⟨[61, 73, 127, 383, 431, 751, 16381],[],295152136229393135921,69,16382⟩),PP77Packing.unpack 71 0xdc0f840f8000421003e1004e184003000c2180043008420108421008061086001827008060100c300806010000ff01ff02ff0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t28 : T := giveRows b28 [t15,t17,t16] (show G b28 [b15,b17,b16] from by decide +kernel)

private def b29 : Box := ((77,⟨[73, 383, 431, 751, 8191, 15493],[],295151103575148045389,69,15494⟩),PP77Packing.unpack 65 0x9c2007c0f86010842001000ff0c021804201801f05e0018006010084218042007c0201000c2103e0010804210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t29 : T := giveRows b29 [t2] (show G b29 [b2] from by decide +kernel)

private def b30 : Box := ((77,⟨[61, 73, 127, 383, 751, 8191, 27583],[],9445102509157777148683,74,27584⟩),PP77Packing.unpack 60 0x9c1384021804201840f8004020184030840003fc07fc21861860100c20108042108421840210842100)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t30 : T := giveRows b30 [t27,t26] (show G b30 [b27,b26] from by decide +kernel)

private def b31 : Box := ((75,⟨[47, 61, 127, 1531, 1723, 9343, 16381],[],37779113648983804376527,76,16382⟩),PP77Packing.unpack 53 0x178607c210084021084021084210c00030801f03e0010000842100c21084210840210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t31 : T := giveRows b31 [] (show G b31 [] from by decide +kernel)

private def b32 : Box := ((76,⟨[47, 61, 127, 1531, 1723, 8191, 9343],[],18890709962690088617797,75,9344⟩),PP77Packing.unpack 59 0x3e07c201008007f840f82f08421840201842100c2010842010081f08600184002010842010842010)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t32 : T := giveRows b32 [t31] (show G b32 [b31] from by decide +kernel)

private def b33 : Box := ((76,⟨[73, 127, 1531, 1723, 8191, 11467],[],590346388837604041067,70,11468⟩),PP77Packing.unpack 48 0x607c3084308006108006108040210c021008610c308601008042010c0210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t33 : T := giveRows b33 [] (show G b33 [] from by decide +kernel)

private def b34 : Box := ((71,⟨[47, 127, 8191, 9343, 27583, 48991, 131071, 499423],[],10384627735881292371605014490592721,114,499424⟩),PP77Packing.unpack 64 0x181f0c300c02007c2108270008402010842108042100842184201082700801f03e0000010080421084210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t34 : T := giveRows b34 [] (show G b34 [] from by decide +kernel)

private def b35 : Box := ((74,⟨[47, 127, 431, 1531, 9343, 15607, 16381],[],2417872259746976691852953,82,16382⟩),PP77Packing.unpack 41 0x1f0c210827000c0002100c210c30080421840201800610806010)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t35 : T := giveRows b35 [] (show G b35 [] from by decide +kernel)

private def b36 : Box := ((75,⟨[47, 127, 431, 1531, 1951, 9343, 16381],[],302253397755260557814129,79,16382⟩),PP77Packing.unpack 55 0x2108618061086100c2180402184020186108043086184030008421084020010c2010)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t36 : T := giveRows b36 [] (show G b36 [] from by decide +kernel)

private def b37 : Box := ((76,⟨[47, 127, 431, 1531, 1951, 8191, 9343],[],151135924608591614007419,78,9344⟩),PP77Packing.unpack 36 0x30c03fc218270804007fc3086010842010842010c30804201002ff)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t37 : T := giveRows b37 [t35,t34,t36] (show G b37 [b35,b34,b36] from by decide +kernel)

private def b38 : Box := ((72,⟨[47, 431, 8191, 9343, 12241, 15493, 131071],[],9903542231886240528682367051,94,131072⟩),PP77Packing.unpack 50 0xf861802700c02010084200108421004e09c03084200100806001084300860010)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t38 : T := giveRows b38 [] (show G b38 [] from by decide +kernel)

private def b39 : Box := ((68,⟨[47, 127, 431, 9343, 16381, 131071, 391711, 1048573, 7995391],[],43556150493958760369720904781086430989047,136,7995392⟩),PP77Packing.unpack 63 0x3e18421860100c2010084308040209c30c30000c1384021008006181f008004021008421008421000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t39 : T := giveRows b39 [] (show G b39 [] from by decide +kernel)

private def b40 : Box := ((70,⟨[47, 61, 127, 431, 9343, 16381, 131071, 391711, 524287],[],166153707428444630529182046077438903,118,524288⟩),PP77Packing.unpack 39 0xc0f82f00c00138040001b8420184210860010086100000000ff00)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t40 : T := giveRows b40 [t39] (show G b40 [b39] from by decide +kernel)

private def b41 : Box := ((71,⟨[47, 127, 431, 9343, 12241, 16381, 131071, 499711],[],81129939461282417677899492364589,107,499712⟩),PP77Packing.unpack 62 0x81f08421861084002184201004e10081f08430008607c0303e00007c00002100861080430008042010)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t41 : T := giveRows b41 [] (show G b41 [] from by decide +kernel)

private def b42 : Box := ((72,⟨[47, 61, 127, 431, 9343, 12241, 16381, 131071],[],9903576881714085698237319239,94,131072⟩),PP77Packing.unpack 72 0x138430080618610008430c02100c2001084300801f08007f84218618430806001084210c201003e01084020108421001ff)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t42 : T := giveRows b42 [t40,t41] (show G b42 [b40,b41] from by decide +kernel)

private def b43 : Box := ((73,⟨[47, 61, 127, 431, 9343, 12241, 16381],[],75558871769606440007609,77,16382⟩),PP77Packing.unpack 60 0x1386018607c30842180042010c00210c30860010c00210c0200001fe181f00080420108430840300)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t43 : T := giveRows b43 [t42] (show G b43 [b42] from by decide +kernel)

private def b44 : Box := ((73,⟨[47, 61, 127, 8191, 9343, 12241, 27583],[],2417943838921026138577507,82,27584⟩),PP77Packing.unpack 53 0x304e18060007c2010003e09c210842100806001008402108430008421804021084210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t44 : T := giveRows b44 [] (show G b44 [] from by decide +kernel)

private def b45 : Box := ((73,⟨[73, 127, 431, 8191, 11467, 24481],[],2361309241947133484749,72,24482⟩),PP77Packing.unpack 56 0x40f84210801f0842100c210086186001081f008421008420010861860010861000084300)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t45 : T := giveRows b45 [] (show G b45 [] from by decide +kernel)

private def b46 : Box := ((72,⟨[61, 127, 12241, 13723, 16381, 27583],[],151117426949225993071331,78,27584⟩),PP77Packing.unpack 56 0xf801f08400304e018402100c21084218040210c00210860108600108421080430804210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t46 : T := giveRows b46 [] (show G b46 [] from by decide +kernel)

private def b47 : Box := ((70,⟨[47, 73, 12241, 15493, 16381, 131071, 220663],[],79228749563021606830770096223,97,220664⟩),PP77Packing.unpack 52 0x210c30c300c201084210842010c2018402108040207c209c210080420108040210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t47 : T := giveRows b47 [] (show G b47 [] from by decide +kernel)

private def b48 : Box := ((72,⟨[47, 73, 12241, 15493, 16381, 27583],[],75559342466735021054233,77,27584⟩),PP77Packing.unpack 66 0x7c0f843086010840218042010c002100c0f81f00003e07c300804020100c21080042184021084003fc21084210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t48 : T := giveRows b48 [t47] (show G b48 [b47] from by decide +kernel)

private def b49 : Box := ((67,⟨[73, 127, 16381, 24481, 27583, 31231, 524287, 770047, 4194271],[],1393796817477026019892339619759739543889829,141,4194272⟩),PP77Packing.unpack 48 0x2704e18002f08042108400020186001800421080430c02018040218004300)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t49 : T := giveRows b49 [] (show G b49 [] from by decide +kernel)

private def b50 : Box := ((73,⟨[47, 61, 73, 127, 431, 16381, 24481],[],1180685505524377758959,71,24482⟩),PP77Packing.unpack 66 0x210c218609c1784030800601080420100c0210801f0842010840300804003fc0f80421008420184021084210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t50 : T := giveRows b50 [t49] (show G b50 [b49] from by decide +kernel)

private def b51 : Box := ((74,⟨[61, 127, 431, 8191, 12241, 13723],[],1180719774158128341937,71,13724⟩),PP77Packing.unpack 62 0x3e18430004e018060007c201008402108601003e10c2007c0f800601000860001fe184021804210c02010)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t51 : T := giveRows b51 [t46] (show G b51 [b46] from by decide +kernel)

private def b52 : Box := ((75,⟨[47, 61, 127, 431, 6121, 8191, 9343],[],18892414336174399981019,75,9344⟩),PP77Packing.unpack 72 0xf84303e0181f08004210000842009c0f807f86186010801f0086010806010840218402180402108421001ff086010c20005fe10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t52 : T := giveRows b52 [t38,t43,t44] (show G b52 [b38,b43,b44] from by decide +kernel)

private def b53 : Box := ((75,⟨[47, 61, 73, 127, 431, 8191, 12241],[],295201453409352061589,69,12242⟩),PP77Packing.unpack 72 0x13807f8430840f842108402010800ff861804210c21840210c0021002ff084210c30c3008420180421008421080421084300)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t53 : T := giveRows b53 [t51,t48,t50] (show G b53 [b51,b48,b50] from by decide +kernel)

private def b54 : Box := ((78,⟨[47, 73, 127, 431, 1531, 1951],[],144167475153047699,58,1952⟩),PP77Packing.unpack 44 0x6007c03fc21086001084207c30008610843080061804021084210084210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t54 : T := giveRows b54 [t37] (show G b54 [b37] from by decide +kernel)

private def b55 : Box := ((78,⟨[47, 61, 73, 127, 1531, 1723],[],18019712826203437,55,1724⟩),PP77Packing.unpack 39 0x82f00ff01ff0c210c21800601084030c021000804210c210084300)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t55 : T := giveRows b55 [t32,t33] (show G b55 [b32,b33] from by decide +kernel)

private def b56 : Box := ((79,⟨[61, 73, 127, 383, 431, 751],[],18017955938550341,55,752⟩),PP77Packing.unpack 64 0x7c308042108421005e01fe03fe181f003e05fe18607c002108004210840210840210842007fe09fe18042100c0210c0210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t56 : T := giveRows b56 [t29,t28,t18,t23,t30] (show G b56 [b29,b28,b18,b23,b30] from by decide +kernel)

private def b57 : Box := ((75,⟨[127, 383, 6007, 8191, 9343, 15583],[3],2417861165069808413304147,82,15584⟩),PP77Packing.unpack 70 0x1372ca50284210086001860100c021082270804093d160047d32c8fa2700841f028040a00050080016005b40b0000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t57 : T := giveRows b57 [] (show G b57 [] from by decide +kernel)

private def b58 : Box := ((71,⟨[383, 6007, 8191, 15583, 18541, 110587, 131071, 524287],[],10633848253647631020586527565344280759,124,524288⟩),PP77Packing.unpack 67 0x18270843084000f8421800421080618006001840f806108402184200108402108420108061806180040210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t58 : T := giveRows b58 [] (show G b58 [] from by decide +kernel)

private def b59 : Box := ((75,⟨[383, 6007, 8191, 15583, 18541],[3],37781086569977706827607,76,18542⟩),PP77Packing.unpack 50 0x58618040210c02018610c00207c21000806184218402001fe10c21080618400210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t59 : T := giveRows b59 [t58] (show G b59 [b58] from by decide +kernel)

private def b60 : Box := ((76,⟨[73, 127, 383, 487, 6007, 16381],[3],1180726324494284475783,71,16382⟩),PP77Packing.unpack 44 0x11391f0084210842018420108430c21081f08402100084210840210000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t60 : T := giveRows b60 [] (show G b60 [] from by decide +kernel)

private def b61 : Box := ((77,⟨[73, 127, 383, 487, 6007, 8191],[3],590399201754025037613,70,8192⟩),PP77Packing.unpack 66 0x46e4dc03fc8f802402181f00081f008040210800042186001084117831f00c210004e001081f008040007fc0000bfcb000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t61 : T := giveRows b61 [t57,t59,t60] (show G b61 [b57,b59,b60] from by decide +kernel)

private def b62 : Box := ((77,⟨[73, 127, 383, 487, 6007, 6911],[],18449557930891027799,65,6912⟩),PP77Packing.unpack 41 0xc30c218040210842010c21842010c002108421086108402100)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t62 : T := giveRows b62 [] (show G b62 [] from by decide +kernel)

private def b63 : Box := ((78,⟨[73, 127, 383, 487, 6007],[3],72079013765599443,57,6008⟩),PP77Packing.unpack 71 0x2370c210c30080430084210084218601080007f84218430008421840f840201008610c00210c30003e010001ff2da0050)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t63 : T := giveRows b63 [t62,t61] (show G b63 [b62,b61] from by decide +kernel)

private def b64 : Box := ((78,⟨[73, 127, 383, 487, 751, 6911],[],2306578659247405007,62,6912⟩),PP77Packing.unpack 44 0x430c210c210804207c218402108040f8061801f008000430080004210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t64 : T := giveRows b64 [] (show G b64 [] from by decide +kernel)

private def b65 : Box := ((73,⟨[73, 127, 751, 863, 1951, 16381, 131071, 3135487],[],20282418250572890435709410093557,105,3135488⟩),PP77Packing.unpack 69 0xf843084021084210801f05e07c00021003e10c0210c00020184020100c308420010086100c002108430c20010)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t65 : T := giveRows b65 [] (show G b65 [] from by decide +kernel)

private def b66 : Box := ((74,⟨[73, 127, 751, 863, 1531, 1951, 16381, 131071],[],9903527694940880079257578441,94,131072⟩),PP77Packing.unpack 54 0x3e103e1840201008007f84207c13800600018610c21000c30806007c201000084030860010)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t66 : T := giveRows b66 [t65] (show G b66 [b65] from by decide +kernel)

private def b67 : Box := ((69,⟨[751, 863, 18541, 131071, 249727, 524287, 2096893, 3135487],[],348449211788061426248653109300163644418409,139,3135488⟩),PP77Packing.unpack 61 0x609c0f842010800610003e07c0f80000430c21800402100843084021008421084201084210804210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t67 : T := giveRows b67 [] (show G b67 [] from by decide +kernel)

private def b68 : Box := ((70,⟨[751, 863, 1531, 18541, 131071, 249727, 524287, 2096893],[],170141270956480458565667122950454120717,128,2096894⟩),PP77Packing.unpack 63 0x7c21000ff0861827080402100c30080421000c0f8607c00021080421008430c210c20108420100840210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t68 : T := giveRows b68 [t67] (show G b68 [b67] from by decide +kernel)

private def b69 : Box := ((71,⟨[751, 863, 1531, 18541, 131071, 249727, 524287, 1048447],[],85070676048090707223400525470796445743,127,1048448⟩),PP77Packing.unpack 51 0x7c0f86108042180270000080421081f0084021000ff0c0f84002184210806010084210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t69 : T := giveRows b69 [t68] (show G b69 [b68] from by decide +kernel)

private def b70 : Box := ((69,⟨[863, 1531, 1951, 18541, 131071, 524221, 6152191, 16777183],[],87112286314861481356424804327252184422653,137,16777184⟩),PP77Packing.unpack 39 0xc0f82708600108027080060001084030804201804210084210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t70 : T := giveRows b70 [] (show G b70 [] from by decide +kernel)

private def b71 : Box := ((72,⟨[751, 863, 1531, 1951, 18541, 131071, 262111, 524287],[],166153854067797309682751108872277167,118,524288⟩),PP77Packing.unpack 50 0x10c0f860007c21804218601080601080430c0201800421084218040210842100)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t71 : T := giveRows b71 [] (show G b71 [] from by decide +kernel)

private def b72 : Box := ((73,⟨[751, 863, 1531, 1951, 18541, 131071, 262111],[],316913930858093581726709052241,99,262112⟩),PP77Packing.unpack 50 0xc2181f00ff04e108430008006108060100c210842010c2100843080421080601001ff)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t72 : T := giveRows b72 [t70,t71] (show G b72 [b70,b71] from by decide +kernel)

private def b73 : Box := ((73,⟨[751, 863, 1951, 8191, 18541, 131071, 195967],[],1267654091051984500739274500797,101,195968⟩),PP77Packing.unpack 48 0x303e09c0201840021084207c20100842100084210c207c20100008430084210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t73 : T := giveRows b73 [] (show G b73 [] from by decide +kernel)

private def b74 : Box := ((75,⟨[751, 863, 1531, 1951, 8191, 18541],[],75559033830186616083151,77,18542⟩),PP77Packing.unpack 60 0x607c03fc303e184210080402108421080603fe10c30804308421008430c0030008017f8421842010c0210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t74 : T := giveRows b74 [t73,t69,t72] (show G b74 [b73,b69,b72] from by decide +kernel)

private def b75 : Box := ((76,⟨[73, 127, 751, 863, 1531, 1951, 8191],[],37781554535335748757181,76,8192⟩),PP77Packing.unpack 67 0xf8270084210800430c13840021800402182700080420100843081f000804013807f804210804207c210008421001ff)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t75 : T := giveRows b75 [t66,t74] (show G b75 [b66,b74] from by decide +kernel)

private def b76 : Box := ((76,⟨[127, 751, 863, 1531, 1951, 9343],[],590345675128970320981,70,9344⟩),PP77Packing.unpack 54 0xc0f84300860104e07c2100842100801f08402010806186010008006010084201084300)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t76 : T := giveRows b76 [] (show G b76 [] from by decide +kernel)

private def b77 : Box := ((70,⟨[61, 127, 3061, 6007, 8191, 13807, 131071, 149503, 16777183],[],1361129522185616231891941076969004451559,131,16777184⟩),PP77Packing.unpack 64 0x1f804000f804201004e1084201860007c30c210080610806010801f0084021000084210084210840210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t77 : T := giveRows b77 [] (show G b77 [] from by decide +kernel)

private def b78 : Box := ((71,⟨[73, 127, 3061, 6007, 13807, 131071, 262111, 499711],[],10384623619327509998378124073814453,114,499712⟩),PP77Packing.unpack 59 0x180430c30082708006000108400f8400f801f08607c02184002180040218600180004207c030000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t78 : T := giveRows b78 [] (show G b78 [] from by decide +kernel)

private def b79 : Box := ((72,⟨[61, 73, 127, 3061, 6007, 13807, 131071, 262111],[],1267656787180946807056609857503,101,262112⟩),PP77Packing.unpack 40 0x7c03fc2105e103e1008060007c2010804030c021008061000804210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t79 : T := giveRows b79 [t78] (show G b79 [b78] from by decide +kernel)

private def b80 : Box := ((63,⟨[73, 127, 863, 8191, 6152191, 16777183, 33554167, 1023410041, 1604452351],[],95780971357511529693988145731517386805503694670183991,177,1604452352⟩),PP77Packing.unpack 59 0xf81f0c308043081f084308400210c020108042010842007c0218040210806108004300860100)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t80 : T := giveRows b80 [] (show G b80 [] from by decide +kernel)

private def b81 : Box := ((67,⟨[73, 127, 863, 8191, 12241, 4194271, 7995391, 16777183, 49217527],[],5708990870760808611634513661161770515359836991,153,49217528⟩),PP77Packing.unpack 70 0x18601840303e07c3008042108420108402010c0308004218402010c0210c207c020108402103e10840210842100)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t81 : T := giveRows b81 [] (show G b81 [] from by decide +kernel)

private def b82 : Box := ((67,⟨[73, 127, 863, 8191, 12241, 6152191, 7995391, 16777183, 33554167],[],5708990816613357810848908193285508339444532831,153,33554168⟩),PP77Packing.unpack 57 0x3e00186100840303e07c3008400f84030008042001fe07c308400210c021840200184300860010)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t82 : T := giveRows b82 [t80] (show G b82 [b80] from by decide +kernel)

private def b83 : Box := ((68,⟨[73, 127, 863, 8191, 12241, 524287, 4194271, 6152191, 15990781],[],44601491953291333891075565277621194008660597,146,15990782⟩),PP77Packing.unpack 27 0xf81f0c21000842010c0200186108042010)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t83 : T := giveRows b83 [] (show G b83 [] from by decide +kernel)

private def b84 : Box := ((70,⟨[61, 73, 127, 863, 8191, 12241, 524287, 4194271, 6152191],[],170141221316880730675731815846573899957,128,6152192⟩),PP77Packing.unpack 72 0x304e01fe18610c20010c0308001f08402010842007c07fc300840f842108403008421080017f84210842180042108610860010)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t84 : T := giveRows b84 [t83,t82,t81] (show G b84 [b83,b82,b81] from by decide +kernel)

private def b85 : Box := ((72,⟨[61, 73, 127, 751, 863, 12241, 131071, 1048447],[],158456574918049770562414439707,98,1048448⟩),PP77Packing.unpack 67 0x2103e07c2007c3000c0218601003e07c0200103e00100c3000080610c21080042186100c00200108430084210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t85 : T := giveRows b85 [] (show G b85 [] from by decide +kernel)

private def b86 : Box := ((72,⟨[61, 73, 127, 751, 863, 8191, 12241, 131071, 524287],[],649037511968312996691386633240677,110,524288⟩),PP77Packing.unpack 66 0x609c1381f0080601000c30c21080420001008400f8061840f800402100842010860108061804201003e001fe10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t86 : T := giveRows b86 [t84] (show G b86 [b84] from by decide +kernel)

private def b87 : Box := ((73,⟨[61, 127, 751, 863, 8191, 12241, 149503],[],19342880261202643086831811,85,149504⟩),PP77Packing.unpack 69 0x1f0086108402100c30c30c021008618402009c201806108004308042100800601800430084207c2018040210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t87 : T := giveRows b87 [] (show G b87 [] from by decide +kernel)

private def b88 : Box := ((73,⟨[61, 73, 127, 751, 863, 12241, 262111],[],302233372588850599030021,79,262112⟩),PP77Packing.unpack 66 0x7c0f8060180421084210c02018060108618421084030084201086180402108600108421840210804210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t88 : T := giveRows b88 [] (show G b88 [] from by decide +kernel)

private def b89 : Box := ((73,⟨[61, 73, 127, 751, 863, 8191, 12241, 131071],[],1237943172286005559343234971,91,131072⟩),PP77Packing.unpack 55 0x9c3081f0c0030086010084210804218607c0f840000030c0021084021084003fc3008421001ff)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t89 : T := giveRows b89 [t86,t85] (show G b89 [b86,b85] from by decide +kernel)

private def b90 : Box := ((67,⟨[127, 6121, 13807, 131071, 149503, 499711, 1048447, 6152191, 16777183],[],2923003340404806729679145078608696304301497471129,162,16777184⟩),PP77Packing.unpack 65 0x3e108421003e0186010800618004207c21084210008400f842180400207c210c300c21800001f086010000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t90 : T := giveRows b90 [] (show G b90 [] from by decide +kernel)

private def b91 : Box := ((66,⟨[61, 127, 751, 13807, 149503, 783487, 1048447, 1048573, 67108351, 2147483647],[],383123885372269102857695704230107605181980024463067881,179,2147483648⟩),PP77Packing.unpack 37 0x17842007c2010c030000c20007c300c02108400210084300)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t91 : T := giveRows b91 [] (show G b91 [] from by decide +kernel)

private def b92 : Box := ((67,⟨[61, 127, 751, 13807, 149503, 783487, 1048447, 1048573, 67108351],[],178405961743870314490779311731870713137952023,148,67108352⟩),PP77Packing.unpack 65 0xfc13860007c02180400000f860100c201000c2010860007c020009c0002009c21003e010c03000080601000ff)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t92 : T := giveRows b92 [t91] (show G b92 [b91] from by decide +kernel)

private def b93 : Box := ((68,⟨[61, 127, 751, 13807, 131071, 149503, 783487, 1048447, 1048573],[],348449149223333262809883902049806383138583,139,1048574⟩),PP77Packing.unpack 58 0x4e07c138601003e018004030c0020100804003fc1382700008402104e18400210084020100843000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t93 : T := giveRows b93 [t92] (show G b93 [b92] from by decide +kernel)

private def b94 : Box := ((70,⟨[61, 127, 751, 8191, 13807, 131071, 149503, 524287, 783487],[],1361132085466781618780885679345320866781,131,783488⟩),PP77Packing.unpack 50 0x10c03fc207c2007c0f84210c20007c00f8400030c20108043000860100840210804210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t94 : T := giveRows b94 [t93] (show G b94 [b93] from by decide +kernel)

private def b95 : Box := ((71,⟨[127, 751, 6121, 8191, 13807, 131071, 149503, 499711],[],166154015510415691054264172336002679,118,499712⟩),PP77Packing.unpack 52 0x303e18430004e001fe108420108421080610c02007c218400210840210842108004210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t95 : T := giveRows b95 [t90] (show G b95 [b90] from by decide +kernel)

private def b96 : Box := ((71,⟨[61, 127, 751, 6121, 13807, 131071, 149503, 262111],[],649037945721537950919120062282309,110,262112⟩),PP77Packing.unpack 42 0x303e09c2007c13802708000040200100804030086108000430084210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t96 : T := giveRows b96 [] (show G b96 [] from by decide +kernel)

private def b97 : Box := ((72,⟨[61, 127, 751, 6121, 8191, 13807, 131071, 149503],[],20282513184891581642809773073829,105,149504⟩),PP77Packing.unpack 32 0x1f00ff01ff0c0bfc210c0f80610c2010086100800601084210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t97 : T := giveRows b97 [t96,t95,t94] (show G b97 [b96,b95,b94] from by decide +kernel)

private def b98 : Box := ((73,⟨[61, 751, 6121, 8191, 13807, 74167],[],604466501640597536817293,80,74168⟩),PP77Packing.unpack 46 0x7c0f842007c030080400f8060100c0021804210c20108420108421804210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t98 : T := giveRows b98 [] (show G b98 [] from by decide +kernel)

private def b99 : Box := ((74,⟨[61, 73, 127, 751, 6121, 8191, 13807],[],75559331464262809117709,77,13808⟩),PP77Packing.unpack 71 0x4e01fe07c2007c00201840218001f01ff03e09c00002184021084207c000210840308430008421084210804303e0010084210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t99 : T := giveRows b99 [t98,t97] (show G b99 [b98,b97] from by decide +kernel)

private def b100 : Box := ((74,⟨[61, 73, 127, 751, 863, 8191, 12241],[],9444828926963291340901,74,12242⟩),PP77Packing.unpack 49 0x5e01fe03fe09c01380004210842010c2108042100c30008400bfc308421084021084210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t100 : T := giveRows b100 [t89,t87,t88] (show G b100 [b89,b87,b88] from by decide +kernel)

private def b101 : Box := ((75,⟨[61, 73, 127, 751, 863, 6121, 8191],[],4722800250138249023581,73,8192⟩),PP77Packing.unpack 59 0x5e01fe03fe018402108421008607c0f8430c210804210800001f0861080042100840210804210c0210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t101 : T := giveRows b101 [t100,t99] (show G b101 [b100,b99] from by decide +kernel)

private def b102 : Box := ((75,⟨[61, 73, 127, 751, 863, 12241],[],1153073974723878811,61,12242⟩),PP77Packing.unpack 50 0x7c0f86184030c02007c0021080421003e0180042100c300842010842108400210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t102 : T := giveRows b102 [] (show G b102 [] from by decide +kernel)

private def b103 : Box := ((76,⟨[61, 73, 127, 863, 3061, 6007],[],2306329195344057967,62,6008⟩),PP77Packing.unpack 59 0xf843080401381f0c0030c2103e01084001b8007f86180402018402108061008000ff84210800042010)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t103 : T := giveRows b103 [t77,t79] (show G b103 [b77,b79] from by decide +kernel)

private def b104 : Box := ((76,⟨[61, 73, 127, 751, 863, 3061, 8191],[],2361785911725727864921,72,8192⟩),PP77Packing.unpack 50 0x184308430c201842010c3000c0f804020100842186108402108040308402010)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t104 : T := giveRows b104 [] (show G b104 [] from by decide +kernel)

private def b105 : Box := ((80,⟨[61, 73, 127, 383, 751],[3],1128735058795497,51,752⟩),PP77Packing.unpack 65 0x308609c0f8403008402108007f80ff842108400f817f82703ff0c30c2100843000843008610084021004ff005ff284b4960050)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t105 : T := giveRows b105 [t75,t76,t103,t101,t102,t104] (show G b105 [b75,b76,b103,b101,b102,b104] from by decide +kernel)

private def b106 : Box := ((80,⟨[47, 73, 127, 383, 487],[3],563960986679403,50,488⟩),PP77Packing.unpack 64 0x3e0bc03fc2186108607c2001804210840210c30080400007fc08fa659600090480004b04e1084210800165000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t106 : T := giveRows b106 [t63,t64] (show G b106 [b63,b64] from by decide +kernel)

private def b107 : Box := ((81,⟨[47, 61, 73, 127, 383],[3],70639877181609,47,384⟩),PP77Packing.unpack 42 0x87c300ff03e03fe05fe1081f03ff081f0c2100081f00c201800607c0300084021004ff05ff06ff07ff)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t107 : T := giveRows b107 [t56,t55,t54,t52,t45,t53,t106,t105] (show G b107 [b56,b55,b54,b52,b45,b53,b106,b105] from by decide +kernel)

theorem checked0 : Closed true (81,(⟨[47, 61, 73, 127, 383],[3],70639877181609,47,384⟩ : Node)) := t107.property
end PP77Single383

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1.H1 := 
  PP77Single383.uniform PP77Single383.checked0
