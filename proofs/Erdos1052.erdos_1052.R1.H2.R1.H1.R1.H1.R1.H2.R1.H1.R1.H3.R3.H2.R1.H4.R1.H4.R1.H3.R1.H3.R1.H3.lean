import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1

/-  The general forest enumeration and soundness argument are from the merged four-unit least-prime proof, with its original credits below. The certificates cover the three-recipient case after cancelling 191 in the middle residual equation. -/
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
/- The three-bit membership hints from the archived sieve share a contiguous bit array. -/
private def cells : Nat := 0x3226d6a7c27033235932cec0fd02016ec860d8003a386300145300200110f036fa193820eb034107cc55c20110800404308270001cc00503802404842e0f7a68108b9880204b8008066044102005511da383ac5901180817c870008554071c0053380c0a8100e0eab80402b07b802980006b3103442848000c01401bff89092502a81b0b63bf005408c1c4b9b40c4dea801b00011b0084c6a000502205e002fb1421e8180f80a988340030000c13460d9184278610aa9618880da120300aca00825062a0e3eb0b118a011c0e120161181aba43103126ebf984140d85ca9c783322c6000000006065c0fc04440418e3b0de8051171b9cc00bae2881a718010837008145b687420d2ad8a00a181410a1a00d875500002f8dee1681e9554e14be4001104c05a1e204c31dc1ef07fae84af098301823718b08380e9a0d03e00006076ea7d70a081d47d8022d24a10e0084640003047b83703fa104001806c50c0017ec72391c100002606880022bee8be95837c2ab003d24b983008613af0010540e0c038a80146680580406600c800000f5388185a00185000800100b849a5891000c925020161859c11c96202041c0586c03803c25880033c48dfde001840804359e76e88c6aea835c0803866f5ea208680e9c02c000e18e031c0022746615e06c066f08800801e01f7025d00f001af6f0400a4300160416401002dc005064287c0a3dae1020005008004e000068000051b3006d840ed000e2fc063430e400062614559b7130050308d88040901542df7980a060856002dcc545ae007341474aab006006040205c048408265804000060a11560782cac8a78028bc60000200c6815ddc05f2dadc08486730204030c55821b021bc32008a10800628800ac3eb7e253c5910008a400c04288849e0090e00c35160380140a03044143a01c071002009c100e02722a135c05d80002e853f0987ad0230086040025ddb14ee40c0419600706a5051208251c620717c0d0e28a078c66c114102ca04618169ec4c38e1802974a95017e2066e7e301cad010007901480114001030b2a0614200708561799fe200830009521251253ea3801575624d04a0e0da101800c200678ba281554000c1000010004d180101c398200e340e2e0301e8780013140083000082d1e80c5680040f003022412b01a1040d86020100c0e0c02808a1dc6880c87050106340192e401439c01960006ebe50a80d0558958570a0154207a7630c0031a7b03c080043a02454012080486d40dc0032144e061d82e8234a051803780023de0c6e1ce00340f48607230218c28e370c015062802881fe1d4771387305581a5724bc44070070ed00e2ac100b400004e0e65142405188006b0072a838080a05cec004568a000d6e80c0719028801800363e0002281981d826a18421040700b002e1eb7821822001a05606bb520e0417a28204240503fc46d90ba017120627860003e07800b800406382838001401500089a58b0406e0a57e1645405c02c6c2914e600230000094ba0678840060e00007184c801c3e8003e17703d1bb024e811da68000018703908ba820c021e538a59e100f6c001f819240640c206ba0c0002ee903b3e071104300184e98b08c2c01bff8105f0011a1d1c0130f8038d053804214c38732db002d5135048462381704b0f001403a7c0200e9866d04e48280021da82c6361045db171600c80018000006629a38c100a0619000d770015001590200c0600804dc060081855414401b1400002030c5c017601f92abfd0ff0020027fc0004038831784a2c40160f12b430212e61433118084074ec0f168ba8d809d7901e0c800161f5b800c600215e000084686001003028a401c00be9409f09c600683f025e1800201842eb008280c5006020005005006031b98007905185dba000143818838e820b01d07d60d01c2d05372ec01448001c0100c460e801e3f0024dc6120dc0c41ea72d8018af80c80c65f40057bb0c0a040580e445c4009c01c282a745a37b30d40c0011661b346f49e2802e607f5303802801be1802dac4a0364473518823002857c90000120700010f40b121616014c2900a0cd51c7900805406c6006001a411bfa22bc01c05446c640b0a8628f865991c06887c57601c8a3517400016500572228718ea0024365a02c6e0a16120828164031c90a111a801270094408ec0020101404f0280203b9472048113aa50a0b1c4984c01d4040400600b00005028101020a40c06b884f9c034a816074669394385001687900301c000eb809801c91a030837c21200005e80000000005a281415950000121f5038a270940b0dc08671a063d10e388d1c02843f0dd00620801e88000000700b0108f5400e42cc0ddf0c38c0aac88208002de9bd8817413530501903694023d2d0168108d10003076003602390e00191202ba0a00a1c4334d00c817e9c00001f0c80da3402439006e1002d9c04d7028e0d0402009820c704041d0a4c5414010dad8037ec7cb042000000003de1c6ac200030580901a00dc0c28107ce0962e380b79e0a080c59c302f0002c79901800e8700405e750131646400048338d64b0e050040850c01e806ba1015004114795d0acd80c252ee000028a41420c2103d19aaa08ef380010d48e075457f868dd102076db015077ca06c8080647d8f1c78540c001c90d08d23f1420e6a38de00400206852101025ce604bc81020e6438243ac30ed2588c70180c51b8002038727015f20004e1864502b0a30c4000557c0d180cc5020d9000318549b0840de804c0061cc090000465302f20e20c1c07034307140400940cc3cc4bfbbaa000000622003ec4d82980c28e3011270640321e81e1900010b113b015e230c0a01638e9c96253783328043802c1cf5a002a00792de010c314023d20030ac83628001040e04c206007380220000a1f4001463e810105018000835000302220040f90b18006f834e0005080c20588000e00b2024012b705186004e077101b8002802164e20188da8e39e866820100b15d9c39028618600340080038e861ec030483980146007f96f58bf84eb194120fa7908600eb0140418a2b986e9e080802b680fc30016c601000e98801af60006d00031180080746a7ba09078207461c06a2608830600a3b108468141032438213002149bc00181d41276c000080899aa00125c0603b0c60151a8144cc0cc00302011c30800e041a080a0064d98011c03e0170310c07000004072c248ac3000401421e0231b20c600816940305832c0088f1000e86ac07b181c0a77c001da2280c0071aa0070a0008b050001d0a800d3013000080030c0201fe83d00f8074018600c0132181811606000b00c0cc8045012abf01e002186e8762a2f4b81580fa80065851c4750cf757dbbe03045b11761a83b002000890140fded6799b186145a12103810004e08c3cc23408040a2bb10a5d4356a0015be9411d40706f0050f69f000810600c29078000a80c3f1c6000386004a05086d859105d850042301b410185d47a3a1c30050c11400060ef001580940032e1751f644c274881c02cb00023b0040fd08d28018278800aee59376020182c00c06fe403100030b2903b40846d1b0bc0d58f06c00030821148e3803d10078214498060603c016af36054802b8040a07880df8026006d90870a001757020e203002e200d900c00030100880589c447cdb0281a01c00020ac05d8823e30005913003dc0159200e06ca9a3f003099d98c00f448801ee110188047032900de6806063293c1b17001874658007814601e8b4638f171a8086f265c0a00598d828500030281581c21c503f600440c30c1e00016280093be05082500b84800900780c00bf201658610071981880030503a770846000039c000afbc0a09004346009082a8009e745c36288b2714a384b842000441451428edef3fc2a20cc3080f00e20f3304400061f39a685226010b7508a6950c4ff91d06070688c37c6e2e44460e180428005da01c0390108385dd5c3122a000a058470c3e2800013a60402e1b600b6c32f578342d218c02b4e01a006003080028e00000100e2c642e2080120216eb5d1801f4040b02bb3add470c281f0bb20b86329c5e050184024030021180039f07830284d0500405cb31981ba0d01c4050006b5b35148201801a1c010101cde8010c2e228a07f704088c101d150630c9c0f0000bd0b4042a02f0b6155408048403030c382c41018c817fd804a802a142010a0043202aa01a1a005cf0020a0d3405581d80500070e8005113a1e0ec6025c2c2442403f200418002c00228010a081ce9bc9c000114043e168ab80051b401e1683c0cef000f02c0a14148001698003ed594fb00004248000001219810a000a02a0cc2fac22008080c0e1cd10d9a1834c00b90c3b700082280ce200406005c01cc9818485e02808a3003000201081cb870c001f0ba813434038ee50350200004c080b100c21c08322057fc6814418c02418603c3080602e0380075008f1183a510a5830c8b8011b0a5003d001a380ae444003a400087859fe55567a601000040632e040356c060281e8d01825c5dc0c058f7a101e8a300381bbb62034779a2607e002200400e0e0d603b12810e0c3da1070b60806100a05b430c0140038030045ce80000ab107181080e2056cdcce05018011147ebfa80744028078a0600b020c18a280f37c4000e972681421c01a80050231990c8018c232404609e07731600dfda401c017a2b1850985007601401581440361821b82c5bf00100449801a8f38b88b8269800535e168000400b00c8f105e00d87085421a80800fb30f50478c2ca10c001c6000c300c0e01454080040320430c80801b0aa01b8634000686631000780c1cc00118d88231bf6145039c05c00a00f80001c2a97f150418a0718541bd822078006500716101bed84149004cc8006402180402807880b36201180195170100e10960d5c01801a2a6800743041a030c5ec0400024047d1007810040080802a6c303f158cc604068035a7c9771028938148000000e28096a0256000000306f628b800c4c90420095dfaf2f235828000c684db00002c1c5558200c18580fc083862040b0c575b7705c01c8c28e021c84280306000c114038b0ce1811e59c02b8e3f8064109546170300147c170b764fb5484a0040e020438186004e280600ae650ce02a8b88026e8d1b51860008460c0c5a984e416c0203c90c008031501c61601c0f67439013103080171a9f0380306094001c51980308e0046414a080c3c7dc807f2e28160140000fc5c9bc101004c886007f6bc0500247451471011d00284001071c03640881e418462f000010d8d0f0a2098b4170f65971c5507740ead8c618a01d408610024ac700c2d015f10001c1088021144850200f50478057a8100810123030033e24545a34180a1f18f0132003be0261c00a0084124000000a04fc816b02810019fc205ec4300c50a142900b1c7605540000a85f29c000280c30049b9c010600026e840509463f0247410aca000510f60e848828041803005a020d840334001fe0ae607941233438038eff820a30183c05e05081c28e1a000aa7e66e00d80629548006478218c00c06f803501c2147695036c8003e7002050a8201170c38f85002094c40032588a1c1c6e00d426f0d6b1560171c0600138444001138816270004010000230245d001521c81c00d201b1d0405446a1302801898300603aa1f00b000542e8bb169c4ff00d5c24eb891006ba0861000a000f45a04b00001140800b5a4f4cc002811e6002a019ba00c0080050b28000010834ae18c2bb58c103c0c1810407678b0006440061851e6f271cc700600b1ea001d51a01871e448080c011891a011c7030ba8403098e8f14068204016c0c0490ae29287a1c28cdc6309002027d5c402070e4a50e441980183a08338060180a0500578019300b3581a7801071804608381af0008101b69090000804501c0bd0a200ee01b52814509a14042b08594403503e14481816a6005804180601000268f00320c66c0b0415061002000200819802003e1fa786a29c02030c0748310098303cc00e01b0190100102072a000802090522600f85e2f0a862c204c050068005b8200e170070100f3403008f4e0320408001ad1830001200072388000b00f80f3600e0562a004427cc08a3008a03400080425232181e3c008600038002817a00c01900080a2001e00200096d010ffca00eda1810f63081c2028a38be0b90ca2c00050dd00202335547404180006f8ac01647bc0010280851300001600c0000618c330480000ad22d3050404314000d48c4a0314245083f430a0c008744018a14c40128140e10c28dea0c42110b5002e0001ca5fa0f43cc4ee05704b400108200090a2006800148410acbd784843a00d9f000681c28001941c619301bc0401a9f40070da180005408028182145800026c03c05c06a32450400780204401db40d6a0001d00004537dd869006081420f43c02eca908181800c3db0b9302000246c000f8850002cc2b130a184c4b22102881f424828801003100d7e4b40d00010a8c081a890c00ea00b060800201003261eb05b30018643a340e88d000608000001026614489c006018202002e301c71840842008600a014003f020dc0ba38024080281c00c05025c601800091e4006200170283f07815c90c02001ac002090a16741618092e10da08971800076100f80000408314c496a746003160e000aa0284200308a0f7018001f00007319a201141e02e30618ea2400f777846058d0127a3d01e9b6e04ca0fa46c2dc6b40c02740b001c0402b82ac2e031838000c21c4a1a8206256b0f68121428008e341fb25c216169161c90a001a9d03f4321edb0d00200020bae8c40d2018b401c00c000079e11b0801c1c611a0220027800c060401046d7a01144000e3e000020428817a30020180005c21435009695890a1c628b20d45ae0154e35318147820c84c150856b951b5ddfc7430c00dd70060e542c5c013001300058002302b610e08f967c066520000018255816e1281c0425a2e0d08185c0c3007019801201001000501ac3011e2b3150b502e4d0441ca00106600ec2f0142b018b8401802020074ab3000700013a8de007b40d500171731baa382e5131e328078a04025a000862c4b0160e0d1d01539f30620000980e50dee00c12000e0502ea0912b620007805f04502140cc0081cd0a00023e94d2c3280001f0a054d544de02000b0403d4007de005270a1d244103c14a0010006c179da4063642e888020a038558c817c04a83213d0019862802600017833380d61808218b60863f8306ba00e038a16b60a9701b6c0003000fe3a000029758001ca006640047e0000200883bb182396050447c0e0d5a019ba0056041e1ee830400158046229000e00a01e00c04192d019ff0b81000e360140c49b000157608303e211a9000802007000af2001683e03020011680018030630006d38606204f05bc47c02064c0784f00e34141400df80c5c017c7e0078240114410448014000087e5c00031f5214cc28ac40200041d018e3077600080601041064012e140c520a8158049198cc3e1961a17400001e0c0d44009087918021505b25d4d805a13c880b8c040500ee000e86386c38380412e020335f0203d0109506010a002829e380808b2e0800b02ee08b8001f025dc08c010380f1680940da5c8008c00e046000035c46032c00c200eb240061830c002201cb80a184019865c4d8588622df81c230c700004661d9f4150161b01187000938010000440836810800a02c0016c0180021c16407861004c0d13014014c00db58a80003c0c37fc0080a000185c70de0408f1020007a03e04c85176a30006821a00b4d00014cbc640538c746c18c03a08792210740142167207adf46e008c7815a1470800c0028634008e18b84b05f5380a403af612c18037e0c00075710f3ec0082ec215a0c78182389009c4680e0508303681620001b0c40426e89c7b10fc36110031cc003e0603281ac800285c32a87c11687c18081837060c1700206a82c4400202a030fa1860c0018a000d2ea0400311a146890086ee41e0ae8a658589803f60f20e00801c2003d28a981800bcc08806e0dd920200a86460258040aad00b281f51c20e11c301ea001580010f0078fd00ad085e80368215b88de17ebd18a06005e80d38209005230a10546191027c860608a8010e86c20001e58a1e42a000670c20a00445008610ad04d0a91a90800566600e16c34e14a15a93e3b0420100188165b86c72289460069c41fee052263a921717aad0a0772609aa77010174015ef06282f50b00000c00072f20389ac10020419420602042a823e18003c170381d81f5495026004180004900720a4ba0450402b728818000405a001d3990023d13600c04e83e32b18a2e104a3105fc005c00c2a3c82c20500089401d742040379400da003d4ef000b820c0438efa1ae8981b7020829e28d53c7a2000804c01c06587eb807400f8f4007b9b66e92680a0f8d681904203b0e0132930980c06b1c05823819c118f02380103103093237204a854ad400027004b0783b630001000580122018a9d701e1a206370834408c173476a9c0ff03606e07070d0001e0429b80de1c281a12e0bc0c7f0000821b140e0a990004420600a0fa2275a0c5030400220d4bf40006fa80191f403e166a201bd13fc28003f82c2806c547d844cba306c00c8024a86140003453d27df8b4c1440c31a902b9429208344026ae1e01841b3e540058de234405010034002500828a2545800000ed78d86a30a65650c301000280c64031760c4080e70083180ac480002c1c5063298e70bb6195806348035108198bc66132e80033430e8a37000980a00c00103ac0e1f02f010256403e2c0e4d38a201900286181800d0c00b424c0435e242e0943d72028b80020000600768039ae3191c20100602135e00c00343000778ab03100a841810007809c1022dc0c6f00c32027038d804050001bb00e6380106065d819e00801aa003ff0c48c00058000155aabe8c38e0822096840e640a2811c000eefe188a0a38190b9807e90cedaea86cab6b700b3b044700044c12add0d84291fe60816b045c86182ac0f68600d30b38107805000030183418e38180428dec10202e0070000001615dd0d5ac268ce031c0235c0542e072182600f80423084b340fe3e04a0c3370002c168d26ec3682700625481140cda41056603b081c040410c1d30c021aa06087a0026210c0018ad000189f96a0c20c60c0d8a000a0d75608b6fd8eb48a007e00001d8020000302d0e09ca0301c32180c4a08a2800e00200d18100fa401b01c70009c403700810ee8a030606198ef9f9c0c4a0021a60017c83012a02f895fc04f3a2808043fe40032902c800820ebe1c800022028bc0f80898a28c1a7ad030a000889c4b28c35881214098020850180028cef7dd0360755c20280d48600116000fb6081009ce6020301186061c000096b428007819700440d217ec5aee000008ef100031594e1c2300048e012d008020ca01460001581dac088f3a021a0b471d01695462306e8630110900cfd0dd07813c4c600002d018015b43000cdd03600061800ae06c00e90d201a01404781b50002440000c0f984a0a0510a1609d80eb9807c2940078618430a7f945a1813002e82da112c7b28d453d60181aae000a1d421205a6823002c80e10eee780000118040a9a41d8005fa404f28d460f0e00004970e400f06000000211078007f60124c015c0f1f800e0a00e14003500449cf7148015e2ea05952110c290941e03d0400b01042a02800c020019800c16dadb20e0ab04800a0604111152ec501a5c80cdc2995146000401152f044846dc83408020f7a061681400020008000357407800ab82a1b014b905100a0752ac806e24da143805d31028a18c45b80010824c807061308a00270183c4100000625ebf030021140a20000a3d200001c02846c09186284fc01040479868000003049a8080d18ec5f3d9e141e002183e02906006583700982d84170ac1a86c060a8d06c0041d370a00a000000c0583020a30c82985746680600c310d864011522e42891818e0541700c7bc0a1001009e1800006e80d8016b901c01475aa147c3028806183c803e41800d0518a00102b390898014c401008070306d0401c107ea000150198e0802e56f736c84120da86231280c3030c40fb801dd400d1e0200f800c02083a20106247405a18a871e0ee82026000287430005881c109f030b823aac1cc2012898207a075170815af8fb4d025c408e029928158800a08a38747a38008c06146b4fc30c34140007f600f84322c004700000080074101502ca400027101800005843701cb000e30800978e6fce0808e0009d41b0401d8ca602c80079be0694d83c6189f2007e3b2006a8184d00c004625251700260d00bf820a821853e5e2c0180125c5000000e03005e06220fd81100380061061000d3304600031a00cc21000221864e6068136e1f9175b0a0eb870131ae58886070802e1900a8280f9f2f5145801201fc0028a0060623814040013c2048c0c7f0000211b004edc0000030001bc4dc094009f1451432e4126002ee54b42cb8001071b08207b0e780fc944207151620e84020176e02043407405100020005e7070b1330388f932b60ac06a00de86467ce780484a00e0ec06a007338c6e0807897843061ae050b7198fa5088a0560d300040e00630c87e20004444c480b10ae14004262813478268083310681fd40625007ecd000001ac3a3e1000b1c011c839642403a850140d80198a05d78130e08c440801001a7556ef3082907c000c002e012c26c06600007d67207050d58155b4357000c04004602a280b60b454078387f22479c0008a3a08519ea807c46038b307901b0e5c006a3000a23000c3d0070fd008c30942c1003002a006085f76800072b9e10751c5032f0b400004801225280c8103cd300003e718164e0a0c60d0036430d837000181a2487e5ce22d944d3a5300502cdc2ef4602a1002218607501842001df366d51821c7f384d3d881e42a8585015017b1c00540003a010106810804260f05010010c00150005a3014483a42b1c8c4003460015c56eee3000086400046c240ccbc511e68200616066102d032628806180100610b1ec68c03006a50038dc009802883612c11a5d8141002c02028410d20286f60198e2801d210228a0749d3800861f61d0e11440840c00ee8246c3081a00100003e00513b820137428804183003fb100318089900822dc2500422aa20405eb0039b668d07dd2260b001600178014a004440800000119c8615cd40007000c000c0780844001c37a280114c295901420b0db554bc7633148406a30a252c00f4b8482b2063f00a40796446c76ad780d84828c0001aa0c9c0116592e03c050251c0543c060c2174507d804027180c901601302b378850f30db8140b286030f763f0940311400e2298137f4ba8288a0dac503e60fc206c31f9e030a1a0131785051d9630628200bae143090a430504e111896850000e1fe23f5780800f160018040217f157e64f90018d5d00001069873dc3f4c066800219061d7f03b81101b6c15c0053c1803d0c00e3c75ae3613821800824036f3ea9770300caa00905c2923d9c061202d0e00801c6a0545000b8f00800d6018801a2a80f047028130d817c08400338490207c71808280deb0f000000128021828207128000e28022e000390480649620008254c0068a401a4041170a06005100178cc3000f311001070026f3f3f610e100806262066384c09a839013200002040e0131f8540c08004c0aa030c00189401db800402867ac8a4ebc4429c8e814884a08822402038778031a95085e45e36117a860c401e010200096ec8c1d004185030d531800707501a0048c9068ef6103616d9f51803b2981c38a30eb7080031158250130081000008028ec06c20420006f0200e080fd6c039ecdad8011e81baa6a090801450e8a807c0a3103b541c006b072d7682011c01401a118012b81d600f1c0fa403f31024b83f1d8000d000d7d2950608ea0043144793820296794068829cc0400f408131820b8eb0108090128046a0162017d1387b8000640301cd02781472c71701444b6000be004cf50024020206a3643061d1651928209040f008006a340d57c8100c040103880b4283600001c08901e1451613248100fd00e7830c0a2c765000404190803e000ae19443f1c00c06f8080087080412006000d8983b0008eb0040381b0b1534095107a1441c6385048006a00edd0d0102e1d1e6a4601004a00600602e580003003440300fc3110958630e372318354400401c5c002bf900003013a3090810df1869d8b621a9311c4002a07404c00832a0cc03186070004100ad00d8002c1803816083119869c0980034180060a08004a01bddd809ca0008b4c00001fe2b8850c00149af801ee01010089005a1e808cc81c00004455790006c00c2f018006bd00060280b440070b434463101040900c88e05cb100df58b80a2446180dc20874ec081a080650800f5040c1856f000980c8200a14402f9163a604060011e08a00557082a18499d1411b50186570380060578580c50c3056048000040f80543415873c9830260602c005338aa6b0000582761edc0c12c0188d9850105c0e2d2c0810118b80a008ce883479b150430165b5141145000738144c58c7793e0389901731c0440092118f4100d580c30878a10810c04a10e800c76c0cdd03d406097001680c8400601700b0129b8401104180729020006207398480bc1e07200d000075dc1703c0dd04001580209c810018807821000001c174c0702003819ce023c00d34043026055ac185042066980d8d800629dc0806a380360048d8af00f0024d710de038428787de00f0b5f043ca67400ada501b2c00118cf0a00e2f028400a280e3288921a0701d0c380fa000031348980bc0c051a5420c51c310003d030c7a1420b8443c8000f8c01ec0800287391590020c0780008014056407b5d29820700020db083a8006a0508540810046fadc00081f007584e2b424604e0d40e1800200c84900fe1bc01b184884170d77c90a050b4c08838b17988606bc020c015c08190ce0d42e04e909b2050a2800ce2e0501108ecc19f28c0800e9b503058701d00018042c030a351f91a05c00000000302a0e3da18880c114c6d20cf6da2594617985a26093943d464040000074eb01a59a161eefeb482051843d138a3219ea3cc2ae315c2d4d603dc0170804b40026e350005bd618028034022080e2000361e025d8180101e7c341b03b0821062b61032023f8180cc07a9ab5180444f07b9d8b00601a1200140cefc02204005d4003f15fc05ac540041e6039a800540e3f11c41af2c0010115157e32e40000cd1af76006209a5ac4a10070240000000600a0da080101480af40158098002efea03176f18010097c829180600031d9d817953038c34aa2007466578a008027eec04146b80005a1e0006004282200c0600000e901c8238a182438ec57200067e2008c29d3081e380de006f401830d816b004c11bc7d00e280870a000218000506ace70281d8600584000ed50c4e2c9ea5c01e0614d0015fa090414452200316d106e0b03284380e07e0e65018ae2ec00100e8412c30f80ab61391ab1b04eb000280000028f50ad00c00833fe298f801335e8a2e513602c58348123005e1c600b6c40e1b295b087efc0001fcb4020811829203392e0e35d8c89381284a40f2fa1a2d8437003a182c00b115afd0138adc0c66366da183180928040a8123eaffe4519d004002a2454066fc0042e1bdfc2143148200006034145200ee1d0002d09a081398804d000aa63001fa1e004c101600d0301ac0e22c08084046f866f0200c028533077708841c069cb420031f8003410030033c0a0c1dd61840580c00940c86301a90b2108035028d86f85c0f416010652046606a00476904f84027000001042590188000e027241c018214424a0cec18084e0121b6011dac081c10a4aadbc021f12c02097804254502803000eebb3dfc08fe0481146e28004d0082aa3682800302b1a00c0a0eb000c81e91848dd880c40c1aa18c18010036084140110a8bc2801d1b86321c0da87984820c0011f406c0c18410a0859602a31002901dc04dab00318198060001a1b0030110800a07bf2001e8820683a1006704a0a907c08c6600190b6d005000aad1806d86b8803003146408005c1a02d0820f0ec3186800032e021f021b2dde4b17a9373501c70008901bd800070c1fc52c38b02b800001c20d814083f2862301c223ac325a81801f0b1000722e058c0307b0e7f980080f89681c21002888800c023a080f00003a00630141d951631c2018a90039180100127b030801060c50012ce498b08088a00240c1808202760bdc0520ab70005342491a8003ccc3c3985a0b000b40c01670c008a602e00101b744a06cae167207855140fb3c600120881e41061d7438029482a001a37401bdf500030020a2104a345c2e0403a0c4c06800c3800fca81b0a800d8f7881fa054341f200961f98478d034168005c02800da8158003c18168a34e00023bf44500eda0003041a126007d87302808d07b84cc23e1ed81d0d1398093002c02bb90002e022a5ac8d441955c05e91c26402c22036307de156b23130ee37dec07969237180ed2898a2895124634011a82c183c15e010e040023715800b5c72468f81c28115d8001b5e9af810abd447123783001e300383be0c7604627040400033cc0c2d1cf035025000c10409e001584c523351f62c9a0b0080048721488748ec0c05d00778c002d751200c762c0e4090177b81e0001d01031d430671df0c3003c1abf86850c2d485a809403c0a276041020324c107abd079938bcc069f401e43000018626c141454010c0da01c17c0c06200295c448101c8e000041c0406cf96a4210100006010ab000681a380cc20304930e8002fc04c482af481b86289594796a862fd284141f8f6007874114501215bbb26288001965f201f5824100201ca1b88b40150081c601e1371e24100d0d6b198980044000400fe86002c082d08c4c3b9c033e80020f13823005831013950000183130000e0017801801368860040145bda84210fa01db3309095060c02e410a2b68da43e040a81800c01205ac0b47c0d4561709301e12601002a02c4420e1000038099064111e26000dc73a52830658004c377f61704402ea2d8c5d201d89a40250761627100efc007aca45e91038e00486bc2120007200029b806480874b7bc0efe000a20006c7dffa5c3ff1025da715821058410058041e482e40247e020468000b00a00808000e7e380027fd0d027ea8801302108b81a18217206ec246001103006b086312d082d46000c21030c02744145b4e1b4b9800a030a8600240242002adc814678253663082016c1b8cb31873c00008e0c69145000ae3a002025861fb43fb144d2803c46038b22ce4610fa0078007110210bb00d80c30040405ac438000a8703802a0c7d0016a2058b6006c2e101d1002e0870281005603f8b3e128022144c300c0166f200500004de010a80c04a00b8480410180110008460302815c1c2381073c68820112a0d207007baa828f7e2a00af085a00021e162008288a0af48200e85c2b552100ed362602298109146060348080005b08140c3eccd1d18542d805f0c6400808d58208a664410513c1b291878ad9c508500200574002e901039447f8a7d519a002ad3d85ac0e280000c401c4002300a91c08280a68201a4cd86e0836d087300858cce71185131ac7dd0e00e2255d2be4e0c00032a4d041286da06284421480000072c018083a740458f43be96c5eb4036701c29047110042000aba2112b00026c1040d987a21a5880165164a36f40a476241ead986f3f99c00ab2608000018725a24189e03431412e6cc0508bf00dc0e2dd85108475c3d193006703882710e507d3006606542140041a03d6f64017884380202a0700c000ca0e4001430487760040102423441406001c0007698413340da7729c583e7a289da01081c400b6801840417e08707031d09cac00da4400b7147e006001e40876060305405800208213f80440385d0ec119103a6b2020418025e26200034005400604d40226482bb5c0ae0cfc29dc92888000619012cd00201a03c1e09a480a28001030db1a00548c1f800010a06760700d380e04e2000c80c870200b005300e844142107061a000a302b0f3a07507b688680840cb1e8e904ae385c30042142cc7182900e4702d046c18ad8802e311e8e05420c2800408662a56003000001030c408030832ec509d0dbec8029e09600880244170e13e020d0f80002d32028b2b3ae4825d0a98056ac0008b609c7141a4c00ac200302c0aa0db2102c020f8a880c4d18c10696dd006202008229c01a1baa106b60360004287201fac3a1060954f8012468b251c102817950500080e016400c00d0b7065c6203d00a0835a6008098016039630c8f1df20c2983202f040e1bec8b483e80c4000000006d3301f2e816d001844e800c0f001c440800883803218140700041801d016c10e30680c80002008dd81a4624d47205cd05e011f0056c34804460008a04120031a85da0034057471a4a108b77f2d19d9bdc70180860830191685389fc1380ac0c803e2dd801a24c100c103428443a4452a8145002983281487206838010a2e6024c300314401d8c801e100031182f85802010402e87c1e01d03b7203f06400c03e3f390400004001d64444cec051000300028b0c2a4d8cc69e61b8a08000186c300550184f6900d2e186f82639e151b51c0c261efda1100c14600180007126408780040087407d1854116a0ad8154357001323d3378831501b801f00073c0000f00115a010c0e08965ba704001af3ea0d06fc04098c042011008087405f36b003eca80eb005622c0722d031628000000c00c05080e00d27990181231000008000e201021c0407b749871e58c5902000583a03230067b921405860f24000081c0c02d402c3697c29002440000d920c040608570018cc42a827c40850100361e4103000ec2d000c6f23dd20120d51c2a10c0002d00018001533f6fd780288a90e851780fa60000815593379e0666d002a85ad281831f8946c135410d03b40f100a044138023087e3e0d843000a4003900986c00006a5928d82010f01806173600b60970f80d334b8af0402103005006a302c042062d1b0085ac06450438250a40401860480200c2120616003a22140590433001110004e00000119a071f11a9e005c7c03002025b40963000e0e0180b0c3a10063ccc2607bbdca940686000417017e8466c01980850a00c0304d66d140400d0e320830538cc09400000c0c514322a0a85838300c64a6083e231871970284100d28104286040e50c56fc020175ed0d3e102e42dfec19d844f3000b022200fda83bf04261db11862b20a0856280161b61409be0445003001f6a19000c066c0a8245603e100008b8481effdfc31a6c298dbe11bfd07095c3f67ee198030087001000e00b80287a826176c0aa88c50f84f1385c5b1a00388104060b81c3b26d0701e280e0040ce5bce9600a111faa1a293e01020c86e260ce400038e36b562181400c7c040c20c01c6e30c180c767fba3145d800c3a3e03863e386540e10e3d0863c017f12ec9001100509501695f806744930005400a48ba261e0c2e142a0003c50c2a8147751a0eb3be811006743d038145b30a7914434062015917a04689e62d0184e8f83c06a5b6c0c721ec7be180158d87050b80618a8c00312548943d0391e6a727c3cc76131c5b808b7022d6a00afd2900ba55680c8af880fe00ec8b6cc1383169a81812d146eb8a025b060098102620068542de1e00e1427810160060a00c24069eb0d2780a08c980400214dca083b10101580a26c29201030056ba0060f80daf4058a19b0500274102c6013019e0209068000e093a1a552d9a180c80070d291640a082d8f4c00602405000a1e144643000010a32c001b565092ea0094702b6080c061a400034aad000ba03855801680c5820b8e140f2d0101c202a0ef774040f001001c160ae3b0384e81691d8e60228a38fb44001130037404000503c714002802e40501856ec001a90c1028093205e351c01403a9e18034ec0f9c164418c32140de86301c1000e03d001db83022d0062b484700142a1c7465f0440802d4009c0a021c01810c6d503041b01448ecb40100e05410dc8b901d724608062881541cb74048c3e387411d00a3003f0dc616ded7fe036600003104b4f0001b162902b1e5830db89b61e76483287a01f88005e700d5c80341eda004d7e18df00001800bfc862040b01c2ee823f160d28801183044d28b90111f9b373a00ac8e01010f40a1add04184186330181c3800219e81000ae3006c00f10160fb665d0006f849b2a06387581201a80190252a06f60b0838107881c3cd1da04538d9d8160001289542009b0e8008a0d40028a600309ac84e46c0c21e41a73c183a02e002a8402632038f02607058181101a00dc8ddd0dc01403840215b0048001cce386680092060c303ac121b20070f8803449400012043138c000031c6108c23a18ac23c0ce12d85888d813ba06af23480a71b0700040887b05c8a66dd0948311e1c0e07c10c10080734c04181638232e025433000256f3ab490191c55a04401002006ee374c0c461f0dc4e23604415600387106812585e5fa80036a45020104820d8778001223c013a1056a0445a08005650e6db403a0af2f844017b147580585100100c30030002e10a0cb06158700c3fa0b6d800f0bf1f3098a001288860085e8a00a2a038028ae8010405147cd0c10418db4181944c0499000240599e0986c7130a8902f95093ae0000ce031741050c8581c80d67ea06003188cc810207f90168a18f92240fe80005600c0d4009543603c527960031e30616dc2a19030a0602b00d7c0200006783c03402bf068606410f49623202b1f042600648696a990813a00669125185a03006366000170000434d46014c04600ec0c362004c0ab3129c283c760060150297c1b5b480304010280c02e34800441489fa00300261c0aa0f2fc37c3b010170382006382f828a808680a280351c30370df6161d767620600360012dc3c4c48071ac217dc6e0670001d8053004ea4169847fd0001c503f698168fb3007408622ac5140e060f01026a545038010c7b6575780d444008004007454142000e3d0d80617b1943161a00140275a00c702323b305b40e18005a370e00beec0020a0521b0337801d87c3548433000404600847d40018e060a80080f821001c004a28484020c271407800ad12ee84aea13214597ce28b517a8372000df49c08060a0a31e00b13340f4b0d0c0017ef00107005013da814e010740022a040000004241101c2fd80200da16a0010819b7a00c2b1a04ac078170fc5a00280031b9b029c33a30c000c0040cc28040781804389d0203001c01a03a429302a37c34d31422c4170b5d70011805144fe60c001acc1d10642e67002000d019c2920360054602900c678a209b016702a020709600040673b41087d81a6ed8818002c0aa5bf033020e68500e241b0acd078a01b87099303182801c041a80e81f015811e8c0318bc6019284e350199e700440500200e200211e028040e8184bc0d0942108602fbb001c0c38b3d550ab20380000520ad11dab034cddb99c0282707d693a18c11800d41018a413d6001180870b68e2014642e043000270605cc701312016da3251e656c415d0a30a38ba1182f004900bd925a30a0514010ea7a1d018219b1c78c44007894825dde1d2c05f2a1802702d0380e01985c021aa980301c31630726000c0410d78000de843160fa122468a8113d9d025009c2dc8004a913fe820b5c5d5a1eb8b021040b1c26cd0187681d29981230079409c3cd20006c65cec388191077a8c20a10006708218001c3aef06840802f31339e1c0618304013612fc44fa8c1cd6b0b0003159183023efa04b043c8400313b23a00c0383320066c00f0a30600000e22cdb418c181861885051078730c40111dba0800379ddd903400ebbbd2e1501081db1c101ce71a38
private def cell (i : Nat) := (cells >>> (3*i)) &&& 7
def keep (p : Nat) : Bool :=
  (cell (0+((p*778336783)%1000000007)%12782) ^^^ cell (12782+((p*22341340)%1000000009)%12782) ^^^ cell (25564+((p*146625205)%998244353)%12782)) == p%7+1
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
def storedFactors : Nat := 0x6cf86c0e1bd529e60b3b60f8d5f61a30aeab3436224f33c6ff65818de678d4ece39ad93e505ea62aae6202ad5f8d60d5026cbcfb5830a86886f9bde19bd9106b262d7cfc646634f893633c509d0a6e3c5b00b02303f684f24c7e1e36e9ede2ad290bc4cce0c45ebd2ade6fc5b776a87dc70fbda442d7380960238c7d0e4c40aab9093358ce4d0c7df1ab8b16c29d592b159f9d7b66b3a55cd42f18a1819f4c985c590d7eba8cc09b10e53e344d7a02f18c3383e0942ce6cd640b96daaa2ca81c1810fac7aa2c2fb81937f5bd4c5d40854f402503d2622f148c74ea3487fb4dde4975c22668b1f1f51b4a0f57eabaaf0d74ea42c050d53f047585346d95d62a9259da39bff44d0ba03beeb7ec153f50fe70afe28c2cac574b0ae5d01bec5a1713f405f59232ec44f71d794ae957f48e3a229ad49820560bbd6b63c11afc01f6c91359c4801402c56f73367689f9b7d4f81e70381572455ddc928363ad901f77859f465eccd27652a45e597b7136ba77ad0c6f51ba08599679dd8196812f2ea242c5f25dbbdad4e3acf8dafa70ae7ea779091c7dba71f88456b01468fa616f34dc4456b125b73466d106dec1a6b2b496d093990472cae5ed9da5ac05b9259a0fbfa2147fd091cbcf8b78d7a7ea95e88c0fc232626e1ab32d31e5627d6299dc438c7a97c9a9c513e2f264b26731205dce8041a387e03369736dbbd9801a919384226a7ac3d2822d5aa9b509c80e589fa6a1b8bd17990b5cc74ce59d6c29b678006a0556738c89962d3be768b6fd34f3adc7b9b6ec2d36caa773746af2f92fecd59678a4c92d1dd48ddeedd0f7c70679143a61c9e4aff08c20f5ee4dd835fecebd388c755ad249c2cf397753e475a6e9099f541d25807619722541bbfc001b6893c890cad1c073bcb80896d9e940b859e03d88554e6346af8c8ff9e81b4e71fc7351c898cd9e93d9f40918a62d6039449d49fece22484b6118679959a5a5f0ec7e8b5b48d912d1efd9ba749daf57600dd2d523f9e80004d1ccd63a532da9d2ce99d14e2a05bdbcc204ea0805e3698c5834faac11bf1ce8de0692760bb0c7b4f3fc9bb57ef42fe551580af33d4f777c209eacede2cc805451677aa459f7fc4eb67c8c643ddf67484ca49a1d7152f69ee289529e85854e1bf53bcf851b6a0efe48f7f348685abd7fc8d53795170f7f9a22ee247a1bbbb5809c44d1d4fb45ed74d5e7a7809149242bf48861e6450bf19589ffbdc26ee4c924e0e79b497fdce7749b5f42abd2303898e3febeb6cbd9fd414b3f5319ec146e7d27d3b2ae0c4ee9167cd17e7d1785c2e01a060b97ac33de75a284ceb2e2c16589c63fd3506fcf367148c1ddc4de44859470876d2ec333795e025851ac800882789a8a36eae3650deee94fe13d015d0863decfac8fba4c39c4ed1e884a68d12ee684c27a8e148e44be692941667e32fadebc5963b029e9bc0ffc3c25496f44dc98c9e19c75b41cb5f0631df7c1c755f08a7bff2e39083710ef2e5c5ead1ba1fea7ae55bd18e12acd88a1361fa26816d15bbee71d595de58c05aacaafd14f7277e1e59a34696c82c21d5c57e35a36933ef47b408019130bd7ad2e8dc971a471c9757f511e725beff3bf49af4fe6caff5e60f5ef5a0a887578814eef792170fd82e29e04514c9a2539fd75021cbb3e1319a3ba0f2d9397cf6f1c2ce8244772c8a8eeaabe222aa93658a729ee0bf54560f9bcbd5708b8bed2c67469d5c16b2cd6f794ebb7445c3fe13256393dd083ec933a0e7e901be4e8b7bc72f4a2ea9be6c0ae34f12d237639f24dec4d2acf23bed50e17be9fb4e305dc9c1192d4057e83eb3fbe0bb6138200444cb28eddaa885910561071d801551c5251273999de05019a575b97f33f1404aa30ce03094a28d3d4989bef0fc521438f1dd959a954859440cdd1e8d1e619c486e0ebe44e5ab636bf724f65ce3f77f1f78e3a0ca0becce29376bdb7b1824993e1fc7ad4a6120495879188487555d8e409a672b91139e72555a8b22186951f04a9bc9735550befcfa4c2dd96a6a4c18e62c11be5ad21b16ed68007a51c49b73eced6770954c620e43ea3e444c6f59d485184b908ed298589c603bdc8ac6df4eeb71c7300caab0516a6e7c3a811d964fc7deff5ddec337a31419f65edd6e5719c25136a24c5b0c0893be7fc0a4e100f6665a68dff1180255e9240985af3b4aa7082e77e3b76e401fdc4072bdf7da9058de75022bb569138a60e0f1a15305bc62c3c453e08e5651c8ded9d94430a778061ca26befa45fb962a9660043ba88c52beb59c8cc7869d8e94cd32c59e13099674a703c981b424ad67ceaf6693886710014ec147d7c0037047416215317192a923a0894e0333c96a49c8e7da11191649f1055d68d8dfdf759a1e526113ac39b63b99c7a8fb89d4ac950671d8974a722ba25952ce5eeb46e5935b72173a31ad0e48cae2862ed82f055a8c3415a0989c45c93fd765fd5b10d9eb0b787b4fc9fb74e87edf801f39dff4926067672fe54f3f87b54601c90f527e0837f4ef31755b06d60c64a177b564662b742b7a890770ef9cec79d14bb1a9cd871223016065b111472b924c3ed9ad42576ded38339772833f1a3275e72787849406a99db649870212d7bb883df4ad56ae63fe8b1f36e65479d781e0c3228f3173056b6bae41fc68cff9bba4de895cf27ebea8467bb29a201920ff6000a495340b1eadbf

def hasFactor (p : Nat) : Bool :=
  let d := p.gcd storedFactors
  decide (1 < d ∧ d < p)

theorem hasFactor_sound {p : Nat} (h : hasFactor p = true) : ¬ p.Prime := by
  obtain ⟨large,small⟩ := of_decide_eq_true h
  intro hp
  have eq := (hp.dvd_iff_eq (by omega : p.gcd storedFactors ≠ 1)).mp (Nat.gcd_dvd_left p storedFactors)
  omega
/-- One proper gcd tests both small factor products. A whole-number gcd uses the
original small-factor test, which also handles a candidate equal to a wheel prime. -/
def combined (p : Nat) : Bool :=
  let g:=p.gcd (wheel*extraWheel)
  bif (1).blt g then bif g.blt p then true else trial p || extended p else false

theorem combined_sound {p : Nat} (yes : combined p=true) : ¬p.Prime := by
  let g:=p.gcd (wheel*extraWheel)
  change (bif (1).blt g then bif g.blt p then true else trial p || extended p else false)=true at yes
  cases large : (1).blt g with
  | false => simp [large] at yes
  | true =>
    cases small : g.blt p with
    | false =>
      simp only [large,small,cond_true,cond_false,Bool.or_eq_true] at yes
      exact yes.elim trial_sound extended_sound
    | true =>
      have h1:=Nat.blt_eq.mp large
      have hp:=Nat.blt_eq.mp small
      intro prime
      have eq:= (prime.dvd_iff_eq (show g≠1 by omega)).mp (Nat.gcd_dvd_left p (wheel*extraWheel))
      omega
end PP77Admissibility

def excludesComposite (p : Nat) : Bool :=
  if PP77Admissibility.combined p then true else
  if PP77Admissibility.keep p then false else
  if PP77Admissibility.hasFactor p then true else
  Core243Event.fermatReject 32 p 2 || Core243Event.fermatReject 32 p 3

theorem excludesComposite_sound {p : Nat} (h : excludesComposite p=true) : ¬p.Prime := by
  unfold excludesComposite at h
  split at h
  · exact PP77Admissibility.combined_sound (by assumption)
  · split at h
    · cases h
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

end OMA.ElevenCensusReplay

namespace ResidueRepair

def boundedLog : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, n =>
    let e := 2^k
    let v := 2^e
    if n < v then boundedLog k n else e + boundedLog k (n/v)

theorem boundedLog_eq (k n : Nat) (h : n < 2^(2^k)) : boundedLog k n = n.log2 := by
  induction k generalizing n with
  | zero =>
    have : n < 2 := by simpa using h
    interval_cases n <;> rfl
  | succ k ih =>
    let e := 2^k
    let v := 2^e
    have vp : 0 < v := by dsimp [v]; positivity
    have hsq : n < v*v := by simpa [v,e,pow_succ,Nat.mul_two,pow_add] using h
    change (if n < v then boundedLog k n else e + boundedLog k (n/v)) = n.log2
    split
    · exact ih n (by assumption)
    · rename_i hn
      have small : n/v < v := (Nat.div_lt_iff_lt_mul vp).mpr hsq
      have pos : 0 < n/v := Nat.div_pos (by omega) vp
      rw [ih (n/v) small]
      symm
      apply (Nat.log2_eq_iff (by omega : n ≠ 0)).mpr
      obtain ⟨lo,hi⟩ := (Nat.log2_eq_iff (by omega : n/v ≠ 0)).mp (Eq.refl (n/v).log2)
      constructor
      · rw [pow_add, Nat.mul_comm]
        exact (Nat.le_div_iff_mul_le vp).mp lo
      · rw [Nat.add_assoc, pow_add, Nat.mul_comm]
        exact (Nat.div_lt_iff_lt_mul vp).mp hi

def fastLog (n : Nat) :=
  if n<2 then 0 else if n<256 then boundedLog 3 n else
  if n<65536 then boundedLog 4 n else if n<2^32 then boundedLog 5 n else
  if n<2^64 then boundedLog 6 n else if n<2^128 then boundedLog 7 n else n.log2

theorem fastLog_eq (n : Nat) : fastLog n = n.log2 := by
  unfold fastLog
  split
  · rename_i small
    interval_cases n <;> rfl
  · repeat' first | split
    all_goals first | rfl | apply boundedLog_eq <;> assumption
end ResidueRepair
namespace PP77FastVal
open OMA.ElevenCensusReplay

theorem gcd_valuation (k n : Nat) :
    2^(valuation 2 k n) = n.gcd (2^k) := by
  induction k generalizing n with
  | zero => simp [valuation]
  | succ k ih =>
    by_cases e : n%2=0
    · have twice : n=2*(n/2) := by omega
      calc
        2^(valuation 2 (k+1) n) = 2*(2^(valuation 2 k (n/2))) := by
          simp only [valuation,if_pos e,pow_add,pow_one]
        _ = 2*((n/2).gcd (2^k)) := by rw [ih]
        _ = (2*(n/2)).gcd (2*2^k) := (Nat.gcd_mul_left ..).symm
        _ = n.gcd (2^(k+1)) := by rw [←twice, pow_succ']
    · have co : n.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
      simp only [valuation,if_neg e,pow_zero]
      exact (co.pow_right (k+1)).gcd_eq_one.symm

theorem log_gcd_valuation (k n : Nat) :
    (n.gcd (2^k)).log2 = valuation 2 k n := by
  rw [←gcd_valuation,Nat.log2_two_pow]
end PP77FastVal

namespace OMA.ElevenCensusReplay
def afterReference (s : Node) (p : ℕ) : Node :=
  let k := valuation 2 128 (p+1)
  let j := valuation 3 128 (p+1)
  let d := (p+1)/2^k
  ⟨(s.openPrimes.filter (fun r => (p+1)%r != 0)) ++ [p], s.parts.erase j,
    s.denominator/d*p, s.twos+k, p+1⟩

def after (s : Node) (p : ℕ) : Node :=
  let two := (p+1).gcd (2^128)
  let j := valuation 3 128 (p+1)
  ⟨(s.openPrimes.filter (fun r => (p+1)%r != 0)) ++ [p], s.parts.erase j,
    s.denominator/((p+1)/two)*p, s.twos+ResidueRepair.fastLog two, p+1⟩

theorem after_eq_reference (s : Node) (p : Nat) : after s p = afterReference s p := by
  dsimp only [after,afterReference]
  rw [ResidueRepair.fastLog_eq,PP77FastVal.log_gcd_valuation,←PP77FastVal.gcd_valuation]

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
  rw [after_eq_reference]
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
  have nextSum : ((afterReference s p).parts).sum = s.parts.sum-cost p := by
    simpa only [afterReference,v3] using erase_sum r hp
  have nextOpens : (afterReference s p).openPrimes.toFinset = insert p (s.openPrimes.toFinset \ used p) := openSet
  have nextTwos : (afterReference s p).twos = s.twos+(p+1).factorization 2 := by simp only [afterReference,v2]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [nextTwos,nextSum,nextOpens] using step
  · rw [nextSum,nextOpens]
    simpa only [afterReference,v2,dEq,r.den] using denStep
  · change (s.openPrimes.filter keep ++ [p]).Nodup
    rw [List.nodup_append_comm]
    simp only [List.singleton_append,List.nodup_cons,List.mem_filter,not_and]
    exact ⟨fun hx => (Finset.disjoint_left.mp r.state.disjoint (List.mem_toFinset.mpr hx) hp).elim,
      r.nodup.filter keep⟩
  · exact fun h => r.noZero (List.mem_of_mem_erase h)
  · intro j hj
    simp only [afterReference,v3,List.count_erase,beq_iff_eq,r.counts j hj,erase_count hp]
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

namespace OrderedHeights
open OMA.ElevenCensusReplay OMA.ElevenParentRapid

def reject (p : Nat) : Bool :=
  bif (661).blt p then excludesComposite p else parentReject p

theorem reject_eq (p : Nat) : reject p = parentReject p := by
  unfold reject
  cases e : Nat.blt 661 p with
  | false => rfl
  | true =>
    have large : 661<p := Nat.blt_eq.mp e
    have no : (excluded true).contains p = false := by
      apply Bool.eq_false_iff.mpr
      intro m
      have mem := List.contains_iff_mem.mp m
      simp [excluded] at mem
      omega
    simp only [cond_true,parentReject,no,Bool.false_or]

private theorem flat (f : Nat→Nat) (p z : Nat) (ts : List Nat)
    (bound : ∀t∈ts,z≤2*t*p-1) : PP77DeepHeight.scan f p ts z=z := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [PP77DeepHeight.scan,if_pos (bound t List.mem_cons_self)]
    exact ih (fun k hk=>bound k (List.mem_cons_of_mem t hk))

def scan (eval : Nat→Nat) (p : Nat) : List Nat → Nat → Nat
  | [],cap => cap
  | t::ts,cap =>
    let q:=2*t*p-1
    bif cap.ble q then cap else
    bif reject q then scan eval p ts cap else
      scan eval p ts (min (eval q) cap)

theorem scan_eq (f : Nat→Nat) (p : Nat) (ts : List Nat) (ordered : ts.Pairwise (·≤·)) (cap : Nat) :
    scan f p ts cap = PP77DeepHeight.scan f p ts cap := by
  induction ts generalizing cap with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨rest,sorted⟩ := List.pairwise_cons.mp ordered
    by_cases h : cap≤2*t*p-1
    · have all (j) (hj : j∈ts) : cap≤2*j*p-1 := by
        have step := Nat.mul_le_mul_right p (Nat.mul_le_mul_left 2 (rest j hj))
        omega
      simp only [scan,PP77DeepHeight.scan,show cap.ble (2*t*p-1) = true from Nat.ble_eq.mpr h,
        if_pos h,cond_true,flat f p cap ts all]
    · have no : cap.ble (2*t*p-1)=false := Bool.eq_false_iff.mpr (fun e=>h (Nat.ble_eq.mp e))
      simp only [scan,PP77DeepHeight.scan,no,if_neg h,cond_false,reject_eq]
      cases parentReject (2*t*p-1) <;> exact ih sorted _

def efficient (rem : Bool) : Nat → Nat → Nat
  | 0,p => p
  | k+1,p => PP77DeepHeight.liftHeight p (scan (efficient rem k) p (factors rem) (46*p-1))

theorem efficient_eq (rem : Bool) (k p : Nat) : efficient rem k p = PP77DeepHeight.efficient rem k p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [efficient,PP77DeepHeight.efficient,scan_eq _ _ _ (by cases rem <;> decide),funext ih]
end OrderedHeights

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
def table : Tree := (.branch 16777183 32156268 28583349 (.branch 1048447 1377959 1321330 (.branch 393143 753525 753525 (.branch 113647 217824 217824 (.branch 24571 47095 47095 (.branch 127 244 215 (.branch 7 9 9 (.branch 3 6 5 .nil .nil) (.branch 31 39 39 .nil .nil)) (.branch 18047 33885 33885 (.branch 8191 10765 10765 .nil .nil) .nil)) (.branch 56767 108804 96121 (.branch 36857 65524 65524 (.branch 35327 56036 56036 .nil .nil) .nil) (.branch 94207 180564 160501 (.branch 83471 159987 159987 .nil .nil) .nil))) (.branch 253951 333764 331691 (.branch 190207 364564 324057 (.branch 141311 270847 270847 (.branch 131071 251220 251220 .nil .nil) (.branch 144383 209185 206877 .nil .nil)) (.branch 207551 397807 397807 (.branch 196583 369095 369095 .nil .nil) .nil)) (.branch 288383 457435 452612 (.branch 282577 541606 541606 (.branch 262111 344488 340036 .nil .nil) .nil) (.branch 288767 553471 553471 (.branch 288751 553440 553440 .nil .nil) .nil)))) (.branch 730111 1399380 1399380 (.branch 565247 1083391 1083391 (.branch 553471 1060820 1060820 (.branch 524221 1004757 976136 (.branch 445183 853268 853268 .nil .nil) (.branch 524287 689063 660745 .nil .nil)) (.branch 565241 1083379 1083379 (.branch 565183 1083268 1083268 .nil .nil) .nil)) (.branch 577531 759040 748350 (.branch 576703 1105348 922725 (.branch 576671 1105287 1086288 .nil .nil) .nil) (.branch 681931 1307035 1307035 (.branch 589711 650715 650715 .nil .nil) .nil))) (.branch 786431 1507327 1442226 (.branch 761623 1459778 1459778 (.branch 761087 1207242 1159752 (.branch 745231 1422802 1371225 .nil .nil) .nil) (.branch 786271 1507020 1486376 (.branch 770047 1475924 1311932 .nil .nil) .nil)) (.branch 909151 1742540 1742540 (.branch 908287 1740884 1547452 (.branch 830111 1591047 1588518 .nil .nil) .nil) (.branch 1015423 1796518 1796518 (.branch 909247 1742724 1549088 .nil .nil) .nil))))) (.branch 2282207 3620053 3477649 (.branch 1491967 2859604 2441401 (.branch 1173343 2056144 2056144 (.branch 1153531 2210935 2113788 (.branch 1117471 2141820 2141820 (.branch 1048573 2009765 1786458 .nil .nil) (.branch 1153343 2210575 2210575 .nil .nil)) (.branch 1155071 1832182 1781314 (.branch 1155061 2213867 2125313 .nil .nil) .nil)) (.branch 1363727 2613811 2509258 (.branch 1362407 2611281 2611281 (.branch 1179421 1507038 1504643 .nil .nil) .nil) (.branch 1491403 2638636 2540909 (.branch 1363847 2614041 2614041 .nil .nil) .nil))) (.branch 1816543 3481708 3094851 (.branch 1660367 3182371 2737704 (.branch 1572607 3014164 2667669 (.branch 1521983 2414180 2414180 .nil .nil) .nil) (.branch 1695467 2456425 2393600 (.branch 1694207 3247231 3247231 .nil .nil) .nil)) (.branch 2096893 4019045 3572485 (.branch 2031103 3593490 3593490 (.branch 2029567 3890004 3457781 .nil .nil) .nil) (.branch 2260967 4333521 4333521 (.branch 2259967 4331604 3850314 .nil .nil) .nil)))) (.branch 4620281 8855539 8855539 (.branch 3042943 5832308 5832308 (.branch 2613901 5009977 5009977 (.branch 2358911 4521247 4340397 (.branch 2282303 4374415 3888368 .nil .nil) (.branch 2610583 4574736 4574736 .nil .nil)) (.branch 2727727 5228144 5228144 (.branch 2727407 3951519 3927466 .nil .nil) .nil)) (.branch 3145721 6029299 5693240 (.branch 3145327 6028544 6028544 (.branch 3079627 5902619 5902619 .nil .nil) .nil) (.branch 4619441 8853929 8853929 (.branch 4194271 7420634 7254955 .nil .nil) .nil))) (.branch 6930047 13282591 11806747 (.branch 6290681 12057139 12057139 (.branch 4717631 9042127 9042127 (.branch 4620283 8855543 7781529 .nil .nil) .nil) (.branch 6930023 13282545 13282545 (.branch 6291437 12058588 12058588 .nil .nil) .nil)) (.branch 9435641 18084979 17715898 (.branch 9435263 18084255 18084255 (.branch 9239071 17708220 17708220 .nil .nil) .nil) (.branch 13860047 26565091 26565091 (.branch 12581357 24114268 24114268 .nil .nil) .nil)))))) (.branch 3153731551 5579678898 5579678898 (.branch 295644191 566651367 552581017 (.branch 100646911 192906580 190264024 (.branch 37741007 59865046 59865046 (.branch 33548287 64300884 64300884 (.branch 25161727 48226644 48226644 (.branch 18480127 35420244 35420244 .nil .nil) (.branch 27720191 53130367 53130367 .nil .nil)) (.branch 36962047 70843924 70843924 (.branch 33554167 64312154 55454791 .nil .nil) .nil)) (.branch 67108351 118730160 118730160 (.branch 37741567 72338004 72338004 (.branch 37741471 72337820 70429009 .nil .nil) .nil) (.branch 98554111 129528260 129528260 (.branch 73924511 141688647 141688647 .nil .nil) .nil))) (.branch 150964031 289347727 289347727 (.branch 147847807 283374964 251888857 (.branch 100663097 192937603 192937603 (.branch 100650623 188976680 188976680 .nil .nil) .nil) (.branch 147848191 283375700 279493841 (.branch 147848087 274268915 274268915 .nil .nil) .nil)) (.branch 197096191 377767700 377767700 (.branch 150966271 289352020 289352020 (.branch 150964223 289348095 257198306 .nil .nil) .nil) (.branch 201326143 385875108 385875108 (.branch 201325001 319343105 319343105 .nil .nil) .nil)))) (.branch 1073733343 2057988908 2057988908 (.branch 591291907 1133309489 1133309489 (.branch 402650111 771746047 771746047 (.branch 301928447 566886064 566886064 (.branch 295644287 566651551 503690267 .nil .nil) (.branch 402603647 771656991 685917325 .nil .nil)) (.branch 536866807 1028994714 1028994714 (.branch 402651967 771749604 681791061 .nil .nil) .nil)) (.branch 805300007 1543491681 1368297357 (.branch 805300003 1543491673 1543491673 (.branch 805203967 1543307604 1543307604 .nil .nil) .nil) (.branch 805304831 1543500927 1543500927 (.branch 805300211 1543492072 1543492072 .nil .nil) .nil))) (.branch 1610416127 2554453167 2484642025 (.branch 1577046271 2015114679 2011912850 (.branch 1576865791 3010566076 3010566076 (.branch 1182728191 2266895700 2266895700 .nil .nil) .nil) (.branch 1610407423 3086614228 3086614228 (.branch 1610283007 3086375764 3086375764 .nil .nil) .nil)) (.branch 2147477503 4115998548 4115998548 (.branch 2147205121 4115476482 4115476482 (.branch 1610600063 3086983455 3086983455 .nil .nil) .nil) (.branch 3153539071 5579338357 5579338357 (.branch 2147483647 4116010324 4116010324 .nil .nil) .nil))))) (.branch 51539200463 98783467555 98783467555 (.branch 8588877823 16462015828 16462015828 (.branch 4730212351 9066240340 9066240340 (.branch 3221200127 6173966911 6173966911 (.branch 3220676611 4115309003 4115309003 (.branch 3154110403 6045378273 5347365981 .nil .nil) (.branch 3220827647 5882206323 5870875711 .nil .nil)) (.branch 4294148101 8198425428 8198425428 (.branch 3221219327 5109520312 5109520312 .nil .nil) .nil)) (.branch 6441664507 12346523639 10927221468 (.branch 6441271103 12345769615 12176649483 (.branch 4731168703 9068073348 9068073348 .nil .nil) .nil) (.branch 6442432511 10219030880 10219030880 (.branch 6442431487 8467195668 8467195668 .nil .nil) .nil))) (.branch 25229852671 33159234939 33159234939 (.branch 12882796543 24692026708 21948468185 (.branch 12879921631 24686516460 24672238544 (.branch 12614156287 24177132884 23170089890 .nil .nil) .nil) (.branch 12883310591 24693011967 24693011967 (.branch 12882804607 24692042164 24670626689 .nil .nil) .nil)) (.branch 25769752831 49199839387 48715423160 (.branch 25769730047 36650282733 36650282733 (.branch 25769730043 49391982583 49391982583 .nil .nil) .nil) (.branch 50465480671 89285081187 89285081187 (.branch 50456625151 96708531540 96708531540 .nil .nil) .nil)))) (.branch 274842779647 526781994324 505710714551 (.branch 137437872127 263422588244 227142830581 (.branch 103058112511 182333583674 182333583674 (.branch 68718952447 131711325524 131711325524 (.branch 51539607551 98784247807 98784247807 .nil .nil) (.branch 100931600383 176870614005 176706996415 .nil .nil)) (.branch 137422045183 240815774416 240815774416 (.branch 103078428671 197566988287 197566988287 .nil .nil) .nil)) (.branch 206156857343 387070017869 387070017869 (.branch 206156853887 395133969951 395133969951 (.branch 206116487167 395056600404 395056600404 .nil .nil) .nil) (.branch 206158430111 395136991047 395136991047 (.branch 206157807103 395135796948 395135796948 .nil .nil) .nil))) (.branch 2199006445567 4214762354004 4214762354004 (.branch 824633720831 1580547964927 1580547964927 (.branch 412316045311 790272420180 758661523373 (.branch 412249747423 790145349228 790145349228 .nil .nil) .nil) (.branch 1614905606143 3095235745108 3093445556707 (.branch 1099503239167 2107381208404 2107381208404 .nil .nil) .nil)) (.branch 26388279066623 50577534877695 44957808780173 (.branch 8796067856383 16859130058068 16859130058068 (.branch 3298534881791 6322191856767 6322191856767 .nil .nil) .nil) (.branch 2305843009213693951 4419532434326246740 4358990894129996784 (.branch 70359751589887 134856190547284 134856190547284 .nil .nil) .nil)))))))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem correct : checked table=true := by decide +kernel
end Memo

def fast (s : Node) (p : Nat) : Nat :=
  if enabled s then
    if p<2 then effective 3 s p else
    match Memo.lookup p Memo.table with
    | none => OrderedHeights.efficient (!s.parts.isEmpty) 3 p
    | some (u,v) => if s.parts.isEmpty then u else v
  else p

theorem fast_eq (s : Node) (p : Nat) : fast s p=effective 3 s p := by
  unfold fast
  simp only [OrderedHeights.efficient_eq]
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

private def B0 : Cache := (row 131071 50 [5,9,19,23,45,49] (row 31231 45 [45] (row 24571 52 [5,23,35,49] (row 18541 37 [7,9,13,15,17,23,27,29,37] (leaf 18429 29 [1,7,19,20]) .nil) (row 28029 36 [5,7,25] (row 26931 25 [1,3,6,18,25] (leaf 24573 20 [3,16]) .nil) (leaf 28031 38 [6,10,14,30,38]))) (row 73327 49 [] (row 48767 40 [6,26,40] (row 36857 42 [4,10,12,18,28,30,36] (row 36551 33 [2,6] (leaf 34953 28 [10,19]) (leaf 36671 34 [2,14,22,30])) (row 46831 30 [13,19] (leaf 41169 26 [4,9,12,21]) .nil)) (row 71581 47 [5,7,11,31] (row 49143 27 [3,23,24] .nil (leaf 53861 29 [2])) (leaf 73091 37 [2]))) (row 92903 39 [10,12,14,22,28,34] (row 73713 23 [6,7,11,12,15,22] .nil (leaf 91697 24 [2])) (row 111179 38 [] (leaf 106867 23 []) .nil)))) (row 149503 50 [23] (row 144383 50 [2,8,10,22,38] (row 137569 26 [7,9,15,17] .nil (leaf 142423 25 [])) (row 146683 41 [3,7,15,19,35] (row 146191 36 [1,23,33] .nil (leaf 146203 31 [11])) .nil)) (leaf 183487 39 [1,9,17,21])))
private def B1 : Cache := (row 18273 27 [2,4,10,15,16,24] (row 9343 53 [15] (row 8191 50 [1,5,7,37,41] .nil (row 8977 51 [] (leaf 8601 22 [2,17]) (leaf 9137 44 [4,6,12,16]))) (row 16381 52 [11,43,47] (row 13723 53 [35,39,47] (row 11651 52 [] (leaf 11467 40 []) .nil) (row 15607 45 [5] (row 13943 43 [4,6,12,18,38,42] (leaf 13749 25 [4,8,19,20]) .nil) .nil)) (leaf 18047 41 [4,10,16,22,26,28,40]))) B0)
private def B2 : Cache := (row 6143 55 [2,8,12,14,38,42] (row 127 55 [25] (row 47 61 [4,14] (row 1 64 [1,2,3,5,7,13,17,19,31,61] .nil (leaf 3 53 [1,2,3,4,6,7,11,18,34,38,43])) (row 61 61 [3,5,9,13,17,19,25,39] .nil (leaf 73 59 [7,11,19]))) (row 1523 55 [2,14,24] (row 191 62 [] (row 141 36 [1,2,7,10,11,13] .nil (leaf 183 36 [4,11,22,31])) (row 573 45 [3,6,14,32,35] (row 219 34 [7] .nil (leaf 381 30 [1,2,7,9,11,17,21,27])) .nil)) (row 4583 54 [4,6,12,20,42,54] (row 2927 34 [4,32] (row 2867 42 [2,6,14,18,20,32] (leaf 1951 42 [3,7,11,17,21,23,27,29,33]) .nil) (row 3431 42 [2] .nil (row 4453 43 [7,35] .nil (leaf 4569 25 [1,3,9,11,25])))) (row 6091 48 [5,11,19,23,29,43] (leaf 5969 46 [28,36]) .nil)))) B1)
private def B3 : Cache := (row 293311 44 [9,21,29] (row 262111 49 [1,21,31] (row 219983 29 [8,22] (row 215401 34 [] (row 196583 37 [4,12,24,36] (leaf 195071 33 [6,22]) (leaf 209291 33 [])) (row 215447 38 [14] (leaf 215443 37 []) .nil)) (row 223087 45 [9,17] .nil (row 249727 44 [9,13] (leaf 247777 32 [5,25]) .nil))) (row 288721 41 [5,41] (row 286277 41 [2,8,14,18,30,38,40] (leaf 279563 42 [12]) .nil) (row 288767 40 [12,22,28,36,40] (leaf 288751 48 [35]) (row 292367 37 [6,18] (row 292363 36 [35] (leaf 290893 34 [19,31]) .nil) (leaf 292381 38 [13,21,25]))))) (row 439121 41 [2,18] (row 374723 43 [6,12,18,24,42] (row 366973 40 [7,23,31] (row 334559 42 [] .nil (leaf 366787 28 [5])) (leaf 371551 41 [7,13,15])) (row 384977 38 [8,12,16,24] (leaf 374783 35 [4,6,22]) (row 393213 25 [10,18,19] (leaf 393143 43 [28,34]) (leaf 429439 36 [1,19])))) (row 499711 41 [7,27,31,33] (row 448509 23 [8,9,23] (row 444643 41 [] .nil (leaf 448439 35 [12,16])) (row 499423 43 [7] .nil (leaf 499651 35 [13,17,25,27,29]))) .nil)))
private def B4 : Cache := (row 524221 41 [19,27] B3 (row 769907 47 [2,8,12,14,16,20,34,38] (row 524287 47 [1,5,29] .nil (row 577531 32 [1,29] (row 569923 38 [] (row 547597 31 [13] .nil (row 559057 27 [1] (leaf 557357 28 [28]) .nil)) (leaf 569983 37 [31])) (row 589711 30 [1,9] (row 582041 41 [22] .nil (row 584733 24 [10,12,18] .nil (leaf 584767 32 []))) (row 658703 36 [4,8,12,18] (row 597943 34 [] .nil (leaf 655321 23 [9,15])) (leaf 733529 40 [20]))))) (row 786271 45 [11,17,25] (row 770047 44 [17,21] .nil (row 780161 26 [2,6] .nil (leaf 780287 26 [8,18]))) (row 837103 28 [11,19] (row 786431 45 [] (leaf 786333 35 [7,15,22]) (leaf 837091 31 [1,11,25,27])) (row 896927 45 [2,20] (row 892351 39 [7,33] (row 850523 29 [28] .nil (leaf 871427 28 [8,18])) .nil) (row 999241 33 [5,9] .nil (leaf 1040257 37 [17])))))))
private def B5 : Cache := (row 1186561 42 [13,17,23,25] (row 1048573 46 [11,23] .nil (row 1163381 39 [34] (row 1154837 36 [12,18,28] (row 1100921 23 [2,10] (row 1100867 33 [8,28] .nil (leaf 1100919 20 [13])) (row 1145107 35 [1,17] (leaf 1118113 26 [11]) .nil)) (row 1155071 43 [2] (leaf 1155061 39 [7,37]) .nil)) (row 1173313 47 [7] .nil (row 1173463 34 [] .nil (leaf 1179421 34 [1,5,29]))))) (row 1572607 44 [13] (row 1467857 28 [14,18,20] (row 1195813 37 [7,23] .nil (row 1317431 33 [2,18] (leaf 1317363 19 [3,6,16,19]) (leaf 1317457 32 [25]))) (row 1564481 41 [22] (row 1498831 34 [5,7,21] .nil (leaf 1499133 18 [10])) .nil)) (row 1784513 46 [18,24,42] (row 1756483 41 [23,35] (row 1723583 31 [] (row 1572861 22 [1,9,11,19] (leaf 1572663 20 [20]) (row 1674181 25 [1,19] .nil (leaf 1709769 15 [8,12]))) (row 1742821 27 [1,9] (leaf 1732279 36 [3,27,31,33]) (leaf 1745167 36 []))) .nil) (row 1793683 34 [3,11] .nil (leaf 1793983 38 [3])))))
private def B6 : Cache := (row 6291437 39 [6,10,18] (row 5269723 32 [3,15] (row 4693061 39 [18] (row 4620281 42 [] (row 4457821 21 [17] (leaf 4366441 31 [3,7,15]) (row 4472947 29 [] (leaf 4458551 20 [2]) .nil)) (row 4620283 37 [31] .nil (leaf 4680839 35 [12]))) (row 5225413 30 [] (row 4717821 20 [1,9,13] (leaf 4717631 27 []) .nil) (leaf 5269449 18 [5,9,12,17]))) (row 6160337 41 [8] (row 5353539 27 [1,9,25] (row 5352871 30 [9,11,19] (leaf 5335643 21 [8,10]) .nil) (row 5965121 37 [] (leaf 5353921 29 []) (leaf 5996527 40 [5,9,21,29]))) (row 6290679 16 [1,9,11] (leaf 6241033 31 []) (leaf 6290681 30 [26])))) (row 7995391 38 [1,5,11,19,21] (row 7026641 31 [] (row 6979909 32 [17,23] (row 6781919 33 [] .nil (leaf 6870977 22 [])) .nil) (row 7995331 36 [5,23,35] (row 7039687 21 [9] .nil (leaf 7928863 31 [19])) .nil)) (row 9160817 43 [4,10,40] (row 9119683 32 [3,7,11] (row 8807363 25 [4] .nil (row 8944721 23 [] (leaf 8941433 27 [8,18,24]) .nil)) .nil) (leaf 9162367 33 []))))
private def B7 : Cache := (row 4194271 56 [3,15] (row 2621093 38 [6,8,10] (row 2096893 41 [] (leaf 2080387 37 [5,13]) (row 2290591 38 [7,19] (row 2279863 27 [3,23] (leaf 2190197 32 [12]) (leaf 2290213 39 [27])) (row 2310141 22 [1,5,22] (row 2292049 34 [3,15] (leaf 2291969 26 [8]) .nil) (row 2358841 34 [3,15] (leaf 2358813 22 [4,6,15]) (leaf 2358911 37 []))))) (row 3145719 28 [1,11,13] (row 3128771 37 [] (row 3120517 35 [1] (row 3079627 36 [] (leaf 2676983 26 []) .nil) (leaf 3121087 34 [])) (row 3145341 21 [1,7,18,21] (leaf 3145327 30 [9]) .nil)) (row 3519743 28 [18] (row 3446369 42 [4,20] (row 3145721 43 [6,30] .nil (leaf 3435277 28 [1])) (row 3446977 30 [9] .nil (leaf 3490143 17 [3,6,10]))) (row 3587707 35 [5,17] (row 3519939 20 [4,5,7,11,12] .nil (leaf 3559937 28 [2,4,20])) (row 3587711 33 [] .nil (leaf 3995647 35 [])))))) B6)
private def B8 : Cache := (row 1982089 37 [] B5 B7)
private def B9 : Cache := (row 1048447 48 [1,13,17] B4 B8)
private def B10 : Cache := (row 194911 55 [7,25,37,51] B2 B9)
private def B11 : Cache := (row 12474367 40 [17,25] (row 10707077 32 [4,6,14,20,26,28] (row 9568183 37 [] (row 9388031 36 [] (row 9355789 24 [] (leaf 9312529 35 []) .nil) (leaf 9435263 35 [6,8,12,16,24,30])) (row 10538903 30 [12,24,26] (leaf 10485089 31 [24]) (row 10539247 25 [5,17,21] .nil (leaf 10539959 22 [])))) (row 12319217 39 [8] (row 11889571 40 [13,19,31] (row 11737169 35 [4,20] (leaf 10707859 22 [11]) (leaf 11737183 35 [11])) .nil) .nil)) (row 15988771 33 [] (row 13960381 20 [] (row 13741061 27 [2,14,22] (row 12582813 19 [7,8,18] (row 12581357 37 [20] (leaf 12474893 25 []) .nil) (row 13394551 25 [1,9] (leaf 13139461 23 [1,3,19]) .nil)) (row 13785617 29 [6,8,10,28] (row 13741249 25 [17] .nil (leaf 13741907 26 [6])) .nil)) (row 14228503 32 [] .nil (row 14351863 26 [] (row 14229389 25 [8,20] .nil (leaf 14349463 28 [])) (leaf 15724273 25 [15])))) (row 15990781 46 [] .nil (leaf 16646017 29 [1,9]))))
private def B12 : Cache := (row 16777183 46 [] B11 (row 24948607 46 [5,41] (row 21078527 32 [4,8,20,26] (row 18771967 41 [5,9,33] (row 18477721 33 [7,17] (row 17614801 29 [5,17] (row 17611981 26 [15] .nil (leaf 17614787 26 [16])) (row 18228193 29 [15] (leaf 17891971 26 [25]) .nil)) (row 18480127 33 [] .nil (row 18711551 33 [6] (leaf 18711487 27 [21]) .nil))) (row 19134103 37 [7] (row 18775423 27 [] .nil (leaf 18870727 28 [])) (row 21076633 25 [23] (leaf 20408099 31 [4]) .nil))) (row 24638387 28 [] (row 23486417 34 [2,18] (row 21411703 31 [15,27,31] (leaf 21078823 40 [19]) (leaf 23472881 27 [10,14])) (row 23982271 43 [1,9,17,23] .nil (leaf 23986111 36 [3]))) (row 24641489 34 [] .nil (leaf 24948263 41 [2])))) (row 25034561 37 [18] (leaf 24952831 37 [23]) .nil)))
private def B13 : Cache := (row 49891381 34 [11] (row 42818969 35 [12] (row 37741567 37 [] (row 37421633 25 [18] (row 37250497 26 [] .nil (leaf 37417013 32 [8])) (row 37539353 27 [2,4,20] (leaf 37425151 30 [1]) (row 37741007 27 [2] (leaf 37547353 29 [23]) (leaf 37741471 32 [7,13,21,27])))) (row 38273023 37 [19,23] (row 38272951 39 [5,7,15,21,25,27,33] (leaf 38268133 26 []) .nil) (row 42155569 40 [7,11] .nil (leaf 42157783 25 [23])))) (row 49277009 35 [] (row 46972867 34 [9,29] (row 46972543 33 [7] (leaf 46964327 25 [6,18]) .nil) (row 47962531 28 [23] (row 46972927 28 [25] .nil (leaf 47558527 27 [])) (row 47972291 29 [6] (leaf 47964541 26 [13,21]) (row 47972343 25 [2,3,14] .nil (leaf 48892079 31 [8]))))) (leaf 49282931 36 [18]))) (row 56213431 31 [1,11,31] (row 50317313 31 [] (leaf 50063201 41 [18]) (row 55151441 27 [6,22] (row 55145711 32 [10] (row 50331549 29 [1,16,24,25] .nil (row 55141903 29 [27] (leaf 54712547 25 [8]) .nil)) .nil) (row 55768367 30 [2,8,14,20] (leaf 55154497 30 [1,5,13]) (row 55842097 29 [] (leaf 55841333 28 [10,16,28]) (leaf 56203211 27 []))))) (row 57394049 35 [16] (row 56908213 35 [7,31] .nil (leaf 57110527 26 [13])) (row 63955267 30 [] (row 63426721 36 [] (row 57397783 25 [3] .nil (leaf 57409463 28 [2,8,12])) (leaf 63926143 35 [7])) (leaf 63962953 37 [3])))))
private def B14 : Cache := (row 37228001 45 [18] (row 33548287 46 [37] (row 28555073 33 [10,14,22] (row 27577153 28 [3] (row 26789029 32 [] (leaf 26786381 25 [14]) (row 27355927 26 [5] (leaf 27354779 25 [8]) (leaf 27484049 25 [4]))) (row 27915053 35 [6,24,32] .nil (leaf 28153369 26 [3,5]))) (row 31981567 40 [] (row 31977481 29 [5,11,23,29] (row 31715329 37 [31] (leaf 28703743 31 [11,23]) (row 31975711 28 [7,19] (leaf 31959331 21 [1,5,11,13,15,19,21]) .nil)) (leaf 31981507 29 [5])) (row 33288097 26 [] .nil (leaf 33292033 33 [23])))) (row 33554167 46 [5] .nil (row 36954737 34 [14] (row 36478903 28 [11] (row 35046017 30 [24] .nil (leaf 35791871 28 [2,18])) (leaf 36671377 29 [5,17])) (row 36962257 37 [] (leaf 36962047 37 []) .nil)))) B13)
private def B15 : Cache := (row 25161727 45 [41,45] B12 B14)
private def B16 : Cache := (row 76528513 35 [3,19] (row 67108351 41 [3,15] (row 66584449 35 [23] (row 66576067 27 [5] (leaf 66572383 26 []) .nil) .nil) (row 73912529 39 [36] (row 71572093 33 [] (row 70966241 25 [] (row 70091843 32 [14,16,24] (leaf 69845497 26 [5]) .nil) (leaf 71526881 25 [])) (row 73286911 28 [1,7,9] (row 72944593 24 [] (leaf 71583553 26 []) (leaf 72957463 38 [])) (leaf 73530607 30 [5]))) (row 75074123 34 [4,28] (row 74845821 25 [7] (leaf 73924511 31 [6,22,26]) (leaf 74850301 26 [5])) (row 75103683 16 [2] (leaf 75090313 26 []) .nil)))) (row 95929027 33 [1,9,17,21] (row 83872111 32 [] (row 76545829 34 [3,15,19,29] (leaf 76536631 30 [9]) (row 83586793 27 [7,11,23] (row 82709401 26 [7,13,25] (leaf 82022849 28 []) .nil) .nil)) (row 93945667 33 [5,21] (row 85665219 15 [13] (row 84317201 21 [6] (leaf 84300389 29 []) (leaf 85366991 31 [2,6])) (row 93926197 21 [1,5,17] (leaf 93158183 24 [4,6,8]) (leaf 93945343 38 [15]))) (row 95444801 34 [] (leaf 95433341 25 []) .nil))) (row 99856417 31 [] (row 98553971 25 [14,22] (row 97795969 35 [1,7,15] (row 95944701 16 [5,15] (leaf 95944691 36 [34]) (leaf 97778189 31 [])) .nil) (row 99776671 33 [5] (leaf 98554111 30 [1,5,9]) (leaf 99793051 40 []))) (row 100126211 33 [2,10,26,30] (leaf 99876737 27 []) .nil))))
private def B17 : Cache := (row 133152769 35 [5,11,23,25] (row 111677021 38 [10] (row 100646911 39 [7,31] (row 100628483 30 [14,18,20,26] .nil (leaf 100644861 17 [6])) (row 108855293 30 [2,20,26] (row 100662501 17 [1,3,15] (leaf 100650623 34 [4,6,18,28]) (row 100663097 33 [8,12] .nil (leaf 107136181 22 [1,9,11,19,21]))) (row 109924277 26 [14,16] .nil (leaf 110308993 30 [15,27])))) (row 127910473 35 [7] (row 114220927 46 [9] (row 112426861 33 [1,5,25] (row 111690497 24 [24] (leaf 111684003 13 []) (leaf 112405093 24 [3,15])) (row 114220543 29 [3] (leaf 112608893 25 [6,12]) .nil)) (row 114806623 43 [11] (leaf 114800311 27 [1,17,19,27]) (row 125812273 28 [15,27] (leaf 114818303 26 [4,8]) (leaf 127836937 29 [])))) (leaf 127926013 40 [7,23,35]))) (row 147078977 36 [2] (row 146573071 32 [1,11,19] (row 133168771 35 [11] .nil (leaf 145816201 30 [3,9,13,19])) (row 146664299 30 [] (row 146597887 26 [] (leaf 146573821 29 []) .nil) (leaf 147052237 29 [5]))) (row 150177761 34 [] (row 149661961 27 [11,17,23] (row 147848191 31 [] (row 147822977 28 [2,10] .nil (leaf 147847807 26 [])) (leaf 147848887 24 [])) (row 150175231 34 [11,33] (row 150157411 27 [1,9] (leaf 149673197 29 [6]) .nil) .nil)) (row 150184063 35 [7] .nil (leaf 150189603 27 [11,18,26])))))
private def B18 : Cache := (row 100138817 37 [12,16,22] B16 B17)
private def B19 : Cache := (row 255852511 34 [1,25] (row 227693069 26 [] (row 220573867 23 [] (row 201325053 14 [2,12] (row 201261061 28 [17,19] .nil (leaf 201325001 29 [2])) (row 201326143 35 [35] .nil (row 218715437 28 [6,16,18,24] (leaf 210228509 22 [4]) .nil))) (row 220618561 31 [3,9] (row 220617223 29 [11] (leaf 220616651 31 [2,30]) .nil) (row 224853721 28 [1,17] (row 223073341 20 [1,7] .nil (leaf 224812771 25 [25])) (leaf 225226951 26 [5,17])))) (row 255658267 26 [] (row 229566853 27 [19] (leaf 228400283 29 [16]) (row 229636607 31 [6,8,14,26] (leaf 229600621 25 [1,5,15]) (row 251584937 24 [] (leaf 229637851 26 [1]) .nil))) (row 255850531 28 [7] (row 255813121 31 [5] (leaf 255721471 34 [1,33]) .nil) (leaf 255850591 25 [1,5,17,21])))) (row 300367937 35 [16] (row 293146141 26 [1] (row 280360687 19 [5] (leaf 266305411 20 [1,17,19]) (row 286276721 23 [10,18] .nil (leaf 291791233 23 []))) (row 295697539 27 [] (row 295627907 24 [4,10] (leaf 293195647 24 [1,21]) (leaf 295662007 22 [])) (row 300314821 27 [1,13,19] (leaf 299572807 23 []) .nil))) (leaf 301928447 25 [4])))
private def B20 : Cache := (row 200277443 35 [4] (row 191888887 27 [5,25] (row 168622229 29 [8] (row 153047683 33 [] (row 150964031 28 [] (leaf 150964027 30 []) (row 150966271 25 [5] (leaf 150964223 30 [6]) .nil)) (row 153064063 30 [3,7,11,15] .nil (row 167749951 33 [19,33] (leaf 167213143 29 [3]) (leaf 168613121 25 [6])))) (row 171313057 32 [] (row 168622417 27 [1,5,17] (leaf 168622367 35 []) (leaf 168627967 29 [])) (row 190228021 31 [5,15,21] (row 172182147 16 [8,12] (leaf 171313231 29 [15]) (leaf 187857247 28 [9])) (row 191850367 31 [] (leaf 190855031 24 []) (row 191858053 41 [] .nil (leaf 191888863 28 [7,27])))))) (row 200253377 33 [22] (row 197130737 39 [] (row 197096191 34 [9,15] (row 191889371 27 [] (leaf 191888981 23 [2]) (leaf 195591937 29 [1])) (leaf 197108221 26 [21])) (leaf 199621133 24 [6,8,12,16,22])) .nil)) B19)
private def B21 : Cache := (row 400506563 30 [4,6,12,28] (row 337187833 33 [23] (row 328055723 20 [12] (row 306181783 28 [] .nil (leaf 318750193 23 [3])) (leaf 335488253 31 [18])) (row 383777657 30 [2,26] (row 375783377 26 [] (leaf 337244833 25 [7]) (row 383479597 27 [9] (leaf 380530687 24 [5,13]) .nil)) (row 400504843 34 [] (leaf 383778743 30 [28]) .nil))) (row 437430683 28 [] (row 402651967 38 [9,21] (row 402497551 35 [5,11,31] .nil (row 402603647 27 [12,18,20] .nil (leaf 402650111 31 [10,30]))) (row 428583013 17 [] (row 420506357 20 [20] .nil (leaf 425774449 19 [7])) (leaf 435421171 30 [1,7]))) (row 450447761 24 [] (row 441236931 14 [1] (row 437700863 34 [4,6,8,14] (row 437479817 24 [2,12] .nil (leaf 437688863 30 [2,10,14,18,22])) (leaf 439722083 19 [2,12])) (row 443457361 29 [9,29] (leaf 441237457 22 []) (leaf 449707441 26 [1,5]))) (row 503232619 21 [1] (row 455630081 26 [] (leaf 450552001 29 []) (row 459182263 36 [] .nil (leaf 459259903 26 []))) (row 511595011 24 [] (row 507447169 28 [3,27] .nil (leaf 509533357 19 [])) (leaf 511611391 27 [21]))))))
private def B22 : Cache := (row 511703623 31 [] B21 (row 586295249 28 [] (row 536866807 36 [17] (row 511705021 34 [1,9,31] .nil (leaf 532672417 25 [])) (row 583663543 28 [] (row 558809837 21 [4] .nil (leaf 575227199 25 [])) (leaf 586292281 26 [13]))) (row 600702943 36 [] (row 588315907 30 [29] (row 588208757 26 [2,24] (leaf 586775941 30 [7,9,15,19,25]) .nil) (row 600621457 28 [] (row 598766591 32 [10] .nil (leaf 598802431 35 [9,11])) (row 600698393 31 [2,22] (leaf 600629647 27 []) .nil))) (row 612228103 28 [27] (row 600832329 12 [8] (leaf 600757457 23 [18]) (row 600832711 26 [3,7] .nil (leaf 603856831 26 [17]))) (row 668852791 27 [23] (leaf 612366631 29 []) (row 670999807 26 [] .nil (leaf 674452183 28 [])))))))
private def B23 : Cache := (row 306151423 39 [35] B20 B22)
private def B24 : Cache := (row 150208321 32 [11,29] B18 B23)
private def B25 : Cache := (row 63963007 41 [1,5,21,29] B15 B24)
private def B26 : Cache := (row 1023410041 39 [5,7,9,37] (row 882473861 33 [14] (row 805300211 25 [] (row 805169153 27 [2] .nil (row 805300007 27 [10] (row 805203967 32 [17] .nil (leaf 805300003 23 [15])) .nil)) (row 882282449 28 [] (row 870842341 33 [5,23,25] (leaf 805304831 29 [6,18]) (leaf 879436853 30 [26])) (leaf 882473671 33 [3,33]))) (row 913764343 26 [] (row 901104377 23 [2,4,14,16] (row 893277113 20 [10] (leaf 882474053 22 [6]) (row 899414881 23 [11,13] .nil (leaf 900907807 23 []))) (row 910622773 27 [27] .nil (leaf 910628791 22 [15]))) (row 1023408163 30 [] (row 918454269 14 [5] .nil (leaf 1023279391 26 [7,13,17])) (leaf 1023408223 25 [3])))) (row 1073733343 35 [15] (leaf 1073602561 27 [1,21]) (row 1172568361 22 [1,3] (row 1144498841 30 [10] (row 1117619317 25 [9] .nil (leaf 1144414489 26 [11])) (row 1167327013 25 [23] (leaf 1145089987 23 [13]) .nil)) (row 1172584529 35 [] .nil (row 1172783057 25 [] .nil (leaf 1176624367 29 [13]))))))
private def B27 : Cache := (row 801105761 34 [10,34] (row 798353461 30 [9,15] (row 767376901 23 [5] (row 751472237 21 [10] (row 685252801 26 [] (row 685252037 28 [2,20,26] (leaf 685172249 25 [8]) .nil) (leaf 685252927 25 [])) (row 751566707 35 [6,18,26] .nil (row 751566847 34 [21] .nil (leaf 760936387 28 [])))) (row 788527601 33 [2] (leaf 767557631 24 [2,10]) .nil)) (row 798355423 39 [3] .nil (row 798388583 23 [4,20] .nil (leaf 798489101 26 [6,14,26])))) B26)
private def B28 : Cache := (row 1527119681 30 [6,22,30] (row 1224596353 31 [] (row 1201185967 24 [] (row 1197338273 31 [26] (row 1182728191 27 [] (leaf 1182641153 23 [2,14]) (leaf 1182789631 25 [1,7,15,21])) (row 1197595727 26 [] (leaf 1197490733 23 [4,12,16]) (row 1201169587 22 [] (leaf 1198278401 26 []) .nil))) (row 1201664467 31 [1] (row 1201520071 23 [3] (leaf 1201254713 36 [8,14]) .nil) (row 1224512503 27 [] .nil (leaf 1224579073 27 [3])))) (row 1370353591 29 [27] (row 1323345833 35 [4,14,16] (row 1224734359 26 [] .nil (row 1312287677 23 [20] (leaf 1224734431 24 []) .nil)) (row 1342088431 23 [3,5,7] .nil (leaf 1349049271 25 [1,19,23]))) (row 1521865027 26 [21] (row 1503133649 31 [24] (leaf 1490620463 25 [10]) .nil) (leaf 1527108221 29 [])))) (row 1596976679 31 [] (row 1577045849 29 [20] (row 1576769489 31 [] (row 1534865407 25 [17,25] (leaf 1534865347 24 [5]) .nil) (leaf 1576865791 29 [5])) (row 1596516001 24 [] (leaf 1577046271 26 [1,5,7]) (leaf 1596518101 29 [7,15]))) (row 1610283007 36 [] (leaf 1610147873 36 [22]) (row 1610600063 29 [] (leaf 1610409967 26 []) (row 1714319041 22 [] .nil (leaf 1714350901 17 []))))))
private def B29 : Cache := (row 1741859453 25 [12] B28 (row 2046816223 36 [11,35] (row 1821053473 29 [11,19] (row 1764662561 29 [] (row 1749716047 28 [21] .nil (row 1758782341 29 [1] .nil (leaf 1758982097 24 [6]))) (row 1798832081 31 [2,6,14] (row 1764948487 28 [1,5] (leaf 1764947721 11 [3,7,9,11]) (row 1798602251 21 [] (leaf 1786557301 22 [5]) .nil)) (leaf 1801717717 19 []))) (row 2045625097 26 [] (row 1821556663 20 [] (row 1821248311 24 [5,7,17] (leaf 1821223199 23 []) .nil) (row 2012930473 19 [7] (leaf 1836806071 21 []) (leaf 2012930809 24 [1]))) (row 2046804187 34 [] (row 2045763583 28 [15,23] .nil (leaf 2046445507 22 [])) .nil))) (row 2147477503 41 [15] (row 2046820351 31 [13] .nil (row 2147074051 25 [1,25] (leaf 2130702241 31 [21,31]) .nil)) .nil)))
private def B30 : Cache := (row 1182601169 32 [] B27 B29)
private def B31 : Cache := (row 2448903073 33 [] (row 2382604097 28 [2,4] (row 2334654391 24 [7,11,13] (row 2290075537 17 [5] (row 2270908061 28 [] (leaf 2254333427 20 [2,14]) (leaf 2288855609 23 [])) (row 2333199361 31 [5,7,27] (leaf 2290175513 23 []) .nil)) (row 2352970447 27 [1] .nil (row 2365137923 29 [10] .nil (leaf 2365159441 30 [])))) (row 2402793571 31 [17,31] (row 2395066269 12 [4] (leaf 2384039809 28 [5]) (row 2395066367 21 [2,16] .nil (leaf 2395080461 23 [2]))) (row 2403039187 28 [] (leaf 2402807321 30 [18,30]) (row 2415524351 37 [] (leaf 2403317283 9 [7]) .nil)))) (row 3053855261 25 [] (row 2449454191 26 [1,13,19] (row 2449008643 27 [23] .nil (leaf 2449024951 25 [1])) (row 2741008147 22 [5,17] (row 2683999231 29 [9,27] (row 2674763653 21 [15] (leaf 2624578559 18 []) .nil) (leaf 2697520303 28 [])) (row 3006261329 32 [] (row 2741011967 25 [] .nil (leaf 3004528721 27 [])) (row 3006267391 24 [5] .nil (leaf 3043739701 29 [3,7,15]))))) (row 3070230523 36 [3,11,15,19,35] (row 3054239171 28 [] .nil (row 3069724673 20 [2] .nil (leaf 3070230431 30 [10]))) (row 3153731551 26 [3,9,13] (row 3153539071 27 [3,27] (leaf 3129469103 27 [12,18]) (leaf 3153719551 28 [23,27])) (leaf 3154092497 32 [8])))))
private def B32 : Cache := (row 3154092541 23 [3,9] B31 (row 3220289603 24 [8,14,16,20] (row 3204441953 37 [10,16] (row 3193432117 28 [] (row 3192837091 35 [7,29] (leaf 3154110403 37 [7,19]) (leaf 3193030111 29 [9,11])) (row 3193438207 33 [1,25] .nil (leaf 3204439087 35 [17,21]))) .nil) (row 3673438213 26 [] (row 3528483781 20 [] (row 3220695041 24 [] (row 3220545541 23 [5] .nil (leaf 3220676611 23 [1,9,19])) (row 3221200127 26 [12] (leaf 3221200029 19 [4,11,19]) (leaf 3501036989 24 []))) (row 3596949253 26 [] (row 3547634693 35 [10,20,26,28] (leaf 3529125401 29 [2,6]) (leaf 3575937809 23 [])) (row 3604213273 23 [19] (leaf 3597653963 22 [10]) (leaf 3654388147 27 [17])))) (row 4294148101 30 [5,13,27] (row 4093478401 23 [1,9] (row 4090777987 28 [] (leaf 4090766377 24 [5,17]) (leaf 4093132801 22 [])) (row 4261412863 30 [] (leaf 4093609411 23 [1,19]) .nil)) (row 4294434817 28 [] .nil (leaf 4485905647 22 [21]))))))
private def B33 : Cache := (row 6440609921 19 [6] (row 6387874733 33 [16] (row 6386843383 32 [] (row 6307454977 18 [1] (row 6139461571 23 [3] (leaf 6136042117 24 []) .nil) (leaf 6386090677 22 [13])) (row 6386876413 28 [7] (leaf 6386858143 27 []) .nil)) (row 6408845897 32 [10,20] (row 6407722817 31 [8,18,24,26] .nil (leaf 6408105007 27 [21])) (row 6440329381 19 [13] .nil (leaf 6440345761 29 [5,11,13])))) (row 7194549121 29 [17,29] (row 7058650961 19 [] (row 6442432509 17 [9] (row 6441656321 22 [] (leaf 6441383939 24 []) (leaf 6442431487 29 [1])) (row 6442450941 22 [5,9,17] (leaf 6442432511 27 [2]) (leaf 6857534053 23 []))) (row 7146649483 24 [] (row 7059791087 18 [2,10] (leaf 7059750977 29 [2,10]) (leaf 7094900821 21 [])) (row 7193241101 25 [14] (leaf 7148203841 18 [10]) (leaf 7193884783 23 [])))) (row 7347624833 26 [4] (row 7284251263 31 [] (row 7194790501 21 [1] .nil (row 7208532337 19 [] .nil (leaf 7208639297 20 [4,18]))) (row 7347224503 23 [3,23] (row 7310147393 21 [] (leaf 7284892723 27 [7,15]) .nil) .nil)) (row 8185765891 22 [13,15] (row 8182547209 25 [] (row 8051713679 27 [] .nil (leaf 8181517147 24 [])) .nil) (leaf 8185988641 19 [5])))))
private def B34 : Cache := (row 6108479297 31 [24] (row 4765183937 31 [2,16,28] (row 4706524399 24 [1,11] (row 4669128193 28 [3] (row 4668799873 28 [] (row 4580613761 26 [] .nil (leaf 4666109089 22 [17])) .nil) (row 4705931917 19 [] (row 4690356277 25 [] (leaf 4690271921 22 []) .nil) .nil)) (row 4730404351 37 [11] (leaf 4730398721 25 [2,6]) (leaf 4730404817 29 [2,26]))) (row 4897796803 28 [3] (row 4805889857 37 [10] (row 4790151221 27 [] (row 4789158181 34 [21,27,29] .nil (leaf 4789176661 21 [9])) (row 4805623807 28 [] (row 4805610059 29 [] (leaf 4804727491 20 []) .nil) .nil)) (leaf 4831045633 24 [7])) (row 4898413441 32 [17,21] (leaf 4898049901 23 [1]) (row 5509822561 23 [1,9,11,15,23] (row 5116704539 24 [] (leaf 4898909623 25 []) (leaf 5248819987 31 [17])) (row 6012522611 21 [] (leaf 6011384713 26 [15,23]) (leaf 6087265441 20 [15,19])))))) B33)
private def B35 : Cache := (row 4565859407 25 [18] B32 B34)
private def B36 : Cache := (row 2147483647 47 [] B30 B35)
private def B37 : Cache := (row 12018123529 23 [9] (row 9795640321 26 [15,21] (row 9016893583 22 [15] (row 8588877823 33 [] (leaf 8588861443 28 []) (row 8971817597 26 [14] .nil (leaf 8971829057 19 []))) (row 9578749237 23 [17] (row 9411908719 27 [5,9] (row 9380676607 25 [1,17] (leaf 9130788853 17 [3]) .nil) (row 9461186561 22 [] (leaf 9413039821 26 [1,9,17]) (leaf 9462328721 22 [6,22]))) (row 9611043217 22 [] (row 9580265087 22 [10,14] .nil (leaf 9610606783 18 [])) (leaf 9611247103 32 [27])))) (row 10869468683 26 [4] (row 10698737953 22 [] (leaf 9796817539 29 [5,21]) (row 10791828353 24 [10] (row 10789996933 31 [7,19] .nil (leaf 10790075069 21 [])) (leaf 10792192613 28 []))) (row 10962606481 17 [] (leaf 10962263359 28 []) (leaf 12015938549 20 [])))) (row 12881213699 28 [] (row 12817695041 33 [] (row 12216934337 26 [8] (row 12025068017 22 [2] .nil (leaf 12216924023 29 [10])) (leaf 12614139907 29 [])) (row 12879921631 33 [7,9,13,17,21] (leaf 12879905251 28 [7,11]) (leaf 12880634191 20 [15]))) (row 12882796543 31 [11] (row 12882255877 30 [17] .nil (leaf 12882526211 21 [])) (row 12884862973 31 [15,31] (leaf 12882804607 33 [5]) (row 14292238897 21 [13] (leaf 14117293039 26 [5,9,13]) (row 14387352253 17 [7] .nil (leaf 14387838181 23 [1,15])))))))
private def B38 : Cache := (row 19595507713 24 [] (row 18823727621 19 [] (row 16374529663 30 [] (row 14692867201 23 [] (row 14616945983 28 [22] (leaf 14390543801 20 []) (leaf 14617601731 20 [5])) (row 16371946051 22 [1,13,21] (leaf 16305095281 23 [7,17,23]) (leaf 16374007297 26 [21]))) (row 17176674313 27 [11] (leaf 16374560767 32 [9,25]) (row 18675236803 33 [15] (leaf 17943560513 30 [8]) .nil))) (row 19223560001 31 [] (row 18920824837 22 [13,21] (leaf 18823808461 17 [1,5]) (row 19060735747 31 [5] (row 18924642449 32 [20] (leaf 18924424193 22 []) .nil) (leaf 19219813297 17 []))) (row 19437055741 24 [1,5,23] (row 19323396101 27 [6,18] (row 19223560063 24 [] .nil (leaf 19226651527 21 [5,13,17])) .nil) (leaf 19591271299 25 [7])))) (row 25765406753 29 [] (row 25232739929 27 [8] (row 24050008063 28 [] (row 24049337857 24 [9] (row 21928064993 36 [4,18,28] .nil (leaf 22039308673 19 [])) .nil) (row 24433868483 29 [6] (row 24430900343 25 [16,18] (leaf 24050135987 21 [12]) .nil) .nil)) (row 25547304661 22 [] (leaf 25547179681 26 [1,25]) (row 25764487183 24 [] (leaf 25551699967 28 []) .nil))) (row 28834129157 19 [] (row 28141834913 33 [12,30] (row 25769730047 25 [2,20] (row 25766559743 29 [2] .nil (leaf 25769730043 33 [])) (leaf 27995456561 24 [6])) (row 28239004481 23 [] (row 28233038321 24 [6] .nil (leaf 28238931137 17 [2,14])) (row 28775662639 19 [7] (leaf 28772948023 17 []) .nil))) (row 29240394751 32 [] (row 29139779233 24 [15] .nil (leaf 29232107453 20 [2,6])) (row 32206881647 20 [6,8] (row 29240459263 32 [] .nil (leaf 29390536607 23 [])) (leaf 32207941697 18 []))))))
private def B39 : Cache := (row 14389116881 30 [10,18] B37 B38)
private def B40 : Cache := (row 51088317121 25 [7] (row 38444392849 26 [1] (row 37354466533 27 [3] (row 34355150881 26 [21] (leaf 32749121311 35 [27]) (row 34355273761 22 [] .nil (leaf 36648422953 17 [3]))) (row 38321060303 32 [2,8] (row 37651970767 23 [] (leaf 37522704881 29 [26]) (leaf 37846882321 25 [15])) (row 38439553267 18 [1] .nil (leaf 38440862651 18 [])))) (row 39187073953 29 [3,7,15] (row 38881230721 26 [5] (row 38444566081 19 [5,9,11,15,19] .nil (leaf 38453293313 18 [4])) (row 39186380833 25 [7] (leaf 39182374423 25 []) .nil)) (row 48699680803 31 [11] (row 43169140753 19 [] (row 39191276911 19 [17] .nil (leaf 43167285383 19 [2,4])) (leaf 43851314839 22 [3,7])) (row 50465467121 26 [] (leaf 48867829601 20 [2]) .nil)))) (row 58474921793 30 [26] (row 56280746161 17 [] (row 51522757903 17 [] (leaf 51095011327 28 [13]) (row 51539607551 42 [] (leaf 51539200463 29 [16]) .nil)) (row 57556028591 19 [2] (leaf 56465236369 17 [1,7,9]) (row 57557980933 19 [15] .nil (leaf 57670674433 20 [])))) (row 68706353251 30 [] (row 65497620481 21 [] (row 64402876103 23 [8] (leaf 58480720553 17 [6,10]) (row 65488065283 17 [11] (leaf 65459987497 21 []) .nil)) (leaf 65497733923 28 [3])) (row 68718952447 33 [] (leaf 68718821377 25 [9]) (row 75676950031 23 [15,17] (leaf 71525642203 24 []) (leaf 75683301329 30 [20]))))))
private def B41 : Cache := (row 103057432741 20 [] (row 100931442641 27 [22] (row 78382534039 20 [7] (row 76906525697 31 [22] (row 76877032241 19 [10] (row 76289273761 26 [1,13] .nil (leaf 76630036481 18 [])) (row 76880039521 26 [3,7,9,11,13,23] .nil (leaf 76897296577 19 [1]))) (row 78382479361 24 [21] (leaf 78372612163 20 [19]) .nil)) (row 96200556497 19 [6,14,16] (row 87712373633 19 [18] (row 85589513231 22 [14] (leaf 84680732699 17 []) .nil) (row 96200362481 27 [6] (leaf 96150888401 21 [2]) .nil)) (row 97735391993 21 [4] (leaf 97399170721 22 [13]) (row 98231367683 17 [] (leaf 97735659011 19 [2]) .nil)))) (row 102177540097 27 [5] (row 100931731409 28 [8] (leaf 100931600383 28 [3]) (leaf 102176439331 17 [11,13])) (row 102541560137 29 [22] (leaf 102189303457 26 []) .nil))) (row 137421389857 25 [1] (row 116548010881 20 [1] (row 103062235169 24 [] (leaf 103058112511 26 [3,11,15,23]) (row 115098444431 22 [] (leaf 109660369967 22 [10]) (row 115124336641 20 [3,5,17] (leaf 115104172697 17 []) .nil))) (row 130996127683 26 [] (row 130979749921 23 [3,15] (row 117549873313 20 [] .nil (leaf 117573793793 22 [])) (row 130980487171 19 [3] .nil (leaf 130991277601 21 []))) (row 130996502467 30 [17,25] (leaf 130996485247 36 [1,5,9,21,29]) .nil))) (row 137437872127 30 [13] (row 137421905953 25 [23] .nil (row 137422045183 26 [3] .nil (leaf 137437511683 29 [3]))) (row 150088733827 17 [17] (row 149383087453 17 [15] (row 143549241037 22 [21] .nil (leaf 147346985411 29 [2,14,18,26])) (leaf 149401866883 22 [3,7])) (row 150608771791 22 [19] .nil (leaf 151369337971 19 [7,9]))))))
private def B42 : Cache := (row 75684813361 30 [21,27] B40 B41)
private def B43 : Cache := (row 32748875227 19 [5] B39 B42)
private def B44 : Cache := (row 261944983561 17 [1] (row 230233282309 19 [] (row 223963645039 22 [1] (row 214595392129 17 [13] (row 206132215841 17 [2,10] .nil (leaf 206157807103 27 [])) (row 219441487663 19 [] (leaf 219433594031 21 []) .nil)) (row 225876823279 20 [1,3,9] (leaf 225136043681 26 []) (row 228859946449 18 [1] (leaf 228691610143 21 [19]) (leaf 230225431727 18 [8,12,14])))) (row 235086015361 21 [] (row 233094835201 27 [3,5,11] .nil (leaf 233897903423 24 [4,6])) (row 261840986401 17 [17] (row 235111180289 17 [] .nil (leaf 259811975041 20 [1,13])) (leaf 261841495081 21 [])))) (row 274842181897 25 [5,13] (row 272730423169 24 [] (row 261991981057 19 [9] (leaf 261959000131 22 [5,9,15,21]) (row 261992970751 27 [13] (leaf 261992970493 26 []) (leaf 272729642881 24 [7,19]))) (leaf 274827034723 27 [])) (row 298803780481 21 [9,11] (row 287098526959 20 [] (row 274842779647 26 [] (leaf 274842517603 23 [19]) .nil) (row 293159292737 18 [] (leaf 290676220157 17 [16]) .nil)) (row 302756126977 24 [] (row 301215757159 17 [] (leaf 300181639001 19 []) .nil) (row 302776502323 23 [11] .nil (leaf 307503591427 19 []))))))
private def B45 : Cache := (row 206123247881 23 [18] (row 156766306231 27 [1] (row 156749220769 29 [13,19,23,25] (row 152485885793 30 [22] (row 151388395537 17 [1] .nil (leaf 151396115459 19 [16])) (row 153284052641 25 [] (leaf 153259292801 24 [18]) (row 153758873011 18 [] .nil (leaf 153793957697 24 [6,18])))) (row 156765857719 21 [15] (leaf 156764809219 26 [21]) .nil)) (row 205083068513 27 [4] (row 196462766081 28 [10] (row 174820938497 22 [] (leaf 172651596011 17 [2]) (leaf 192266565389 21 [])) (row 204378412003 22 [7,11,15] (row 204354039937 23 [13] (leaf 204342605827 20 []) .nil) .nil)) (row 206099705857 17 [] (leaf 206087127041 17 [2]) (row 206119764041 24 [] (leaf 206116487167 27 [9]) .nil)))) B44)
private def B46 : Cache := (row 549684503041 22 [7,21] (row 467740486943 23 [] (row 412249747423 22 [15] (row 412246600193 17 [8] (leaf 412174249987 17 [13]) .nil) (row 412315549697 24 [] .nil (row 460413475381 19 [3,7] .nil (leaf 461365151041 27 [3,9])))) (row 523890049027 17 [] (row 470247166049 17 [16] (row 467760650813 17 [8] .nil (leaf 467799375871 39 [7,21])) (row 523588115209 20 [3,9] (leaf 515242504607 17 []) .nil)) (row 523983462403 17 [] (row 523968202273 17 [] (leaf 523920990337 23 [5,21]) .nil) (leaf 549650809627 23 [])))) (row 626993323393 20 [] (row 605588709377 18 [] (row 586317412543 17 [] (row 549686607871 39 [13] .nil (leaf 574195913839 20 [])) (row 602431666927 25 [25] (leaf 597606374401 18 [17]) .nil)) (row 615152752831 17 [5] (leaf 609946697537 18 [18]) (leaf 626950389763 19 [11]))) (row 807452803063 30 [3,27] (row 781788364991 17 [] (row 699284338721 17 [] .nil (leaf 701621038519 25 [1])) (row 785850589123 24 [] .nil (leaf 807450492931 21 [1,3]))) (row 824464900087 26 [25] (row 820237050047 21 [10] (leaf 817509554881 27 []) .nil) (row 824633720831 24 [] (leaf 824630312963 17 []) .nil)))))
private def B47 : Cache := (row 410169376577 31 [] (row 390941898593 28 [10,22,26] (row 313496582281 21 [13] (row 307564054337 23 [] .nil (row 313441645441 17 [7] (leaf 307624612033 17 [11]) (row 313494331393 19 [19] (leaf 313493741641 17 []) .nil))) (row 347821213343 20 [4] (leaf 342357858013 22 []) (row 389597446363 21 [] (row 384730996877 17 [2,4,16] (leaf 384579718823 17 []) .nil) (leaf 390939599717 26 [16])))) (row 408707511523 21 [] (row 403652231309 18 [] (leaf 390942687041 22 []) (row 408683131267 25 [] (leaf 403725631489 23 [11,13]) .nil)) (row 410168203073 25 [2,4,8,12,20] (leaf 408752324611 17 [7]) (leaf 410168594431 27 [13])))) B46)
private def B48 : Cache := (row 307538243743 28 [23] B45 B47)
private def B49 : Cache := (row 1219887086153 19 [] (row 1047840497923 17 [7] (row 935596967231 24 [6] (row 903507231041 21 [] (row 877733876413 17 [] (leaf 877731339649 24 []) (leaf 891740775743 17 [])) (row 920901202621 17 [17] .nil (row 920927900773 17 [15] .nil (leaf 922729715903 17 [12])))) (row 1047746551297 17 [] (leaf 940344089473 24 []) (leaf 1047778017667 26 []))) (row 1099373740291 18 [13] (leaf 1099301897731 20 [9]) (row 1195212739459 24 [] (row 1099503239167 26 [] (leaf 1099376361463 30 [3,19]) (leaf 1172555998387 17 [5])) (row 1210981302529 23 [21] (leaf 1200728903131 20 []) .nil)))) (row 1829830510241 19 [] (row 1614608400949 17 [7] (row 1381345648513 18 [] (row 1230220497841 17 [] .nil (leaf 1254122061823 23 [])) (row 1381352682173 17 [] .nil (leaf 1571701975073 17 [2,8]))) (row 1640475664193 19 [18] (row 1640373961277 17 [4] (leaf 1614905606143 23 [11]) .nil) (row 1649061658883 18 [16] (leaf 1648993239811 20 [11,19]) (leaf 1801094499803 17 [])))) (row 2061239215423 17 [11] (row 1880688191489 21 [] (row 1841800648759 19 [13,17] .nil (leaf 1845033955729 17 [5])) .nil) (row 2421901216771 17 [1] (row 2198745383689 19 [13] .nil (leaf 2199006445567 24 [])) (row 2460311816509 18 [] (leaf 2460301250549 17 []) .nil)))))
private def B50 : Cache := (row 5496635519101 17 [3] (row 3270057515713 28 [] (row 3116779115491 17 [9] (row 2748321324271 22 [] (leaf 2507686305793 17 [11]) .nil) (leaf 3127535165633 20 [])) (row 4819453326439 19 [15] (row 3683156907319 17 [] (row 3297972795401 17 [] .nil (leaf 3566970229373 24 [4,6])) (row 4191119982691 17 [11] (leaf 3741916748149 21 [1,5]) (leaf 4397484213313 24 []))) (row 4946383963523 17 [12] (row 4843925052943 17 [] .nil (leaf 4904297363489 20 [])) (row 5015946577801 21 [3,17] (leaf 5015066460163 17 [11]) .nil)))) (row 9638904220111 17 [] (row 8383742894113 17 [15] (row 7166836632271 21 [13,19] (row 6595943926049 17 [4] (leaf 5612367596449 20 []) .nil) (row 7459034717089 17 [9,17] (leaf 7367213376143 17 []) (leaf 8378911065409 19 [9]))) (row 8794415165467 17 [] (leaf 8383758598147 17 [9]) (row 8794949812513 19 [] .nil (leaf 9637202872567 17 [])))) (row 10031890623649 17 [15] (row 9840114909283 22 [7] (leaf 9688890344449 17 []) (leaf 9841917554201 17 [6])) (row 12573617416193 17 [16] (row 12573591760897 17 [] (leaf 12467093352577 17 []) .nil) (row 13077860184163 19 [19] (leaf 12575645892611 17 []) .nil)))))
private def B51 : Cache := (row 2460614139713 23 [] B49 B50)
private def B52 : Cache := (row 160511211110401 17 [] (row 50294436135169 17 [9] (row 35177929621507 18 [] .nil (row 37524388321471 17 [] (leaf 35179957592419 17 [1,7,17]) (row 39234378901769 17 [4] (leaf 39234354008449 20 []) (leaf 39369540345271 17 [9])))) (row 67061923971331 17 [] (row 52767517903369 17 [9] (row 52314559378051 17 [9,11] .nil (leaf 52761449214211 17 [])) (row 59672277727369 17 [] (leaf 57071522071871 17 [2,6,10]) (leaf 59877847215671 17 []))) (row 70359497903131 17 [15] (row 67068061779457 17 [] .nil (leaf 67069945577731 17 [])) (row 78720923582467 17 [] (leaf 70368052118593 18 [7]) (leaf 157468533383569 17 []))))) (row 837129725695369 17 [5] (row 536557336134427 17 [5,17] (row 418567345234081 22 [] (leaf 359211444574399 17 [3]) (row 481455870869761 17 [] (leaf 422142898475041 21 [1]) .nil)) (row 562944400171561 17 [] (leaf 562845750335521 17 [13]) (row 641966775828739 17 [] (leaf 620088050554897 17 []) (leaf 642041172712321 18 [])))) (row 9007128383586337 25 [] (row 1688847711993857 17 [] (row 1255499326697761 17 [3,7,15] (leaf 1125684824561929 21 [1]) .nil) (row 3377147815657729 17 [] (leaf 2251522787246209 17 [7,17]) .nil)) (row 36028726135226401 17 [1,11] (leaf 10272655974629641 17 [1]) (row 72057024921207049 17 [7,11] (leaf 72044397717362689 17 []) .nil)))))
private def B53 : Cache := (row 35177828976643 17 [7] (row 20063882310529 18 [5,17] (row 17588825891683 19 [] (row 13191992043521 24 [] (row 13191954300929 17 [] (leaf 13125319917377 23 [2,14]) (leaf 13191966363649 17 [])) (row 16764448045057 17 [] (row 13194096803873 18 [6] .nil (leaf 14968373702683 17 [])) (row 16767519817729 17 [7,13] (leaf 16767386345737 17 []) .nil))) (row 17592013553929 17 [9] (row 17588930746369 18 [3,13,15] .nil (leaf 17590038552577 18 [])) (row 19277960699119 17 [] (leaf 19277905544431 17 [7]) (leaf 19684886917279 17 [15,17])))) (row 26250633576257 22 [14] (row 20063939713921 22 [3] .nil (row 25020331971197 21 [4,14] .nil (leaf 25151295717377 17 [2,12]))) (row 29939101166879 22 [] (row 26383915426081 17 [5,11] (row 26378045937667 22 [] .nil (leaf 26383412893697 20 [18])) (row 29465201764993 17 [] (leaf 26388037107977 17 [16]) (leaf 29469918087781 17 [17]))) (row 33530956743433 17 [15] (row 33515777278729 17 [] (leaf 30090953768063 17 []) .nil) (leaf 33534973051009 17 [9]))))) B52)
private def B54 : Cache := (row 13080230318209 20 [9] B51 B53)
private def B55 : Cache := (row 872079146737 17 [] B48 B54)
private def B56 : Cache := (row 151370720257 20 [5,13] B43 B55)
private def B57 : Cache := (row 8588345347 30 [] B36 B56)
private def B58 : Cache := (row 685094161 26 [] B25 B57)
private def B59 : Cache := (row 9239071 39 [9] B10 B58)
def table : Cache := B59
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
private def v0 : PLift (validate B0=true) := ⟨checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v1 : PLift (validate B1=true) := ⟨checked_row (by decide +kernel) (by decide +kernel) (v0.down)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v2 : PLift (validate B2=true) := ⟨checked_row (by decide +kernel) (by decide +kernel) (v1.down)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v3 : PLift (validate B3=true) := ⟨checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v4 : PLift (validate B4=true) := ⟨checked_row (by decide +kernel) (v3.down) (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v5 : PLift (validate B5=true) := ⟨checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v6 : PLift (validate B6=true) := ⟨checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v7 : PLift (validate B7=true) := ⟨checked_row (by decide +kernel) (by decide +kernel) (v6.down)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v8 : PLift (validate B8=true) := ⟨checked_row (by decide +kernel) (v5.down) (v7.down)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v9 : PLift (validate B9=true) := ⟨checked_row (by decide +kernel) (v4.down) (v8.down)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v10 : PLift (validate B10=true) := ⟨checked_row (by decide +kernel) (v2.down) (v9.down)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v11 : PLift (validate B11=true) := ⟨checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v12 : PLift (validate B12=true) := ⟨checked_row (by decide +kernel) (v11.down) (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v13 : PLift (validate B13=true) := ⟨checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v14 : PLift (validate B14=true) := ⟨checked_row (by decide +kernel) (by decide +kernel) (v13.down)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v15 : PLift (validate B15=true) := ⟨checked_row (by decide +kernel) (v12.down) (v14.down)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v16 : PLift (validate B16=true) := ⟨checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v17 : PLift (validate B17=true) := ⟨checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v18 : PLift (validate B18=true) := ⟨checked_row (by decide +kernel) (v16.down) (v17.down)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v19 : PLift (validate B19=true) := ⟨checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v20 : PLift (validate B20=true) := ⟨checked_row (by decide +kernel) (by decide +kernel) (v19.down)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v21 : PLift (validate B21=true) := ⟨checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v22 : PLift (validate B22=true) := ⟨checked_row (by decide +kernel) (v21.down) (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v23 : PLift (validate B23=true) := ⟨checked_row (by decide +kernel) (v20.down) (v22.down)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v24 : PLift (validate B24=true) := ⟨checked_row (by decide +kernel) (v18.down) (v23.down)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v25 : PLift (validate B25=true) := ⟨checked_row (by decide +kernel) (v15.down) (v24.down)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v26 : PLift (validate B26=true) := ⟨checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v27 : PLift (validate B27=true) := ⟨checked_row (by decide +kernel) (by decide +kernel) (v26.down)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v28 : PLift (validate B28=true) := ⟨checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v29 : PLift (validate B29=true) := ⟨checked_row (by decide +kernel) (v28.down) (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v30 : PLift (validate B30=true) := ⟨checked_row (by decide +kernel) (v27.down) (v29.down)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v31 : PLift (validate B31=true) := ⟨checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v32 : PLift (validate B32=true) := ⟨checked_row (by decide +kernel) (v31.down) (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v33 : PLift (validate B33=true) := ⟨checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v34 : PLift (validate B34=true) := ⟨checked_row (by decide +kernel) (by decide +kernel) (v33.down)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v35 : PLift (validate B35=true) := ⟨checked_row (by decide +kernel) (v32.down) (v34.down)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v36 : PLift (validate B36=true) := ⟨checked_row (by decide +kernel) (v30.down) (v35.down)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v37 : PLift (validate B37=true) := ⟨checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v38 : PLift (validate B38=true) := ⟨checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v39 : PLift (validate B39=true) := ⟨checked_row (by decide +kernel) (v37.down) (v38.down)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v40 : PLift (validate B40=true) := ⟨checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v41 : PLift (validate B41=true) := ⟨checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v42 : PLift (validate B42=true) := ⟨checked_row (by decide +kernel) (v40.down) (v41.down)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v43 : PLift (validate B43=true) := ⟨checked_row (by decide +kernel) (v39.down) (v42.down)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v44 : PLift (validate B44=true) := ⟨checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v45 : PLift (validate B45=true) := ⟨checked_row (by decide +kernel) (by decide +kernel) (v44.down)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v46 : PLift (validate B46=true) := ⟨checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v47 : PLift (validate B47=true) := ⟨checked_row (by decide +kernel) (by decide +kernel) (v46.down)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v48 : PLift (validate B48=true) := ⟨checked_row (by decide +kernel) (v45.down) (v47.down)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v49 : PLift (validate B49=true) := ⟨checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v50 : PLift (validate B50=true) := ⟨checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v51 : PLift (validate B51=true) := ⟨checked_row (by decide +kernel) (v49.down) (v50.down)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v52 : PLift (validate B52=true) := ⟨checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v53 : PLift (validate B53=true) := ⟨checked_row (by decide +kernel) (by decide +kernel) (v52.down)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v54 : PLift (validate B54=true) := ⟨checked_row (by decide +kernel) (v51.down) (v53.down)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v55 : PLift (validate B55=true) := ⟨checked_row (by decide +kernel) (v48.down) (v54.down)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v56 : PLift (validate B56=true) := ⟨checked_row (by decide +kernel) (v43.down) (v55.down)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v57 : PLift (validate B57=true) := ⟨checked_row (by decide +kernel) (v36.down) (v56.down)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v58 : PLift (validate B58=true) := ⟨checked_row (by decide +kernel) (v25.down) (v57.down)⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private def v59 : PLift (validate B59=true) := ⟨checked_row (by decide +kernel) (v10.down) (v58.down)⟩
theorem all_checked : validate table = true := (v59.down)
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


namespace ResidueGroup
/-- The first possible successor at or above x when d divides p+1. -/
def multipleFloor (x d : Nat) := (x/d+1)*d-1

theorem multipleFloor_le {x p d : Nat} (least : x≤p) (positive : 0<d) (divides : d∣p+1) :
    multipleFloor x d ≤ p := by
  obtain ⟨k,hk⟩ := divides
  have h : x/d < k := (Nat.div_lt_iff_lt_mul positive).mpr (by simpa [Nat.mul_comm] using least.trans_lt (Nat.lt_succ_self p) |>.trans_eq hk)
  have z := Nat.mul_le_mul_right d (show x/d+1≤k by omega)
  have eq : k*d = p+1 := by simpa [Nat.mul_comm] using hk.symm
  unfold multipleFloor
  omega


/-- The successor is a multiple of twice every partial odd product. -/
theorem bound {x p d k t : Nat} (lo : x≤p) (hk : 1≤k) (form : p+1=2^k*(d*t)) :
    multipleFloor x (2*d) ≤ p := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  have dp : 0<d := by by_contra! h; simp [show d=0 by omega] at form
  apply multipleFloor_le lo (by positivity)
  refine ⟨2^u*t,?_⟩
  rw [form,pow_succ]
  ac_rfl
end ResidueGroup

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
  | [],d,c => if c ≤ ResidueGroup.multipleFloor x (2*d) then c else row d c
  | q::qs,d,c =>
    if c ≤ ResidueGroup.multipleFloor x (2*d) then c else
    group row x qs (d*q) (group row x qs d c)

theorem group_le (row : Nat→Nat→Nat) (h : ∀d c,row d c≤c) (x : Nat)
    (qs : List Nat) (d c : Nat) : group row x qs d c≤c := by
  induction qs generalizing d c with
  | nil => unfold group; split <;> first | exact le_rfl | exact h _ _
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
  | slnil =>
    unfold group
    split
    · exact (by assumption : c≤ResidueGroup.multipleFloor x (2*d)).trans ((ResidueGroup.bound lo hk form).trans large)
    · exact good d c k hk (by simpa using form)
  | cons q hsub ih =>
    unfold group
    split
    · exact (by assumption : c≤ResidueGroup.multipleFloor x (2*d)).trans ((ResidueGroup.bound lo hk form).trans large)
    · exact (group_le row h x _ _ _).trans (ih positive d c form up)
  | @cons_cons us qs q hsub ih =>
    unfold group
    split
    · exact (by assumption : c≤ResidueGroup.multipleFloor x (2*d)).trans ((ResidueGroup.bound lo hk form).trans large)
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
  against (PP77DeepHeight.fast s) (reject side) 17 (2^(max 1 (ResidueRepair.fastLog (x/d)+1))*d) c
theorem row_sound {a s S x} {side : Bool} (st : Realizes side a s S)
    (least : ∀p∈S,x≤p) {p} (mem : p∈S) (d c k : Nat) (one : 1≤k)
    (form : p+1=2^k*d) : row side s x d c≤PP77DeepHeight.fast s p := by
  unfold row
  rw [ResidueRepair.fastLog_eq]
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
          change p+1 = 2^n*(2^(max 1 (ResidueRepair.fastLog ((m+1)/d)+1))*d)
          rw [ResidueRepair.fastLog_eq,form,ee,pow_add]
          ring

end PP77SharedRows
namespace PP77DyadicPrices
open OMA.ElevenCensusReplay OMA.ElevenReplaySound OMA.ElevenParentRapid
open PP77DeepHeight PP77DyadicGroups

def guide : Node := ⟨[],[],1,0,23⟩

def ceilingPrice (z : Nat) :=
  against (fast guide) excludesComposite 128 z (2^180)

abbrev Entries := List (Nat×Nat)

def pick (k : Nat) : Entries → Option Nat
  | []=>none
  | (i,h)::es=>if i≤k then some h else pick k es

def checks (d : Nat) (entries : Entries) : Bool :=
  entries.all (fun p=>decide (p.2≤ceilingPrice (2^p.1*d)))

private theorem pick_bound {d k h : Nat} (xs : Entries) (valid : checks d xs=true)
    (found : pick k xs=some h) : ∃i≤k,h≤ceilingPrice (2^i*d) := by
  induction xs with
  | nil=>simp [pick] at found
  | cons a xs ih=>
    obtain ⟨i,w⟩:=a
    simp only [checks,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at valid
    simp only [pick] at found
    split at found
    · rename_i small
      cases found;exact ⟨i,small,valid.1⟩
    · exact ih valid.2 found

inductive Prices where
  | nil
  | branch (d : Nat) (es : Entries) (left right : Prices)

def Prices.lookup (d k : Nat) : Prices → Option Nat
  | .nil=>none
  | .branch r es l t=>if d<r then l.lookup d k else if r<d then t.lookup d k else pick k es

def Prices.valid : Prices → Bool
  | .nil=>true
  | .branch d es l r=>checks d es && l.valid && r.valid

theorem branch_valid {d es l r} (numeric : checks d es=true)
    (left : Prices.valid l=true) (right : Prices.valid r=true) :
    Prices.valid (.branch d es l r)=true := by simp [Prices.valid,numeric,left,right]

theorem numeric_sound (t : Prices) (yes : t.valid=true) {d k h}
    (found : t.lookup d k=some h) : ∃i≤k,h≤ceilingPrice (2^i*d) := by
  induction t with
  | nil=>simp [Prices.lookup] at found
  | branch q es l r il ir=>
    simp only [Prices.valid,Bool.and_eq_true] at yes
    unfold Prices.lookup at found
    split at found
    · exact il yes.1.2 found
    · split at found
      · exact ir yes.2 found
      · have eq : d=q := by omega
        subst q;exact pick_bound es yes.1.1 found

def exponent (x d : Nat) := max 1 (ResidueRepair.fastLog (x/d)+1)
def start (x d : Nat) := 2^(exponent x d)*d
def value (t : Prices) (side : Bool) (s : Node) (x d c : Nat) : Nat :=
  if enabled s && s.parts.isEmpty then
    match t.lookup d (exponent x d) with
    | some h=>if h+1<start x d then PP77SharedRows.shared side s x d c else min c h
    | none=>PP77SharedRows.shared side s x d c
  else PP77SharedRows.shared side s x d c

theorem value_le (t : Prices) (side : Bool) (s : Node) (x d c : Nat) :
    value t side s x d c≤c := by
  unfold value
  split
  · split
    · split
      · exact PP77SharedRows.shared_le ..
      · exact min_le_left _ _
    · exact PP77SharedRows.shared_le ..
  · exact PP77SharedRows.shared_le ..

theorem value_good (t : Prices) (valid : t.valid=true) {side a s S x}
    (st : Realizes side a s S) (least : ∀p∈S,x≤p)
    {p} (mem : p∈S) (d c k : Nat) (one : 1≤k) (form : p+1=2^k*d) :
    value t side s x d c≤fast s p := by
  unfold value
  split
  · rename_i active
    simp only [Bool.and_eq_true,List.isEmpty_iff] at active
    split
    · rename_i h found
      split
      · exact PP77SharedRows.shared_good st least mem d c k one form
      · obtain ⟨en,empty⟩:=active
        have pos : 0<d := by
          cases d with
          | zero=>simp at form
          | succ n=>omega
        have small : exponent x d≤k := by
          simpa only [exponent,ResidueRepair.fastLog_eq] using PP77ZeroBudget.dyadic_start pos (least p mem) one form
        obtain ⟨i,le,cap⟩:=numeric_sound _ valid found
        obtain ⟨j,eq⟩:=Nat.exists_eq_add_of_le (le.trans small)
        have pretty : p+1=2^j*(2^i*d) := by rw [form,eq,pow_add];ring
        have prime := (st.state.future p mem).1
        have notReject : excludesComposite p=false := Bool.eq_false_iff.mpr (fun yes=>excludesComposite_sound yes prime)
        have bound := against_good (fast guide) excludesComposite notReject (fast_ge guide prime.two_le) 128
          (2^i*d) (2^180) j pretty
        have same : fast guide p=fast s p := by
          rw [fast_eq,fast_eq];change (if enabled guide then height false 3 p else p) = _;rw [show enabled guide=true by decide];simp [effective,en,empty]
        rw [←same]
        exact (min_le_right _ _).trans (cap.trans bound)
    · exact PP77SharedRows.shared_good st least mem d c k one form
  · exact PP77SharedRows.shared_good st least mem d c k one form

private def B0 : Prices := (.branch 18541 [(2,3119124)] (.branch 6091 [(24,3270080724991),(20,97932105044),(12,4197090215),(6,23909204),(2,373580)] (.branch 1951 [(12,336091076),(8,7658324)] (.branch 127 [(26,1199481086648889884278783),(8,8167707988)] (.branch 61 [(26,64275617240404),(20,3923072340),(18,61298004),(14,10508228),(10,957780)] (.branch 47 [(15,106351628499626801583444),(8,1475924)] .nil .nil) (.branch 73 [(20,304955897105312858222906),(12,73356628),(8,286548)] .nil .nil)) (.branch 1523 [(25,14384328306820939320918015),(15,48974091604),(3,47826260)] (.branch 191 [(6,230904831546394172368879615)] .nil .nil) .nil)) (.branch 4453 [(8,293257503659348),(2,1092468)] (.branch 2927 [(5,24095124444500)] (.branch 2867 [(21,16183682198029),(19,5762012500),(15,1440503124),(7,90031444),(3,241154)] .nil .nil) (.branch 3431 [(3,1895426972771669071188)] .nil .nil)) (.branch 5969 [(3,3071058203988)] (.branch 4583 [(21,38632807057413460),(13,9210778964),(7,35979604),(5,562180),(1,140544)] .nil .nil) .nil))) (.branch 11651 [(1,371336339367801207570)] (.branch 9137 [(17,78869663774294758740),(13,1147704660),(7,48881830),(5,1120804)] (.branch 8191 [(8,2157711396787540),(6,1377959),(2,344488)] (.branch 6143 [(15,3236435382850900),(13,192906580),(9,48226644),(3,3014164)] .nil .nil) (.branch 8977 [(1,5299085489590100635418623)] .nil .nil)) (.branch 11467 [(1,3305137723331678568447)] (.branch 9343 [(16,22060535024725547615780863),(1,586790228)] .nil .nil) .nil)) (.branch 15607 [(6,143949167379192486035455),(1,957228)] (.branch 13943 [(19,7345860091663700),(13,7005558100),(7,109461844),(5,1710340),(1,427584)] (.branch 13723 [(1,834225373950266)] .nil .nil) .nil) (.branch 18047 [(17,145081324884),(11,2266895700),(5,35420244),(1,553440)] (.branch 16381 [(12,276170199610512724),(1,64300884)] .nil .nil) .nil)))) (.branch 91697 [(3,403287670928703487)] (.branch 46831 [(1,735309140)] (.branch 36551 [(3,4138696)] (.branch 28031 [(11,880248148),(7,55015508),(1,3173970)] (.branch 24571 [(24,1618151835260244),(6,395056600404),(1,1507020)] .nil .nil) (.branch 31231 [(1,1944107066788090800)] .nil .nil)) (.branch 36857 [(13,18518529364),(5,72338004),(1,650715)] (.branch 36671 [(3,1062985096)] .nil .nil) .nil)) (.branch 71581 [(12,294628135097684),(8,280979284),(6,17561204),(1,4390300)] (.branch 53861 [(3,7580261860306321407)] (.branch 48767 [(7,6272671110484),(1,5982084)] .nil .nil) .nil) (.branch 73327 [(1,10821155221543202330771455)] (.branch 73091 [(3,2633380802913095385087)] .nil .nil) .nil))) (.branch 146191 [(2,2350483068244)] (.branch 131071 [(24,8838997431939323220),(20,2107381208404),(10,131711325524),(6,118730160),(1,7420634)] (.branch 106867 [(1,235003018251075583)] (.branch 92903 [(15,746854896980),(1,182337620)] .nil .nil) (.branch 111179 [(1,8011291247542789996543)] .nil .nil)) (.branch 144383 [(11,1160706872660),(9,283375700),(3,70843924),(1,759040)] (.branch 137569 [(1,23143035)] .nil .nil) .nil)) (.branch 149503 [(24,44125497268028785523949567),(1,2403733951828)] (.branch 146683 [(8,9212474708),(4,35986228),(1,2249138)] (.branch 146203 [(1,573895508)] .nil .nil) .nil) (.branch 194911 [(26,47394797598781754),(8,8595596662724),(1,47818164)] (.branch 183487 [(18,737533580628),(10,46095848788),(2,180061908)] .nil .nil) .nil)))))
private def B1 : Prices := (.branch 429439 [(2,295911053252)] (.branch 288767 [(13,2321421784404),(1,1554523515)] (.branch 247777 [(6,15935198287188),(1,15196988)] (.branch 215447 [(15,6368893169268293032),(1,6765610324)] (.branch 215401 [(1,907870965849216340)] (.branch 209291 [(1,471281434805999239167)] .nil .nil) (.branch 215443 [(1,7762152116156654157823)] .nil .nil)) (.branch 223087 [(18,2057614397585821370679295),(10,56044213588),(1,202082499)] (.branch 219983 [(1,107938324)] .nil .nil) .nil)) (.branch 286277 [(9,8989861204),(3,96319940),(1,1504997)] (.branch 262111 [(22,1078851582383444),(2,1053565998420),(1,1004757)] (.branch 249727 [(14,68979786014186913748308),(10,3921046868),(1,245065428)] .nil .nil) (.branch 279563 [(1,2194755924)] .nil .nil)) (.branch 288751 [(1,19016033559205204)] (.branch 288721 [(6,1216899703951938900),(1,17708220)] .nil .nil) .nil))) (.branch 366973 [(8,5900252566868),(1,90030708)] (.branch 292381 [(1,2642962925)] (.branch 292363 [(1,19253906027926868)] (.branch 290893 [(1,292314109268)] .nil .nil) (.branch 292367 [(7,146897655124),(1,35863684)] .nil .nil)) (.branch 334559 [(1,385720265659762117443583)] (.branch 293311 [(10,1178975688020),(1,287835860)] .nil .nil) .nil)) (.branch 374783 [(7,3012911519060),(1,11493344)] (.branch 374723 [(13,173793990812),(7,2941825364),(1,31519556)] (.branch 371551 [(8,5833846100),(1,91153844)] .nil .nil) .nil) (.branch 393143 [(1,202272580916564)] (.branch 384977 [(13,33159234939),(9,3010566076),(1,129528260)] .nil .nil) .nil)))) (.branch 569983 [(1,2346055913264468)] (.branch 524221 [(20,134856190547284),(1,526781994324)] (.branch 499423 [(8,1151591033190530674589695),(1,122525108)] (.branch 444643 [(1,1919056797066528642388)] (.branch 439121 [(19,253136022012231625474047),(3,220633126228),(1,3366593)] .nil .nil) (.branch 448439 [(13,56328721748),(1,3520545108)] .nil .nil)) (.branch 499711 [(8,128550977230164),(1,84065666)] (.branch 499651 [(1,7845186900)] .nil .nil) .nil)) (.branch 557357 [(1,286760895862100)] (.branch 547597 [(1,8598003028)] (.branch 524287 [(6,539492676359508),(2,32156268),(1,2009765)] .nil .nil) .nil) (.branch 569923 [(1,41067280166878003068927)] (.branch 559057 [(2,19670069506866151423),(1,2143050)] .nil .nil) .nil))) (.branch 658703 [(5,323203604),(1,20200224)] (.branch 589711 [(2,578703060),(1,1507038)] (.branch 582041 [(1,4679075714388)] (.branch 577531 [(2,594280889800020)] .nil .nil) (.branch 584767 [(1,630956231206947345748)] .nil .nil)) (.branch 655321 [(1,643088340)] (.branch 597943 [(1,10080827645791393108)] .nil .nil) .nil)) (.branch 770047 [(22,13293936298654778611028),(18,3095235745108),(1,176870614005)] (.branch 769907 [(17,1547336504660),(15,96708531540),(13,24177132884),(9,5579338357),(3,377767700),(1,5902619)] (.branch 733529 [(1,1474225067348)] .nil .nil) .nil) (.branch 780287 [(1,382860820)] (.branch 780161 [(1,5981233)] .nil .nil) .nil)))))
private def B2 : Prices := (.branch 196583 [(13,6321387951444),(5,1543307604),(1,6028544)] B0 B1)
private def B3 : Prices := (.branch 1564481 [(1,12576992089428)] (.branch 1154837 [(1,9066240340)] (.branch 999241 [(10,67385528704965104980),(6,980588500),(1,61286780)] (.branch 850523 [(1,437595181241684)] (.branch 837091 [(2,3285861204),(1,2200352)] (.branch 786431 [(1,7253545694315738193461247)] .nil .nil) (.branch 837103 [(1,3285908308)] .nil .nil)) (.branch 896927 [(3,1802617574740),(1,6876439)] (.branch 892351 [(8,13561572663956400),(1,218923444)] .nil .nil) .nil)) (.branch 1100867 [(9,566397492352340),(1,281821951)] (.branch 1048447 [(18,77361733935394233052561407),(14,240815774416),(2,16462015828),(1,4019045)] (.branch 1040257 [(1,261334750548)] .nil .nil) (.branch 1048573 [(24,19342757773601845666643967),(12,16859130058068),(1,4115998548)] .nil .nil)) (.branch 1145107 [(2,287675307348)] (.branch 1118113 [(1,4388966228)] .nil .nil) .nil))) (.branch 1186561 [(14,298089436500),(1,18630589780)] (.branch 1173313 [(8,43287609258712750270447615),(1,287852788)] (.branch 1155071 [(3,2663412390495470686830591),(1,8855543)] (.branch 1155061 [(8,304271552152950100),(1,283374964)] .nil .nil) (.branch 1163381 [(1,38307905666372948)] .nil .nil)) (.branch 1179421 [(6,1120271310903452),(2,72337820)] (.branch 1173463 [(1,5284807529533064347647)] .nil .nil) .nil)) (.branch 1317457 [(1,84729165862228)] (.branch 1317431 [(3,661933544788),(1,9323356)] (.branch 1195813 [(8,17747519189306),(1,270805650)] .nil .nil) .nil) (.branch 1498831 [(8,6024613156180),(1,91928300)] (.branch 1467857 [(1,46094624084)] .nil .nil) .nil)))) (.branch 2190197 [(1,11790518797)] (.branch 1784513 [(19,39348610359060),(1,896615470420)] (.branch 1732279 [(5,445629890647380)] (.branch 1674181 [(2,1682359932244)] (.branch 1572607 [(14,7252369714381039209545727),(1,24692026708)] .nil .nil) (.branch 1723583 [(1,970290969567765200895)] .nil .nil)) (.branch 1756483 [(1,28241024079188)] (.branch 1745167 [(1,31438133803597145571327)] .nil .nil) .nil)) (.branch 1982089 [(1,71412282254521272369151)] (.branch 1793983 [(4,129270098724944072409087)] (.branch 1793683 [(4,7040803668),(1,27503138)] .nil .nil) .nil) (.branch 2096893 [(1,1208776516279782588022783)] (.branch 2080387 [(15,8768403837633779028),(6,32664849748),(1,127597068)] .nil .nil) .nil))) (.branch 2358911 [(1,84988725604801312718847)] (.branch 2291969 [(1,1124592788)] (.branch 2290213 [(1,589158772200788)] (.branch 2279863 [(4,36656014251348),(1,32268829)] .nil .nil) (.branch 2290591 [(8,2301781300564),(1,385342850)] .nil .nil)) (.branch 2358841 [(4,148147795284)] (.branch 2292049 [(4,143952901460)] .nil .nil) .nil)) (.branch 3079627 [(1,55477628038560473939967)] (.branch 2676983 [(1,47093982973738876927)] (.branch 2621093 [(11,5523684276049368404),(9,5144331860),(7,1286082964),(1,321520740)] .nil .nil) .nil) (.branch 3121087 [(2,14056126250190899249151)] (.branch 3120517 [(2,13152338116995274068),(1,11961980)] .nil .nil) .nil)))))
private def B4 : Prices := (.branch 5996527 [(2,367786988)] (.branch 4458551 [(1,34182223)] (.branch 3587707 [(6,901308536148),(1,220046028)] (.branch 3446369 [(5,6926411322708),(1,105688648)] (.branch 3145721 [(7,6473910058308948),(1,385875108)] (.branch 3145327 [(1,3086614228)] .nil .nil) (.branch 3435277 [(1,13168560)] .nil .nil)) (.branch 3519743 [(1,1768469058900)] (.branch 3446977 [(1,3382633428)] .nil .nil) .nil)) (.branch 4194271 [(16,74146866891415924984075604),(4,263422588244),(1,64312154)] (.branch 3995647 [(1,1052551955736778068)] (.branch 3587711 [(1,483886875289582916948)] .nil .nil) .nil) (.branch 4457821 [(1,1119899735380)] (.branch 4366441 [(8,274235782484)] .nil .nil) .nil))) (.branch 5225413 [(1,1470823002478559100927)] (.branch 4680839 [(1,36747706708)] (.branch 4620281 [(1,2552435216900163202536788)] (.branch 4472947 [(1,629511326326499311615)] .nil .nil) (.branch 4620283 [(2,19017132533962068)] .nil .nil)) (.branch 4717631 [(1,165986884481808596991)] (.branch 4693061 [(1,2357994083668)] .nil .nil) .nil)) (.branch 5352871 [(1,5252950740)] (.branch 5335643 [(1,2618022164)] (.branch 5269723 [(4,330966709588),(2,80802418)] .nil .nil) .nil) (.branch 5965121 [(1,214916133702559363760127)] (.branch 5353921 [(1,241775112598150932)] .nil .nil) .nil)))) (.branch 8944721 [(1,19669649493424340991)] (.branch 6979909 [(1,1202401402644)] (.branch 6291437 [(11,3161086383444),(7,8467195668),(1,771749604)] (.branch 6241033 [(1,3513389236650871095295)] (.branch 6160337 [(9,3551192501462614939795455),(1,2015114679)] .nil .nil) (.branch 6290681 [(1,809140873418068)] .nil .nil)) (.branch 6870977 [(1,226248098217022804)] (.branch 6781919 [(1,15271523940628443430911)] .nil .nil) .nil)) (.branch 7928863 [(3,7967598138708)] (.branch 7039687 [(1,6908279508)] (.branch 7026641 [(1,3955647223658281172991)] .nil .nil) .nil) (.branch 7995391 [(12,8034451150164),(6,31384574804),(2,289815233),(1,30648997)] (.branch 7995331 [(6,128550253712724),(1,336260776)] .nil .nil) .nil))) (.branch 9388031 [(1,169119731653370659733503)] (.branch 9239071 [(10,9968841295786872755540),(1,9066608340)] (.branch 9160817 [(11,19305480888570434900),(5,12328889255),(1,166478055)] (.branch 9119683 [(8,35797795668),(1,139835138)] .nil .nil) (.branch 9162367 [(1,20631816303515864662015)] .nil .nil)) (.branch 9355789 [(1,38508524125640020)] (.branch 9312529 [(1,83879804268553875488767)] .nil .nil) .nil)) (.branch 10538903 [(1,82737414484)] (.branch 10485089 [(1,337161988953428)] (.branch 9568183 [(1,161311703132892648788)] .nil .nil) .nil) (.branch 10539959 [(1,11588807476782301183)] (.branch 10539247 [(1,646407148)] .nil .nil) .nil)))))
private def B5 : Prices := (.branch 3128771 [(1,112725855277820913123327)] B3 B4)
private def B6 : Prices := (.branch 786271 [(18,50567180539220),(12,182333583674),(1,3086375764)] B2 B5)
private def B7 : Prices := (.branch 18480127 [(1,4868121186910164308)] (.branch 14228503 [(1,14992554307081295188)] (.branch 12581357 [(1,25187254532442)] (.branch 12319217 [(9,1661535006622414624084),(1,6044629140)] (.branch 11737169 [(5,23589017965908),(1,359939848)] (.branch 10707859 [(1,42031915860)] .nil .nil) (.branch 11889571 [(1,186682117460)] .nil .nil)) (.branch 12474893 [(1,102693576790857044)] (.branch 12474367 [(1,3133827110228)] .nil .nil) .nil)) (.branch 13741907 [(1,1685673924)] (.branch 13741061 [(1,97244430)] (.branch 13394551 [(1,51345777)] .nil .nil) (.branch 13741249 [(1,3452094895444)] .nil .nil)) (.branch 13960381 [(1,3837400309420785663)] (.branch 13785617 [(1,1691035684)] .nil .nil) .nil))) (.branch 16646017 [(2,16335291348),(1,63809730)] (.branch 15724273 [(1,987568207188)] (.branch 14349463 [(1,1009753690933854994431)] (.branch 14229389 [(1,6981886868)] .nil .nil) (.branch 14351863 [(1,252480643979970347007)] .nil .nil)) (.branch 15990781 [(1,48460645906085413160657128)] (.branch 15988771 [(1,36003511558856096350207)] .nil .nil) .nil)) (.branch 17891971 [(1,1150680271508820)] (.branch 17611981 [(1,1106126337364)] (.branch 16777183 [(1,309484401078790636309577727)] .nil .nil) .nil) (.branch 18477721 [(8,4641997706580),(1,4533200884)] (.branch 18228193 [(1,1144827737428)] .nil .nil) .nil)))) (.branch 23975057 [(1,183808769)] (.branch 20408099 [(1,625848368)] (.branch 18775423 [(1,660601468957214375935)] (.branch 18711551 [(1,2118723312)] (.branch 18711487 [(1,75211595404628)] .nil .nil) (.branch 18771967 [(10,285288406149476666),(6,18421556948),(1,1151347308)] .nil .nil)) (.branch 19134103 [(8,689378713126949517000703),(1,4694233268)] (.branch 18870727 [(1,1327909360709536841727)] .nil .nil) .nil)) (.branch 21411703 [(1,1344769144148)] (.branch 21078823 [(1,19552430839964)] (.branch 21076633 [(1,338873590043988)] .nil .nil) .nil) (.branch 23486417 [(3,11800577987924),(1,180062529)] (.branch 23472881 [(1,46069441108)] .nil .nil) .nil))) (.branch 24952831 [(1,275105651899010)] (.branch 24641489 [(1,110975400678254176108543)] (.branch 23986111 [(4,432095362246669420724223)] (.branch 23982271 [(10,6024858096980),(2,23534601940),(1,91932037)] .nil .nil) (.branch 24638387 [(1,202823710583117140)] .nil .nil)) (.branch 24948607 [(6,105153253391035880788),(1,1412474979)] (.branch 24948263 [(3,14381694457643664979001343),(1,191270015)] .nil .nil) .nil)) (.branch 26786381 [(1,841163793748)] (.branch 25161727 [(1,106051510410463761748)] (.branch 25034561 [(1,12578431587668)] .nil .nil) .nil) (.branch 27346961 [(1,3354560548)] (.branch 26789029 [(1,112910254048925799764)] .nil .nil) .nil)))))
private def B8 : Prices := (.branch 37421633 [(1,12892954337512)] (.branch 33292033 [(1,535274810856788)] (.branch 31715329 [(1,130540621635343700)] (.branch 28153369 [(6,7242472343557460),(1,431684990)] (.branch 27716417 [(1,7265692418047)] (.branch 27577153 [(4,1940569624605299310591),(1,422849678)] .nil .nil) (.branch 27915053 [(7,897645674845524),(1,3424246500)] .nil .nil)) (.branch 28703743 [(1,112671759188)] (.branch 28555073 [(11,896705439060),(1,56044089940)] .nil .nil) .nil)) (.branch 31981507 [(6,4500996968998340919295),(1,1810645318)] (.branch 31977481 [(6,125522272084),(1,1961285500)] (.branch 31975711 [(1,7844707764)] .nil .nil) .nil) (.branch 33288097 [(1,585610395488566116351)] (.branch 31981567 [(1,9218059086331171305422847)] .nil .nil) .nil))) (.branch 36954737 [(1,1160477287764)] (.branch 35791871 [(3,17983363110228)] (.branch 33554167 [(6,579272380325388342351188),(1,2057988908)] (.branch 33548287 [(1,8837446124111746388)] .nil .nil) (.branch 35046017 [(1,751300874134413)] .nil .nil)) (.branch 36671377 [(1,2249177788)] (.branch 36478903 [(1,143191853908)] .nil .nil) .nil)) (.branch 37228001 [(1,18704936097108)] (.branch 36962257 [(1,1331705654815780058955775)] (.branch 36962047 [(1,1331698088768406076522495)] .nil .nil) .nil) (.branch 37417013 [(9,42127811451029251162111),(1,18359281044)] (.branch 37250497 [(1,655317673470960074751)] .nil .nil) .nil)))) (.branch 42818969 [(1,336157452628)] (.branch 38268133 [(1,673220115308455395327)] (.branch 37741007 [(3,79535295744244536660),(1,289347719)] (.branch 37539353 [(5,75445490505044),(3,1151206824),(1,170549158)] (.branch 37425151 [(2,10534243506117784109055)] .nil .nil) (.branch 37547353 [(1,603692549363028)] .nil .nil)) (.branch 37741567 [(1,1359783256620628868857855)] (.branch 37741471 [(1,6349193748)] .nil .nil) .nil)) (.branch 40167221 [(1,10529595981823)] (.branch 38273023 [(1,35501537976949)] (.branch 38272951 [(8,2403745445204),(6,9389630644),(1,2347407660)] .nil .nil) .nil) (.branch 42157783 [(1,677819805160788)] (.branch 42155569 [(8,113468338408),(1,7091771149)] .nil .nil) .nil))) (.branch 47972291 [(1,5431939410)] (.branch 47558527 [(1,1673316909964763070463)] (.branch 46972867 [(10,48335201395627348),(1,46096040148)] (.branch 46972543 [(8,105772763575722300145663),(1,11523930548)] .nil .nil) (.branch 46972927 [(1,3020953945986388)] .nil .nil)) (.branch 47964541 [(2,753107246420)] (.branch 47962531 [(1,771149503223124)] .nil .nil) .nil)) (.branch 49282931 [(1,24761847272788)] (.branch 49277009 [(1,443847838740665155452927)] (.branch 48892079 [(1,23989713428)] .nil .nil) .nil) (.branch 50063201 [(1,25153888212308)] (.branch 49891381 [(1,134290492034)] .nil .nil) .nil)))))
private def B9 : Prices := (.branch 27484049 [(1,842844168)] B7 B8)
private def B10 : Prices := (.branch 71572093 [(1,161166025682463242584063)] (.branch 57409463 [(3,19315823892)] (.branch 55842097 [(1,7859076476274596642815)] (.branch 55154497 [(1,211425570)] (.branch 55145711 [(1,108232648788)] (.branch 55141903 [(1,13094113967684370)] .nil .nil) (.branch 55151441 [(1,6765243428)] .nil .nil)) (.branch 55841333 [(1,109597922900)] (.branch 55768367 [(3,27363678740),(1,427557479)] .nil .nil) .nil)) (.branch 57110527 [(1,896711421268)] (.branch 56213431 [(2,220656454484)] (.branch 56203211 [(1,1977474688411135639551)] .nil .nil) (.branch 56908213 [(8,234234792304268628),(1,13961481588)] .nil .nil)) (.branch 57397783 [(4,504876238536508964863),(1,880099338)] (.branch 57394049 [(1,6654742853158)] .nil .nil) .nil))) (.branch 66576067 [(1,4083332108)] (.branch 63962953 [(4,2304508250370532393877503),(1,980765278)] (.branch 63926143 [(8,575795507588066082553855),(1,15683213748)] (.branch 63426721 [(1,1142594228243729653694463)] .nil .nil) (.branch 63955267 [(1,18001807289348786225151)] .nil .nil)) (.branch 66572383 [(1,4046955556579130130)] (.branch 63963007 [(6,257101950440788),(2,3923064428),(1,245191525)] .nil .nil) .nil)) (.branch 70091843 [(1,2031757644720)] (.branch 67108351 [(16,18536720866165638426875220),(4,4214762354004),(1,1028994714)] (.branch 66584449 [(1,734095391760616)] .nil .nil) .nil) (.branch 71526881 [(1,629157098864401973247)] (.branch 70966241 [(1,624225657272431280127)] .nil .nil) .nil)))) (.branch 76536631 [(1,75107947220)] (.branch 73924511 [(7,594285255021908),(1,9068073348)] (.branch 73286911 [(2,17979722164)] (.branch 72944593 [(1,300240697965237588)] (.branch 71583553 [(1,1259311182096313090047)] .nil .nil) (.branch 72957463 [(1,5257139250891147987386367)] .nil .nil)) (.branch 73912529 [(1,9735191441135981908)] (.branch 73530607 [(1,4509877228)] .nil .nil) .nil)) (.branch 75074123 [(5,38625733179168084),(1,2302273104)] (.branch 74893297 [(1,19632828448767)] (.branch 74850301 [(6,1316780420672536969215),(1,3128437069)] .nil .nil) .nil) (.branch 76528513 [(4,76902380295508),(1,1173437198)] (.branch 75090313 [(1,1321002756429429342207)] .nil .nil) .nil))) (.branch 84317201 [(1,10342909988)] (.branch 83872111 [(1,90496951879861127173460)] (.branch 82709401 [(1,20291373044)] (.branch 76545829 [(4,4807486305620),(1,1173702710)] .nil .nil) (.branch 83586793 [(1,20506626548)] .nil .nil)) (.branch 84311231 [(1,22101683339263)] (.branch 84300389 [(1,11864225015237120622591)] .nil .nil) .nil)) (.branch 93926197 [(1,360050420)] (.branch 93158183 [(1,2856850944)] (.branch 85366991 [(7,11513738572550561420628)] .nil .nil) .nil) (.branch 93945667 [(6,377618491594068),(1,5762000908)] (.branch 93945343 [(1,5900268582228)] .nil .nil) .nil)))))
private def B11 : Prices := (.branch 112608893 [(1,13813357540)] (.branch 100628483 [(1,3160002708820)] (.branch 99776671 [(6,1682152685827633010004),(1,6119635820)] (.branch 97795969 [(2,23992611060),(1,257063688)] (.branch 95944691 [(1,3159274710535329108)] (.branch 95929027 [(2,94138351828),(1,367727935)] .nil .nil) (.branch 97778189 [(1,55044226943170241363967)] .nil .nil)) (.branch 98554111 [(6,96714434260),(2,5579678898)] (.branch 98553971 [(1,2856791538450)] .nil .nil) .nil)) (.branch 99876737 [(1,3514100277626414301183)] (.branch 99856417 [(1,1644040173691163988)] (.branch 99793051 [(1,28763388627056953806290943)] .nil .nil) .nil) (.branch 100138817 [(13,12578503562580),(1,786156472660)] (.branch 100126211 [(11,11888091874399152),(3,196514376788),(1,767634283)] .nil .nil) .nil))) (.branch 110308421 [(1,216498660948)] (.branch 107136181 [(1,379097254)] (.branch 100650623 [(1,3086619104)] (.branch 100646911 [(8,414263724888905044),(1,24692042164)] .nil .nil) (.branch 100663097 [(1,49199839387)] .nil .nil)) (.branch 109924277 [(1,3451915429204)] (.branch 108855293 [(3,218774174782804),(1,568713366)] .nil .nil) .nil)) (.branch 111690497 [(1,2462781636930061)] (.branch 111677021 [(1,219184766548)] (.branch 110308993 [(1,6927993075028)] .nil .nil) .nil) (.branch 112426861 [(2,6895514140)] (.branch 112405093 [(1,1723544758)] .nil .nil) .nil)))) (.branch 145816201 [(4,143094298580),(1,2235848414)] (.branch 125812273 [(1,7901681743188)] (.branch 114220927 [(1,112088803028)] (.branch 112638047 [(1,3537135043924)] (.branch 112634801 [(1,12753725158)] .nil .nil) (.branch 114220543 [(4,16075112340401741103103),(1,1751381658)] .nil .nil)) (.branch 114806623 [(1,450654264148)] (.branch 114800311 [(2,28840287196500),(1,301760816)] .nil .nil) .nil)) (.branch 127926013 [(8,2056815587448148),(1,31384515188)] (.branch 127910473 [(8,134779091862085260628),(1,31380702708)] (.branch 127836937 [(1,17991449432418299150335)] .nil .nil) .nil) (.branch 133168771 [(1,522731815764)] (.branch 133152769 [(1,8166703164)] .nil .nil) .nil))) (.branch 147822977 [(1,1133309489)] (.branch 146664299 [(1,1207343538083550548)] (.branch 146573821 [(1,20628431426183430668287)] (.branch 146573071 [(2,575348161364),(1,385277785)] .nil .nil) (.branch 146597887 [(1,2578977301822273748991)] .nil .nil)) (.branch 147078977 [(3,2649539304044935006650367),(1,1127605489)] (.branch 147052237 [(1,8325418955)] .nil .nil) .nil)) (.branch 147848887 [(1,650246281640959541247)] (.branch 147848191 [(1,83231132236875240046591)] (.branch 147847807 [(2,2600966127002910195711)] .nil .nil) .nil) (.branch 150157411 [(2,147354472660)] (.branch 149661961 [(1,587473084244)] .nil .nil) .nil)))))
private def B12 : Prices := (.branch 95444801 [(1,429845170218051143991295)] B10 B11)
private def B13 : Prices := (.branch 50317313 [(1,28326129009635576774655)] B9 B12)
private def B14 : Prices := (.branch 10707077 [(7,336230770004),(1,328350360)] B6 B13)
private def B15 : Prices := (.branch 199621133 [(1,22603254443)] (.branch 168622417 [(2,10342174908),(1,646385930)] (.branch 150966271 [(1,9259264620)] (.branch 150964027 [(1,42492595983971843571711)] (.branch 150184063 [(8,1352737780327574191210495),(1,36845156788)] (.branch 150177761 [(1,676340508478935406739455)] .nil .nil) (.branch 150208321 [(1,589617729364)] .nil .nil)) (.branch 150964223 [(1,18518278020)] (.branch 150964031 [(1,10623149277467937603583)] .nil .nil) .nil)) (.branch 168613121 [(1,18910362978)] (.branch 153064063 [(4,37551716788),(1,2346982298)] (.branch 153047683 [(1,344632744064358897680383)] .nil .nil) (.branch 167749951 [(1,168569465427284)] .nil .nil)) (.branch 168622367 [(1,22209644916932695380)] (.branch 168622229 [(1,76372898795)] .nil .nil) .nil))) (.branch 191888887 [(1,11769185068)] (.branch 190228021 [(1,11667318620)] (.branch 171313057 [(1,2820505245905671508)] (.branch 168627967 [(2,23732276542045134258175)] .nil .nil) (.branch 171313231 [(1,10759384577364)] .nil .nil)) (.branch 191858053 [(1,110598637567850095642148863)] (.branch 191850367 [(1,108002155166511612821503)] .nil .nil) .nil)) (.branch 197096191 [(1,178538826554)] (.branch 195591937 [(2,27527117955933547790335)] (.branch 191889371 [(1,6751507029155928604671)] .nil .nil) .nil) (.branch 197130737 [(1,28409533238287079953137663)] (.branch 197108221 [(1,543280896993805)] .nil .nil) .nil)))) (.branch 224853721 [(2,38734663950568)] (.branch 218715437 [(1,26829093604)] (.branch 201325001 [(3,106067940206559188308),(1,1543491673)] (.branch 200277443 [(5,1803938835331031505043455),(1,6141841584)] (.branch 200253377 [(1,1609853451982164)] .nil .nil) (.branch 201261061 [(1,50561072092500)] .nil .nil)) (.branch 214174861 [(1,757849507)] (.branch 201326143 [(1,13258567733560563028)] .nil .nil) .nil)) (.branch 220618561 [(4,148457381389),(1,2319646583)] (.branch 220617223 [(1,865996139348)] (.branch 220573867 [(1,226971078517675348)] .nil .nil) .nil) (.branch 224812771 [(1,14458307604731220)] (.branch 223073341 [(1,855114472)] .nil .nil) .nil))) (.branch 251584937 [(1,1106482254419169640447)] (.branch 229566853 [(1,230688363599188)] (.branch 227693069 [(1,4005618830872049352703)] (.branch 225226951 [(2,13813919660)] .nil .nil) (.branch 228400283 [(1,28689511814484)] .nil .nil)) (.branch 229636607 [(1,28168757124)] (.branch 229600621 [(2,9656346116)] .nil .nil) .nil)) (.branch 255813121 [(1,15689871420)] (.branch 255721471 [(2,4210208860181714260)] (.branch 255658267 [(1,4497587796856979587071)] .nil .nil) .nil) (.branch 255850591 [(2,15692169580)] (.branch 255850531 [(1,62768663604)] .nil .nil) .nil)))))
private def B16 : Prices := (.branch 402651967 [(10,1618476224304468),(1,395135796948)] (.branch 335488253 [(1,168563612472660)] (.branch 299572807 [(1,658767569323990974463)] (.branch 293146141 [(2,5157081450674604998655)] (.branch 280360687 [(1,17195455468)] (.branch 266305411 [(1,1020837407)] .nil .nil) (.branch 291791233 [(1,641655707133192175615)] .nil .nil)) (.branch 295697539 [(1,10403932237927911784447)] (.branch 295662007 [(1,325083814588089106431)] .nil .nil) .nil)) (.branch 306151423 [(1,20161958690935887188)] (.branch 300367937 [(1,25871600099560)] (.branch 300314821 [(2,4715343109460)] .nil .nil) .nil) (.branch 328055723 [(1,2575456129364)] (.branch 306181783 [(1,21545627559788032294911)] .nil .nil) .nil))) (.branch 383778743 [(1,197454658603930964)] (.branch 380530687 [(1,23339215468)] (.branch 337244833 [(1,82737399028)] (.branch 337187833 [(1,5421361727362388)] .nil .nil) (.branch 375783377 [(1,6610851080582916472831)] .nil .nil)) (.branch 383777657 [(3,49363524963882324)] (.branch 383479597 [(1,376321311188)] .nil .nil) .nil)) (.branch 402497551 [(6,1083385408130),(1,24686516460)] (.branch 400506563 [(7,3144243523924),(5,49128805060),(1,12282201264)] (.branch 400504843 [(1,26375713106144089428)] .nil .nil) .nil) (.branch 402650111 [(1,790267951188)] (.branch 402603647 [(1,3160707031380)] .nil .nil) .nil)))) (.branch 507447169 [(1,7780856590)] (.branch 449707441 [(2,18913410088)] (.branch 437430683 [(1,230460058604238361940)] (.branch 428583013 [(1,430676783879508)] (.branch 420506357 [(1,845121341445460)] .nil .nil) (.branch 435421171 [(2,73250281565)] .nil .nil)) (.branch 441237457 [(1,485145714581812805631)] (.branch 439722083 [(1,3371202635)] .nil .nil) .nil)) (.branch 455630081 [(1,8015529152384331677695)] (.branch 450552001 [(1,63409556994207229411327)] (.branch 450447761 [(1,1981090203700658438143)] .nil .nil) .nil) (.branch 459259903 [(1,8079385656316445851647)] (.branch 459182263 [(1,7741435640700625835348)] .nil .nil) .nil))) (.branch 536866807 [(1,134872395076948)] (.branch 511703623 [(1,288063530733366595813375)] (.branch 511595011 [(1,526432586916255060)] (.branch 509533357 [(1,70029731345154965503)] .nil .nil) (.branch 511611391 [(1,2056443132728660)] .nil .nil)) (.branch 532672417 [(1,4685436130296370036735)] (.branch 511705021 [(10,2106183149960910164),(2,502153193940),(1,1961535912)] .nil .nil) .nil)) (.branch 583663543 [(1,38437842712138175828)] (.branch 575227199 [(1,5059751951308152635391)] (.branch 558809837 [(1,17136835000)] .nil .nil) .nil) (.branch 586295249 [(1,41256860389460815118335)] (.branch 586292281 [(1,6312391223821)] .nil .nil) .nil)))))
private def B17 : Prices := (.branch 255852511 [(2,16454555891225940),(1,672526599)] B15 B16)
private def B18 : Prices := (.branch 798355423 [(4,13459616417193414448468),(1,12241449818)] (.branch 685094161 [(1,180470696992100930900)] (.branch 600757457 [(1,301846178714964)] (.branch 600629647 [(1,21132776987631816802303)] (.branch 598766591 [(1,1175179229268)] (.branch 588315907 [(1,605378586942461268)] .nil .nil) (.branch 600621457 [(1,42264977655248818536447)] .nil .nil)) (.branch 600702943 [(1,10821302201020641194278911)] (.branch 600698393 [(3,4829064039060820),(1,4605354345)] .nil .nil) .nil)) (.branch 612366631 [(1,86182941599553938259967)] (.branch 603856831 [(3,151701718226260)] (.branch 600832711 [(1,6141845489)] .nil .nil) (.branch 612228103 [(1,157496074587952468)] .nil .nil)) (.branch 670999807 [(1,11804353440511229427711)] (.branch 668852791 [(1,10753925757359444)] .nil .nil) .nil))) (.branch 751566847 [(1,3020954006279508)] (.branch 685252927 [(1,6027548489632308002815)] (.branch 685252037 [(3,1377199443236180),(1,5253598949)] (.branch 685172249 [(1,336191183508)] .nil .nil) (.branch 685252801 [(1,12055094762649174409215)] .nil .nil)) (.branch 751566707 [(1,92192182724)] (.branch 751472237 [(1,1474889510484)] .nil .nil) .nil)) (.branch 767557631 [(3,1506459777108)] (.branch 767376901 [(1,47065783260)] (.branch 760936387 [(1,53546137952278930259967)] .nil .nil) .nil) (.branch 798353461 [(1,783450863060)] (.branch 788527601 [(3,1701622708975080758924628),(1,6045378273)] .nil .nil) .nil)))) (.branch 882473671 [(4,14529082966683243860),(1,13531262954)] (.branch 805300007 [(1,1580535480404)] (.branch 805169153 [(3,424202822065650488660),(1,4115309003)] (.branch 798489101 [(1,97947996388)] (.branch 798388583 [(1,24483916544)] .nil .nil) (.branch 801105761 [(1,1572303573588)] .nil .nil)) (.branch 805300003 [(1,50577135121748)] (.branch 805203967 [(1,186724074641564)] .nil .nil) .nil)) (.branch 870842341 [(6,14001547137865044),(2,36625140740)] (.branch 805304831 [(1,98784059268)] (.branch 805300211 [(1,7083495566759730085887)] .nil .nil) .nil) (.branch 882282449 [(1,7262967339888760148)] (.branch 879436853 [(1,113117848982082900)] .nil .nil) .nil))) (.branch 910622773 [(1,234258296009479508)] (.branch 899414881 [(1,3530503212884)] (.branch 882474053 [(1,99923215846)] (.branch 882473861 [(1,27712032499028)] .nil .nil) (.branch 893277113 [(1,1753205213780)] .nil .nil)) (.branch 901067521 [(1,236209444225023)] (.branch 900907807 [(1,1981117218701352894463)] .nil .nil) .nil)) (.branch 1023408163 [(1,288063788845920239484927)] (.branch 913764343 [(1,16075112322809555058687)] (.branch 910628791 [(1,57192344761684)] .nil .nil) .nil) (.branch 1073602561 [(2,4315389869512020),(1,4115476482)] (.branch 1023410041 [(10,269591442931571840340),(8,1004306386900),(6,172166809181),(1,62769149180)] .nil .nil) .nil)))))
private def B19 : Prices := (.branch 1323345833 [(1,40582605544)] (.branch 1197490733 [(1,36723049144)] (.branch 1172783057 [(1,10315908864241467129855)] (.branch 1145089987 [(1,17979439582548)] (.branch 1144414489 [(1,4492208340820)] (.branch 1117619317 [(1,1096757089748)] .nil .nil) (.branch 1144498841 [(1,2246269725268)] .nil .nil)) (.branch 1172584529 [(1,632601972400471858828628)] (.branch 1167327013 [(1,18768476713080148)] .nil .nil) .nil)) (.branch 1182728191 [(1,4868121446218814804)] (.branch 1182601169 [(1,1331490546009078241427455)] (.branch 1176624367 [(1,18474571394388)] .nil .nil) .nil) (.branch 1197450481 [(1,313904458891263)] (.branch 1197338273 [(1,154008021705774420)] .nil .nil) .nil))) (.branch 1224512503 [(1,43083703532979010666495)] (.branch 1201254713 [(1,589415645844)] (.branch 1201169587 [(1,1320699927837395648511)] (.branch 1197595727 [(1,21068326835381633810431)] .nil .nil) (.branch 1201185967 [(1,5282871751351434477567)] .nil .nil)) (.branch 1201664467 [(2,19784253415032706388),(1,4606380455)] (.branch 1201520071 [(1,18423307754)] .nil .nil) .nil)) (.branch 1224734359 [(1,21545754698516575289343)] (.branch 1224596353 [(1,689386459881258547675135)] (.branch 1224579073 [(1,18776879118)] .nil .nil) .nil) (.branch 1312287677 [(1,2637397279462740)] (.branch 1224734431 [(1,5386438991288492621823)] .nil .nil) .nil)))) (.branch 1596516001 [(1,18024072259682420091)] (.branch 1527119681 [(1,187326680868)] (.branch 1503133649 [(1,48335262653437268)] (.branch 1349049271 [(2,1355639826371924),(1,5171355537)] (.branch 1342088431 [(1,20578689274)] .nil .nil) (.branch 1370353591 [(1,352524345619600724)] .nil .nil)) (.branch 1527108221 [(1,214921375470313157951487)] (.branch 1521865027 [(1,6117199379780948)] .nil .nil) .nil)) (.branch 1576769489 [(1,887642310388695923949567)] (.branch 1534865407 [(1,385590934033748)] (.branch 1534865347 [(1,86896991952)] .nil .nil) .nil) (.branch 1577046271 [(2,89285081187)] (.branch 1577045849 [(1,3169500487308628)] .nil .nil) .nil))) (.branch 1714319041 [(1,1764038718417884500)] (.branch 1610283007 [(1,29008279801144967207845887)] (.branch 1596976679 [(1,53847429120659752834388)] (.branch 1596518101 [(1,391679107444)] .nil .nil) (.branch 1610147873 [(1,12944111856604500)] .nil .nil)) (.branch 1610600063 [(1,226671807611553043185663)] (.branch 1610409967 [(1,28330631747245831094271)] .nil .nil) .nil)) (.branch 1749716047 [(1,7033055972513108)] (.branch 1741859453 [(1,13674757945684)] (.branch 1714350901 [(1,58904648429305069567)] .nil .nil) .nil) (.branch 1758982097 [(1,215768470564)] (.branch 1758782341 [(1,6741998972)] .nil .nil) .nil)))))
private def B20 : Prices := (.branch 1073733343 [(1,67436180518228)] B18 B19)
private def B21 : Prices := (.branch 588208757 [(3,18914635291120980),(1,4509600469)] B17 B20)
private def B22 : Prices := (.branch 2290075537 [(1,140457966268)] (.branch 2045625097 [(1,1943034004849154204)] (.branch 1821053473 [(1,7148241899348)] (.branch 1798832081 [(1,13791045953)] (.branch 1798602251 [(1,988792044359293861887)] (.branch 1786557301 [(1,109575514460)] .nil .nil) (.branch 1798687333 [(1,27579872438)] .nil .nil)) (.branch 1802207431 [(1,4737230960)] (.branch 1801717717 [(1,29663554906032002388)] .nil .nil) .nil)) (.branch 1836806071 [(1,483860016247740912980)] (.branch 1821248311 [(1,111703229740)] (.branch 1821223199 [(1,4004912168151807950847)] .nil .nil) (.branch 1821556663 [(1,500705682905337167871)] .nil .nil)) (.branch 2012930809 [(1,7716234766)] (.branch 2012930473 [(1,493838942708)] .nil .nil) .nil))) (.branch 2147074051 [(2,138084046299551060),(1,8198425428)] (.branch 2046816223 [(1,8034435947348)] (.branch 2046445507 [(1,2250090630556451602431)] (.branch 2045763583 [(1,118601412693699)] .nil .nil) (.branch 2046804187 [(1,9217986573873571013066751)] .nil .nil)) (.branch 2130702241 [(1,8564445726725460)] (.branch 2046820351 [(1,32137808604500)] .nil .nil) .nil)) (.branch 2270908061 [(1,159800948395503993749503)] (.branch 2147483647 [(1,79228162477370849446124847103)] (.branch 2147477503 [(1,134873040401748)] .nil .nil) .nil) (.branch 2288855609 [(1,1087033075366282475)] (.branch 2282705021 [(1,598397425025023)] .nil .nil) .nil)))) (.branch 2402807321 [(1,1207272917849428)] (.branch 2382604097 [(1,18266631409)] (.branch 2352970447 [(2,82787787721273354747903),(1,9019720045)] (.branch 2333199361 [(1,143102894140)] (.branch 2290175513 [(1,271914982451929717)] .nil .nil) (.branch 2334654391 [(1,572768543924)] .nil .nil)) (.branch 2365159441 [(1,9968661176540789560660)] (.branch 2365137923 [(1,4641977363540)] .nil .nil) .nil)) (.branch 2395080461 [(1,18362283533)] (.branch 2395066367 [(3,300845883069780),(1,18362175479)] (.branch 2384039809 [(1,100265902823)] .nil .nil) .nil) (.branch 2402793571 [(1,603633004631380)] (.branch 2402504843 [(1,294707260740)] .nil .nil) .nil))) (.branch 2449454191 [(1,9389574397)] (.branch 2448903073 [(1,5514439483514631281967103)] (.branch 2415427583 [(1,3250751453416)] (.branch 2403039187 [(1,169098849798904682119167)] .nil .nil) (.branch 2415524351 [(1,87028436536543673495584767)] .nil .nil)) (.branch 2449024951 [(2,21541851282704389111807),(1,6253869200)] (.branch 2449008643 [(1,39375565864916308)] .nil .nil) .nil)) (.branch 2683999231 [(1,2633897912020)] (.branch 2674763653 [(1,167989422814548)] (.branch 2624578559 [(1,5274801000240468)] .nil .nil) .nil) (.branch 2740404673 [(1,172112028955988)] (.branch 2697520303 [(1,189821116115861679112191)] .nil .nil) .nil)))))
private def B23 : Prices := (.branch 3221200127 [(1,25288568463700)] (.branch 3154092497 [(1,1547608051860)] (.branch 3069724673 [(1,23534555825)] (.branch 3006267391 [(1,170200984597)] (.branch 3005626837 [(1,11521569540)] (.branch 3004528721 [(1,105712456471246507343871)] .nil .nil) (.branch 3006261329 [(1,3384749350265683020087295)] .nil .nil)) (.branch 3054239171 [(1,214922974881499572076543)] (.branch 3053855261 [(1,26861994952115290636287)] .nil .nil) .nil)) (.branch 3153539071 [(4,811249961098630484),(1,48354265754)] (.branch 3070230523 [(1,47076868018)] (.branch 3070230431 [(1,6025838925908)] .nil .nil) .nil) (.branch 3153731551 [(1,48357217114)] (.branch 3153719551 [(1,50706024355943764)] .nil .nil) .nil))) (.branch 3204439087 [(1,805023460021588)] (.branch 3193030111 [(1,3133426882260)] (.branch 3192837091 [(1,783309366324)] (.branch 3154110403 [(1,773808418868)] .nil .nil) (.branch 3192853471 [(1,195828346220)] .nil .nil)) (.branch 3193438207 [(2,205378509895718228),(1,12241513125)] (.branch 3193432117 [(1,224717807689908971634687)] .nil .nil) .nil)) (.branch 3220545541 [(1,182332424474)] (.branch 3220289603 [(1,1580088765204)] (.branch 3204441953 [(11,402512090010964),(1,6289251406420)] .nil .nil) .nil) (.branch 3220695041 [(1,414262938859558228)] (.branch 3220676611 [(2,3160557314260)] .nil .nil) .nil)))) (.branch 4093132801 [(1,4500447108730848280575)] (.branch 3597653963 [(1,4841825493517)] (.branch 3547634693 [(1,6962824357460)] (.branch 3528483781 [(1,969902236407131275263)] (.branch 3501036989 [(1,461129740675133560148)] .nil .nil) (.branch 3529125401 [(1,27056628073)] .nil .nil)) (.branch 3596949253 [(1,63278200451099156021247)] (.branch 3575937809 [(1,7863570402398665965567)] .nil .nil) .nil)) (.branch 3673438213 [(1,944994350886376788)] (.branch 3654388147 [(1,918060262806868)] (.branch 3604213273 [(1,3621821056243028)] .nil .nil) .nil) (.branch 4090777987 [(1,287862909654822308282367)] (.branch 4090766377 [(1,250900337788)] .nil .nil) .nil))) (.branch 4580613761 [(1,9426926768319976788)] (.branch 4294434817 [(1,302193985025126315327487)] (.branch 4261412863 [(1,1199481086367414907568127)] (.branch 4093478401 [(1,15691667202)] .nil .nil) (.branch 4294148101 [(1,180599600132)] .nil .nil)) (.branch 4565859407 [(1,2294082576078164)] (.branch 4485905647 [(1,18031283165549908)] .nil .nil) .nil)) (.branch 4668799873 [(1,328537583879847172636671)] (.branch 4666109089 [(1,1172226146817364)] (.branch 4581056773 [(1,1123885928308)] .nil .nil) .nil) (.branch 4690356277 [(1,1140512779753787792776)] (.branch 4669128193 [(4,328560687345935583281151),(1,71593298958)] .nil .nil) .nil)))))
private def B24 : Prices := (.branch 2741011967 [(1,90256268464273839444)] B22 B23)
private def B25 : Prices := (.branch 6307454977 [(1,24178577410)] (.branch 4897796803 [(4,344651810264487603208191),(1,75099550978)] (.branch 4789176661 [(1,4699778696660)] (.branch 4730404817 [(3,608449845930579284),(1,36266436929)] (.branch 4730398721 [(3,580262243108),(1,36266390193)] (.branch 4706524399 [(1,18041676861)] .nil .nil) (.branch 4730404351 [(1,18568413879124)] .nil .nil)) (.branch 4789158181 [(1,13200150349989243)] (.branch 4765183937 [(3,598557931115860),(1,36533076849)] .nil .nil) .nil)) (.branch 4805623807 [(1,4944999302319920468)] (.branch 4804727491 [(1,13243063368327400)] (.branch 4790151221 [(1,168538462921436925263871)] .nil .nil) (.branch 4805610059 [(1,676329489718759603044351)] .nil .nil)) (.branch 4831045633 [(1,1185216528628)] (.branch 4805889857 [(1,9432359826004)] .nil .nil) .nil))) (.branch 6011384713 [(1,377547020694868)] (.branch 5248819987 [(1,1318615555560788)] (.branch 4898909623 [(1,43091264751297923907583)] (.branch 4898413441 [(1,1230585955865940)] .nil .nil) (.branch 5116704539 [(1,22503504546098950701055)] .nil .nil)) (.branch 6011242207 [(1,1575811077111807)] (.branch 5509822561 [(1,21120986482)] .nil .nil) .nil)) (.branch 6108479297 [(1,196426280144819540)] (.branch 6087265441 [(1,382312735110484)] (.branch 6012522611 [(1,12373802574088066388)] .nil .nil) .nil) (.branch 6139461571 [(1,94138410754)] (.branch 6136042117 [(1,26986598624659052167167)] .nil .nil) .nil)))) (.branch 6441383939 [(1,28329506159600290758655)] (.branch 6407722817 [(1,3144055995540)] (.branch 6386876413 [(8,449436472400753283039231),(1,1566913679988)] (.branch 6386843383 [(1,7190946369938129516756991)] (.branch 6386090677 [(1,100270138416468)] .nil .nil) (.branch 6386858143 [(1,224717593381898578558975)] .nil .nil)) (.branch 6391939457 [(1,2150613687016)] (.branch 6387874733 [(1,802385203795284)] .nil .nil) .nil)) (.branch 6440329381 [(1,101121758387540)] (.branch 6408845897 [(1,12578428213844)] (.branch 6408105007 [(1,23776285794440112)] .nil .nil) .nil) (.branch 6440609921 [(1,790048150308)] (.branch 6440345761 [(1,395007873340)] .nil .nil) .nil))) (.branch 7058650961 [(1,907921257450001748)] (.branch 6728500333 [(1,1523746536949)] (.branch 6442431487 [(2,906691626381660951412735)] (.branch 6441656321 [(1,7082676027076269572095)] .nil .nil) (.branch 6442432511 [(3,226672942624212256817151),(1,49391982583)] .nil .nil)) (.branch 6857534053 [(1,15079876858286761312255)] (.branch 6853581829 [(1,1681412075380)] .nil .nil) .nil)) (.branch 7094900821 [(1,3900462975303494402047)] (.branch 7059791087 [(1,54125064999)] (.branch 7059750977 [(1,54124757489)] .nil .nil) .nil) (.branch 7148203841 [(1,14029541405268)] (.branch 7146649483 [(1,31431296824791355359231)] .nil .nil) .nil)))))
private def B26 : Prices := (.branch 9380676607 [(2,2356626084779348)] (.branch 8181517147 [(1,2155213379452397770068)] (.branch 7284251263 [(1,4100668909214983107117055)] (.branch 7206944581 [(1,1889257280241663)] (.branch 7194549121 [(1,1807424222909780)] (.branch 7193884783 [(1,15819519935578653065215)] .nil .nil) (.branch 7194790501 [(1,27580030252)] .nil .nil)) (.branch 7208639297 [(1,221064938440)] (.branch 7208532337 [(1,990733140466350424063)] .nil .nil) .nil)) (.branch 7346729057 [(1,1925900941918207)] (.branch 7310147393 [(1,235067516791379284)] (.branch 7284892723 [(1,1787227014708)] .nil .nil) .nil) (.branch 7347624833 [(1,225327161544)] (.branch 7347224503 [(1,112657442378)] .nil .nil) .nil))) (.branch 8971817597 [(1,281738997392724)] (.branch 8588345347 [(1,2417404306529895822917631)] (.branch 8185765891 [(1,128527438843220)] (.branch 8182547209 [(1,71974446408972445417471)] .nil .nil) (.branch 8185988641 [(1,463452895366)] .nil .nil)) (.branch 8588877823 [(1,19340433481596758449455103)] (.branch 8588861443 [(1,604387393659869071409151)] .nil .nil) .nil)) (.branch 9083678657 [(1,2381231857860607)] (.branch 9016893583 [(1,566309007111508)] (.branch 8971829057 [(1,1233078796323760635903)] .nil .nil) .nil) (.branch 9336891523 [(1,2447610091405311)] (.branch 9130788853 [(1,140005429078)] .nil .nil) .nil)))) (.branch 10698737953 [(1,11763386781851900182527)] (.branch 9610606783 [(1,660435869243212300287)] (.branch 9462328721 [(1,1160712323108)] (.branch 9459269867 [(1,198914932059)] (.branch 9413039821 [(1,36083319312)] .nil .nil) (.branch 9461186561 [(1,311538732599847769428)] .nil .nil)) (.branch 9580265087 [(1,18802866944084)] (.branch 9578749237 [(1,2406386154984788)] .nil .nil) .nil)) (.branch 9659916653 [(1,203134247330)] (.branch 9611247103 [(1,2472499519704880468)] (.branch 9611043217 [(1,10567453772149153595391)] .nil .nil) .nil) (.branch 9796817539 [(1,600871475724)] (.branch 9795640321 [(1,615218455573844)] .nil .nil) .nil))) (.branch 10927323773 [(1,335104595704)] (.branch 10791828353 [(1,21180761780820)] (.branch 10789996933 [(1,2647145914228)] (.branch 10701574243 [(1,2805353478356991)] .nil .nil) (.branch 10790075069 [(1,320279281695618598)] .nil .nil)) (.branch 10869468683 [(1,222220248629)] (.branch 10792192613 [(1,759433041100272180396031)] .nil .nil) .nil)) (.branch 12018123529 [(1,11793785223124)] (.branch 10962606481 [(1,376672290518501163007)] (.branch 10962263359 [(1,771400705917650653413375)] .nil .nil) .nil) (.branch 12216924023 [(1,23977749549140)] (.branch 12025068017 [(1,92192188129)] .nil .nil) .nil)))))
private def B27 : Prices := (.branch 7193241101 [(1,225886952547668)] B25 B26)
private def B28 : Prices := (.branch 4705931917 [(1,646778357782962765823)] B24 B27)
private def B29 : Prices := (.branch 1764662561 [(1,248354176629820786475007)] B21 B28)
private def B30 : Prices := (.branch 150175231 [(1,589487840084)] B14 B29)
private def B31 : Prices := (.branch 18675236803 [(1,1172904472491348)] (.branch 14389116881 [(1,26068652367792)] (.branch 12882255877 [(1,3236297497761108)] (.branch 12879921631 [(1,3159874106804)] (.branch 12817695041 [(1,28862883305198127224455167)] (.branch 12614139907 [(1,1775282368273890720874495)] .nil .nil) (.branch 12879905251 [(1,3159870088244)] .nil .nil)) (.branch 12881213699 [(1,906434831482752006619135)] (.branch 12880634191 [(1,808972523910484)] .nil .nil) .nil)) (.branch 12884862973 [(1,809238113973588)] (.branch 12882796543 [(1,50569270696788)] (.branch 12882526211 [(1,7082243682061797818367)] .nil .nil) (.branch 12882804607 [(6,29009497013786054582337535),(1,790145349228)] .nil .nil)) (.branch 14387352253 [(1,3529697086068)] (.branch 14292238897 [(1,224407207001428)] .nil .nil) .nil))) (.branch 16371946051 [(1,62759126527)] (.branch 14692867201 [(1,241903972432269890900)] (.branch 14616945983 [(1,117506837091538260)] (.branch 14390543801 [(1,3955642559804834054143)] .nil .nil) (.branch 14617601731 [(1,896546239500)] .nil .nil)) (.branch 16365078811 [(1,16059597339860)] (.branch 16103445121 [(1,987677967420)] .nil .nil) .nil)) (.branch 16374560767 [(1,16068902299348)] (.branch 16374529663 [(1,4609020355540870840188927)] (.branch 16374007297 [(1,60753229959316715)] .nil .nil) .nil) (.branch 17943560513 [(1,8804307025044)] (.branch 17176674313 [(1,67424172236628)] .nil .nil) .nil)))) (.branch 19591271299 [(1,4806391892020)] (.branch 19060735747 [(6,1285393369384585893598548),(1,1169058459148)] (.branch 18920824837 [(1,297082177707348)] (.branch 18823727621 [(1,2587113424672220250111)] (.branch 18677233303 [(1,4896124646981631)] .nil .nil) (.branch 18823808461 [(1,72157932432)] .nil .nil)) (.branch 18924642449 [(1,38034191271155028)] (.branch 18924424193 [(1,20807624449168945184767)] .nil .nil) .nil)) (.branch 19223560063 [(2,84546111266075340439551)] (.branch 19223560001 [(1,10821902207154746464141311)] (.branch 19219813297 [(1,1236077343459857748)] .nil .nil) .nil) (.branch 19323396101 [(1,2370336588388)] (.branch 19226651527 [(1,1179234626988)] .nil .nil) .nil))) (.branch 24050008063 [(1,1692368864856003504504831)] (.branch 22039284101 [(1,2703485516388)] (.branch 21925956421 [(1,236068628858235)] (.branch 19595507713 [(1,86181954330471172145151)] .nil .nil) (.branch 21928064993 [(1,672460659784)] .nil .nil)) (.branch 24049337857 [(1,23600416883668)] (.branch 22039308673 [(1,3029059519263493062655)] .nil .nil) .nil)) (.branch 24556029601 [(1,96390601527124)] (.branch 24433868483 [(1,2997221200580)] (.branch 24050135987 [(1,188809600921940)] .nil .nil) .nil) (.branch 25547179681 [(1,97930855442)] (.branch 25232739929 [(1,12380864391828)] .nil .nil) .nil)))))
private def B32 : Prices := (.branch 32207941697 [(1,2213312900161435860991)] (.branch 28239004481 [(1,62098227567356136128511)] (.branch 25769730043 [(1,58028273309546537931505663)] (.branch 25764487183 [(1,113313412965576875180031)] (.branch 25567904129 [(1,6702472659992575)] (.branch 25551699967 [(1,1798041038282248670937087)] .nil .nil) (.branch 25632420031 [(1,402463171046740)] .nil .nil)) (.branch 25766559743 [(3,3626320901787325724360703),(1,197543624695)] (.branch 25765406753 [(1,52819015835274057533)] .nil .nil) .nil)) (.branch 28141834913 [(1,220932165290324)] (.branch 27413430181 [(1,420339262774)] (.branch 25769730047 [(1,131711953572)] .nil .nil) (.branch 27995456561 [(1,3434109338148)] .nil .nil)) (.branch 28238931137 [(1,216498472049)] (.branch 28233038321 [(1,3463252700708)] .nil .nil) .nil))) (.branch 29240394751 [(1,31550017820934432967972180)] (.branch 28834129157 [(1,14835196666525865300)] (.branch 28775662639 [(1,7059629234100)] (.branch 28772948023 [(1,462616215441200468)] .nil .nil) (.branch 28781231657 [(1,7544827191492607)] .nil .nil)) (.branch 29139779233 [(1,1689354044296899)] (.branch 28834129921 [(1,28295892829140)] .nil .nil) .nil)) (.branch 29386940801 [(1,7703610209337343)] (.branch 29386908037 [(1,7382618219599188)] (.branch 29240459263 [(1,32921830360247242024026111)] .nil .nil) .nil) (.branch 29390536607 [(1,64630473491945371992063)] (.branch 29390471303 [(1,225326946655)] .nil .nil) .nil)))) (.branch 38320835057 [(1,10045576985182207)] (.branch 35887270327 [(1,2031771612358)] (.branch 34355150881 [(1,138091948979082580)] (.branch 32748875227 [(1,2008597680588)] (.branch 32209972841 [(1,3951090001828)] .nil .nil) (.branch 32749121311 [(1,5776959491214424706)] .nil .nil)) (.branch 35762836717 [(1,9375013068341247)] (.branch 34355273761 [(1,37774022975647211585535)] .nil .nil) .nil)) (.branch 37522704881 [(1,4826370022644733268)] (.branch 37354466533 [(1,572768486838)] (.branch 36648422953 [(1,561942485278)] .nil .nil) .nil) (.branch 37846882321 [(1,2376986059797844)] (.branch 37651970767 [(1,82797559333997074448383)] .nil .nil) .nil))) (.branch 38881230721 [(1,2384715484220)] (.branch 38444392849 [(1,147370172586)] (.branch 38439553267 [(1,147351620855)] (.branch 38321060303 [(1,293794795655)] .nil .nil) (.branch 38440862651 [(1,2641635966657165787135)] .nil .nil)) (.branch 38453293313 [(1,808617825095)] (.branch 38444566081 [(1,1616868607748)] .nil .nil) .nil)) (.branch 39187073953 [(4,9613895476468),(1,600868467278)] (.branch 39186380833 [(1,9613725431028)] (.branch 39182374423 [(1,9304330251700656284)] .nil .nil) .nil) (.branch 43167285383 [(1,330949187935)] (.branch 39191276911 [(1,9845684840617300)] .nil .nil) .nil)))))
private def B33 : Prices := (.branch 25547304661 [(1,26288242442278098260)] B31 B32)
private def B34 : Prices := (.branch 65497620481 [(1,36007697655259493040127)] (.branch 56283505277 [(1,441863038761300)] (.branch 51522757903 [(1,1770308481544884322303)] (.branch 50465467121 [(1,887797886410990693646335)] (.branch 48699680803 [(1,191162480378708)] (.branch 43851314839 [(1,672386827530)] .nil .nil) (.branch 48867829601 [(1,374653360273)] .nil .nil)) (.branch 51095011327 [(1,802259804515668)] (.branch 51088317121 [(1,12533667133684)] .nil .nil) .nil)) (.branch 55990912931 [(1,109891498445908)] (.branch 51539607551 [(1,59421121884545331690551115775)] (.branch 51539200463 [(1,4439227426028162)] .nil .nil) (.branch 53787480983 [(1,14100065414807551)] .nil .nil)) (.branch 56280746161 [(1,226222785464980820)] (.branch 56274898831 [(1,14752127079153663)] .nil .nil) .nil))) (.branch 58474921793 [(1,7521355683532723540)] (.branch 57654893617 [(1,3536166808508)] (.branch 56471443337 [(1,1731790929000)] (.branch 56465236369 [(1,216450072746)] .nil .nil) (.branch 57557980933 [(1,3614948178490708)] .nil .nil)) (.branch 57670674433 [(1,15852394280191893962751)] (.branch 57666625937 [(1,15116959989628927)] .nil .nil) .nil)) (.branch 64402876103 [(1,21668807685396)] (.branch 58776057929 [(1,15407790929739775)] (.branch 58480720553 [(1,6621816973384)] .nil .nil) .nil) (.branch 65488065283 [(1,257062485590868)] (.branch 65459987497 [(1,35987008703511538958335)] .nil .nil) .nil)))) (.branch 75684823061 [(1,580250310133)] (.branch 74708293633 [(1,19584330926129151)] (.branch 68718952447 [(1,154741324316800017137401855)] (.branch 68706353251 [(1,4524736950353846949204)] (.branch 65497733923 [(1,1004298586818)] .nil .nil) (.branch 68718821377 [(1,67436070044628)] .nil .nil)) (.branch 73301739913 [(1,19215611307753471)] (.branch 71525642203 [(1,314573101145377170522111)] .nil .nil) .nil)) (.branch 75676950031 [(1,4752916072346964)] (.branch 75669515017 [(1,19836309344616447)] (.branch 75036252047 [(1,575277932359)] .nil .nil) .nil) (.branch 75684813361 [(1,304218235610158420)] (.branch 75683301329 [(1,152106078967518548)] .nil .nil) .nil))) (.branch 78372612163 [(1,78755488497620308)] (.branch 76888712371 [(1,18863364101684)] (.branch 76630036481 [(1,5265976009234910806015)] (.branch 76627895273 [(1,20087542978445311)] .nil .nil) (.branch 76880039521 [(1,1178827272654)] .nil .nil)) (.branch 76906525697 [(1,423948286412096423)] (.branch 76897296577 [(1,294772970210)] .nil .nil) .nil)) (.branch 81859355483 [(1,627588392035)] (.branch 78382534039 [(1,19229848350900)] (.branch 78382479361 [(1,216042250697613544)] .nil .nil) .nil) (.branch 87712373633 [(1,44070438907827540)] (.branch 85589513231 [(1,2687738954155348)] .nil .nil) .nil)))))
private def B35 : Prices := (.branch 130928619649 [(1,34322152069267455)] (.branch 102541560137 [(1,824340078710314324)] (.branch 100931600383 [(4,7102429966793540802445311),(1,1428570343881)] (.branch 97735659011 [(1,749306719083)] (.branch 97399170721 [(1,1529296845880660)] (.branch 96200556497 [(1,11800601596964)] .nil .nil) (.branch 97735391993 [(1,2997218687784)] .nil .nil)) (.branch 100931442641 [(1,811396211056923988)] (.branch 98231367683 [(1,197422521315841364)] .nil .nil) .nil)) (.branch 102177540097 [(1,5784820731644)] (.branch 102176439331 [(1,401076583187284)] (.branch 100931731409 [(1,49523836211348)] .nil .nil) .nil) (.branch 102234361573 [(1,26800124480192511)] (.branch 102189303457 [(1,1797733238164827104346111)] .nil .nil) .nil))) (.branch 115098444431 [(1,126552077990814292115455)] (.branch 109660369967 [(1,147584059055015)] (.branch 103058112511 [(4,404537444309844),(1,1580224391834)] (.branch 103057432741 [(1,26511591079018845524)] .nil .nil) (.branch 103062235169 [(1,13574567171441158346068)] .nil .nil)) (.branch 114364418881 [(1,404674097577)] (.branch 111981825671 [(1,29355363708698623)] .nil .nil) .nil)) (.branch 116548010881 [(1,446767375042)] (.branch 115104172697 [(1,236884981654901577044)] (.branch 115103406221 [(1,30173667320397823)] .nil .nil) .nil) (.branch 117573793793 [(1,129273753397141195194367)] (.branch 117549873313 [(1,32311863137809802985471)] .nil .nil) .nil)))) (.branch 149383087453 [(1,9382054601848148)] (.branch 137421389857 [(1,526781994450)] (.branch 130991277601 [(1,72013216429766699122687)] (.branch 130979749921 [(1,2008356165454)] (.branch 130972499971 [(1,32903086072714580)] .nil .nil) (.branch 130980487171 [(1,2008367469954)] .nil .nil)) (.branch 130996502467 [(1,32909116011763028)] (.branch 130996127683 [(1,2304508249297409045168127)] .nil .nil) .nil)) (.branch 137437872127 [(1,2157957842890068)] (.branch 137422045183 [(4,2417554185463477596848127),(1,1945050485666)] (.branch 137421905953 [(1,2209492124334118228)] .nil .nil) .nil) (.branch 146486259553 [(1,575007397498708)] (.branch 143549267777 [(1,16644294669213064)] .nil .nil) .nil))) (.branch 151369337971 [(1,37135944248884)] (.branch 150088733827 [(1,37705491830330708)] (.branch 149417885623 [(1,39169002208755711)] (.branch 149401866883 [(1,2114611038958)] .nil .nil) (.branch 150063343277 [(1,39338205060005887)] .nil .nil)) (.branch 151353611341 [(1,148528343929300)] (.branch 150608771791 [(1,151344545844122964)] .nil .nil) .nil)) (.branch 151388395537 [(1,580322182890)] (.branch 151372666927 [(1,39681436398911487)] (.branch 151370720257 [(1,8569911546856)] .nil .nil) .nil) (.branch 151396784129 [(1,39687758578712575)] (.branch 151396115459 [(1,19016966993548628)] .nil .nil) .nil)))))
private def B36 : Prices := (.branch 96200362481 [(1,11800577797668)] B34 B35)
private def B37 : Prices := (.branch 43169140753 [(1,5933121527377786044415)] B33 B36)
private def B38 : Prices := (.branch 206123247881 [(1,103565114327323988)] (.branch 175405264409 [(1,86065516403348)] (.branch 156764809219 [(1,630122630267884884)] (.branch 153779144257 [(1,40312279992107007)] (.branch 153284052641 [(1,1348300785851263854051327)] (.branch 153259292801 [(1,77004007766381908)] .nil .nil) (.branch 153758873011 [(1,10566229296832992772095)] .nil .nil)) (.branch 156749220769 [(1,2461171765034324)] (.branch 153812301337 [(1,40320971921686527)] .nil .nil) .nil)) (.branch 172651596011 [(1,1323662236083)] (.branch 156766306231 [(2,165184444188457797244244),(1,412071433520)] (.branch 156765857719 [(1,9845731949327700)] .nil .nil) (.branch 171185738341 [(1,44875314191663103)] .nil .nil)) (.branch 174820938497 [(1,359782393969057813844)] (.branch 173929025761 [(1,45594450529091583)] .nil .nil) .nil))) (.branch 204378412003 [(1,50140837078068)] (.branch 196493854721 [(1,1506452886193)] (.branch 195470784307 [(1,49106431061316948)] (.branch 192266565389 [(1,105699662138880066322431)] .nil .nil) (.branch 196462766081 [(1,385590922228308)] .nil .nil)) (.branch 204354039937 [(1,3208630899064148)] (.branch 204342605827 [(1,56169267789208578162687)] .nil .nil) .nil)) (.branch 206099705857 [(1,7081531970968277221375)] (.branch 206087127041 [(1,1580001307313)] (.branch 205083068513 [(1,6289214101064)] .nil .nil) .nil) (.branch 206119764041 [(1,906524309110099766411263)] (.branch 206116487167 [(1,202268979406548)] .nil .nil) .nil)))) (.branch 233094835201 [(6,914974926442324),(1,3574120806414)] (.branch 225876823279 [(1,865861155901)] (.branch 219441487663 [(1,833744703717614107410)] (.branch 206157807103 [(1,7253532994129604636573695)] (.branch 206132215841 [(1,1580346988113)] .nil .nil) (.branch 219433594031 [(1,106715483225395070198389)] .nil .nil)) (.branch 225136043681 [(1,3960635165739919182135295)] (.branch 223963645039 [(1,858527305981)] .nil .nil) .nil)) (.branch 230196449741 [(1,60344618120904703)] (.branch 228859946449 [(1,877296461386)] (.branch 228691610143 [(1,229808844889085268)] .nil .nil) .nil) (.branch 230233282309 [(1,31643021374972491726847)] (.branch 230225431727 [(1,112963945167380)] .nil .nil) .nil))) (.branch 261841495081 [(1,68975507030663245419860)] (.branch 235111180289 [(1,8078358642121718628351)] (.branch 235086015361 [(1,241904116641836651860)] (.branch 233897903423 [(1,7172869038304)] .nil .nil) (.branch 235094432897 [(1,7209562608840)] .nil .nil)) (.branch 261840986401 [(1,65780041724974420)] (.branch 257655129829 [(1,67542746353893375)] .nil .nil) .nil)) (.branch 261991981057 [(1,257101464077268)] (.branch 261959000131 [(1,16066818674700)] (.branch 261944983561 [(1,688541099644)] .nil .nil) .nil) (.branch 261992970751 [(1,4113638964751700)] (.branch 261992970493 [(1,1078365771713939330388)] .nil .nil) .nil)))))
private def B39 : Prices := (.branch 313493741641 [(1,10771562942790146981887)] (.branch 301215757159 [(1,207557003340325096)] (.branch 288554690561 [(1,75642880802422783)] (.branch 274842517603 [(1,276185214915663188)] (.branch 274827034723 [(1,9669616649764384104513535)] (.branch 272730423169 [(1,12027441833530000295)] .nil .nil) (.branch 274842181897 [(1,16856987156348)] .nil .nil)) (.branch 287098526959 [(1,18907208021619749770580)] (.branch 274842779647 [(1,4835085312514455242801151)] .nil .nil) .nil)) (.branch 298803780481 [(1,293226109912020)] (.branch 293159292737 [(1,9426927155257103700)] (.branch 290676220157 [(1,36512033798067540)] .nil .nil) .nil) (.branch 301162972399 [(1,73885315895220)] (.branch 300181639001 [(1,2413185010944529748)] .nil .nil) .nil))) (.branch 307538243743 [(1,4944650729222919508)] (.branch 304934556191 [(1,79936764298133503)] (.branch 302776502323 [(1,1188498697118548)] (.branch 302756126977 [(1,1331535527966554464452607)] .nil .nil) (.branch 302791995397 [(1,79375104841351167)] .nil .nil)) (.branch 307503591427 [(1,1236023395889272148)] (.branch 306518402977 [(1,18799795382588)] .nil .nil) .nil)) (.branch 307588303697 [(1,80632428284346367)] (.branch 307564054337 [(1,676340508058921964929023)] (.branch 307557995203 [(1,80624483094495231)] .nil .nil) .nil) (.branch 313441645441 [(1,76897683681524)] (.branch 307624612033 [(1,1207529143766868)] .nil .nil) .nil)))) (.branch 389597446363 [(1,6264012156068779348)] (.branch 345296265679 [(1,84712683846580)] (.branch 342369733861 [(1,89750171513257983)] (.branch 313496582281 [(1,4922314337254740)] (.branch 313494331393 [(1,315025855699965268)] .nil .nil) (.branch 342357858013 [(1,88071779908781954388)] .nil .nil)) (.branch 345294379621 [(1,1323628455212)] (.branch 342393714139 [(1,1344009459233620)] .nil .nil) .nil)) (.branch 384579718823 [(1,13214058520397284900863)] (.branch 347821213343 [(1,10666517209184)] (.branch 345336405121 [(1,21180632847420)] .nil .nil) .nil) (.branch 384797979529 [(1,100872481545650175)] (.branch 384730996877 [(1,2949604309389)] .nil .nil) .nil))) (.branch 403725631489 [(1,1584757678804820)] (.branch 392988221441 [(1,103019504321429503)] (.branch 390941898593 [(1,767288632971860)] (.branch 390939599717 [(1,49106183746852180)] .nil .nil) (.branch 390942687041 [(1,429846030195573250850815)] .nil .nil)) (.branch 403677257681 [(1,792283897741908)] (.branch 403652231309 [(1,12979974624310023508)] .nil .nil) .nil)) (.branch 408752324611 [(1,100280570304564)] (.branch 408707511523 [(1,6571266943242032468)] (.branch 408683131267 [(1,3594814839231774810177535)] .nil .nil) .nil) (.branch 410168594431 [(1,6440193824025940)] (.branch 410168203073 [(1,3144622890225)] .nil .nil) .nil)))))
private def B40 : Prices := (.branch 272729642881 [(1,66909672386804)] B38 B39)
private def B41 : Prices := (.branch 549686607871 [(1,8630812659051860)] (.branch 467799375871 [(1,114766780213684)] (.branch 448204288097 [(1,117494064898899967)] (.branch 412249747423 [(1,23899830280139066)] (.branch 412197593377 [(1,1580090774610)] (.branch 412174249987 [(1,6471685290462548)] .nil .nil) (.branch 412246600193 [(1,202275665161364)] .nil .nil)) (.branch 438868056961 [(1,6729310206734)] (.branch 412315549697 [(1,1813382964818818774335487)] .nil .nil) .nil)) (.branch 461365151041 [(1,7074265649294)] (.branch 460413475381 [(1,7059673289174)] (.branch 460393515613 [(1,120689397756854271)] .nil .nil) (.branch 460450424333 [(1,56481918718180)] .nil .nil)) (.branch 467760650813 [(1,229514559332244)] (.branch 467740486943 [(1,15040817764326790484)] .nil .nil) .nil))) (.branch 523890049027 [(1,18000725018166412967935)] (.branch 515242504607 [(1,4241486938026039137620)] (.branch 510879857723 [(1,133924089422938111)] (.branch 470247166049 [(1,54524363100485158)] .nil .nil) (.branch 515226377873 [(1,3922615694734)] .nil .nil)) (.branch 523588115209 [(1,8028351099870)] (.branch 517919839061 [(1,1016504004130388)] .nil .nil) .nil)) (.branch 523983462403 [(1,18003934677325844578303)] (.branch 523968202273 [(1,18003410343251582910463)] (.branch 523920990337 [(1,32133820740668)] .nil .nil) .nil) (.branch 549684503041 [(1,92472638683010)] (.branch 549650809627 [(1,1208694912802758122799103)] .nil .nil) .nil)))) (.branch 699284338721 [(1,24027226923293451747327)] (.branch 615152752831 [(1,25871567204776)] (.branch 602431666927 [(1,38743983771551618388)] (.branch 597606374401 [(1,150131470185518420)] (.branch 574195913839 [(1,157833770971861683798015)] .nil .nil) (.branch 602360434241 [(1,157905173673672703)] .nil .nil)) (.branch 609946697537 [(1,306463245235017044)] (.branch 605588709377 [(1,834579033716859112)] .nil .nil) .nil)) (.branch 626949210331 [(1,9613221225074)] (.branch 615249224257 [(1,37735285754428)] (.branch 615231395881 [(1,161279219041828863)] .nil .nil) .nil) (.branch 626993323393 [(1,10080902316408788308)] (.branch 626950389763 [(1,2460989263283028)] .nil .nil) .nil))) (.branch 807450492931 [(1,3095226889567)] (.branch 785850589123 [(1,3456207441741433161121791)] (.branch 781788364991 [(1,26862043680237250674687)] (.branch 701621038519 [(1,2689547314321)] .nil .nil) (.branch 785849016577 [(1,3012421230210)] .nil .nil)) (.branch 807353467009 [(1,3094854956866)] (.branch 807303692711 [(1,211629819222032383)] .nil .nil) .nil)) (.branch 820237050047 [(1,1609851916892244)] (.branch 817509554881 [(1,3445634835403625811236180)] (.branch 807452803063 [(4,207717754664165659988),(1,12380942980298)] .nil .nil) .nil) (.branch 824497406209 [(1,216137048053252095)] (.branch 824464900087 [(1,53023531900515734868)] .nil .nil) .nil)))))
private def B42 : Prices := (.branch 1210981302529 [(1,4867589399409153364)] (.branch 1047746551297 [(1,36000297378539211063295)] (.branch 903507231041 [(1,496708353154638212497407)] (.branch 877733876413 [(1,30158706350281126313983)] (.branch 872079146737 [(1,56085730819958986068)] (.branch 824633720831 [(1,3626777458839489477607423)] .nil .nil) (.branch 877731339649 [(1,3860303256029924473962495)] .nil .nil)) (.branch 900550819841 [(1,236073994116399103)] (.branch 891740775743 [(1,30639979746606840807423)] .nil .nil) .nil)) (.branch 935596967231 [(1,114766561313668)] (.branch 920927900773 [(1,57839183784015188)] (.branch 920901202621 [(1,231350027990717780)] .nil .nil) .nil) (.branch 940588705811 [(1,246569685696118783)] (.branch 940344089473 [(1,3870465981637039838548)] .nil .nil) .nil))) (.branch 1099503239167 [(1,19342665539863884932841471)] (.branch 1099301897731 [(1,1078781595640020)] (.branch 1047840497923 [(1,257070202157108)] (.branch 1047778017667 [(1,18432705820047258494697471)] .nil .nil) (.branch 1047841972483 [(1,274685486034583551)] .nil .nil)) (.branch 1099376361463 [(4,1104747181447533908),(1,16857104209098)] (.branch 1099373740291 [(1,17261633554222420)] .nil .nil) .nil)) (.branch 1195212739459 [(1,5256601218804709102452735)] (.branch 1172555998387 [(1,71916767901068)] (.branch 1148174480183 [(1,35210684058944)] .nil .nil) .nil) (.branch 1200728903131 [(1,4826379456263050580)] (.branch 1195334940673 [(1,18328469090318)] .nil .nil) .nil)))) (.branch 1571701975073 [(1,12049715142225)] (.branch 1236746371457 [(1,37926888724680)] (.branch 1230304332349 [(1,4829354605913940)] (.branch 1219887086153 [(1,167660004474875822473215)] (.branch 1211176263683 [(1,317502590466916351)] .nil .nil) (.branch 1230220497841 [(1,19779688560743241044)] .nil .nil)) (.branch 1230504414017 [(1,322569349108072447)] (.branch 1230356357311 [(1,4829558821231444)] .nil .nil) .nil)) (.branch 1381231677697 [(1,362081596918202367)] (.branch 1254122061823 [(1,2757843579249600071991295)] (.branch 1253897224849 [(1,307622785829620)] .nil .nil) .nil) (.branch 1381352682173 [(1,7403205602540315533)] (.branch 1381345648513 [(1,94925350157363936493567)] .nil .nil) .nil))) (.branch 1648993239811 [(1,6472848130671444)] (.branch 1640472535613 [(1,201231297701860)] (.branch 1614905606143 [(1,6339042805979988)] (.branch 1614608400949 [(1,365646702491834)] .nil .nil) (.branch 1640373961277 [(1,50304801479160)] .nil .nil)) (.branch 1648795091329 [(1,6472070331830100)] (.branch 1640475664193 [(1,824244967318902100)] .nil .nil) .nil)) (.branch 1801094499803 [(1,14826647116180446598484)] (.branch 1800796744163 [(1,13806108371915)] (.branch 1649061658883 [(1,207139734346732884)] .nil .nil) .nil) (.branch 1807086633151 [(1,473716918360735743)] (.branch 1806886463903 [(1,473664445193388031)] .nil .nil) .nil)))))
private def B43 : Prices := (.branch 824630312963 [(1,414329453459297620)] B41 B42)
private def B44 : Prices := (.branch 410169376577 [(1,230904831438870731265409023)] B40 B43)
private def B45 : Prices := (.branch 152485885793 [(1,1225846641389819220)] B37 B44)
private def B46 : Prices := (.branch 2806337635391 [(1,344244083274628)] (.branch 2345112363409 [(1,614757135393488895)] (.branch 1880990237057 [(1,493090304703070207)] (.branch 1845033955729 [(1,75441388412029)] (.branch 1841800648759 [(1,28918725919714644)] (.branch 1829830510241 [(1,235362539805059929428)] .nil .nil) (.branch 1841990014817 [(1,56487693787720)] .nil .nil)) (.branch 1880688191489 [(1,1033919267381585989599231)] (.branch 1871046714883 [(1,28689382961538)] .nil .nil) .nil)) (.branch 2198745383689 [(1,23673074869322663)] (.branch 2061239215423 [(1,8091051000273748)] (.branch 2060904338179 [(1,8089736495465300)] .nil .nil) (.branch 2061308789083 [(1,8091324100080468)] .nil .nil)) (.branch 2199006445567 [(1,141423956803567572308)] (.branch 2199001759777 [(1,2157953726927828)] .nil .nil) .nil))) (.branch 2459995240849 [(1,644872992417120255)] (.branch 2422039325473 [(1,634923076936794111)] (.branch 2421901216771 [(1,9283954664287)] (.branch 2401419986947 [(1,629517841058234367)] .nil .nil) (.branch 2421914141237 [(1,634890260640432127)] .nil .nil)) (.branch 2422354313221 [(1,9285691534012)] (.branch 2422353264647 [(1,635005374207623167)] .nil .nil) .nil)) (.branch 2460614139713 [(1,5410947716168965030936575)] (.branch 2460311816509 [(1,2472331259836585300)] (.branch 2460301250549 [(1,84535307275326856364031)] .nil .nil) .nil) (.branch 2748321324271 [(1,44187964640754750804)] (.branch 2507686305793 [(1,9843504645672788)] .nil .nil) .nil)))) (.branch 4191119982691 [(1,11281058037981533)] (.branch 3566970229373 [(1,109387087034104)] (.branch 3280744793783 [(1,860027563221450751)] (.branch 3127535165633 [(1,402280219830891402580)] (.branch 3116779115491 [(1,3058599238668500)] .nil .nil) (.branch 3270057515713 [(1,55130482684348731017745748)] .nil .nil)) (.branch 3297972795401 [(1,113317482394759953645567)] (.branch 3297588610051 [(1,864443068593209343)] .nil .nil) .nil)) (.branch 3741916748149 [(1,14344014201236)] (.branch 3683156907319 [(1,126552307703772864315391)] (.branch 3614024616701 [(1,7093125647711828)] .nil .nil) .nil) (.branch 3761976886403 [(1,986179668909228031)] (.branch 3742771423921 [(1,918226589335284)] .nil .nil) .nil))) (.branch 4819453326439 [(1,302687372651443540)] (.branch 4616875141121 [(1,1210286116994023423)] (.branch 4593551540033 [(1,9015610489238100)] (.branch 4397484213313 [(1,4633623149436579463124308)] .nil .nil) (.branch 4616874281101 [(1,70792072310214)] .nil .nil)) (.branch 4803709907329 [(1,18856162622902100)] (.branch 4780846949689 [(1,18326579973806)] .nil .nil) .nil)) (.branch 4904297363489 [(1,157704207708013811028)] (.branch 4844701909013 [(1,34285582740706)] (.branch 4843925052943 [(1,166435997493322028417023)] .nil .nil) .nil) (.branch 4922022608897 [(1,423948714001342696)] (.branch 4920357806113 [(1,1207127781766388)] .nil .nil) .nil)))))
private def B47 : Prices := (.branch 9688890344449 [(1,27345992707731099806221)] (.branch 7523046081923 [(1,14765231776787540)] (.branch 6595943926049 [(1,184937703983696)] (.branch 5612367596449 [(1,1478436030499219618223444)] (.branch 5015946577801 [(1,76911180859614)] (.branch 5015066460163 [(1,19685807544959828)] .nil .nil) (.branch 5496635519101 [(1,84281744626214)] .nil .nil)) (.branch 6539329269793 [(1,1714245932100616191)] (.branch 6539304329377 [(1,401077332201788)] .nil .nil) .nil)) (.branch 7367423192461 [(1,1931325785364496383)] (.branch 7203186761647 [(1,27612215919645)] (.branch 7166836632271 [(1,112528890908831060)] .nil .nil) .nil) (.branch 7459034717089 [(1,7319799402370004)] (.branch 7367995312793 [(1,14460918800575060)] .nil .nil) .nil))) (.branch 9233750005807 [(1,2420572161522270207)] (.branch 8383758598147 [(1,8227261770981588)] (.branch 8382217048363 [(1,118640610530675)] (.branch 8378911065409 [(1,5436834807748951)] .nil .nil) (.branch 8383742894113 [(1,526543767045731668)] .nil .nil)) (.branch 8794949812513 [(1,1208768698070549330395135)] (.branch 8794415165467 [(1,565592244161409799508)] .nil .nil) .nil)) (.branch 9638904220111 [(1,425076742445099107707)] (.branch 9637202872567 [(1,331131769300740164550655)] (.branch 9301639033373 [(1,2438368862764531711)] .nil .nil) .nil) (.branch 9688234886933 [(1,2539712646200164351)] (.branch 9687792650407 [(1,2539596716548292607)] .nil .nil) .nil)))) (.branch 12573617416193 [(1,1579380466059613524)] (.branch 10031890623649 [(1,630056234581816660)] (.branch 9841917554201 [(1,1207275219981988)] (.branch 9840114909283 [(1,2414108191077428)] (.branch 9759147163457 [(1,2558301874017271807)] .nil .nil) (.branch 9841889396249 [(1,2579992253890297855)] .nil .nil)) (.branch 10031177782411 [(1,9805625904284050)] (.branch 9844065042241 [(1,2415077290363124)] .nil .nil) .nil)) (.branch 12313623109679 [(1,3227942416463691775)] (.branch 11049042721967 [(1,2896440255307317247)] (.branch 10955457254447 [(1,5375477692848660)] .nil .nil) .nil) (.branch 12573591760897 [(1,432025323250461332996095)] (.branch 12467093352577 [(1,428366065803977698574335)] .nil .nil) .nil))) (.branch 13191966363649 [(1,453272512814435985784831)] (.branch 13080230318209 [(1,12836066018935764)] (.branch 12575645892611 [(1,432095902678727784398847)] (.branch 12575606177857 [(1,3296619705888145407)] .nil .nil) (.branch 13077860184163 [(1,13141749890449364308)] .nil .nil)) (.branch 13191954300929 [(1,453272098342532779343871)] (.branch 13125319917377 [(1,100627452699889)] .nil .nil) .nil)) (.branch 14043777682607 [(1,3681492056829329407)] (.branch 13194096803873 [(1,1618475874608420)] (.branch 13191992043521 [(1,6950192059244494852543828)] .nil .nil) .nil) (.branch 14734339367207 [(1,112963268481919)] (.branch 14340247497601 [(1,3602576096677320020)] .nil .nil) .nil)))))
private def B48 : Prices := (.branch 4946383963523 [(1,38832411702964564)] B46 B47)
private def B49 : Prices := (.branch 24627294978049 [(1,6455897614725677055)] (.branch 19277905544431 [(1,3243094509874562)] (.branch 17588825891683 [(1,2417389823354128748773375)] (.branch 16764448045057 [(1,576022048712087595646975)] (.branch 15047836388609 [(1,3944700022255517695)] (.branch 15046060321681 [(1,40498835736712103)] .nil .nil) (.branch 16754786138401 [(1,65768120521936724)] .nil .nil)) (.branch 16767519817729 [(1,4113631528616180)] (.branch 16767386345737 [(1,576123007954698912137215)] .nil .nil) .nil)) (.branch 17592013553929 [(1,17263629300922324)] (.branch 17589988227073 [(1,4611109873797824511)] (.branch 17588930746369 [(1,269696938110990)] .nil .nil) (.branch 17590038552577 [(1,1208778245099158264348671)] .nil .nil)) (.branch 19211359256717 [(1,589148350539320)] (.branch 19113569155969 [(1,4801736328121406804)] .nil .nil) .nil))) (.branch 19685696487683 [(1,2414778769155780)] (.branch 19373299201793 [(1,9505832141679764)] (.branch 19277960699119 [(1,662385685890315208097791)] (.branch 19277935673153 [(1,591190027310024)] .nil .nil) (.branch 19372189749389 [(1,5078303309663830015)] .nil .nil)) (.branch 19684886917279 [(1,1236315884468680020)] (.branch 19620357951617 [(1,601690977182920)] .nil .nil) .nil)) (.branch 20063939713921 [(1,307647075613454)] (.branch 20063882310529 [(1,843829564602818)] (.branch 19787962126337 [(1,106524819199883204)] .nil .nil) .nil) (.branch 22568244011393 [(1,5916129758122606591)] (.branch 22097913705061 [(1,84708669202732)] .nil .nil) .nil)))) (.branch 29836293168001 [(1,468469584461839700)] (.branch 26388037107977 [(1,3314618933157729620)] (.branch 26378045937667 [(1,29002968226474347401838591)] (.branch 25151295717377 [(1,192826600499889)] (.branch 25020331971197 [(1,708267858876960)] .nil .nil) (.branch 26250633576257 [(1,824339895984006484)] .nil .nil)) (.branch 26383915426081 [(1,1618213479466300)] (.branch 26383412893697 [(1,13256152330076837204)] .nil .nil) .nil)) (.branch 29272524924991 [(1,1795381528732780)] (.branch 28916867406689 [(1,14188542940882068)] (.branch 28817412436097 [(1,220933495343409)] .nil .nil) .nil) (.branch 29469918087781 [(1,7403472115236459860)] (.branch 29465201764993 [(1,121279074702741145474388)] .nil .nil) .nil))) (.branch 33530956743433 [(1,2105922915256890708)] (.branch 33511653253123 [(1,8784878830386675711)] (.branch 29939074389841 [(1,7848348716850479103)] (.branch 29936847452737 [(1,7847764938650288127)] .nil .nil) (.branch 30090953768063 [(1,1033917298714228434141183)] .nil .nil)) (.branch 33515777278729 [(1,1151593338497287451574271)] (.branch 33515681389321 [(1,526240885387525460)] .nil .nil) .nil)) (.branch 35177929621507 [(1,2417408916245795571761151)] (.branch 35177828976643 [(1,8630294042269748)] (.branch 33534973051009 [(1,32908986887390164)] .nil .nil) .nil) (.branch 35179957592419 [(1,134856504104271)] (.branch 35179765728649 [(1,138092307073523540)] .nil .nil) .nil)))))
private def B50 : Prices := (.branch 67061923971331 [(1,2304230162109640692727807)] (.branch 50040468381887 [(1,13117808543501385727)] (.branch 39369540345271 [(1,38634642258825940)] (.branch 39234354008449 [(1,10784657110142397611769855)] (.branch 38757445230857 [(1,304271783359048020)] (.branch 38220138732541 [(1,37506696142866900)] .nil .nil) (.branch 39031621627967 [(1,17678322165036129)] .nil .nil)) (.branch 39365043818687 [(1,4944669397427819860)] (.branch 39234378901769 [(1,1203187619654248)] .nil .nil) .nil)) (.branch 41913324143633 [(1,10987326444308529151)] (.branch 40122904495231 [(1,615217868926874)] (.branch 39814380379009 [(1,10437100930074935295)] .nil .nil) .nil) (.branch 44901428933951 [(1,11770640186461650943)] (.branch 42658824439601 [(1,11182754873894764543)] .nil .nil) .nil))) (.branch 52767867027457 [(1,13832779734045687807)] (.branch 52491963632093 [(1,13760453314371387391)] (.branch 52314559378051 [(1,51338020936327380)] (.branch 50294436135169 [(1,33843844567300007)] .nil .nil) (.branch 52491916684147 [(1,13760441007249031167)] .nil .nil)) (.branch 52767517903369 [(1,51782524235839444)] (.branch 52761449214211 [(1,1812869590916809147547647)] .nil .nil) .nil)) (.branch 59877847215671 [(1,2057387164369532829564927)] (.branch 59672277727369 [(1,959420747117223040340)] (.branch 57071522071871 [(1,437548335884343)] .nil .nil) .nil) (.branch 67035700922401 [(1,11547975885709811944)] (.branch 59884345827841 [(1,58766504705721300)] .nil .nil) .nil)))) (.branch 80245885500289 [(1,4921747644017724)] (.branch 77097576180019 [(1,75658421424658644)] (.branch 70368052118593 [(1,17263628786428148)] (.branch 67069945577731 [(1,67397604618526741844)] (.branch 67068061779457 [(1,2304441055591003037106175)] .nil .nil) (.branch 70359497903131 [(1,4418951718972110164)] .nil .nil)) (.branch 76832403729589 [(1,20141153643289378815)] (.branch 73881901629461 [(1,19367697220753424383)] .nil .nil) .nil)) (.branch 78739551838081 [(1,1236315949926989140)] (.branch 78720923582467 [(1,316422006137900848468)] (.branch 78058478071997 [(1,20462561675705581567)] .nil .nil) .nil) (.branch 79138853391251 [(1,20745775583396102143)] (.branch 78752269992127 [(1,20644435064816140287)] .nil .nil) .nil))) (.branch 134038305830629 [(1,35137337643664408575)] (.branch 100588735719809 [(1,26368733536533610495)] (.branch 88392344999983 [(1,23171522887675543551)] (.branch 87646651744909 [(1,21502645228084340)] .nil .nil) (.branch 98922689260651 [(1,6067258274653260)] .nil .nil)) (.branch 120349179589757 [(1,236205323141496404)] (.branch 104641218830497 [(1,1643006657263910228)] .nil .nil) .nil)) (.branch 140710607263777 [(1,32630313573183762746)] (.branch 134140145434657 [(1,35164034284822724607)] (.branch 134139359002657 [(1,35163828126392516607)] .nil .nil) .nil) (.branch 150002733536521 [(1,2300041914226654)] (.branch 146513404138627 [(1,38407609814516236287)] .nil .nil) .nil)))))
private def B51 : Prices := (.branch 37524388321471 [(1,154450769782992184628564)] B49 B50)
private def B52 : Prices := (.branch 14968373702683 [(1,3850623794605697881428)] B48 B51)
private def B53 : Prices := (.branch 462609511165343 [(1,121270307694927675391)] (.branch 236219073089537 [(1,115904825195932820)] (.branch 179605721089343 [(1,20336893957193298)] (.branch 157468533383569 [(1,5410577608252104630075391)] (.branch 153718707872161 [(1,2357020187373134)] (.branch 152987230641409 [(1,40104684589261520895)] .nil .nil) (.branch 155002513008647 [(1,40632978770138759167)] .nil .nil)) (.branch 160511211110401 [(1,2580725790086597530964)] (.branch 157504714096673 [(1,1207536141407825)] .nil .nil) .nil)) (.branch 211045803147523 [(1,55324391020304269311)] (.branch 209979482621941 [(1,52751325596927513940)] (.branch 201210346078241 [(1,6318541427779642708)] .nil .nil) (.branch 209980384395581 [(1,55045097886995185663)] .nil .nil)) (.branch 235750984826881 [(1,14459393736048700)] (.branch 228285633236669 [(1,7000759419257848)] .nil .nil) .nil))) (.branch 320983540990081 [(1,84143909369303793663)] (.branch 307381717715329 [(1,1178296584575426)] (.branch 263837018865983 [(1,33140743831102035284)] (.branch 240766969741313 [(1,1845880101350065)] .nil .nil) (.branch 268280259149923 [(1,70328060254597414911)] .nil .nil)) (.branch 314970776846653 [(1,82567699325689004031)] (.branch 314969424185333 [(1,82567344733639933951)] .nil .nil) .nil)) (.branch 402355666038787 [(1,105475123718071779327)] (.branch 398947710792067 [(1,6264010989716507988)] (.branch 359211444574399 [(1,4828851565420230)] .nil .nil) .nil) (.branch 422142898475041 [(1,1109632761705820)] (.branch 418567345234081 [(1,460219663092203356061433855)] .nil .nil) .nil)))) (.branch 642041172712321 [(1,10570592384692140859807060)] (.branch 562845750335521 [(1,8837428741268127060)] (.branch 536556366471523 [(1,1944150083559586106)] (.branch 536463310342147 [(1,526449328549093588)] (.branch 481455870869761 [(1,16542697758822580562690047)] .nil .nil) (.branch 536495339348323 [(1,2105923038721950548)] .nil .nil)) (.branch 536560602185761 [(1,140656142499384131583)] (.branch 536557336134427 [(1,32908849949578188)] .nil .nil) .nil)) (.branch 627750038364289 [(1,105136134425285223309)] (.branch 620088050554897 [(1,21306063182189418141188095)] (.branch 562944400171561 [(1,19342622305625530274152447)] .nil .nil) .nil) (.branch 641966775828739 [(1,22057810458423978415357951)] (.branch 629767336470529 [(1,165089728651730354175)] .nil .nil) .nil))) (.branch 925189713559549 [(1,58106848356678661460)] (.branch 837129725695369 [(1,51343956509315964)] (.branch 804711457886209 [(1,210950280416122372095)] (.branch 797895546327169 [(1,12528023938064989524)] .nil .nil) (.branch 836983027886209 [(1,51334959043687484)] .nil .nil)) (.branch 844280789766409 [(1,142032151146989032)] (.branch 844132838811649 [(1,221284358897440915455)] .nil .nil) .nil)) (.branch 1072926788425729 [(1,281261320025074302975)] (.branch 944759337032893 [(1,247662991647150702591)] (.branch 936720796426399 [(1,58831061859825464660)] .nil .nil) .nil) (.branch 1125684824561929 [(1,4315125160820726)] (.branch 1073114840039689 [(1,281310616627364233215)] .nil .nil) .nil)))))
private def B54 : Prices := (.branch 3377147815657729 [(1,3393646308453155558740)] (.branch 1674065898000739 [(1,6571266671618900820)] (.branch 1284082035097633 [(1,336614401008633905151)] (.branch 1240237744074919 [(1,325120883182775566335)] (.branch 1240013360863489 [(1,325062062470198460415)] (.branch 1233635507176951 [(1,323390146393394642943)] .nil .nil) (.branch 1240020406003759 [(1,77879894939201418580)] .nil .nil)) (.branch 1255549706766337 [(1,77007048681668668)] (.branch 1255499326697761 [(1,19250989676032334)] .nil .nil) .nil)) (.branch 1431901572639743 [(1,43911648227618784)] (.branch 1424675630963999 [(1,373470168603426553855)] (.branch 1414505602809863 [(1,370804156742988726271)] .nil .nil) .nil) (.branch 1653663339921409 [(1,1622794957576209364)] (.branch 1436901801647293 [(1,376675185891027976191)] .nil .nil) .nil))) (.branch 2480476156625953 [(1,650241941602553823231)] (.branch 2110367159895697 [(1,2070973639577643988)] (.branch 1688847711993857 [(1,58028365527504342143205375)] (.branch 1688571644231713 [(1,442648925105478172671)] .nil .nil) (.branch 2092492335599377 [(1,548534310823363084287)] .nil .nil)) (.branch 2401948365488701 [(1,629656352322670034943)] (.branch 2251522787246209 [(1,552373590471069940)] .nil .nil) .nil)) (.branch 2874159049818113 [(1,90256258588421596500)] (.branch 2874136750224319 [(1,753437704250803879935)] (.branch 2511000228302977 [(1,658243643848255602687)] .nil .nil) .nil) (.branch 3377123259728137 [(1,885292599798172745727)] (.branch 3218780029794317 [(1,843783872130401435647)] .nil .nil) .nil)))) (.branch 6696266784376201 [(1,1755386159923514834943)] (.branch 5627853537113663 [(1,1475308037633124073471)] (.branch 4503043427008771 [(1,1180445816129787265023)] (.branch 3831903557859841 [(1,240663980252573267284)] (.branch 3688606412919937 [(1,57916038824726904148)] .nil .nil) (.branch 4292484398056513 [(1,1125249030044126543871)] .nil .nil)) (.branch 5136358449381409 [(1,19689374055962066)] (.branch 4895600358031363 [(1,1283352260255773622271)] .nil .nil) .nil)) (.branch 6404412737995703 [(1,785607962527472900)] (.branch 6383163746902177 [(1,1673308077267924287487)] (.branch 5658170965588489 [(1,1483255569603228860415)] .nil .nil) .nil) (.branch 6613448621359669 [(1,1733675875397709070335)] (.branch 6437691034046497 [(1,1687602078429084909567)] .nil .nil) .nil))) (.branch 9007128383586337 [(1,79227539124995400924026372095)] (.branch 7638051534917761 [(1,1918841490670753142100)] (.branch 7402672039093687 [(1,1940566059016175484927)] (.branch 6718984557707837 [(1,9042601388750570114)] .nil .nil) (.branch 7493761615613759 [(1,1964444644963453239295)] .nil .nil)) (.branch 7704550702662017 [(1,3780366211439496340)] (.branch 7703298526187521 [(1,1889875905091338484)] .nil .nil) .nil)) (.branch 9791202246819841 [(1,2402108284553134324)] (.branch 9605709207568483 [(1,147287541182716738)] (.branch 9407630827653367 [(1,2466153975684364238847)] .nil .nil) .nil) (.branch 9992080841207741 [(1,2619364040037562056703)] (.branch 9870283633549981 [(1,37836087261941592)] .nil .nil) .nil)))))
private def B55 : Prices := (.branch 1171909095362689 [(1,287508364728979700)] B53 B54)
private def B56 : Prices := (.branch 26783456858810401 [(1,6570874749361485044)] (.branch 13506929386594561 [(1,35503928673334273)] (.branch 11457763234639873 [(1,3003583885381434867711)] (.branch 10270855804262401 [(1,2692443223952562847743)] (.branch 10078103203349569 [(1,2641914286138869415935)] (.branch 10077436799914301 [(1,2641739592476734521343)] .nil .nil) (.branch 10078595919543479 [(1,2642043448732805758975)] .nil .nil)) (.branch 11397405045927479 [(1,2987761348359613054975)] (.branch 10272655974629641 [(1,39378514569413622)] .nil .nil) .nil)) (.branch 13394155030713409 [(1,3511197376371335888895)] (.branch 12808827478524221 [(1,1571216170698971108)] (.branch 12766326729355363 [(1,3346615954140132278271)] .nil .nil) (.branch 13392527181909019 [(1,3510770645574357876735)] .nil .nil)) (.branch 13438664099498021 [(1,1648476129538423908)] (.branch 13438606386330781 [(1,51514657814267992)] .nil .nil) .nil))) (.branch 19736990894701309 [(1,5173933741100579946495)] (.branch 18750542407227149 [(1,575016633821632568)] (.branch 14803044241691389 [(1,3880529229693947478015)] (.branch 14677662355591549 [(1,230458869199261441364)] .nil .nil) (.branch 15330391601385769 [(1,644752469635424340)] .nil .nil)) (.branch 18910716303822989 [(1,4957330814749373628415)] (.branch 18815264596886269 [(1,4932308722486154100735)] .nil .nil) .nil)) (.branch 20152554733508641 [(1,316421979389063675220)] (.branch 19840716228326927 [(1,5201124714958533951487)] (.branch 19740450192234469 [(1,5174840575193112641535)] .nil .nil) .nil) (.branch 25749682912958467 [(1,6750124877534584373247)] (.branch 20156086866813481 [(1,309059998624473374)] .nil .nil) .nil)))) (.branch 53576725547929729 [(1,14044817142036490878975)] (.branch 36028726135226401 [(1,138110116851701202)] (.branch 30655228429330441 [(1,8036084201378399125503)] (.branch 27016012690229281 [(1,72717843529174860125)] (.branch 26788151188697641 [(1,7022353105209954402303)] .nil .nil) (.branch 29220561052509119 [(1,7659994756548950491135)] .nil .nil)) (.branch 34339940700258307 [(1,9002009414928513630207)] (.branch 30813195023204353 [(1,8077494196162881912831)] .nil .nil) .nil)) (.branch 40312492154523649 [(1,2472499518810783804)] (.branch 40174317900421249 [(1,10531456391688027897855)] (.branch 39345097107682343 [(1,3388912373321634897684)] .nil .nil) .nil) (.branch 52907186754410663 [(1,13869301564548228841471)] (.branch 51241529497635293 [(1,13432659508628106248191)] .nil .nil) .nil))) (.branch 72057024921207049 [(1,17677990114002796020)] (.branch 68679214904160673 [(1,16849300723154085108)] (.branch 54031704934140169 [(1,3393479238956984694100)] (.branch 54022236470059009 [(1,14161605157207148855295)] .nil .nil) (.branch 54034397262778369 [(1,848412082888637431124)] .nil .nil)) (.branch 72044397717362689 [(1,72396358615011244856660)] (.branch 68679892137934849 [(1,263272919862083586)] .nil .nil) .nil)) (.branch 81050907466020617 [(1,8925684182571099512793)] (.branch 81048195353812529 [(1,21246298122829831602175)] (.branch 80352007205048353 [(1,18196639170127873170)] .nil .nil) .nil) (.branch 102130613818852123 [(1,26772927628929170931711)] (.branch 91958071336124351 [(1,24106256652336981868543)] .nil .nil) .nil)))))
private def B57 : Prices := (.branch 1289999746797273121 [(1,338165693624424365031423)] (.branch 216137170444882081 [(1,568131990883690040)] (.branch 152398049348489279 [(1,39950234248410373554175)] (.branch 122629863988053311 [(1,32146683065284247158783)] (.branch 122615127602841589 [(1,1925220990201416736084)] (.branch 119900257327579199 [(1,31431133056880921542655)] .nil .nil) (.branch 122615654183289149 [(1,60163414319267209108)] .nil .nil)) (.branch 144114086349636097 [(1,37778643052039005011967)] (.branch 144097175001112609 [(1,37774209843491663773695)] .nil .nil) .nil)) (.branch 204964934447580599 [(1,53730327775826568544255)] (.branch 183906060799737889 [(1,48209870402286489174015)] (.branch 180113752101585661 [(1,47215739430918071517183)] .nil .nil) .nil) (.branch 214305209476026961 [(1,56178824832883611664383)] (.branch 214280537377042561 [(1,56172357190167445110783)] .nil .nil) .nil))) (.branch 490572536059396129 [(1,7522112219577407310)] (.branch 288192640815538441 [(1,1104738456459564022)] (.branch 274685771551088641 [(1,72007226897488580706303)] (.branch 244417648811216929 [(1,59963796508351886580)] .nil .nil) (.branch 274718480695079329 [(1,17253785752881355617620)] .nil .nil)) (.branch 362055030730813487 [(1,2775755235602903399)] (.branch 319746586518141149 [(1,2510223868558420113748)] .nil .nil) .nil)) (.branch 860077600886802421 [(1,225464182606869933850623)] (.branch 657455174398279681 [(1,165166765519235019167060)] (.branch 657368788908952933 [(1,172325283799748557668351)] .nil .nil) .nil) (.branch 1285578171203196961 [(1,337006604111890864144383)] (.branch 981044463831849119 [(1,481365816920160634388)] .nil .nil) .nil)))) (.branch 6558928673749336637 [(1,50285119832078247549)] (.branch 2629497167484592129 [(1,689306905473080919064575)] (.branch 1955341190183584009 [(1,5139753985625420822)] (.branch 1714455215386267681 [(1,26288313302589437774)] (.branch 1458867843169292351 [(1,382433451879770974060543)] .nil .nil) (.branch 1928446965009405473 [(1,236556161041153738020)] .nil .nil)) (.branch 2557972691744622629 [(1,670557193304702354456575)] (.branch 1961733458614118591 [(1,514256655774939503919103)] .nil .nil) .nil)) (.branch 3944081100452308063 [(1,1033917195996969844867071)] (.branch 3458056424574486529 [(1,868737545723501938464084)] (.branch 3386675774828445961 [(1,887796734316628138000383)] .nil .nil) .nil) (.branch 5865068608437552127 [(1,1537492545290253664780287)] (.branch 5116536877041249431 [(1,627628523583726596868)] .nil .nil) .nil))) (.branch 54855817491222995209 [(1,14380123420419160856068095)] (.branch 18444474670973460481 [(1,4835108368147666824331263)] (.branch 10026111950490814327 [(1,2628285091149464030937087)] (.branch 7673294718980458559 [(1,2011508170812413328490495)] .nil .nil) (.branch 13715641720942657801 [(1,3595473183294792086585343)] .nil .nil)) (.branch 40932295009921149551 [(1,10730155543080769827897343)] (.branch 35164034678608920961 [(1,9218040706789256976400383)] .nil .nil) .nil)) (.branch 147572826618903134209 [(1,9051133365959392231484)] (.branch 110680464388570218497 [(1,54307214526658453875860)] (.branch 104581556427868769929 [(1,27415427528227230824267775)] .nil .nil) .nil) (.branch 2619687568700047639991 [(1,686735378009305288537800703)] (.branch 660488777093726927039 [(1,173143169982457951561711615)] .nil .nil) .nil)))))
private def B58 : Prices := (.branch 107153240228930089 [(1,28089579006572649250815)] B56 B57)
private def B59 : Prices := (.branch 10043994612009481 [(1,2632972923570613387263)] B55 B58)
private def B60 : Prices := (.branch 152899062128929 [(1,9377809143907644)] B52 B59)
private def B61 : Prices := (.branch 1829716238737 [(1,479649133687472127)] B45 B60)
private def B62 : Prices := (.branch 12216934337 [(1,5994442448020)] B30 B61)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C0 : PLift (B0.valid=true) := ⟨branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C1 : PLift (B1.valid=true) := ⟨branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C2 : PLift (B2.valid=true) := ⟨branch_valid (by decide +kernel) (C0.down) (C1.down)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C3 : PLift (B3.valid=true) := ⟨branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C4 : PLift (B4.valid=true) := ⟨branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C5 : PLift (B5.valid=true) := ⟨branch_valid (by decide +kernel) (C3.down) (C4.down)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C6 : PLift (B6.valid=true) := ⟨branch_valid (by decide +kernel) (C2.down) (C5.down)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C7 : PLift (B7.valid=true) := ⟨branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C8 : PLift (B8.valid=true) := ⟨branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C9 : PLift (B9.valid=true) := ⟨branch_valid (by decide +kernel) (C7.down) (C8.down)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C10 : PLift (B10.valid=true) := ⟨branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C11 : PLift (B11.valid=true) := ⟨branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C12 : PLift (B12.valid=true) := ⟨branch_valid (by decide +kernel) (C10.down) (C11.down)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C13 : PLift (B13.valid=true) := ⟨branch_valid (by decide +kernel) (C9.down) (C12.down)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C14 : PLift (B14.valid=true) := ⟨branch_valid (by decide +kernel) (C6.down) (C13.down)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C15 : PLift (B15.valid=true) := ⟨branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C16 : PLift (B16.valid=true) := ⟨branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C17 : PLift (B17.valid=true) := ⟨branch_valid (by decide +kernel) (C15.down) (C16.down)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C18 : PLift (B18.valid=true) := ⟨branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C19 : PLift (B19.valid=true) := ⟨branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C20 : PLift (B20.valid=true) := ⟨branch_valid (by decide +kernel) (C18.down) (C19.down)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C21 : PLift (B21.valid=true) := ⟨branch_valid (by decide +kernel) (C17.down) (C20.down)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C22 : PLift (B22.valid=true) := ⟨branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C23 : PLift (B23.valid=true) := ⟨branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C24 : PLift (B24.valid=true) := ⟨branch_valid (by decide +kernel) (C22.down) (C23.down)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C25 : PLift (B25.valid=true) := ⟨branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C26 : PLift (B26.valid=true) := ⟨branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C27 : PLift (B27.valid=true) := ⟨branch_valid (by decide +kernel) (C25.down) (C26.down)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C28 : PLift (B28.valid=true) := ⟨branch_valid (by decide +kernel) (C24.down) (C27.down)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C29 : PLift (B29.valid=true) := ⟨branch_valid (by decide +kernel) (C21.down) (C28.down)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C30 : PLift (B30.valid=true) := ⟨branch_valid (by decide +kernel) (C14.down) (C29.down)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C31 : PLift (B31.valid=true) := ⟨branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C32 : PLift (B32.valid=true) := ⟨branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C33 : PLift (B33.valid=true) := ⟨branch_valid (by decide +kernel) (C31.down) (C32.down)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C34 : PLift (B34.valid=true) := ⟨branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C35 : PLift (B35.valid=true) := ⟨branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C36 : PLift (B36.valid=true) := ⟨branch_valid (by decide +kernel) (C34.down) (C35.down)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C37 : PLift (B37.valid=true) := ⟨branch_valid (by decide +kernel) (C33.down) (C36.down)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C38 : PLift (B38.valid=true) := ⟨branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C39 : PLift (B39.valid=true) := ⟨branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C40 : PLift (B40.valid=true) := ⟨branch_valid (by decide +kernel) (C38.down) (C39.down)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C41 : PLift (B41.valid=true) := ⟨branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C42 : PLift (B42.valid=true) := ⟨branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C43 : PLift (B43.valid=true) := ⟨branch_valid (by decide +kernel) (C41.down) (C42.down)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C44 : PLift (B44.valid=true) := ⟨branch_valid (by decide +kernel) (C40.down) (C43.down)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C45 : PLift (B45.valid=true) := ⟨branch_valid (by decide +kernel) (C37.down) (C44.down)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C46 : PLift (B46.valid=true) := ⟨branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C47 : PLift (B47.valid=true) := ⟨branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C48 : PLift (B48.valid=true) := ⟨branch_valid (by decide +kernel) (C46.down) (C47.down)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C49 : PLift (B49.valid=true) := ⟨branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C50 : PLift (B50.valid=true) := ⟨branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C51 : PLift (B51.valid=true) := ⟨branch_valid (by decide +kernel) (C49.down) (C50.down)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C52 : PLift (B52.valid=true) := ⟨branch_valid (by decide +kernel) (C48.down) (C51.down)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C53 : PLift (B53.valid=true) := ⟨branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C54 : PLift (B54.valid=true) := ⟨branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C55 : PLift (B55.valid=true) := ⟨branch_valid (by decide +kernel) (C53.down) (C54.down)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C56 : PLift (B56.valid=true) := ⟨branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C57 : PLift (B57.valid=true) := ⟨branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C58 : PLift (B58.valid=true) := ⟨branch_valid (by decide +kernel) (C56.down) (C57.down)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C59 : PLift (B59.valid=true) := ⟨branch_valid (by decide +kernel) (C55.down) (C58.down)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C60 : PLift (B60.valid=true) := ⟨branch_valid (by decide +kernel) (C52.down) (C59.down)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C61 : PLift (B61.valid=true) := ⟨branch_valid (by decide +kernel) (C45.down) (C60.down)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def C62 : PLift (B62.valid=true) := ⟨branch_valid (by decide +kernel) (C30.down) (C61.down)⟩
def table := B62
theorem valid : table.valid=true := (C62.down)
end PP77DyadicPrices


namespace PP77ZeroBudget
open Finset ElevenForest OMA.ElevenCensusReplay OMA.ElevenPartitionBridge
open OMA.ElevenReplaySound OMA.ElevenParentRapid OMA.ElevenReplayCap PP77DyadicGroups
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
def initial (side : Bool) (s : Node) (x d : Nat) := PP77DyadicPrices.value PP77DyadicPrices.table side s x d (2^180)
def ordered (side : Bool) (s : Node) (x : Nat) :=
  s.openPrimes.insertionSort (fun a b=>initial side s x a ≤ initial side s x b)
def weights (side : Bool) (s : Node) (x : Nat) :=
  limits (PP77DyadicPrices.value PP77DyadicPrices.table side s x) x (initial side s x) (ordered side s x)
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
  have initialBound := grouped st empty least os perm (PP77DyadicPrices.value PP77DyadicPrices.table side s x) (initial side s x)
    (PP77DyadicPrices.value_le PP77DyadicPrices.table side s x) (fun _ hp=>PP77DyadicPrices.value_good PP77DyadicPrices.table PP77DyadicPrices.valid st least hp)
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

namespace CappedBudget
open Finset ElevenForest OMA.ElevenCensusReplay OMA.ElevenPartitionBridge
open OMA.ElevenReplaySound OMA.ElevenParentRapid OMA.ElevenReplayCap PP77DyadicGroups
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

/-- The dyadic lower bound applies before a catalogue lookup or height calculation. -/
def price (side : Bool) (s : Node) (x d c : Nat) :=
  bif c.ble (PP77DyadicPrices.start x d-1) then c else
    PP77DyadicPrices.value PP77DyadicPrices.table side s x d c

theorem price_le (side : Bool) (s : Node) (x d c : Nat) : price side s x d c ≤ c := by
  unfold price
  cases c.ble (PP77DyadicPrices.start x d-1) <;> simp only [cond] <;>
    first | exact le_rfl | exact PP77DyadicPrices.value_le .. 

theorem price_good {a s S x} {side : Bool} (st : Realizes side a s S)
    (least : ∀p∈S,x≤p) {p} (mem : p∈S) (d c k : Nat) (one : 1≤k) (form : p+1=2^k*d) :
    price side s x d c ≤ PP77DeepHeight.fast s p := by
  unfold price
  cases e : c.ble (PP77DyadicPrices.start x d-1) with
  | false => exact PP77DyadicPrices.value_good PP77DyadicPrices.table PP77DyadicPrices.valid st least mem d c k one form
  | true =>
    have hd : 0<d := by by_contra! h; simp [show d=0 by omega] at form
    have idx := PP77ZeroBudget.dyadic_start hd (least p mem) one form
    have v := Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by decide : 0<2) idx)
    have bound := Nat.ble_eq.mp e
    unfold PP77DyadicPrices.start PP77DyadicPrices.exponent at bound
    rw [ResidueRepair.fastLog_eq] at bound
    exact (show c≤p by omega).trans (PP77DeepHeight.fast_ge s (st.state.future p mem).1.two_le)

def order (side : Bool) (s : Node) (x cap : Nat) :=
  s.openPrimes.insertionSort (fun a b=>price side s x a cap ≤ price side s x b cap)

def weights (side : Bool) (s : Node) (x cap : Nat) :=
  limits (price side s x) x (fun r=>price side s x r cap) (order side s x cap)

def upper (side : Bool) (s : Node) (x cap : Nat) :=
  (weights side s x cap).foldl (fun v u=>includePath v u.2) (PP77RootHeight.tail s x)

def test (side : Bool) (s : Node) (x cap : Nat) :=
  let v:=upper side s x cap
  decide (2^s.twos*v.numerator*(threshold+1)<s.denominator*v.denominator*(2*threshold))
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

theorem upper_sound {a s S x cap} {side : Bool} (st : Realizes side a s S)
    (empty : s.parts=[]) (least : ∀p∈S,x≤p) :
    (∏p∈S,AW p) ≤ val (upper side s x cap) := by
  let os:=order side s x cap
  let P:=weights side s x cap
  let F:=fun r=>max 2 ((P.lookup r).getD 2)
  have perm : os.Perm s.openPrimes := List.perm_insertionSort _ _
  have key : P.map Prod.fst=os := keys _ _ _ _
  have nd := perm.nodup_iff.mpr st.nodup
  have initialBound := PP77ZeroBudget.grouped st empty least os perm (price side s x) (fun r=>price side s x r cap)
    (price_le side s x) (fun _ hp=>price_good st least hp)
  change (∏p∈S,AW p) ≤ (∏r∈s.openPrimes.toFinset,BW (F r))*val (PP77RootHeight.tail s x) at initialBound
  have vals (u) (h : u∈P) : F u.1=u.2 := by
    have eq := lookup_of_member (P:=P) (key ▸ nd) (show (u.1,u.2)∈P from h)
    simp [F,eq,max_eq_right (PP77ZeroBudget.limits_two os h)]
  have mp : P.map (fun u=>BW u.2)=os.map (fun r=>BW (F r)) := by
    rw [←key,List.map_map]
    apply List.map_congr_left
    intro p h
    simp [vals p h]
  have same : os.toFinset=s.openPrimes.toFinset := by
    ext r
    simpa only [List.mem_toFinset] using perm.mem_iff (a:=r)
  unfold upper
  rw [rapid_fold_factor P _ (fun u=>BW u.2) (fun v u h=>rapid_inc_val v (by have := PP77ZeroBudget.limits_two os h; omega)),mp,
    ←List.prod_toFinset (fun r=>BW (F r)) nd,same,mul_comm]
  exact initialBound

theorem no_test {a s S x cap} {side : Bool} (st : Realizes side a s S) (ha : 262≤a)
    (empty : s.parts=[]) (least : ∀p∈S,x≤p) : test side s x cap=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  let v:=upper side s x cap
  let W:=(∏p∈S,ElevenForest.AW p)
  have h:=upper_sound (cap:=cap) st empty least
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


def kills (side : Bool) (s : Node) (x : Nat) :=
  test side s x (32*x) || PP77ZeroBudget.kills side s x

theorem no_kill {a s S x} {side : Bool} (st : Realizes side a s S) (ha : 262≤a)
    (empty : s.parts=[]) (least : ∀p∈S,x≤p) : kills side s x=false := by
  simp only [kills,no_test st ha empty least,PP77ZeroBudget.no_kill st ha empty least,Bool.false_or]
end CappedBudget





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
  if s.parts=[] then CappedBudget.kills true s x else
  let ps:=x::xs
  let P:=getPrices s ps scan codes
  let v:=upper s ps x scan P
  2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold) &&
    valid s ps scan P rich

def leafCut (side : Bool) (s : Node) (count : Nat) : Bool :=
  if count=0 ∧ s.parts=[] then CappedBudget.kills side s (floor s) else false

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
    exact Bool.false_ne_true ((CappedBudget.no_kill rt ha empty lo).symm.trans yes)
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
      · rename_i test
        exact CappedBudget.no_kill real ha test.2 (fun q mem=>low.trans (least q mem))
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

namespace PP77ShapeBook
open OMA.ElevenGuidedFullChunks
private def a0 : Tree := (.step 1 true [] [])
private def a2 : Tree := (.step 1 true [] [a0])
private def a1 : Tree := (.step 1 true [] [a2])
private def a42 : Tree := (.step 2 true [] [a0,a0])
private def a6 : Tree := (.step 1 true [] [a1])
private def a24 : Tree := (.step 1 true [] [a2,a6])
private def a33 : Tree := (.step 1 true [] [a1,a2])
private def a4 : Tree := (.step 1 true [] [a0,a0])
private def a67 : Tree := (.step 1 true [] [a4,a0])
private def a51 : Tree := (.step 1 true [] [a67])
private def a15 : Tree := (.step 1 true [] [a2,a0])
private def a31 : Tree := (.step 1 true [] [a4,a2])
private def a9 : Tree := (.step 1 true [] [a2,a2])
private def a3 : Tree := (.step 1 true [] [a6])
private def a26 : Tree := (.step 1 true [] [a4])
private def a10 : Tree := (.step 1 true [] [a26])
private def a44 : Tree := (.step 1 true [] [a10])
private def a11 : Tree := (.step 1 true [] [a0,a2])
private def a8 : Tree := (.step 1 true [] [a11])
private def a22 : Tree := (.step 1 true [] [a8])
private def a17 : Tree := (.step 1 true [] [a2,a1])
private def a37 : Tree := (.step 1 true [] [a17])
private def a13 : Tree := (.ref 1)
private def a16 : Tree := (.step 2 true [] [(.step 2 true [] [a0])])
private def a27 : Tree := (.step 1 true [] [a3])
private def a45 : Tree := (.step 2 true [] [a0,a0,a0])
private def a5 : Tree := (.ref 0)
private def a14 : Tree := (.step 1 true [] [a0,a0,a0])
private def a20 : Tree := (.step 1 true [] [a0,a6])
private def a39 : Tree := (.step 1 true [] [a9])
private def a7 : Tree := (.step 1 true [] [a27])
private def a61 : Tree := (.step 1 true [] [a20])
private def a25 : Tree := (.step 1 true [] [a0,a0,a2])
private def a30 : Tree := (.step 1 true [] [a15])
private def a64 : Tree := (.step 1 true [] [a30])
private def a59 : Tree := (.step 1 true [] [a31])
private def a62 : Tree := (.step 1 true [] [a1,a0])
private def a18 : Tree := (.step 1 true [] [a39])
private def a43 : Tree := (.step 1 true [] [a7])
private def a19 : Tree := (.step 1 true [] [a43])
private def a58 : Tree := (.step 1 true [] [a19])
private def a29 : Tree := (.step 1 true [] [a0,a1])
private def a12 : Tree := (.step 1 true [] [a29])
private def a60 : Tree := (.step 1 true [] [a11,a0])
private def a54 : Tree := (.step 1 true [] [a0,a4])
private def a23 : Tree := (.ref 2)
private def a21 : Tree := (.step 1 true [] [a44])
private def a34 : Tree := (.step 1 true [] [a62])
private def a38 : Tree := (.step 1 true [] [a22])
private def a56 : Tree := (.step 1 true [] [a6,a2])
private def a57 : Tree := (.step 1 true [] [a18])
private def a35 : Tree := (.step 1 true [] [(.step 1 true [] [a0,a3])])
private def a28 : Tree := (.step 1 true [] [a1,a1])
private def a41 : Tree := (.step 2 true [] [a0,(.step 2 true [] [a0])])
private def a68 : Tree := (.step 1 true [] [a12])
private def a66 : Tree := (.step 2 true [] [(.step 4 true [] [a0])])
private def a36 : Tree := (.step 1 true [] [a68])
private def a40 : Tree := (.step 1 true [] [a0,a2,a0])
private def a53 : Tree := (.step 1 true [] [a0,a2,a2])
private def a49 : Tree := (.step 1 true [] [a6,a0])
private def a52 : Tree := (.step 1 true [] [a21])
private def a50 : Tree := (.step 1 true [] [a1,a6])
private def a65 : Tree := (.step 1 true [] [a24])
private def a48 : Tree := (.ref 4)
private def a32 : Tree := (.ref 3)
private def a55 : Tree := (.step 1 true [] [a11,a1])
private def a46 : Tree := (.step 1 true [] [a2,a0,a0])
private def a47 : Tree := (.step 1 true [] [a14])
private def a63 : Tree := (.step 1 true [] [a28])
private def atom (i : Nat) : Tree := (if i<34 then (if i<17 then (if i<8 then (if i<4 then (if i<2 then (if i<1 then a0 else a1) else (if i<3 then a2 else a3)) else (if i<6 then (if i<5 then a4 else a5) else (if i<7 then a6 else a7))) else (if i<12 then (if i<10 then (if i<9 then a8 else a9) else (if i<11 then a10 else a11)) else (if i<14 then (if i<13 then a12 else a13) else (if i<15 then a14 else (if i<16 then a15 else a16))))) else (if i<25 then (if i<21 then (if i<19 then (if i<18 then a17 else a18) else (if i<20 then a19 else a20)) else (if i<23 then (if i<22 then a21 else a22) else (if i<24 then a23 else a24))) else (if i<29 then (if i<27 then (if i<26 then a25 else a26) else (if i<28 then a27 else a28)) else (if i<31 then (if i<30 then a29 else a30) else (if i<32 then a31 else (if i<33 then a32 else a33)))))) else (if i<51 then (if i<42 then (if i<38 then (if i<36 then (if i<35 then a34 else a35) else (if i<37 then a36 else a37)) else (if i<40 then (if i<39 then a38 else a39) else (if i<41 then a40 else a41))) else (if i<46 then (if i<44 then (if i<43 then a42 else a43) else (if i<45 then a44 else a45)) else (if i<48 then (if i<47 then a46 else a47) else (if i<49 then a48 else (if i<50 then a49 else a50))))) else (if i<60 then (if i<55 then (if i<53 then (if i<52 then a51 else a52) else (if i<54 then a53 else a54)) else (if i<57 then (if i<56 then a55 else a56) else (if i<58 then a57 else (if i<59 then a58 else a59)))) else (if i<64 then (if i<62 then (if i<61 then a60 else a61) else (if i<63 then a62 else a63)) else (if i<66 then (if i<65 then a64 else a65) else (if i<67 then a66 else (if i<68 then a67 else a68)))))))
private def readCount (b : Nat) : Nat×Nat :=
  if b%2=0 then (0,b/2) else if b%4=1 then (1,b/4) else if b%8=3 then (2,b/8) else ((b/8)%32,b/256)

private def decode : Nat→Nat→List Tree→List Tree
  | 0,_,stack=>stack
  | k+1,b,stack=>
    if b%2=0 then decode k (b/2) (a0::stack)
    else if b%4=1 then decode k (b/16) (atom (1+(b/4)%4)::stack)
    else if b%8=3 then decode k (b/512) (atom (5+(b/8)%64)::stack)
    else
      let (n,t):=readCount (b/8)
      if n=31 then decode k (t/256) (.ref (t%256)::stack)
      else decode k (t/8) (.step (2^(t%8)) true [] (stack.take n)::stack.drop n)
def unpack (n b : Nat) := (decode n b []).headD (.ref 0)
end PP77ShapeBook


namespace PP77Middle191Three
open Finset OMA.ElevenCensusReplay OMA.ElevenPartitionBridge OMA.ElevenReplaySound
open OMA.ElevenGuidedFullChunks

def residual : Node := ⟨[47,61,73,127,191],[1,1,1],35227719429993,46,192⟩

private theorem unit_costs {U : Finset Nat} (total : ∑r∈U,cost r=3)
    (lower : 3≤(U.filter (fun r=>3∣r+1)).card) (j : Nat) (pos : 0<j) :
    ([1,1,1]:List Nat).count j=count U j := by
  classical
  let R:=U.filter (fun r=>3∣r+1)
  have good (r) (hr : r∈R) : 1≤cost r :=
    Nat.prime_three.factorization_pos_of_dvd (by omega : r+1≠0) (Finset.mem_filter.mp hr).2
  have here (r) (hr : r∈U) (h : 0<cost r) : r∈R := by
    apply Finset.mem_filter.mpr
    refine ⟨hr,?_⟩
    by_contra no
    exact h.ne' (Nat.factorization_eq_zero_of_not_dvd no)
  have mass : ∑r∈R,cost r=3 := by
    rw [←total]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro r hr out
    by_contra! nonzero
    exact out (here r hr (by omega))
  have card_bound (W : Finset Nat) (sub : W⊆R) : W.card≤∑r∈W,cost r := by
    calc
      W.card = ∑_r∈W,1 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun r hr=>good r (sub hr))
  have card : R.card=3 := by
    have := card_bound R (Finset.Subset.refl _)
    change 3≤R.card at lower
    omega
  have one (r) (hr : r∈R) : cost r=1 := by
    have le:=card_bound (R.erase r) (Finset.erase_subset _ _)
    have cardE:=Finset.card_erase_of_mem hr
    have sumE:=Finset.add_sum_erase R cost hr
    have low:=good r hr
    omega
  by_cases eq : j=1
  · subst j
    have same : U.filter (fun r=>cost r=1)=R := by
      ext r
      constructor
      · intro hr
        obtain ⟨h,c⟩:=Finset.mem_filter.mp hr
        exact here r h (by omega)
      · intro h
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,one r h⟩
    rw [count,same,card]; decide
  · have empty : U.filter (fun r=>cost r=j)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hit
      obtain ⟨hr,c⟩:=Finset.mem_filter.mp hit
      have v:=one r (here r hr (by omega))
      omega
    simp [count,empty,Ne.symm eq]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem uniform (closed : Closed true (81,residual)) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1.H3 := by
  refine ⟨0,?_⟩
  intro p U prime large pr bal no total limit
  have hp : Odd p := prime.odd_of_ne_two (by omega)
  have dvd : 257 ∣ (2:Nat)^(8*p)+1 := by
    have h := hp.nat_add_dvd_pow_add_pow (256:Nat) 1
    rw [one_pow] at h
    rw [pow_mul,show (2:Nat)^8=256 by decide]
    exact h
  have restored : (2^(8*p)+1)*2^46*(∏ r∈U,(r+1)) =
      2^(8*p+1)*35227719429993*(∏r∈U,r) := by
    calc
      _ = ((2^(8*p)+1)/257*257)*2^46*(∏r∈U,(r+1)) := by rw [Nat.div_mul_cancel dvd]
      _ = 257*(((2^(8*p)+1)/257)*2^46*(∏r∈U,(r+1))) := by ring
      _ = _ := by rw [bal];ring
  let O := ([47,61,73,127,191] : List Nat).toFinset
  have disj : Disjoint O U := by
    apply Finset.disjoint_left.mpr
    intro r slot mem
    have h : ∀q∈O,q≤191 := by decide
    exact (h r slot).not_gt (pr r mem).1
  have den : denominator 3 O=35227719429993 := by decide
  have state : State (8*p) 46 3 O U :=
    ⟨by decide,fun r h=>⟨(pr r h).2.1,by have := (pr r h).1;omega⟩,
     disj,no,total,by simpa only [den] using restored⟩
  have st : Realizes true (8*p) residual U := by
    refine ⟨state,den.symm,by decide,by decide,unit_costs total limit,by decide,
      fun r h=>(pr r h).1,?_,by decide⟩
    apply Finset.disjoint_left.mpr
    intro r old mem
    have h : ∀q∈(excluded true).toFinset,q≤191 ∨ q∈({257,331,661}:Finset Nat) := by decide
    rcases h r old with low | eq
    · exact low.not_gt (pr r mem).1
    · exact (pr r mem).2.2 eq
  exact (close closed (8*p) U (by omega) st).elim
end PP77Middle191Three

namespace PP77Middle191Three
open OMA.ElevenGuidedFullChunks OMA.ElevenCensusReplay
private abbrev G := rowGood true
private abbrev T := Ticket true

private def b0 : Box := ((78,⟨[73, 191, 1523, 1951, 18047],[1],576464803799782143,60,18048⟩),PP77ShapeBook.unpack 50 0x2fe9f43fdb97803fc8ff0cac2f91fe89f87827e29aadcc3c3e7187d360df24fca47f92b2f8a785e)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t0 : T := giveRows b0 [] (show G b0 [] from by decide +kernel)

private def b1 : Box := ((76,⟨[47, 191, 1523, 2927, 8191, 9343, 524287],[1],1237942842119805120562061817,91,524288⟩),PP77ShapeBook.unpack 91 0x55fab37e87faa893f43fdde5f472f93c446a6f978b804fcaa6981feaa29fd1ff2aa8b893f28127e49f8064fe0ff0256137edf06f178df178)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t1 : T := giveRows b1 [] (show G b1 [] from by decide +kernel)

private def b2 : Box := ((77,⟨[191, 1523, 2927, 8191, 13723],[1],73789804605751385133,67,13724⟩),PP77ShapeBook.unpack 32 0x47f87c3c0ff29a887cab0fc87c1b2f03fc9f4f92ff3b37e42565e)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t2 : T := giveRows b2 [] (show G b2 [] from by decide +kernel)

private def b3 : Box := ((78,⟨[47, 73, 191, 1523, 2927, 8191],[1],18448795423911171201,65,8192⟩),PP77ShapeBook.unpack 47 0x4ff837ed3014fe8bf945c0188c8ff592f97e862f49665b21b27e0f88e061f22d3e536f0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t3 : T := giveRows b3 [t1,t2] (show G b3 [b1,b2] from by decide +kernel)

private def b4 : Box := ((73,⟨[47, 61, 73, 6143, 73327, 131071, 194911, 524287],[],324519023692686577905828365507429,109,524288⟩),PP77ShapeBook.unpack 56 0x1f04fc0ff0f83c3c3ea30787dc301fe07f9440ff0581fe8b04d454161e1f04fc09f87d6713d0f9ec0f87e6761e1e1e1e1f2582c16)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t4 : T := giveRows b4 [] (show G b4 [] from by decide +kernel)

private def b5 : Box := ((71,⟨[73, 6091, 16381, 770047, 4194271, 7995391, 18771967],[1],2722259098106108786220557974597573600677,132,18771968⟩),PP77ShapeBook.unpack 48 0x6fc27e47f93cbe2f52f17c53c524fd3e25f0da783c3c3c3e1f0f87c2b1986c426de1e1e1e1e1f03fd5561b1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t5 : T := giveRows b5 [] (show G b5 [] from by decide +kernel)

private def b6 : Box := ((72,⟨[73, 4583, 6091, 16381, 770047, 4194271, 7995391],[1],664614073028164633319929509655577373,120,7995392⟩),PP77ShapeBook.unpack 64 0x9bf64fcba783d3d0ff2e2fb6623fc3e0faa788ff0f03fcd03ffb61e1f01fea1997c3c3e1f25a8b7aa7a3a81fe1e1f0f04fc1174065e5b)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t6 : T := giveRows b6 [t5] (show G b6 [b5] from by decide +kernel)

private def b7 : Box := ((73,⟨[47, 61, 73, 4583, 6091, 16381, 786431, 4194271],[],81129659928430317400977113052691,107,4194272⟩),PP77ShapeBook.unpack 49 0xf03fc0ff04fd41f03fc15a87c360f88d41607faac473b0f87c3e1f0f8d62b0f87f961f0588787c3e1f0f886c41621)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t7 : T := giveRows b7 [] (show G b7 [] from by decide +kernel)

private def b8 : Box := ((74,⟨[61, 73, 4583, 6091, 16381, 131071, 770047],[1],158456400539975983148450601783,98,770048⟩),PP77ShapeBook.unpack 49 0x11fe1e1f07c1e1e1e1f6982c9bf11180d3e83fcbcb65f2f97c965f44fd3c13ca5b2f2d81e07fe87c3c3fb63ab)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t8 : T := giveRows b8 [t6] (show G b8 [b6] from by decide +kernel)

private def b9 : Box := ((74,⟨[61, 73, 4583, 16381, 131071, 1145107],[1],38685661117664021354080353,86,1145108⟩),PP77ShapeBook.unpack 43 0x87f882cbe0b2f8927e07fc7893f23fc2f6f50dd5be5e23fd575f0f0fa8d43c3e4b11787a7c)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t9 : T := giveRows b9 [] (show G b9 [] from by decide +kernel)

private def b10 : Box := ((70,⟨[61, 73, 16381, 770047, 1048573, 18771967, 24948607],[1],21267648380323241135200818261294944217,125,24948608⟩),PP77ShapeBook.unpack 74 0x23fc3f7607f81fed50bcbe1e1f555927e5f2fa1fe07f85b23fc4faa785f95b1fe0bcbe5f24fcde5637c2f97c3c0ff0b61e5e0597c765edfcf2f4f85e5ea)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t10 : T := giveRows b10 [] (show G b10 [] from by decide +kernel)

private def b11 : Box := ((73,⟨[47, 61, 73, 4583, 16381, 194911, 524287, 786431],[],324518909051326109543328695110567,109,786432⟩),PP77ShapeBook.unpack 30 0x787c13f03fc1f55b0c3e07f888d4160f0f0f88c6604fc13f0cc291)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t11 : T := giveRows b11 [] (show G b11 [] from by decide +kernel)

private def b12 : Box := ((74,⟨[47, 73, 4583, 16381, 194911, 499711],[1],19342857078176967558692583,85,499712⟩),PP77ShapeBook.unpack 51 0x227e0bf91fe47f99bf279405e04fc0ff50582c0ff0f0f8cd41303fc3ea07fb178b35607f94c3e1f8b515c0c264e)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t12 : T := giveRows b12 [] (show G b12 [] from by decide +kernel)

private def b13 : Box := ((75,⟨[47, 61, 73, 4583, 16381, 194911],[1],2361193333284228326133,72,194912⟩),PP77ShapeBook.unpack 78 0x49fd2b0f0f0f0f0f0f0f82c3e07fae2d401a37e47fa824fd8ff25937e4323fdbd424fc8ff1191ea21ff4bf95bc05e21fe5ea5f0f2eb32f109343fc262565)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t13 : T := giveRows b13 [t12,t10,t11] (show G b13 [b12,b10,b11] from by decide +kernel)

private def b14 : Box := ((75,⟨[47, 61, 73, 6091, 16381, 293311],[1],4722394794695097515841,73,293312⟩),PP77ShapeBook.unpack 52 0x44fc3c0ff0f887c3e3385a82c3c3ff390fa81feeb02d3d13f2717eb8787d50689f91fe5e5f2f97cb93c2987c3cb89e1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t14 : T := giveRows b14 [] (show G b14 [] from by decide +kernel)

private def b15 : Box := ((75,⟨[47, 61, 73, 4583, 6091, 16381, 131071],[1],9671423725277640466071783,84,131072⟩),PP77ShapeBook.unpack 45 0x47ff3e89f91fe4f93cde03fd55661ea32f52f97c4bc0f83eb310187c3e1e1fd698787d3b21a4c)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t15 : T := giveRows b15 [t8,t7,t9] (show G b15 [b8,b7,b9] from by decide +kernel)

private def b16 : Box := ((71,⟨[61, 73, 4583, 8191, 18047, 194911, 4194271, 16777183],[],10633824757334771530621774899560305853,124,16777184⟩),PP77ShapeBook.unpack 34 0x17f00ff0fae82fe33cd8781fe1f48a87c3e2311a43ee30f0fac4d661e1e1f0b)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t16 : T := giveRows b16 [] (show G b16 [] from by decide +kernel)

private def b17 : Box := ((72,⟨[61, 73, 4583, 8191, 18047, 194911, 524287, 4194271],[],332307043473792671956615034643525917,119,4194272⟩),PP77ShapeBook.unpack 38 0x17f0f88781fe2319880c0ff4581fe2b0f03fd40ff3181fedd106a1f0f83c3c3c3c3f13159)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t17 : T := giveRows b17 [t16] (show G b17 [b16] from by decide +kernel)

private def b18 : Box := ((74,⟨[61, 73, 4583, 8191, 18047, 131071, 194911],[],19807085784037962496158236291,95,194912⟩),PP77ShapeBook.unpack 46 0xff0f81fe220f8cc3e1fe586c3c3de607f80c3e07fa87f97db0f0fd187c3e1e1e07f80b50f0f8587c3e1f7182c172)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t18 : T := giveRows b18 [t17] (show G b18 [b17] from by decide +kernel)

private def b19 : Box := ((74,⟨[61, 73, 6091, 8191, 18047, 131071, 293311],[],39614239751608111735731531607,96,293312⟩),PP77ShapeBook.unpack 56 0xf87c0ff07d161f03fd754161f078781feaa33d87878787c0c3eab0f87c3c3e0f81fe0f8787d96283c3eb21e1f0f81fe2aa2b3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t19 : T := giveRows b19 [] (show G b19 [] from by decide +kernel)

private def b20 : Box := ((74,⟨[61, 73, 4583, 6091, 8191, 131071, 288751],[],9903559404686454205738839343,94,288752⟩),PP77ShapeBook.unpack 51 0xff418787d661e1f1987f5561f50f81fe1e1f04fc0ff0f8ec40b50f81fe1e07f80b555987878781feeb11543c3c3c3e231)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t20 : T := giveRows b20 [] (show G b20 [] from by decide +kernel)

private def b21 : Box := ((75,⟨[61, 73, 4583, 6091, 8191, 18047, 131071],[],618974606413056367080871871,90,131072⟩),PP77ShapeBook.unpack 44 0xbf8060bf81fe1e1e0bf81fe1e1e1e1f511c807f81f6582d45543e1e1e1e07f855960787e8c8693)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t21 : T := giveRows b21 [t18,t20,t19] (show G b21 [b18,b20,b19] from by decide +kernel)

private def b22 : Box := ((74,⟨[47, 61, 6091, 8191, 28031, 73327, 131071],[],9903654092290465274590452353,94,131072⟩),PP77ShapeBook.unpack 54 0x7c0ff0f83ec390f9660b0f81fe1f0f0f81fe618cc161e07f81fe618cc0ff519a82c3c3c3e07f8161f190f03fd76330787878787d67613)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t22 : T := giveRows b22 [] (show G b22 [] from by decide +kernel)

private def b23 : Box := ((72,⟨[47, 6091, 31231, 73327, 131071, 149503, 262111],[1],2596165717741164350825053621942497,112,262112⟩),PP77ShapeBook.unpack 41 0x9bf3d87d743f2c30fa98cbec9fa8c8ff523fc3c3c3c0ff550f8a6e5630cbe5f52d847f8bc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t23 : T := giveRows b23 [] (show G b23 [] from by decide +kernel)

private def b24 : Box := ((74,⟨[47, 73, 6091, 8191, 31231, 73327, 131071],[1],39614761168656277562119946487,96,131072⟩),PP77ShapeBook.unpack 70 0xcdf81fee30f9d728ffa47e249fa5620cfe6c9f8cc8ff127e49f82c8c5e0997cbea0bc018327e25fc4160b2f24fc2f25610ff0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t24 : T := giveRows b24 [t23] (show G b24 [b23] from by decide +kernel)

private def b25 : Box := ((75,⟨[47, 73, 4583, 8191, 31231, 73091],[],75559733702153107666771,77,73092⟩),PP77ShapeBook.unpack 32 0x7c0ff0f81fe5d83e3207f94c61e1f0f03fd56550f87c3e1f4b0c3f86b3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t25 : T := giveRows b25 [] (show G b25 [] from by decide +kernel)

private def b26 : Box := ((76,⟨[61, 73, 4583, 6091, 8191, 18047],[],4722437506489279604801,73,18048⟩),PP77ShapeBook.unpack 52 0x2ff20304fc3ea1f59813f3543e21e1f3ac3c3c3e630581fe09f92c961e1e1e07faa82c43e07f82c3e0bfdacccc3c3c0ffd55)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t26 : T := giveRows b26 [t21] (show G b26 [b21] from by decide +kernel)

private def b27 : Box := ((76,⟨[47, 61, 73, 4583, 6091, 16381],[1],73787670234282491673,67,16382⟩),PP77ShapeBook.unpack 62 0x1b3f101827e04df87c3e0dfb9653519866ba9f1127e9f61880d82c97f0b80ff1782c430f878787d556ab5581fe07f81619da4c)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t27 : T := giveRows b27 [t15,t13,t14] (show G b27 [b15,b13,b14] from by decide +kernel)

private def b28 : Box := ((76,⟨[47, 73, 4583, 6091, 8191, 31231],[1],18890191869579616319313,75,31232⟩),PP77ShapeBook.unpack 44 0x49f80e0ff218787c3e4b35c927f07f913f1eb13e0be1e1e1e1e1f0fc2d47649f91fe378ce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t28 : T := giveRows b28 [t25,t24] (show G b28 [b25,b24] from by decide +kernel)

private def b29 : Box := ((77,⟨[47, 61, 73, 4583, 6091, 6143],[],9223646465400918673,64,6144⟩),PP77ShapeBook.unpack 49 0x3e07f81fe1f3587c643fb30f8ac07f87827e09f8660581fe1f558221e1f05c80c561f50faf6c161f0f87c3e09ccc26)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t29 : T := giveRows b29 [t4] (show G b29 [b4] from by decide +kernel)

private def b30 : Box := ((71,⟨[47, 61, 73, 1523, 6143, 16381, 1048573, 4194271, 18771967],[],680564741982725863922093656548555625063,130,18771968⟩),PP77ShapeBook.unpack 50 0x1bf0faed417f501fe1118c27f1981feb1b013f5904ff54027e08c1f997df6d5607f82ca09f882ca0b)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t30 : T := giveRows b30 [] (show G b30 [] from by decide +kernel)

private def b31 : Box := ((71,⟨[47, 61, 73, 1523, 4583, 6143, 1048573, 4194271, 33548287],[],340282378975456045506103915478223634949,129,33548288⟩),PP77ShapeBook.unpack 31 0x13f07fc1bf1192c0ffdd027e232ec07f976281ffa0b55e5e8606)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t31 : T := giveRows b31 [] (show G b31 [] from by decide +kernel)

private def b32 : Box := ((71,⟨[47, 61, 73, 1523, 4583, 6143, 16381, 1048573, 33554167],[],1329228042879818382897544593261791399,121,33554168⟩),PP77ShapeBook.unpack 31 0x1bf1181fe0dfea8cc13f525a8943e1fdd104fe7600ff05a85)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t32 : T := giveRows b32 [] (show G b32 [] from by decide +kernel)

private def b33 : Box := ((71,⟨[73, 1523, 4583, 16381, 131071, 1048573, 7995391, 9239071],[],21778073014923261227909368067332198321547,135,9239072⟩),PP77ShapeBook.unpack 37 0x9f8781fec30faeca07f81fe21f05c4c43c3e1f0fb1883f5607f81fed57587878787f073b5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t33 : T := giveRows b33 [] (show G b33 [] from by decide +kernel)

private def b34 : Box := ((71,⟨[47, 73, 1523, 6143, 16381, 131071, 1048573, 7995391, 18771967],[],2787593499130426677740371386885816426159853,142,18771968⟩),PP77ShapeBook.unpack 31 0x1f0f87c3c3eab558787c0ff556cc3c3c3c3ebb05878787878787c0ff016ab)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t34 : T := giveRows b34 [] (show G b34 [] from by decide +kernel)

private def b35 : Box := ((72,⟨[47, 73, 1523, 4583, 6143, 16381, 131071, 1048573, 7995391],[],680564855377955089313981963962417826597,130,7995392⟩),PP77ShapeBook.unpack 50 0x4fc13fb581fe21e07f82f543c3c3c3e230587c1e1e1e1fd55880c0ff04fc3c3ea07fe883c0ff0e87d6f61ee30fee8c1643)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t35 : T := giveRows b35 [t33,t34] (show G b35 [b33,b34] from by decide +kernel)

private def b36 : Box := ((72,⟨[61, 73, 4583, 16381, 131071, 524287, 1572607, 2290591],[],21267651864411278058726178170438419767,125,2290592⟩),PP77ShapeBook.unpack 43 0x3e07f80ffe187c3c3c3c3e09ff2ca2981fe087c5621f10f8787c0ff0843c3df61e07fa87c569)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t36 : T := giveRows b36 [] (show G b36 [] from by decide +kernel)

private def b37 : Box := ((73,⟨[47, 61, 73, 1523, 4583, 16381, 131071, 524287, 1572607],[],664614410912477912783940284240247397,120,1572608⟩),PP77ShapeBook.unpack 52 0xff0187c13f0f81fe58982ca1e1f1d87d560f87d516b30f0f81fe07f887c5960b0f81fe1f54d87cf62309cc3c3c3e1f07de35)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t37 : T := giveRows b37 [t36] (show G b37 [b36] from by decide +kernel)

private def b38 : Box := ((74,⟨[47, 61, 73, 1523, 4583, 6143, 16381, 131071, 524287],[],2596151693484355479933476810218853,112,524288⟩),PP77ShapeBook.unpack 42 0xff04fc2ff018787c0ff30c11827e1a1fb182c0ff503fc3eab29977643498ac5b61e1f561feeb6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t38 : T := giveRows b38 [t30,t31,t32,t35,t37] (show G b38 [b30,b31,b32,b35,b37] from by decide +kernel)

private def b39 : Box := ((75,⟨[47, 61, 1523, 4583, 6143, 16381, 149503],[],77371570087982876582230979,87,149504⟩),PP77ShapeBook.unpack 33 0xff03fc13f13641f03fc0ff1db0c40ff13d887f26aa1f0f0f0fe8cc3c3ea13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t39 : T := giveRows b39 [] (show G b39 [] from by decide +kernel)

private def b40 : Box := ((73,⟨[47, 61, 73, 1523, 24571, 73327, 131071, 262111],[],5070633123666249614799589987877,103,262112⟩),PP77ShapeBook.unpack 47 0x3fc3e1f61b43e07fa83e09f81bf1182fe0f87cab61a8aac0ff9496d304ff497a1161b8c59a87c46)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t40 : T := giveRows b40 [] (show G b40 [] from by decide +kernel)

private def b41 : Box := ((74,⟨[47, 61, 73, 1523, 8191, 24571, 73327, 131071],[],158457889657245405934216578437,98,131072⟩),PP77ShapeBook.unpack 68 0x3fc13f503fc43e09f92c662a630f81fe0bfa87c161fdd295609f8a50f9661e1e1f10f0f86607f83e0f0f0f81ffa03e1f0f03fc160781feab16603)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t41 : T := giveRows b41 [t40] (show G b41 [b40] from by decide +kernel)

private def b42 : Box := ((76,⟨[47, 61, 73, 1523, 4583, 6143, 16381],[],37779339654874818501989,76,16382⟩),PP77ShapeBook.unpack 54 0x7f81fe1f0f87c13f6580ff03fc40ff5107f443f225998030f87c0ff105c8d8c861f0f03fc1f529a2c3c3c13f1e581fea55)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t42 : T := giveRows b42 [t38,t39] (show G b42 [b38,b39] from by decide +kernel)

private def b43 : Box := ((74,⟨[47, 61, 4583, 9137, 9343, 131071, 262111],[],9903586690323779041243957867,94,262112⟩),PP77ShapeBook.unpack 50 0xff04fd43eb301fe1f0fe8787c460b955878787cd61e1f0f98d661e1e1f11c4d161f0f878781fea1e1e1f08c421e07f82c)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t43 : T := giveRows b43 [] (show G b43 [] from by decide +kernel)

private def b44 : Box := ((74,⟨[47, 61, 4583, 8191, 9343, 131071, 146191],[],4951778365154438363271806261,93,146192⟩),PP77ShapeBook.unpack 46 0x4fc3f4b0f0f0f87ec60b0fb0e260b0f86607f878787d661e1e1e1f0fa8cd661f0f83eb330f0f81fe02f43c3e0b1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t44 : T := giveRows b44 [] (show G b44 [] from by decide +kernel)

private def b45 : Box := ((75,⟨[47, 61, 4583, 8191, 9137, 9343, 131071],[],309488264820789948254095627,89,131072⟩),PP77ShapeBook.unpack 21 0x13f01827e10feacb32187c3c13f8da884c3c3f0b5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t45 : T := giveRows b45 [t44,t43] (show G b45 [b44,b43] from by decide +kernel)

private def b46 : Box := ((76,⟨[47, 61, 4583, 8191, 9137, 9343],[],2361226089835203426037,72,9344⟩),PP77ShapeBook.unpack 46 0x4fc13f504fc4aa09f9443c3e320b01827e09feaa881fe09faeca81ffaaa0b0f0f8cc3ea1b0787da60b)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t46 : T := giveRows b46 [t45] (show G b46 [b45] from by decide +kernel)

private def b47 : Box := ((77,⟨[47, 61, 1523, 4583, 8191, 9343],[1],1180742257246037479869,71,9344⟩),PP77ShapeBook.unpack 61 0x23fdbc3e1f07c3f762d324fc3e09f827e4a87c13f5531e81fe0b0587c3ea9b51cc16df0f83c3f2a5f24fc00f0f0f0f0f0f0f0fa26)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t47 : T := giveRows b47 [] (show G b47 [] from by decide +kernel)

private def b48 : Box := ((78,⟨[47, 61, 73, 1523, 4583, 6143],[],2306290193204005769,62,6144⟩),PP77ShapeBook.unpack 57 0x7f81fe030f81fe430f81fe1982c3ebb05acc3e1f0f87c0ff590f0f0f87c3efd87c8b42d67ab2878787c1e1e1f0f0f0f03fc0ff6aa8ac)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t48 : T := giveRows b48 [t42,t41] (show G b48 [b42,b41] from by decide +kernel)

private def b49 : Box := ((78,⟨[47, 61, 73, 1523, 4583, 8191],[1],9225536206674594459,64,8192⟩),PP77ShapeBook.unpack 41 0x4bf827e030f0f87c3eeb0f88d321e07faac3e07f8cd54173b0f0f87c3ee30f03fd4a2132196c3cb65e)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t49 : T := giveRows b49 [t46,t47] (show G b49 [b46,b47] from by decide +kernel)

private def b50 : Box := ((72,⟨[191, 6091, 6143, 8191, 9343, 131071, 144383, 499711, 524287],[],696898537695499034693819835880094455592203,140,524288⟩),PP77ShapeBook.unpack 51 0x3c0ff04fc40ff5982d4161f5582c0ff90f82c13f0f87e450607f87d4d76c30f0f94c41e1f0f0f87c1f04fca651078787d2c1613)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t50 : T := giveRows b50 [] (show G b50 [] from by decide +kernel)

private def b51 : Box := ((73,⟨[61, 191, 6091, 6143, 8191, 9343, 131071, 577531],[],649038753326755335967056062291483,110,577532⟩),PP77ShapeBook.unpack 30 0x787c3e1e1e1f0faac41f04ff9633107c3c0ff0fa87d861b0faac2659)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t51 : T := giveRows b51 [] (show G b51 [] from by decide +kernel)

private def b52 : Box := ((71,⟨[191, 6091, 6143, 9343, 131071, 262111, 524287, 93945343],[1],87112286842545939836789234846054721177279,137,93945344⟩),PP77ShapeBook.unpack 72 0x91f937e8df81fe1f07cab29843fd972b0bc23fcbe1e1f5d0787c96a5e500ff6e913f03fd17f44fda6a8bcdf23fcbea9d400de)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t52 : T := giveRows b52 [] (show G b52 [] from by decide +kernel)

private def b53 : Box := ((72,⟨[191, 6091, 6143, 9343, 131071, 183487, 262111, 524287],[1],170141187050413205291431490480566371711,128,524288⟩),PP77ShapeBook.unpack 59 0x86fc3fc68bf84bfe92fe05a1fec9f89bf06f013c02f00e3e1f0f87d43c3e4b54187878787c560b078787d426)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t53 : T := giveRows b53 [t52] (show G b53 [b52] from by decide +kernel)

private def b54 : Box := ((71,⟨[191, 6091, 6143, 9343, 131071, 366973, 524287, 1048447],[1],1361129682043219557697205526298267475613,131,1048448⟩),PP77ShapeBook.unpack 41 0x227e7b19a7c97fa3fda5f24fc2789f27945fdcbcbe13ff9fcc65647f87c3c3de77b2f84cb6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t54 : T := giveRows b54 [] (show G b54 [] from by decide +kernel)

private def b55 : Box := ((73,⟨[191, 6091, 6143, 8191, 9343, 131071, 366973],[1],20282470828795710880086328856547,105,366974⟩),PP77ShapeBook.unpack 51 0x27e4bf80d13f0f83c3c3ea8399a7f4bcbc9bf5d50f88cdbd3e27887f84bf888a797a978e18787ca6a5e5b)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t55 : T := giveRows b55 [t54] (show G b55 [b54] from by decide +kernel)

private def b56 : Box := ((73,⟨[191, 6091, 6143, 9343, 131071, 183487, 262111],[1],324519179476914753353471458343553,109,262112⟩),PP77ShapeBook.unpack 66 0x25fd97f22fe12fe87f96c0ffec50ff21fe89f92fe0bc02784fa7827fc8ff3782c43fcb8527cbc23fc2d8073351)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t56 : T := giveRows b56 [t53] (show G b56 [b53] from by decide +kernel)

private def b57 : Box := ((71,⟨[47, 61, 191, 6143, 9343, 194911, 524221, 4194271],[1],10384594774929169960378919103425163,114,4194272⟩),PP77ShapeBook.unpack 88 0x27fd45be5e23fc97f6f8118b62e4bf91fe47f93843fc8ff66fc0066fc1689f97d3ea0a7eb97c253513c2e47fa7f93f23fd3c2d0c25fc53c42e2f23fc2f2e5e)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t57 : T := giveRows b57 [] (show G b57 [] from by decide +kernel)

private def b58 : Box := ((67,⟨[47, 191, 6143, 9343, 262111, 4194271, 16777183, 798355423, 2046820351],[1],11972621421156171440220604419036601343551878229598157,174,2046820352⟩),PP77ShapeBook.unpack 45 0x8ffa67e4bf81633f5280ff680a5c0091b7cc7f812e)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t58 : T := giveRows b58 [] (show G b58 [] from by decide +kernel)

private def b59 : Box := ((68,⟨[47, 61, 191, 6143, 9343, 262111, 4194271, 16777183, 798355423],[1],356811923593448020125463795313432801585753127,149,798355424⟩),PP77ShapeBook.unpack 70 0x2afc4ffa37e530207978bcbfa17037e000d2ff03fc0597c9f08ff37c227e26fc0345cdc9ed4f9cbc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t59 : T := giveRows b59 [t58] (show G b59 [b58] from by decide +kernel)

private def b60 : Box := ((68,⟨[47, 61, 191, 9343, 194911, 262111, 16777183, 33554167, 100646911],[1],11417981573221317750751273416053567178017285631,154,100646912⟩),PP77ShapeBook.unpack 68 0x4dfc9bfaf959397ebe22013f2a887c37a09f8964b0cd0ff21fedf04f0781fea20f827ea3b1561f55ec27e11fec7f88f4b85f25a85b)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t60 : T := giveRows b60 [] (show G b60 [] from by decide +kernel)

private def b61 : Box := ((68,⟨[47, 61, 9343, 194911, 262111, 16777183, 33554167, 150184063],[1],89202981333130102680706250110078876874418753,147,150184064⟩),PP77ShapeBook.unpack 57 0x25fe207f94f448fc6607fb750ff03e47fa80f03fc20f827e0582e303fc17f02ad50ff0bdbc4609c)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t61 : T := giveRows b61 [] (show G b61 [] from by decide +kernel)

private def b62 : Box := ((69,⟨[47, 61, 191, 6143, 9343, 194911, 262111, 16777183, 33554167],[1],696898296305373494700349746400235404885503,140,33554168⟩),PP77ShapeBook.unpack 69 0x8bff40607fd8c43e231187f761e1e1e07fe80ff683c17f023fed29fd3e25127e9e3b7c2aa93e5b2da2fe5527cbc6f0430)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t62 : T := giveRows b62 [t60,t61] (show G b62 [b60,b61] from by decide +kernel)

private def b63 : Box := ((69,⟨[47, 191, 6143, 9343, 194911, 262111, 4194271, 16777183, 31981567],[1],45671926679738870207801753648337130324930425933,156,31981568⟩),PP77ShapeBook.unpack 50 0x8ffa3fe07f8cc337e4bdd2f3780b8847f927ea1887f89e27c9bf1d12fe23d4ea0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t63 : T := giveRows b63 [] (show G b63 [] from by decide +kernel)

private def b64 : Box := ((69,⟨[47, 191, 9343, 194911, 262111, 4194271, 16777183, 23982271],[1],5575186304126644047773763922269041458527603,143,23982272⟩),PP77ShapeBook.unpack 40 0x347ea2afd0ffe58bc8bf827e50fcd86862575e05e5f5c09f85d555)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t64 : T := giveRows b64 [] (show G b64 [] from by decide +kernel)

private def b65 : Box := ((69,⟨[47, 61, 191, 6143, 9343, 262111, 4194271, 16777183, 24948607],[1],11150372626261927989732321166938796866758343,144,24948608⟩),PP77ShapeBook.unpack 35 0x167e8dfa8802df05cad661e1f03fc43e07ff2ca0062f89785b)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t65 : T := giveRows b65 [t59] (show G b65 [b59] from by decide +kernel)

private def b66 : Box := ((70,⟨[47, 61, 191, 6143, 9343, 262111, 524287, 4194271, 24948607],[1],348449165339913586205311670478341983447527,139,24948608⟩),PP77ShapeBook.unpack 90 0x137e87fb1fe25863fc9ff28fc09fac4c04ff446f93ca6e88fc563fc1380bc29ff0d937e87f927e2e37c6aa27e5f24fda291fe280baea2784e)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t66 : T := giveRows b66 [] (show G b66 [] from by decide +kernel)

private def b67 : Box := ((70,⟨[47, 61, 191, 6143, 9343, 194911, 262111, 4194271, 16777183],[1],87112289634340652622678149965214804822439,137,16777184⟩),PP77ShapeBook.unpack 49 0xccfc06434cfc97f0bca04fc3eab19aa9561fd258b7d1e0ac16d26db03fc16a249facad4256)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t67 : T := giveRows b67 [t64,t65,t63,t62] (show G b67 [b64,b65,b63,b62] from by decide +kernel)

private def b68 : Box := ((67,⟨[191, 9343, 131071, 262111, 9239071, 16777183, 24948607, 255852511],[1],46768052564124541559979468392200532895989089568643,166,255852512⟩),PP77ShapeBook.unpack 89 0x12fe2fa7c5e153f1f1797d45f23fc9bf26fca7f4e8dfa893f24fe3ca4ac23db8a6023fc172b2f9552b2ab2fe1f0f8cd440ff04fcaaaa584fc5f2f6f525624)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t68 : T := giveRows b68 [] (show G b68 [] from by decide +kernel)

private def b69 : Box := ((70,⟨[47, 6143, 131071, 194911, 262111, 524287, 7995391, 10707077],[],22300747920571076191886043956579338727049643,145,10707078⟩),PP77ShapeBook.unpack 44 0x1f0f87c36d0f87c3e3b04fc13f6b40ff6856a1e1e1f03fd1602c3e07f843e09f8965587ca69)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t69 : T := giveRows b69 [] (show G b69 [] from by decide +kernel)

private def b70 : Box := ((70,⟨[47, 6143, 9343, 131071, 194911, 262111, 524287, 7995391, 9388031],[],182687724568010302127800098054562285022797995247,158,9388032⟩),PP77ShapeBook.unpack 27 0xffb181fe1e1f03fc09f896220f0f81fe7b1181f0ac3f561fab)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t70 : T := giveRows b70 [] (show G b70 [] from by decide +kernel)

private def b71 : Box := ((71,⟨[47, 191, 6143, 9343, 131071, 194911, 262111, 524287, 7995391],[1],11150375001687777034314166217097513772383501,144,7995392⟩),PP77ShapeBook.unpack 55 0x197f24fc49e8bfa91fe49f80bc0b127e8ff01a97d669590c3fcb0f8ac56934f2fa27e8bfae6c441fe4f0df4f8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t71 : T := giveRows b71 [t68,t70,t69] (show G b71 [b68,b70,b69] from by decide +kernel)

private def b72 : Box := ((71,⟨[47, 61, 191, 6143, 9343, 194911, 262111, 524287, 4194271],[1],2722259213332748277323198966764120912071,132,4194272⟩),PP77ShapeBook.unpack 65 0x91f8787d6a6203afa788ff4f91fe571584323fdbe53f90bf93c6e137ed5d50117f1597d409e89f89e21fe4e)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t72 : T := giveRows b72 [t67,t66] (show G b72 [b67,b66] from by decide +kernel)

private def b73 : Box := ((71,⟨[47, 61, 191, 6143, 9343, 131071, 194911, 262111, 3145721],[],170141187311892085976664636754867714331,128,3145722⟩),PP77ShapeBook.unpack 34 0xbf813f03fd40b0f8e87ca607faa92d561f03fd5561f18c3ea607f81ff837182c561)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t73 : T := giveRows b73 [] (show G b73 [] from by decide +kernel)

private def b74 : Box := ((67,⟨[61, 191, 262111, 770047, 1572607, 24948607, 33554167, 306151423],[1],730750819980562994741431204520263135272940403313,160,306151424⟩),PP77ShapeBook.unpack 50 0x48fd517f46c29ec8ff84fe4357e27fc10ff14ac22fe0505c0faea97cbc7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t74 : T := giveRows b74 [] (show G b74 [] from by decide +kernel)

private def b75 : Box := ((68,⟨[61, 191, 9343, 262111, 770047, 1572607, 24948607, 33554167],[1],22300745311506848883303056683270155738766833,145,33554168⟩),PP77ShapeBook.unpack 53 0x97f88d860323fc8ff998796c3e87f92fe5552fe6cbe3c2a9787cbe25e2ec50ff0582d3ea5f0f91ff436f05e12b)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t75 : T := giveRows b75 [t74] (show G b75 [b74] from by decide +kernel)

private def b76 : Box := ((72,⟨[47, 61, 191, 6143, 9343, 131071, 194911, 524221],[1],324518664088405645671637647115563,109,524222⟩),PP77ShapeBook.unpack 60 0x86fc17ff1827e0f87d4361e1f01feaa3203fc330787ca66300d13f23fca5e4df9382cbcbd6760f87d66098787d5621e1f0f86da4e)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t76 : T := giveRows b76 [t57] (show G b76 [b57] from by decide +kernel)

private def b77 : Box := ((72,⟨[47, 61, 191, 6143, 9343, 131071, 194911, 262111, 524287],[1],85070620699219637800473315094027088871,127,524288⟩),PP77ShapeBook.unpack 31 0x29fc060df82fe2a55e82c0ff50fa8ad40ff6a0621a4c5f1398)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t77 : T := giveRows b77 [t73,t72,t71] (show G b77 [b73,b72,b71] from by decide +kernel)

private def b78 : Box := ((72,⟨[61, 191, 6143, 9343, 131071, 194911, 262111, 770047],[1],2658458515131613370821100740633420233,122,770048⟩),PP77ShapeBook.unpack 46 0x18ff26fd50ff24fd0ff8f89be4bf88ff23fc2f4ac0df0061791fedd93c23fc160b50)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t78 : T := giveRows b78 [t75] (show G b78 [b75] from by decide +kernel)

private def b79 : Box := ((70,⟨[47, 191, 8191, 131071, 194911, 499711, 524287, 896927, 1572607],[],178406033617958790166285092924656166508591087,148,1572608⟩),PP77ShapeBook.unpack 42 0x7c3c3e09f87c17f2827e05329827e0bf887c3eab3556582d3b07cab02c161e1e1e1e1e1ef3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t79 : T := giveRows b79 [] (show G b79 [] from by decide +kernel)

private def b80 : Box := ((70,⟨[47, 191, 6143, 8191, 131071, 194911, 499711, 896927, 1048573],[],1393796694705562607613003638569221899510477,141,1048574⟩),PP77ShapeBook.unpack 39 0x7c0ff07c0ff4d878787e4161e07fa643e1e1e1f0f8a0c3e1e1e1f53059ad43e1f03fd445)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t80 : T := giveRows b80 [] (show G b80 [] from by decide +kernel)

private def b81 : Box := ((69,⟨[47, 191, 6143, 9343, 131071, 194911, 499711, 1048447, 6291437],[],11150373581951505321836245584237710248647389,144,6291438⟩),PP77ShapeBook.unpack 36 0xf87c261e1f0f0f8787c3c3e27b0787c3e1f10f8c882c3fcb09878787c43c3c3fbd3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t81 : T := giveRows b81 [] (show G b81 [] from by decide +kernel)

private def b82 : Box := ((67,⟨[47, 191, 9343, 131071, 194911, 1572607, 2096893, 16777183, 63963007],[1],5846006623753819535393743839907201321840085722791,163,63963008⟩),PP77ShapeBook.unpack 66 0x19bf531fe44fc93f64fc6625fd50ff8f47c11fea47f91ff2b2562d8bcb60f0fe88bc4f8227f1f127e5f4f0bea5b0df28)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t82 : T := giveRows b82 [] (show G b82 [] from by decide +kernel)

private def b83 : Box := ((70,⟨[47, 191, 9343, 131071, 194911, 499711, 524287, 1048447, 1572607],[1],713624249455328171905349422102960952999594733,150,1572608⟩),PP77ShapeBook.unpack 74 0x97f23fd497f0192fe43fd93f45fc127f2b48c0d80787f7862f91fe47fab7c21fe2785f23fc2f05e3797cbe2f4f8e798787c1f8598ff0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t83 : T := giveRows b83 [t82] (show G b83 [b82] from by decide +kernel)

private def b84 : Box := ((70,⟨[191, 6143, 131071, 194911, 499711, 524287, 1048447, 1756483],[1],11150379639989612151354385211055479811640791,144,1756484⟩),PP77ShapeBook.unpack 57 0x24fd0ff03fc103fc3f563b12fa1fe9f23fcbc06be89fb7c265e1f8b52797a978bcb60f0f87d43e1e1e1f03fc0f88c454165e)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t84 : T := giveRows b84 [] (show G b84 [] from by decide +kernel)

private def b85 : Box := ((70,⟨[47, 191, 6143, 9343, 131071, 194911, 499711, 1048447, 1048573],[1],5575187677130504107328960398554839799820743,143,1048574⟩),PP77ShapeBook.unpack 54 0x85fc9ff227e0bdbc51f81f55aac16e386e8607c3e0f0f87878787c3ea53110f0f0fa878787d4c065f90f826)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t85 : T := giveRows b85 [t81] (show G b85 [b81] from by decide +kernel)

private def b86 : Box := ((70,⟨[191, 6143, 9343, 131071, 194911, 499711, 524287, 1048447, 1155071],[],22835970733477794175531366120357634372642032927,155,1155072⟩),PP77ShapeBook.unpack 28 0x1f03fc3e0b0587c3c3fa0b0f03fc0ff359ec170b0dc87c3e1f07c162239)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t86 : T := giveRows b86 [] (show G b86 [] from by decide +kernel)

private def b87 : Box := ((70,⟨[191, 6143, 8191, 9343, 131071, 194911, 499711, 1048573, 1155071],[],356812042751484994441769397495346184232163549,149,1155072⟩),PP77ShapeBook.unpack 36 0x7c3e1f0f0f92f43c0ff03fd497a07fa81fe07faaaa8c7661f518787ca60b0f0f0f0f8577b)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t87 : T := giveRows b87 [] (show G b87 [] from by decide +kernel)

private def b88 : Box := ((71,⟨[47, 191, 6143, 9343, 131071, 194911, 499711, 524287, 1048447],[1],2787596497029506392896993018585373926401517,142,1048448⟩),PP77ShapeBook.unpack 37 0x91f80c86930f0f0f87d43c3e330582db649f8781fe0fbd8787e643c3c3e1f0359cc7e38)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t88 : T := giveRows b88 [t85,t86,t83,t84] (show G b88 [b85,b86,b83,b84] from by decide +kernel)

private def b89 : Box := ((71,⟨[47, 191, 6143, 8191, 131071, 194911, 499711, 524287, 896927],[],696899011968737801619533250097553190887663,140,896928⟩),PP77ShapeBook.unpack 30 0xff03fc0ff03fc17f11181fe0f87cc6ad18103fd4541f3ce40643)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t89 : T := giveRows b89 [t80,t79] (show G b89 [b80,b79] from by decide +kernel)

private def b90 : Box := ((72,⟨[47, 191, 6143, 8191, 9343, 131071, 194911, 499711, 524287],[1],21778118404810817203176955835853217025901,135,524288⟩),PP77ShapeBook.unpack 70 0x91fa27e4bfa8887878787878787ccb2f00f82c3c0ff07d2a0321a2fe9323fc3c0ff01fe1f04fc0ff1281fe5303fc330542b1fe09194be8e)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t90 : T := giveRows b90 [t89,t88,t87] (show G b90 [b89,b88,b87] from by decide +kernel)

private def b91 : Box := ((69,⟨[61, 191, 6143, 131071, 194911, 524287, 770047, 1048447, 3587707],[],713624210044157189181669565931031632752326161,150,3587708⟩),PP77ShapeBook.unpack 57 0x1e1e1f03fc1f5b183e1f0f0f878787d86a03fc3c0ff5988787ca6130fe87c0ff2878787c165310787878787c1e1e1e1e1e1e07faac)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t91 : T := giveRows b91 [] (show G b91 [] from by decide +kernel)

private def b92 : Box := ((63,⟨[61, 191, 770047, 1048447, 1048573, 1572607, 33554167, 306151423, 798355423, 2147483647],[1],210624583428410480695658327389107369741631912448554504502498373459,218,2147483648⟩),PP77ShapeBook.unpack 53 0x237e1e1e1f0787c0ff12da8bf92fe062ffa5592b2d27e1f0cc97f544fd4309e13e097c9e)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t92 : T := giveRows b92 [] (show G b92 [] from by decide +kernel)

private def b93 : Box := ((64,⟨[61, 191, 770047, 1048447, 1048573, 1572607, 24948607, 306151423, 1073733343],[1],98079714735109495303730723300190815556004037065644627717,187,1073733344⟩),PP77ShapeBook.unpack 78 0x10ff24fd3e47f9be87f827889f87c1e1fc344fc89f927e530fe88bc13e09f2f15b97c8ff45fccbf917f4f027c05f8f1388ff2713ea5b)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t93 : T := giveRows b93 [] (show G b93 [] from by decide +kernel)

private def b94 : Box := ((64,⟨[61, 191, 770047, 1048447, 1048573, 1572607, 33554167, 306151423, 798355423],[1],98079714703601875994009991820490621757750648169920385197,187,798355424⟩),PP77ShapeBook.unpack 51 0x89fa1fe47f91fe10f2f97c165e047fa97dbf21789f0f0f0f83e1e09f808ff43fd50ff4ac278060b)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t94 : T := giveRows b94 [t92] (show G b94 [b92] from by decide +kernel)

private def b95 : Box := ((64,⟨[770047, 1048447, 1048573, 1572607, 33554167, 435421171, 798355423],[1],11972621435389742628465387627366389980394255230401219,174,798355424⟩),PP77ShapeBook.unpack 77 0xc7f87f750ff2f97c8ff287f787c4bcdeb32f97c8ff170bc49f91fe47f953cbe1f559781e07f964beb330c8ff43fc50ff178178bc247fa7cbc23fc5f0fac96c)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t95 : T := giveRows b95 [] (show G b95 [] from by decide +kernel)

private def b96 : Box := ((65,⟨[61, 191, 770047, 1048447, 1048573, 1572607, 24948607, 33554167, 306151423],[1],3064991088326689663680395191607078329346765300530328973,182,306151424⟩),PP77ShapeBook.unpack 40 0x24fe49fa1fe47fa92b0a97cbc525fc27c01fe1bdd82c0607fa95607f82f4486de5b)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t96 : T := giveRows b96 [t94,t93] (show G b96 [b94,b93] from by decide +kernel)

private def b97 : Box := ((65,⟨[61, 9343, 1048447, 1048573, 1572607, 24948607, 33554167, 588315907],[1],374144420547885183663948621573110877835580141500263,169,588315908⟩),PP77ShapeBook.unpack 33 0x57c3e07faa6e5669f0f88c1647fc7d3e47fb1fea0adf14f2797d4bc5e)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t97 : T := giveRows b97 [] (show G b97 [] from by decide +kernel)

private def b98 : Box := ((65,⟨[191, 770047, 1048447, 1048573, 1572607, 24948607, 33554167, 437700863],[],23945242901059119914641129696691866925322389057518811,175,437700864⟩),PP77ShapeBook.unpack 18 0x3e1f2588c3c3e1f0fb2c3dd621f03ff41)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t98 : T := giveRows b98 [] (show G b98 [] from by decide +kernel)

private def b99 : Box := ((65,⟨[191, 9343, 770047, 1048447, 1572607, 24948607, 33554167, 511703623],[1],748288840905338952126944530444250914518810525716163,170,511703624⟩),PP77ShapeBook.unpack 24 0x93f23fc8ff4f8f5a87cbe9f023fc25f958)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t99 : T := giveRows b99 [] (show G b99 [] from by decide +kernel)

private def b100 : Box := ((66,⟨[191, 9343, 770047, 1048447, 1048573, 1572607, 4194271, 24948607, 31981567],[1],6129982187692888486513571828013280274308841876893715223,183,31981568⟩),PP77ShapeBook.unpack 72 0x193f47fe48ff23fc8ff2fad3e20be5e137e1fe5c927f07f950ffa1907ff2c408ff9585e1646143fe97f227f2b5d525fc7573c40b687f9eb)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t100 : T := giveRows b100 [] (show G b100 [] from by decide +kernel)

private def b101 : Box := ((67,⟨[61, 191, 9343, 770047, 1048447, 1048573, 1572607, 4194271, 24948607],[1],11692013510447008355698389685183658972458708933509,164,24948608⟩),PP77ShapeBook.unpack 63 0x23fc069bf91fe1e1f81a87cbc02c3e07faa898c8609faa8cc3e07facc82d0ff49c4d3d3e5f23fc87faa93e097c4dbad8787c460b05ffe27c5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t101 : T := giveRows b101 [t100,t96,t95,t98,t99,t97] (show G b101 [b100,b96,b95,b98,b99,b97] from by decide +kernel)

private def b102 : Box := ((66,⟨[61, 191, 6143, 9343, 770047, 2096893, 4194271, 6291437, 24948607],[],182687711108854715931588860320357474805103155317,158,24948608⟩),PP77ShapeBook.unpack 54 0x7c0ff0f0fa36b3027e07fe82fe07f87c96a1f07d556d50f98607fe87c6a603ff4161e1f2ac0ff68781fe50fe98787c761)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t102 : T := giveRows b102 [] (show G b102 [] from by decide +kernel)

private def b103 : Box := ((66,⟨[191, 6143, 9343, 194911, 770047, 1048573, 2096893, 4194271, 15990781],[1],187072218311926294988576130042776949429053237071407,168,15990782⟩),PP77ShapeBook.unpack 83 0x41fe49fa92fe23124fd17f093f005f2b2f47c4911fea49f8927e27978bc09bf564fc3e19e2d17f19b27e543fc8ff23fc96290ff509e5e05811fe0b05a78)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t103 : T := giveRows b103 [] (show G b103 [] from by decide +kernel)

private def b104 : Box := ((68,⟨[61, 191, 6143, 9343, 194911, 770047, 1048573, 2096893, 4194271],[1],713624013550526643714471727966845016211043567,150,4194272⟩),PP77ShapeBook.unpack 47 0x8ff813f0f03fca6a0187dc607f81ff8bdd3183c3e1f19a89bf0787c1f59e8865f2f27c8e5d87c260b5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t104 : T := giveRows b104 [t102,t103] (show G b104 [b102,b103] from by decide +kernel)

private def b105 : Box := ((69,⟨[61, 191, 6143, 9343, 131071, 194911, 770047, 1048573, 2096893],[1],22300755740409019283279388445892586129937167,145,2096894⟩),PP77ShapeBook.unpack 41 0x46fc3e1f0f8787d56ab3b30f0f83c3e07f94c3e0f82cc73b3018787878787c3e4b0f03fc974b68d2b)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t105 : T := giveRows b105 [t104] (show G b105 [b104] from by decide +kernel)

private def b106 : Box := ((71,⟨[61, 191, 6143, 8191, 131071, 194911, 524287, 770047, 896927],[],1393799003127591957229862688672780657049213,141,896928⟩),PP77ShapeBook.unpack 45 0xf81fec303fc3e21f22c17f02c3e7b0f81feaba1f0f99607f8a887d4360b0980c3ea1e1e1e1f0fc87d16a)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t106 : T := giveRows b106 [t91] (show G b106 [b91] from by decide +kernel)

private def b107 : Box := ((71,⟨[61, 191, 6143, 9343, 131071, 194911, 524287, 770047, 1048447],[1],5575196910820109294201844315458560477322967,143,1048448⟩),PP77ShapeBook.unpack 58 0x127e4df947ea47f80cbd3e07faa88bc998787878787e06247f82c3ee6a10c9590ff24fc3c3c3c3c3f33194fabe04f8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t107 : T := giveRows b107 [t101,t105] (show G b107 [b101,b105] from by decide +kernel)

private def b108 : Box := ((69,⟨[47, 61, 191, 6143, 131071, 194911, 896927, 1048573, 2096893],[],43556171556923082806883180910530690696821,136,2096894⟩),PP77ShapeBook.unpack 38 0x1e1e09f827e1e07fac943ea1f50f827eaa287878787c26130f04fc40ff5572f4161b)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t108 : T := giveRows b108 [] (show G b108 [] from by decide +kernel)

private def b109 : Box := ((72,⟨[47, 61, 191, 6143, 8191, 9343, 131071, 194911, 524287, 786431],[],696900297403926351310131289119576955782227,140,786432⟩),PP77ShapeBook.unpack 43 0x3c3e07f8787878787ee721e1f03fca1f05878787d7623078787c1f0f0f03fd75fb0f0f0f83ea1efb)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t109 : T := giveRows b109 [] (show G b109 [] from by decide +kernel)

private def b110 : Box := ((72,⟨[47, 61, 191, 6143, 9343, 131071, 194911, 524287, 1048447],[1],340283456475442585747995489660439352967,129,1048448⟩),PP77ShapeBook.unpack 45 0x51fe89f878787c3ed303fc13f503ff403ffe630623d23fc5f23fd8ff0591feaa2178bc9e16c5e)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t110 : T := giveRows b110 [] (show G b110 [] from by decide +kernel)

private def b111 : Box := ((73,⟨[47, 61, 191, 6143, 8191, 9343, 131071, 194911, 524287],[1],2658467039335655707786689318400127751,122,524288⟩),PP77ShapeBook.unpack 68 0x113f24fc3e1e07f8787f43c3e5981fea1f0f03fc3ea307c3e1ea35518180190d3d3c930f0f0f81fe1e1f8d83c3f461e1e1e1e07f81fe1104fc4607ffcd40b1b75b)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t111 : T := giveRows b111 [t106,t107,t109,t108,t110] (show G b111 [b106,b107,b109,b108,b110] from by decide +kernel)

private def b112 : Box := ((73,⟨[47, 191, 6143, 8191, 9343, 131071, 194911, 374783],[],10384628971187787295654108094593073,114,374784⟩),PP77ShapeBook.unpack 51 0x1f04fc3e1e07f892c43c3c3c3c0ff5087c0ff04fe362a350f88df61f0f94c41fc583c3c3e0f0f0f0f87fe613a98787f5660b)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t112 : T := giveRows b112 [] (show G b112 [] from by decide +kernel)

private def b113 : Box := ((73,⟨[47, 61, 191, 6143, 9343, 131071, 194911, 262111],[1],162259641568872845980299559390233,108,262112⟩),PP77ShapeBook.unpack 47 0x29ff0ff25fcc7f825ff962a2f2978be27b00c86930fdec3c3e07f81f0ac1e1f59878787ecd4bc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t113 : T := giveRows b113 [t76,t77,t78] (show G b113 [b76,b77,b78] from by decide +kernel)

private def b114 : Box := ((73,⟨[47, 191, 6143, 8191, 9343, 131071, 194911, 499711],[1],41538543593128986992195030271307923,116,499712⟩),PP77ShapeBook.unpack 40 0x97f0191fe1e1e1f0f8787d40ff56182d561f0588787c3c3eb30f88e45f2fa7c9e17a4de)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t114 : T := giveRows b114 [t90] (show G b114 [b90] from by decide +kernel)

private def b115 : Box := ((73,⟨[47, 61, 191, 6143, 9343, 131071, 194911, 196583],[],40564858804773207637661433875483,106,196584⟩),PP77ShapeBook.unpack 25 0x7c3e07fa81fe3350587d3130f81fea7b90f81fe20f856)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t115 : T := giveRows b115 [] (show G b115 [] from by decide +kernel)

private def b116 : Box := ((72,⟨[47, 61, 191, 6143, 9343, 131071, 292367, 524221],[],162259609537233050654024458982537,108,524222⟩),PP77ShapeBook.unpack 36 0xf827e07fa8781fea0f0f0f0f0f0f0fb984d3607f87d43e07fe8787d7550b3d87ddb5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t116 : T := giveRows b116 [] (show G b116 [] from by decide +kernel)

private def b117 : Box := ((69,⟨[191, 6091, 6143, 9343, 499711, 524221, 524287, 770047, 4194271],[1],22835963660484717794814337029173577056414750211,155,4194272⟩),PP77ShapeBook.unpack 67 0x31fe27ff527f25fe46aacbfa8be9c043e07f81fe332827ea1fd618781ffbb2888787cc61087f9bc22fe0b014d93f59593cd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t117 : T := giveRows b117 [] (show G b117 [] from by decide +kernel)

private def b118 : Box := ((66,⟨[191, 6091, 6143, 524221, 1048573, 1756483, 67108351, 127926013],[1],45671926210838841912551693021741991800116204401,156,127926014⟩),PP77ShapeBook.unpack 58 0x47fc44fd13f11ff2b05d51ff2781bc26fd527f11fe2e050c49f93d54bc148ff2fa462f17)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t118 : T := giveRows b118 [] (show G b118 [] from by decide +kernel)

private def b119 : Box := ((69,⟨[191, 6091, 6143, 131071, 499711, 524221, 1048573, 1756483],[1],348449157428464204660585360729690599147387,139,1756484⟩),PP77ShapeBook.unpack 58 0x49f9517f66fc068dfa7880ff55503fd461f55984c4be9f9ea5e0fa81fe4b55290ff25fda617c3e231017cbc4f1e5e)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t119 : T := giveRows b119 [t118] (show G b119 [b118] from by decide +kernel)

private def b120 : Box := ((70,⟨[47, 191, 6091, 9343, 131071, 499711, 524221, 524287, 1572607],[1],11150382929315284829099591965298505082334739,144,1572608⟩),PP77ShapeBook.unpack 42 0x97fe9a1fe1e1e1f0f87c3f20dc82d17f1bcbea247f94bec9f86d0ff15a91fe5700)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t120 : T := giveRows b120 [] (show G b120 [] from by decide +kernel)

private def b121 : Box := ((70,⟨[47, 191, 6091, 6143, 9343, 131071, 499711, 524221, 1048573],[1],87112338951839915339209604755060234336569,137,1048574⟩),PP77ShapeBook.unpack 37 0x9ff0f87d7b0580c1e1f0f0f0fcca8781fe07fa8c0f0f878781feaaa2b183fd67dc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t121 : T := giveRows b121 [t119] (show G b121 [b119] from by decide +kernel)

private def b122 : Box := ((70,⟨[47, 191, 6091, 6143, 9343, 131071, 499711, 524221, 524287, 786431],[],11417984861432079439591441702861814918251783247,154,786432⟩),PP77ShapeBook.unpack 28 0x7c0ff503fc3fa1bd0f878787c3c3f161e1f1b90f0f87d45621e1f0b)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t122 : T := giveRows b122 [] (show G b122 [] from by decide +kernel)

private def b123 : Box := ((70,⟨[47, 191, 6091, 6143, 131071, 499711, 524221, 524287, 896927],[],1393797198492550023139488868378201131432593,141,896928⟩),PP77ShapeBook.unpack 20 0x1f03fe261f03fc0ff0fc1880ff55919cccc3e231)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t123 : T := giveRows b123 [] (show G b123 [] from by decide +kernel)

private def b124 : Box := ((70,⟨[191, 6091, 6143, 9343, 131071, 499711, 524221, 524287, 770047],[1],713624034532673841552944473247153061488239011,150,770048⟩),PP77ShapeBook.unpack 22 0x327e030f83c3e1e1fddacc3e2b50f0fb0c43c3c3e335)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t124 : T := giveRows b124 [t117] (show G b124 [b117] from by decide +kernel)

private def b125 : Box := ((72,⟨[47, 191, 6091, 6143, 9343, 131071, 262111, 499711, 524287],[1],21778147050968213343621981461128647818001,135,524288⟩),PP77ShapeBook.unpack 59 0x89fb1ff330ff8c3e0b0591fe87fa927e1e1e1e07fe88c400f87c1e1e1f030587c3c3e0f0f87c3fdb681649f97e3cbf29e2f13c)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t125 : T := giveRows b125 [] (show G b125 [] from by decide +kernel)

private def b126 : Box := ((71,⟨[61, 191, 6091, 6143, 9343, 131071, 524221, 524287, 770047],[1],87112483228292161538828668706665125944361,137,770048⟩),PP77ShapeBook.unpack 60 0x127e1f0f8cc3ea310f87c3e207f88d47b10fb8c3e1e1f0f0f0f81fe55a81e1f61a91fe49f87878787f43e23543fc3c3e0f0f51ace8605e)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t126 : T := giveRows b126 [] (show G b126 [] from by decide +kernel)

private def b127 : Box := ((73,⟨[61, 191, 6091, 6143, 9343, 131071, 262111, 288767],[],10384634377186803056854046788602751,114,288768⟩),PP77ShapeBook.unpack 59 0x1fe1f0f87827e043c0ff14c543c13f04fc0ff04fda331187827ea2b2c3fa1fc5804fc13f907c5310fa8c07fb8d41f398139)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t127 : T := giveRows b127 [] (show G b127 [] from by decide +kernel)

private def b128 : Box := ((73,⟨[47, 61, 191, 6091, 6143, 9343, 131071, 524221],[1],10141260282705844143152233114503,104,524222⟩),PP77ShapeBook.unpack 60 0x47fa27e030f87c3e1e1f05fc5607feeaa9563b90f0f8787c1e1f5955987c3e1f7d8787d6720f0fb5927e5f2fa7c4be958bc4f0bc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t128 : T := giveRows b128 [t126] (show G b128 [b126] from by decide +kernel)

private def b129 : Box := ((73,⟨[47, 191, 6091, 6143, 9343, 131071, 262111, 499711],[1],41538598231442346164642612655146223,116,499712⟩),PP77ShapeBook.unpack 68 0x187f927f15f80c86936d92fedc8ff24fc8ff27fc21fe15822fe0de0be9595207c3c3e07f81fe0faea82c466b64f0be1319905ffe5e)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t129 : T := giveRows b129 [t124,t122,t123,t121,t120,t125] (show G b129 [b124,b122,b123,b121,b120,b125] from by decide +kernel)

private def b130 : Box := ((73,⟨[47, 191, 6091, 6143, 9343, 131071, 262111, 374783],[],10384642630757015436671230837246373,114,374784⟩),PP77ShapeBook.unpack 23 0xf8781fe1b0f82c3f330fbcc1f03fd41f05d8d6607facc16)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t130 : T := giveRows b130 [] (show G b130 [] from by decide +kernel)

private def b131 : Box := ((74,⟨[47, 61, 191, 6091, 6143, 9343, 131071, 196583],[],1267658341396194200024605044023,101,196584⟩),PP77ShapeBook.unpack 46 0x1e1e07f8787878787c461f0f81ff1b0583ea61e1e1f04fca5aa81fe1e1f6ac3e1e1e1e07f8cca6a1e1e1f5982ce6cb)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t131 : T := giveRows b131 [] (show G b131 [] from by decide +kernel)

private def b132 : Box := ((74,⟨[61, 191, 6091, 6143, 8191, 9343, 131071, 144383],[],162259969285764600814383046869919,108,144384⟩),PP77ShapeBook.unpack 45 0x27e1e1f03fc13f154a7b03fc0610f84c3e1e1f03fc13f05427b0f0f87d21f0f82c3e0fcecd6643)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t132 : T := giveRows b132 [t50,t51] (show G b132 [b50,b51] from by decide +kernel)

private def b133 : Box := ((74,⟨[191, 6091, 6143, 8191, 9343, 131071, 183487],[1],10141263049224980045546675703393,104,183488⟩),PP77ShapeBook.unpack 46 0x8ff97c0b0face4061f90590e8ff0f0f0f87878787c5160f0f87c1f0f0f87e6c0b92f91fe1f594f91978)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t133 : T := giveRows b133 [t56,t55] (show G b133 [b56,b55] from by decide +kernel)

private def b134 : Box := ((74,⟨[47, 61, 191, 6143, 8191, 9343, 131071, 194911],[1],5070633144319152883414407220473,103,194912⟩),PP77ShapeBook.unpack 50 0x24fe030f0f0f0f81fe2552181fe0f0f87c13f104fd4687c3e0f0f88c0ff5514c3ea07fa8cc22936dd6d3c)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t134 : T := giveRows b134 [t115,t113,t112,t114,t111] (show G b134 [b115,b113,b112,b114,b111] from by decide +kernel)

private def b135 : Box := ((74,⟨[47, 61, 191, 6091, 6143, 9343, 131071, 262111],[1],5070639814048486257143027413773,103,262112⟩),PP77ShapeBook.unpack 33 0x26fc0607f81fe1f07e4c3e818ec861f90f878787c3c3c3c3ea532cd26dbadb7e56)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t135 : T := giveRows b135 [t127,t116,t130,t129,t128] (show G b135 [b127,b116,b130,b129,b128] from by decide +kernel)

private def b136 : Box := ((75,⟨[61, 191, 6091, 6143, 8191, 9343, 144383],[],1237954767154935880663022689,91,144384⟩),PP77ShapeBook.unpack 48 0x1f03fc13f03c0ff0f87c3d462ab0f81fea07fb44761f0fc0d426aa1f0fd2c4161e1e1f1987878787d43e0b4587ed6b3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t136 : T := giveRows b136 [] (show G b136 [] from by decide +kernel)

private def b137 : Box := ((75,⟨[47, 61, 191, 6091, 6143, 8191, 9343, 131071],[1],158458098732487957133651535213,98,131072⟩),PP77ShapeBook.unpack 48 0x4afc064349b6c3e07f878787e26a0b0f0fb0d43c3c3c3e1e1f0f0faed44e75b078787c3c3c3e1f04c1317a7d3c)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t137 : T := giveRows b137 [t132,t133,t134,t131,t135] (show G b137 [b132,b133,b134,b131,b135] from by decide +kernel)

private def b138 : Box := ((75,⟨[191, 6091, 6143, 8191, 9343, 183487],[1],77372287151429225729159583,87,183488⟩),PP77ShapeBook.unpack 39 0x127e09f88c93f95b1fedf024fd553d44f23fc6265edfeb6f08ff0dd79797d643cbc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t138 : T := giveRows b138 [] (show G b138 [] from by decide +kernel)

private def b139 : Box := ((74,⟨[73, 191, 6091, 8191, 11467, 36857, 131071],[],9903558793229124447598117319,94,131072⟩),PP77ShapeBook.unpack 36 0x7f8787878781ffa504fc407f8787878787c0ff102c3e61dad207fe87e5861e1f8b)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t139 : T := giveRows b139 [] (show G b139 [] from by decide +kernel)

private def b140 : Box := ((75,⟨[73, 6091, 6143, 8191, 11467, 36671],[],2417879147728881208636991,82,36672⟩),PP77ShapeBook.unpack 39 0x4fc3c0ff03fd443c3c3e1f03fda287c3c3c3c3fa1f0fa8cc36321f3187c0ff31ecfccf6ab)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t140 : T := giveRows b140 [] (show G b140 [] from by decide +kernel)

private def b141 : Box := ((69,⟨[191, 6091, 13723, 524287, 786271, 1048447, 4194271, 7995391],[1],178405989800263661571433927943051170956398907,148,7995392⟩),PP77ShapeBook.unpack 67 0x9bf127e47fb3c25fc1f0787f43c3df639c1e1f07c3e2305a97ab27e49fa1ff2e04fd557621f03fca611185ca8127e1e1e1e1efb14)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t141 : T := giveRows b141 [] (show G b141 [] from by decide +kernel)

private def b142 : Box := ((71,⟨[61, 191, 6091, 13723, 131071, 524287, 786271, 1048447],[1],42535318052651974116861745941564902097,126,1048448⟩),PP77ShapeBook.unpack 66 0x9bf45fcc7f82cbc0587c3e0bf81fe6887f160f986058a791ffa87fa1ffaba087878781fe07f94c330fa8ec4dfe87d4260305a7a7c4f05e)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t142 : T := giveRows b142 [t141] (show G b142 [b141] from by decide +kernel)

private def b143 : Box := ((72,⟨[61, 191, 6091, 8191, 24571, 131071, 524287, 658703],[],166153703694016097726368618896389867,118,658704⟩),PP77ShapeBook.unpack 44 0x3e07f87c1f03fd4543c3e1f4ec40ff07d20fe187c3e0f827e07f85303fd4662ab618781ffba2c3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t143 : T := giveRows b143 [] (show G b143 [] from by decide +kernel)

private def b144 : Box := ((72,⟨[61, 191, 6091, 13723, 24571, 131071, 524287, 1048447],[1],1329230379693148616730630990498430197,121,1048448⟩),PP77ShapeBook.unpack 59 0x5f25fc9ff48fc23fc8ff54e25fc3f6647fb7845354078787c168307878787d8644fd56bc3ea6213f005e)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t144 : T := giveRows b144 [] (show G b144 [] from by decide +kernel)

private def b145 : Box := ((73,⟨[61, 191, 6091, 8191, 13723, 24571, 131071, 524287],[1],10384622246109321996858781076365941,114,524288⟩),PP77ShapeBook.unpack 62 0x24fc0647f8787c3c0ff0cd43c3eb9321b1ff4bfa8937e24fc8ff4703c0ff0f0f82d560b31978b27e009e03e1f03fc598787f747293)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t145 : T := giveRows b145 [t143,t142,t144] (show G b145 [b143,b142,b144] from by decide +kernel)

private def b146 : Box := ((66,⟨[191, 13723, 786271, 1048447, 1048573, 24948607, 127926013],[1],5575186311628351736579483781497516876994873,143,127926014⟩),PP77ShapeBook.unpack 66 0x10ff43fdbc07f83e4624fca5f6fa56237e89fb0ff6e47f854332d82c9f8f292fe47f98c6f97d59f4f153e332d8be2f16f89797c7d1e)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t146 : T := giveRows b146 [] (show G b146 [] from by decide +kernel)

private def b147 : Box := ((73,⟨[61, 191, 13723, 24571, 194911, 262111],[1],154743021490456713631204353,88,262112⟩),PP77ShapeBook.unpack 79 0x8bf83e47fa97c93f23fcbc47f88ff24fd42f007faae3ca5f0797843ea5b10b0f927e5e07fa986a291fe4bf91fe07f88362d1fe503fdbe3302927e0bc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t147 : T := giveRows b147 [] (show G b147 [] from by decide +kernel)

private def b148 : Box := ((74,⟨[61, 191, 8191, 13723, 24571, 194911],[1],4835737870704895793588193,83,194912⟩),PP77ShapeBook.unpack 62 0x8bf87c3c3c3e07f816a501f8d3ec7fe97c5f23fd4bc97f2187ea7247f8cf165e9f2143c3c3c3c3c3ea1f0f878787e96a20b27c3c3c3c3fb65e)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t148 : T := giveRows b148 [t147,t146] (show G b148 [b147,b146] from by decide +kernel)

private def b149 : Box := ((71,⟨[61, 6143, 13723, 131071, 146683, 194911, 262111],[],1298077226057027256164872214975509,111,262112⟩),PP77ShapeBook.unpack 35 0x7f8781fe26350f0f81fe1e1e1e1e1fc31761e07f81fe1e1fa300ff04fc2decc6bb)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t149 : T := giveRows b149 [] (show G b149 [] from by decide +kernel)

private def b150 : Box := ((75,⟨[61, 191, 6091, 8191, 13723, 24571],[1],151117583771380375036533,78,24572⟩),PP77ShapeBook.unpack 61 0x65fc9ff2f8f81ef3e5a27e5f378161f0f0f0f7597d93f0fc6c3e06ade14061e1e1e1ee32f10cc9f87f44165f2f91feb30f82cbc27bd6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t150 : T := giveRows b150 [t145,t148] (show G b150 [b145,b148] from by decide +kernel)

private def b151 : Box := ((75,⟨[191, 6091, 6143, 8191, 13723, 31231],[1],19343218594082409669309819,85,31232⟩),PP77ShapeBook.unpack 38 0x8ff0f81fea50f75927e49f8787c16289f893f23fd73958907f98d5664ac87f9eb57)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t151 : T := giveRows b151 [] (show G b151 [] from by decide +kernel)

private def b152 : Box := ((74,⟨[61, 73, 191, 6091, 6143, 16381, 18047, 131071],[],316913209741355300397753298171,99,131072⟩),PP77ShapeBook.unpack 24 0x7c3c3eab0d87c13f05fec61f3d87d40ff0cd549b013)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t152 : T := giveRows b152 [] (show G b152 [] from by decide +kernel)

private def b153 : Box := ((68,⟨[61, 73, 191, 16381, 144383, 194911, 786271, 1048573, 4194271],[],348449161158387285250544144586172182184019,139,4194272⟩),PP77ShapeBook.unpack 47 0x37e09f81ffa0f0fe94c17f0fe887c9622330f87c3eba2a1f1187c3e4b1982c0ff1182d737182c0ff03ff54177b55)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t153 : T := giveRows b153 [] (show G b153 [] from by decide +kernel)

private def b154 : Box := ((70,⟨[61, 73, 191, 16381, 131071, 144383, 194911, 524287, 786271],[],5444524633497505547989208864598787009361,133,786272⟩),PP77ShapeBook.unpack 33 0x3e1f04fc3e21f91db0c0ff5087c161b03fc4473b0f80c3c3e1f03fd76a0f836b3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t154 : T := giveRows b154 [t153] (show G b154 [b153] from by decide +kernel)

private def b155 : Box := ((72,⟨[61, 73, 191, 16381, 24571, 131071, 144383, 194911],[],324519988454926563441015716491403,109,194912⟩),PP77ShapeBook.unpack 62 0x4fc0ff0f0f0f0f0fbd83c0ffdd504fc01878787827ea07fbcc3c3e3187d21e1e1fb58787c3e21f9b502c3c3e1e09f807878787878787c2b)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t155 : T := giveRows b155 [t154] (show G b155 [b154] from by decide +kernel)

private def b156 : Box := ((68,⟨[191, 16381, 131071, 149503, 499711, 770047, 786271, 24948607],[1],356811939877882580731716556306918888658291817,149,24948608⟩),PP77ShapeBook.unpack 65 0x97f25fc97f4fdecbc2f97d49e50f2f237e9f556e49f891fe2fab85f459795403e944fc97f0f94fa76b17c661f0f8ed64256)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t156 : T := giveRows b156 [] (show G b156 [] from by decide +kernel)

private def b157 : Box := ((67,⟨[191, 131071, 149503, 194911, 524287, 770047, 786271, 7995391, 33548287],[1],47890486888306541442140382233202596005695507534978429,176,33548288⟩),PP77ShapeBook.unpack 70 0x25fc97f0f0f0f03ff368b05b0f43c0ffedaac1fe8bf92fe89f88ff24fc97f22fe13e005b0be5e17966229f2da8ff105c84fb789e0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t157 : T := giveRows b157 [] (show G b157 [] from by decide +kernel)

private def b158 : Box := ((67,⟨[191, 16381, 131071, 149503, 524287, 770047, 786271, 7995391, 24948607],[1],2993155399765634570943436459967984344891606507950999,172,24948608⟩),PP77ShapeBook.unpack 56 0x28fc13f25fd17f2848fc63b5a1fe0ba189f6f84ac0bfa9e5e0787c6310781fe1f399a60b0f0f0fe82f571e)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t158 : T := giveRows b158 [] (show G b158 [] from by decide +kernel)

private def b159 : Box := ((68,⟨[61, 191, 16381, 131071, 149503, 194911, 770047, 786271, 16777183],[1],5708991462120562026849188395020495771694147653,153,16777184⟩),PP77ShapeBook.unpack 60 0x137e8ffa7d169e84fe13f44fc5be9f2f9727e7a3c5bd3d53c056df109f82c3e1e1f0f92ccb67e56ce1bcbcdcbf234ac)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t159 : T := giveRows b159 [] (show G b159 [] from by decide +kernel)

private def b160 : Box := ((65,⟨[191, 16381, 24571, 149503, 770047, 1048573, 4194271, 15990781, 24948607],[1],11972621804899084822273827786929592013647041454668811,174,24948608⟩),PP77ShapeBook.unpack 84 0x8bfa27e2b24fd63e9e4ac89fe897e566f11ff1591fedf1bf39783eab32fea1f05ace0ff6f43fd0ff2f63fcbea12f037d13f25fc5f63fd3d45e00ab552f8e14f0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t160 : T := giveRows b160 [] (show G b160 [] from by decide +kernel)

private def b161 : Box := ((68,⟨[61, 191, 16381, 24571, 149503, 194911, 770047, 1048573, 4194271],[1],356812016098242031955919199007918115501113643,149,4194272⟩),PP77ShapeBook.unpack 71 0x4df82fe1f89a2c0f03fdd60b0781fe2204fc03c0ff8187c161e1f0f8eca1e09f80ff50fbac03fc058a27e21fe036fb37e02865f4f63fc4ac)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t161 : T := giveRows b161 [t160] (show G b161 [b160] from by decide +kernel)

private def b162 : Box := ((68,⟨[47, 61, 191, 16381, 149503, 194911, 786271, 1048573, 4194271],[1],696898487615881122237810059410798131679743,140,4194272⟩),PP77ShapeBook.unpack 58 0x93f0f0f05fd4a50f8787c0ff07c43e1607fa8c81fecb160d0ff51a1fe87fa7c45fc3c3c3ff319833d8ff0f0f85647a3cb6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t162 : T := giveRows b162 [] (show G b162 [] from by decide +kernel)

private def b163 : Box := ((69,⟨[47, 61, 191, 16381, 131071, 149503, 194911, 786271, 1048573],[1],21778082930335487280824725511783268634143,135,1048574⟩),PP77ShapeBook.unpack 50 0x127e47f87c17f05fc41fc187c1b1182c4621fb1a888ffc4fc10ff0f87b8f46c7f83c3c3c3c3c3c3ed305800c)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t163 : T := giveRows b163 [t162] (show G b163 [b162] from by decide +kernel)

private def b164 : Box := ((70,⟨[61, 191, 16381, 24571, 131071, 149503, 194911, 524287, 770047],[1],5575194397703679198073136621369386618520217,143,770048⟩),PP77ShapeBook.unpack 36 0x49f927e8bf80c87a395813f9d81fe252a4d0ff2f5cbc1f298787c1325fdb60bc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t164 : T := giveRows b164 [t158,t157,t159,t161] (show G b164 [b158,b157,b159,b161] from by decide +kernel)

private def b165 : Box := ((71,⟨[47, 191, 16381, 24571, 131071, 149503, 194911, 499711],[1],5316926111980983924329204055805856541,123,499712⟩),PP77ShapeBook.unpack 46 0x127ec9f878787bed0ff11fe2311979797c9e2565f24fc069f7997e3e05b0f0f0fa94c8ff10f0f0facd4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t165 : T := giveRows b165 [t156] (show G b165 [b156] from by decide +kernel)

private def b166 : Box := ((71,⟨[47, 61, 191, 16381, 24571, 131071, 149503, 194911, 524287],[1],340283303086789406762752690685583050217,129,524288⟩),PP77ShapeBook.unpack 38 0x49f80d13f0f03fc43e07f843c3e4b0f81fe07f87d860d290c3c3c3fb530787c6f72b)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t166 : T := giveRows b166 [t164,t163] (show G b166 [b164,b163] from by decide +kernel)

private def b167 : Box := ((72,⟨[191, 6091, 16381, 24571, 131071, 149503, 183487],[1],1298079847070307834665973490826031,111,183488⟩),PP77ShapeBook.unpack 39 0x4bf83e5e4bfa7d8ffd1a2de5f4acbc243fcbf5f0f0f0fa6c13fd658563ab25e)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t167 : T := giveRows b167 [] (show G b167 [] from by decide +kernel)

private def b168 : Box := ((72,⟨[47, 61, 191, 16381, 24571, 131071, 149503, 194911],[1],649040130857315567165984834042391,110,194912⟩),PP77ShapeBook.unpack 37 0x19ffa980ff03fd561f0f87c0ff2987e2c5571b15081fe0f0fa8787c1e1fdf9806432f5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t168 : T := giveRows b168 [t165,t166] (show G b168 [b165,b166] from by decide +kernel)

private def b169 : Box := ((66,⟨[73, 191, 16381, 24571, 366973, 1048573, 24948607, 33554167],[1],1393796579103628604202076726026786426163803,141,33554168⟩),PP77ShapeBook.unpack 71 0x45fc0ff0513f23fc5e2b784ff827e2aa47e5e327ede5d3ab799ff4f95f2f3bca89fca5635bcbcb96db88dbcbcb8a7a7a97958ff14e)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t169 : T := giveRows b169 [] (show G b169 [] from by decide +kernel)

private def b170 : Box := ((67,⟨[73, 191, 16381, 24571, 366973, 1048573, 4194271, 24948607],[1],174224577580291456777193978671832190930339,138,24948608⟩),PP77ShapeBook.unpack 65 0x27fd13f43fcbe22789bf43fc9f2e6f93c207f92c0ffd09f45fc67a9d3a711fea9eaa4e0191fe20b21fe23fc461f0f9c61f1199782e)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t170 : T := giveRows b170 [t169] (show G b170 [b169] from by decide +kernel)

private def b171 : Box := ((71,⟨[73, 191, 16381, 24571, 131071, 194911, 366973],[1],40564947893008304221924267409439,106,366974⟩),PP77ShapeBook.unpack 82 0x127e2f97c3e0d97c8ff4f93cdfaf11793e3cbea9e24fd1bf24fc006c7fa27eab05c8ff17c425fe3ea46fc87f8cc05e1727cad3c1e07f92d543c3c3e5993c)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t171 : T := giveRows b171 [t170] (show G b171 [b170] from by decide +kernel)

private def b172 : Box := ((64,⟨[16381, 223087, 499711, 770047, 786271, 16777183, 24948607, 33554167],[1],11972621627200227281868147285089584319421812492156193,174,33554168⟩),PP77ShapeBook.unpack 49 0x45fd0ff43fc97f21fe1f0f0fb8e26aaa0b97a27e49f93e95927e4ac9066de1f4f17817c3e5319)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t172 : T := giveRows b172 [] (show G b172 [] from by decide +kernel)

private def b173 : Box := ((65,⟨[16381, 223087, 499711, 770047, 786271, 4194271, 16777183, 24948607],[1],1496577748001871853404925712552481958887718622348409,171,24948608⟩),PP77ShapeBook.unpack 46 0x109f92fe9f24fcbe511fe4bfa791feaa5e03fca6330588bcb635d3c5f12d82f0580d50ff0f0f0fe2c4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t173 : T := giveRows b173 [t172] (show G b173 [b172] from by decide +kernel)

private def b174 : Box := ((67,⟨[16381, 194911, 223087, 499711, 524287, 770047, 786271, 4194271],[1],365375463181509069788117722784836806292419902073,159,4194272⟩),PP77ShapeBook.unpack 57 0x11fe49f80c8ff65fd0bf94e517fd0f92c4160b6f2f97cbfa52f52f002dbc9ff1d0c9f2fa7d48ff0f0f03ff162a4f2f13c5b)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t174 : T := giveRows b174 [t173] (show G b174 [b173] from by decide +kernel)

private def b175 : Box := ((71,⟨[47, 16381, 24571, 131071, 194911, 223087, 499711],[1],41538576894673032729659950272148179,116,499712⟩),PP77ShapeBook.unpack 59 0x11fec9f927e09f87c3e1f35a43c3e2b0580c3c3c3c3c3c3ea13078787c3ea8b0591fe87f8049f87c3e2b359b7cbe9e4ac278b65e)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t175 : T := giveRows b175 [t174] (show G b175 [b174] from by decide +kernel)

private def b176 : Box := ((71,⟨[47, 61, 24571, 131071, 194911, 223087, 393143],[],40564994494386232807735482126329,106,393144⟩),PP77ShapeBook.unpack 33 0xfe87c43c3c3e0bf88aa83c3c3e07fe827e03fd54b307f643c3ea35)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t176 : T := giveRows b176 [] (show G b176 [] from by decide +kernel)

private def b177 : Box := ((71,⟨[47, 16381, 24571, 131071, 194911, 223087, 374783],[],10384637296568245262775314226854129,114,374784⟩),PP77ShapeBook.unpack 28 0x787c43c0ff03fc0ff07d7f6a1f0f81fed10fc5883c3c3fa61f0b)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t177 : T := giveRows b177 [] (show G b177 [] from by decide +kernel)

private def b178 : Box := ((73,⟨[61, 73, 191, 6091, 16381, 24571, 131071, 144383],[],10141301669371957959885418109543,104,144384⟩),PP77ShapeBook.unpack 52 0x2fe07f83c13f71b4c3ea3c587c3c3e19b0c3c3fa730187c3eafb0f03fc3e1f0787878787c3e3a207f82c0b0fd9878787cc62b35)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t178 : T := giveRows b178 [t155] (show G b178 [b155] from by decide +kernel)

private def b179 : Box := ((73,⟨[73, 191, 6091, 16381, 24571, 131071, 183487],[1],633832289894734366070353536921,100,183488⟩),PP77ShapeBook.unpack 52 0x97f44fd8ff2f4f2f841e1e07f80b018787c3b23fc8ff0f0f0f8461f4e56724fd8647faa1fe5f1dacd23512fc8d29e2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t179 : T := giveRows b179 [t171] (show G b179 [b171] from by decide +kernel)

private def b180 : Box := ((73,⟨[47, 61, 73, 191, 16381, 24571, 131071, 194911],[1],316916246179568546471421261681,99,194912⟩),PP77ShapeBook.unpack 52 0x32fe25fc3ea1f0f03fd43c3e061e1e1e07f80ff19e88ad660321a4c8ff2f97c3c3c3c3c3c3e0f03fc0b92f1bc03e135)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t180 : T := giveRows b180 [t177,t176,t175] (show G b180 [b177,b176,b175] from by decide +kernel)

private def b181 : Box := ((74,⟨[47, 61, 73, 191, 16381, 24571, 73091],[],302234605916704733391697,79,73092⟩),PP77ShapeBook.unpack 39 0xbf82fea1307c3c3c13f0b21e1f10f83ea1f7982c0ff0ccf609f97443f1b5587f660b)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t181 : T := giveRows b181 [] (show G b181 [] from by decide +kernel)

private def b182 : Box := ((74,⟨[47, 61, 73, 191, 6091, 16381, 24571, 131071],[1],9903683504162166407013595461,94,131072⟩),PP77ShapeBook.unpack 45 0x51f80d23f21a4c3c3c3c3c3e1e1f6988781fe0bf95421f518cc7726b07c0cbdbcbe3b6eb624fc0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t182 : T := giveRows b182 [t178,t167,t168,t179,t180] (show G b182 [b178,b167,b168,b179,b180] from by decide +kernel)

private def b183 : Box := ((74,⟨[47, 73, 191, 6091, 6143, 16381, 31231, 131071],[1],1267682490195409346930950686123,101,131072⟩),PP77ShapeBook.unpack 28 0x18ff0f0f0f0f0f0f0f0f0f0f878781fe22a1e1f258ce3edf11e)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t183 : T := giveRows b183 [] (show G b183 [] from by decide +kernel)

private def b184 : Box := ((75,⟨[61, 73, 191, 6091, 6143, 16381, 18047],[],2417874356198970789860101,82,18048⟩),PP77ShapeBook.unpack 57 0x17f0187c43c0ff0fd5ed4c0ff0f0f0fe87c0c3c3c3c3e2310f83c3c3e1f03fd4aa21f078787c3c3e07f80ff50b0d161f0787c672e3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t184 : T := giveRows b184 [t152] (show G b184 [b152] from by decide +kernel)

private def b185 : Box := ((75,⟨[47, 73, 191, 6091, 6143, 16381, 31231],[1],9671723647453741460208213,84,31232⟩),PP77ShapeBook.unpack 50 0x137e1f5304fc543c13f07c07f8417aa330f87c1e07f8787d2c3c3eab15598c3c3ebb0f0f0fa2c3e1e1e1e1e1f555806)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t185 : T := giveRows b185 [t183] (show G b185 [b183] from by decide +kernel)

private def b186 : Box := ((73,⟨[61, 191, 6091, 8191, 18047, 24571, 131071, 149503],[],1298094236491028545347593484339227,111,149504⟩),PP77ShapeBook.unpack 56 0x1f0f81fe07f821f50f85878787878781fe0781fe09fa803fc963310f0ff4d5661e1e1e1e1e1e1e1e1e07f87d43f20fa87e4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t186 : T := giveRows b186 [] (show G b186 [] from by decide +kernel)

private def b187 : Box := ((71,⟨[47, 73, 8191, 24571, 31231, 131071, 146683, 194911],[],20769317995499597552789015155410031,115,194912⟩),PP77ShapeBook.unpack 39 0x1f04fc0f0f03fc99c87c3e1f0fa8781fe07f943c3e360b0f0f0f8187e2c3c3c3c0ff26613)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t187 : T := giveRows b187 [] (show G b187 [] from by decide +kernel)

private def b188 : Box := ((73,⟨[47, 73, 6091, 8191, 24571, 31231, 36671, 131071],[],162262235526572217982191094691807,108,131072⟩),PP77ShapeBook.unpack 53 0x3e07f827fa09f81feaab01fe1b07878781fe07faa80ff0fa8cc162987f5862b3901878787c3c3ea1e1f09a87c16b30f87d4721eeb)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t188 : T := giveRows b188 [t187] (show G b188 [b187] from by decide +kernel)

private def b189 : Box := ((75,⟨[47, 61, 191, 6091, 8191, 24571, 28031],[],4835942543241066694709749,83,28032⟩),PP77ShapeBook.unpack 52 0xf0f0f81fe0b03fc0ff0787c3e1f558b307c3ea1f0f0f0f0fe8a878787c0ffd158a643e1e09ffec3e0b79a8787bcc3e0b9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t189 : T := giveRows b189 [] (show G b189 [] from by decide +kernel)

private def b190 : Box := ((76,⟨[47, 61, 73, 191, 6091, 6143, 16381],[1],18890690099410144698303,75,16382⟩),PP77ShapeBook.unpack 79 0x29fc06d3f827e0890c3c3c3e1f55a9261f0f0f87ce6aab0f0f0f0f0f82689fb7c8ff2f8be5c2da8ff017d3cbe1f12d8bd232ccdb0787878787878787c1e07fee0d4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t190 : T := giveRows b190 [t184,t181,t182,t185] (show G b190 [b184,b181,b182,b185] from by decide +kernel)

private def b191 : Box := ((76,⟨[47, 61, 191, 6091, 6143, 8191, 9343],[1],1208948575447566259002003,81,9344⟩),PP77ShapeBook.unpack 59 0x127f05827e330f80ff9910f81feaaa21f5587eec064349a27e0fc9a27e0b17d3d0ff4fa8787878787f43e2310be5e1797cbc12b)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t191 : T := giveRows b191 [t137,t136,t138] (show G b191 [b137,b136,b138] from by decide +kernel)

private def b192 : Box := ((76,⟨[73, 191, 6091, 6143, 8191, 11467],[1],37780391907737692796733,76,11468⟩),PP77ShapeBook.unpack 41 0x227e1e07f8cd40305fc861f54c0ff503fc557a1e07fe87f43e2cb10feacc3c3c3c0ffd5058787d1613)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t192 : T := giveRows b192 [t140,t139] (show G b192 [b140,b139] from by decide +kernel)

private def b193 : Box := ((76,⟨[61, 191, 6091, 6143, 8191, 13723],[1],37780933503218820717489,76,13724⟩),PP77ShapeBook.unpack 29 0x49f80c861e1e1f03fd261e1f03fc3c0ff10fe8787cc663559ca84c3c3fc673)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t193 : T := giveRows b193 [t150,t151,t149] (show G b193 [b150,b151,b149] from by decide +kernel)

private def b194 : Box := ((77,⟨[47, 61, 73, 191, 6091, 6143, 8191],[1],9445921653395305245333,74,8192⟩),PP77ShapeBook.unpack 66 0x1abf0190d26db0f0f0fd6c3e1e1f0f87c3c3ebd30f87c43c3f8b10787d761e1e1f07878787878787f4c0b45fc0bffc8ff0f837ff0f0f87c0ffd25acac8256)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t194 : T := giveRows b194 [t191,t192,t193,t190,t186,t189,t188] (show G b194 [b191,b192,b193,b190,b186,b189,b188] from by decide +kernel)

private def b195 : Box := ((71,⟨[47, 191, 9137, 9343, 16381, 131071, 499711, 524287, 1572607],[],174224629144108907667499554505113603149251,138,1572608⟩),PP77ShapeBook.unpack 44 0x7ca607f827e207f98c0ff289d61e1e1e1e1f0f81fea5f983e2730f0f87c3c0ff03ff540ff5cce3155)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t195 : T := giveRows b195 [] (show G b195 [] from by decide +kernel)

private def b196 : Box := ((72,⟨[47, 191, 6143, 9137, 9343, 16381, 131071, 499711, 524287],[],680565390356434264760012999640032674499,130,524288⟩),PP77ShapeBook.unpack 66 0x7f827e09f8805fd3607f82fea03fc16aa0813f10f89601f03fc43ea3287f443c3c3fba030f0f81fe07fa8887c162b0f0f0f0fc4c1e1e1fa3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t196 : T := giveRows b196 [t195] (show G b196 [b195] from by decide +kernel)

private def b197 : Box := ((72,⟨[61, 191, 6143, 9137, 9343, 16381, 131071, 524287, 770047],[],1361131736953144845925833538183465902649,131,770048⟩),PP77ShapeBook.unpack 34 0x1e1e07f8787cf61e1f930fa87f43c3f261e1f04fc07f83fa0b2982d40ff5587d46a0b)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t197 : T := giveRows b197 [] (show G b197 [] from by decide +kernel)

private def b198 : Box := ((75,⟨[47, 61, 191, 6143, 9137, 9343, 16381],[],1208940934412652343392137,81,16382⟩),PP77ShapeBook.unpack 56 0x7f87c3e0329827e07f87c1bf0f0f8ee888c3e07f827e14461e09f94aa1f541887c0ff044439103fc07f83e330d83f16b3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t198 : T := giveRows b198 [t196,t197] (show G b198 [b196,b197] from by decide +kernel)

private def b199 : Box := ((79,⟨[47, 61, 73, 191, 6091],[1, 1],563181204850623,50,6092⟩),PP77ShapeBook.unpack 73 0x17c97f01a27e47f91fe4bf82fecbf84ac0a47fa1fe52f10bc1f12d80f0f0fb8e4be9e17939757d3e5e5f05fd56aa4f1797c9e4f2f97c6617)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t199 : T := giveRows b199 [t194] (show G b199 [b194] from by decide +kernel)

private def b200 : Box := ((79,⟨[47, 61, 73, 1523, 4583],[1],1126301575714149,51,4584⟩),PP77ShapeBook.unpack 47 0x49fa2fe0327fc86930f87c0ff03fcaab6182c561f0b03fc0ff086c3edb59ad6c3c3c3c3f664f878787ec62f1702fff06ffe)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t200 : T := giveRows b200 [t29,t27,t26,t22,t28,t48,t49] (show G b200 [b29,b27,b26,b22,b28,b48,b49] from by decide +kernel)

private def b201 : Box := ((79,⟨[47, 73, 191, 1523, 1951],[1, 1],4503880829820429,53,1952⟩),PP77ShapeBook.unpack 45 0x127e032f87cf60b2f21fe0bf8a103fc0ff155ab8c4be1e1f05cb7b793cbe1e1e1e1f0fa8787cf62a5e5b)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t201 : T := giveRows b201 [t0] (show G b201 [b0] from by decide +kernel)

private def b202 : Box := ((79,⟨[47, 73, 191, 1523, 2927],[1],2252325164682111,52,2928⟩),PP77ShapeBook.unpack 38 0x4df87f43ebc344fc0ff03fc4ac32987878787c163b0f0f87c26a0baf078781fed5580e169e)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t202 : T := giveRows b202 [t3] (show G b202 [b3] from by decide +kernel)

private def b203 : Box := ((72,⟨[47, 127, 4583, 8191, 9343, 24571, 499423, 524287],[1],10384594655065073544441246385405191,114,524288⟩),PP77ShapeBook.unpack 76 0x127e4ff87c66e346fcdf944fd556a9e0b03fc696524fc1f2f9797291feab25fdbe04fd4685e8e53786e87faec8ff11ff336f913f26fc25600)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t203 : T := giveRows b203 [] (show G b203 [] from by decide +kernel)

private def b204 : Box := ((73,⟨[47, 127, 4583, 8191, 9343, 15607, 24571, 524287],[1],324519232757803711098797076500319,109,524288⟩),PP77ShapeBook.unpack 50 0xa3fa193e9c0b19b2fe4bfa700f8787c3fa1f08d558ff23fd1eae12fe027c3c3c0ff56193c)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t204 : T := giveRows b204 [] (show G b204 [] from by decide +kernel)

private def b205 : Box := ((71,⟨[47, 127, 4583, 9343, 15607, 36857, 131071, 262111, 524287],[],680567601799775890114715767140546110281,130,524288⟩),PP77ShapeBook.unpack 27 0x3c3e9b0f0f83c3e09fa87c5a61f03fc1f2992b304fca351)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t205 : T := giveRows b205 [] (show G b205 [] from by decide +kernel)

private def b206 : Box := ((72,⟨[47, 127, 8191, 9343, 15607, 36857, 131071, 293311],[],2596165375039165886057897005941551,112,293312⟩),PP77ShapeBook.unpack 55 0x1f0f81fe1f03fd661e1f03fd541f6183c3c3c0ff03fd40b0261f0f0f0f0f87cd6afb2ac3e9b0f0f8ed43c0ff03fd4b30fe87ed6a0b)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t206 : T := giveRows b206 [] (show G b206 [] from by decide +kernel)

private def b207 : Box := ((72,⟨[47, 127, 4583, 9343, 15607, 36857, 131071, 262111],[],1298082160724518994586392123284663,111,262112⟩),PP77ShapeBook.unpack 44 0x27e09faaaa81fe1f0f03fd43c3e1dab43c3c3c3e3b90f87d43c0ff04fc407fc840ff35852203)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t207 : T := giveRows b207 [t205] (show G b207 [b205] from by decide +kernel)

private def b208 : Box := ((74,⟨[47, 127, 4583, 8191, 9343, 15607, 36857],[],309490446289230345489546793,89,36858⟩),PP77ShapeBook.unpack 49 0x1fe09f813f03fc43e9633140ff0666303fc06430f0f0f8787c3c3c3e1e1f5daccc3c3c3c0ff1b99ac3c3c3fb61e1e1e1fe3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t208 : T := giveRows b208 [t207,t206] (show G b208 [b207,b206] from by decide +kernel)

private def b209 : Box := ((74,⟨[47, 4583, 6143, 8191, 9343, 15607, 48767],[],19807519807899845244815354447,95,48768⟩),PP77ShapeBook.unpack 41 0x7c3e09f87c3c3e07f882c40b04fc0ff81940ff683e1e09f881fea0b5055560b0f87c363273)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t209 : T := giveRows b209 [] (show G b209 [] from by decide +kernel)

private def b210 : Box := ((70,⟨[47, 127, 4583, 9343, 16381, 249727, 1048573, 9435263],[],2658456140169761693971506623576910001,122,9435264⟩),PP77ShapeBook.unpack 53 0x781fe09f827e09f9a06fcd5187c4b2881fe09fa8a603fd4aa1f04fd4a5503fc0ffd25e87c13f68a2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t210 : T := giveRows b210 [] (show G b210 [] from by decide +kernel)

private def b211 : Box := ((72,⟨[47, 127, 4583, 9343, 16381, 24571, 249727, 524287],[1],10384605301703628301340376003591669,114,524288⟩),PP77ShapeBook.unpack 69 0xa3f06fe96535c19497f83fc8ff2f13927fa5f64fd17f2e0d5af37c49f93e010f827ea07f92c0ff5555ab2ca601a83e0b11a97d6629f0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t211 : T := giveRows b211 [t210] (show G b211 [b210] from by decide +kernel)

private def b212 : Box := ((72,⟨[47, 127, 1951, 9343, 16381, 24571, 293311, 524287],[1],5192305740377096798016649234601949,113,524288⟩),PP77ShapeBook.unpack 68 0x12bf546fc249f978f5aec4baa2fe5f2b2cc8ff116c330fe87c3c3e09f855446fc93f6fc6c1f30d384bf9bedea17093f1b84e)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t212 : T := giveRows b212 [] (show G b212 [] from by decide +kernel)

private def b213 : Box := ((73,⟨[127, 4583, 9343, 16381, 24571, 366787],[1],618972681776570731056458001,90,366788⟩),PP77ShapeBook.unpack 29 0x127e64fc1687f90ff127e04fc1785e03c3efd8ec5e)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t213 : T := giveRows b213 [] (show G b213 [] from by decide +kernel)

private def b214 : Box := ((73,⟨[47, 127, 1951, 4583, 9343, 16381, 24571, 524287],[1],81130053793237330428488203450197,107,524288⟩),PP77ShapeBook.unpack 15 0x8df887f8787ded3e1f7b9256)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t214 : T := giveRows b214 [] (show G b214 [] from by decide +kernel)

private def b215 : Box := ((73,⟨[47, 127, 1951, 4583, 9343, 24571, 393143],[],1237945589817104645774445931,91,393144⟩),PP77ShapeBook.unpack 15 0x3c3e1f0f87c330f04fd476ad5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t215 : T := giveRows b215 [] (show G b215 [] from by decide +kernel)

private def b216 : Box := ((74,⟨[47, 127, 1951, 4583, 9343, 16381, 24571],[1],154743592332515073668597931,88,24572⟩),PP77ShapeBook.unpack 68 0x16fe1e1f0faacc3e2ab0f83e6b5981fe07fa88a8ff8064bf9be0524fc201f50fd5a4fe5e10cac7f9384bea24db75b0bc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t216 : T := giveRows b216 [t211,t212,t213,t215,t214] (show G b216 [b211,b212,b213,b215,b214] from by decide +kernel)

private def b217 : Box := ((74,⟨[47, 1951, 4583, 6143, 9343, 16381, 48767],[],4951894942771724646592791461,93,48768⟩),PP77ShapeBook.unpack 29 0x1e1e1f03fc13f03fc7e6a1f0f8dcdacb3da8787c3fa1e07f94161fe3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t217 : T := giveRows b217 [] (show G b217 [] from by decide +kernel)

private def b218 : Box := ((72,⟨[127, 4583, 8191, 9343, 18047, 24571, 131071, 249727],[],166153670382064217847937544275252349,118,249728⟩),PP77ShapeBook.unpack 19 0xf0f87878787d43e230787c0ff0f88e76a635)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t218 : T := giveRows b218 [] (show G b218 [] from by decide +kernel)

private def b219 : Box := ((73,⟨[127, 1951, 4583, 8191, 9343, 18047, 24571, 131071],[],1298080747838268545336812394659037,111,131072⟩),PP77ShapeBook.unpack 44 0x2fe0307c3ea1e1f03fd43e658cc3c3ea1e1ff980ff5550fe87c3e13510f878787c3f461f0f82f86213)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t219 : T := giveRows b219 [t218] (show G b219 [b218] from by decide +kernel)

private def b220 : Box := ((75,⟨[47, 127, 4583, 6143, 8191, 9343, 15607],[1],154749421674694794395280621,88,15608⟩),PP77ShapeBook.unpack 63 0x113f4afc8ff2f0af44fc4f828fc074337cb65327e287facc25fd4021b27fa47f9686a20b23fc453c24db65f4f8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t220 : T := giveRows b220 [t203,t204,t208,t209] (show G b220 [b203,b204,b208,b209] from by decide +kernel)

private def b221 : Box := ((73,⟨[127, 4583, 6143, 13723, 15607, 16381, 131071],[1],1267663507781976803069561254803,101,131072⟩),PP77ShapeBook.unpack 49 0x117f0f83c3e1e1e1f6187c1399cec8ff0f0f0f87cc62d34f927e1e1f90f04fc662303fc16a250f03fd97329e5e4ac5b)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t221 : T := giveRows b221 [] (show G b221 [] from by decide +kernel)

private def b222 : Box := ((75,⟨[127, 4583, 6143, 8191, 13723, 15607],[1],4836084618230138534678223,83,15608⟩),PP77ShapeBook.unpack 69 0x47f927e4df84bf91fe1795652f227e0b10fdac4be5f370030be1f03fda330f81fe4b0f8787c3ecd82c3c3c3c3e5982c3c3c3ed312f23fd662f93cb6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t222 : T := giveRows b222 [t221] (show G b222 [b221] from by decide +kernel)

private def b223 : Box := ((72,⟨[47, 4583, 15607, 16381, 18541, 36857, 131071],[],1267653116938386786680144471713,101,131072⟩),PP77ShapeBook.unpack 43 0xff04fc07f81fe07f8cfa6a0b50f87c09f87d743c3fa0b0faaf450f81fe07f9ad2bc31458ec3c3ea7b)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t223 : T := giveRows b223 [] (show G b223 [] from by decide +kernel)

private def b224 : Box := ((71,⟨[47, 127, 15607, 16381, 24571, 28031, 131071, 293311],[],10384627662994500098089101584134391,114,293312⟩),PP77ShapeBook.unpack 29 0x7f82c13f05fd586a1f19c813f105fc6c79350fe987cb307d5d73b9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t224 : T := giveRows b224 [] (show G b224 [] from by decide +kernel)

private def b225 : Box := ((74,⟨[47, 73, 127, 4583, 15607, 16381, 24571],[1],9671889963198770228976837,84,24572⟩),PP77ShapeBook.unpack 37 0x127e1f0587c061e1f0f87d661e07f81fe3dc8161e1ef310f0f0f8cc169f0f927eb3091a7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t225 : T := giveRows b225 [t224] (show G b225 [b224] from by decide +kernel)

private def b226 : Box := ((76,⟨[47, 127, 1951, 4583, 6143, 8191, 9343],[1],19344917132525760483449253,85,9344⟩),PP77ShapeBook.unpack 61 0x227e0324fc861f03fc3e1f0f88d4a21e1f0588787878781fed0f8787c0ff0ce43e5582d27eb0f04fdb607f81fea05a6e43e1f0f83c3e53105acc265e)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t226 : T := giveRows b226 [t220,t216,t217,t219] (show G b226 [b220,b216,b217,b219] from by decide +kernel)

private def b227 : Box := ((76,⟨[47, 73, 127, 4583, 6143, 8191, 15607],[1],1209109256368695278909931,81,15608⟩),PP77ShapeBook.unpack 48 0x63fc97f0f0fb0d165f03fc061f0f87d43c3ed30f8c88787c3e0faaf6261e1f7b4f4f87878787c2c4303c3c3e61a7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t227 : T := giveRows b227 [t223,t225] (show G b227 [b223,b225] from by decide +kernel)

private def b228 : Box := ((80,⟨[47, 61, 73, 191, 1523],[1, 1],140818416514119,48,1524⟩),PP77ShapeBook.unpack 62 0x137e0321a4db65f45fc0ff0fd6c3e0f0f0f0fe4c16a1e1f0faac16287fa1fe47fa82da25fd48ff4f827c05e9f4f0bdbcb69e1797a797)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t228 : T := giveRows b228 [t201,t202,t200,t199,t198] (show G b228 [b201,b202,b200,b199,b198] from by decide +kernel)

private def b229 : Box := ((81,⟨[47, 61, 73, 127, 191],[1, 1, 1],35227719429993,46,192⟩),PP77ShapeBook.unpack 29 0xdf01b7b7b792fe432fa4cbe5f92d9b69f0f0f04fc560f0f87d2c560b4e)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def t229 : T := giveRows b229 [t228,t226,t222,t227] (show G b229 [b228,b226,b222,b227] from by decide +kernel)

theorem checked0 : Closed true (81,(⟨[47, 61, 73, 127, 191],[1, 1, 1],35227719429993,46,192⟩ : Node)) := t229.property
end PP77Middle191Three

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1.H3 := 
  PP77Middle191Three.uniform PP77Middle191Three.checked0
