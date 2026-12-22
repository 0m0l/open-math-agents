import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1

/-! The general forest enumeration and soundness argument are from the merged four-unit least-prime proof, with its original credits below. The certificate classifies the three possible initial prime sets in the first 47 residual. -/
/-!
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

def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e=0 then 1 % m else
      let r := modPow m a fuel (e/2)
      (r*r*(a^(e%2))) % m
theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm
theorem modPow_modEq (m a fuel e : Nat) (he : e < 2^fuel) :
    modPow m a fuel e ≡ a^e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e=0 := by simpa using he
    simp [he0,modPow,Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e=0
    · simp [he0,modPow,Nat.ModEq]
    · have hh : e/2 < 2^fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e/2)
      have hr : r ≡ a^(e/2) [MOD m] := ih (e/2) hh
      simp only [modPow,if_neg he0]
      change (r*r*a^(e%2))%m ≡ a^e [MOD m]
      calc
        (r*r*a^(e%2))%m ≡ r*r*a^(e%2) [MOD m] := by simp [Nat.ModEq]
        _ ≡ a^(e/2)*a^(e/2)*a^(e%2) [MOD m] :=
          (hr.mul hr).mul (Nat.ModEq.refl _)
        _ ≡ a^e [MOD m] := by
          rw [← pow_add,← pow_add]
          have heq : e/2+e/2+e%2=e := by omega
          rw [heq]
theorem modPow_correct (m a fuel e : Nat) (hm : 0 < m) (he : e < 2^fuel) :
    modPow m a fuel e = a^e % m := by
  have h := modPow_modEq m a fuel e he
  change modPow m a fuel e % m = a^e % m at h
  rwa [Nat.mod_eq_of_lt (modPow_lt m a fuel e hm)] at h
def divisorReject (p a : Nat) : Bool := decide (1<a ∧ a<p ∧ p%a=0)
theorem divisorReject_sound {p a : Nat} (h : divisorReject p a = true) : ¬ p.Prime := by
  intro hp
  unfold divisorReject at h
  obtain ⟨ha,hap,hd⟩ := decide_eq_true_eq.mp h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with h1 | h2 <;> omega
def fermatReject (fuel p a : Nat) : Bool :=
  decide (1<a ∧ a<p ∧ p-1<2^fuel) && !(modPow p a fuel (p-1) == 1)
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
  have hmod : modPow p a fuel (p-1) = 1 := by
    rw [modPow_correct _ _ _ _ hp.pos hfuel,hf,Nat.mod_eq_of_lt hp.one_lt]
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



theorem bounded_cost {S : Finset ℕ} (h : ∑ p∈S,cost p ≤ 5) :
    ∀ p ∈ S, cost p ≤ 5 := by
  intro p hp
  exact (Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hp).trans h



/-- An actual positive cost is always admitted by its partition slot. -/
theorem count_pos {S : Finset ℕ} {p : ℕ} (hp : p∈S) : 0 < count S (cost p) := by
  exact Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩

/-- Erasing one prime updates every slot exactly, including repeated costs. -/
theorem erase_count {S : Finset ℕ} {p : ℕ} (hp : p∈S) (j : ℕ) :
    count (S.erase p) j = count S j - if cost p=j then 1 else 0 := by
  have he := count_insert (Finset.notMem_erase p S) j
  rw [Finset.insert_erase hp] at he
  omega

/-- This is the exact integer update in the C++ visit loop, conditional on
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

/-- The simple factors consumed by this successor. -/
def used (p : ℕ) := ((p+1).primeFactors.erase 2).erase 3

theorem used_iff {p c : ℕ} : c ∈ used p ↔ c.Prime ∧ c ≠ 2 ∧ c ≠ 3 ∧ c ∣ p+1 := by
  simp only [used,mem_erase,Nat.mem_primeFactors]
  have : p+1 ≠ 0 := by omega
  tauto

/-- The search can preload 37, or 19,23,31, before starting at 4. No order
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

/-- Squarefreeness of the odd factors other than 3 gives the exact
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


end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

def denominator (b : ℕ) (O : Finset ℕ) := 257*3^b*(∏ c∈O,c)
def oddPart (p : ℕ) := 3^(cost p)*(∏ c∈used p,c)

theorem oddPart_pos (p : ℕ) : 0 < oddPart p :=
  Nat.mul_pos (by positivity) (Finset.prod_pos fun c hc => (used_iff.mp hc).1.pos)

/-- The exact division in the implementation is justified by the product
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

/-- This identifies the number of paths charged by the C++ horizon to the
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

/-- Every state records the unexpanded actual prime set. The integer equation,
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

/-- The right side of the exact state equation contains every open or future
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

/-- Once every possible supplier of an open prime r has been proved at least L r,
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

/-- Bound the contribution of at most this many distinct roots in one valuation class,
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
private def w0x13 (i : Nat) : Nat := if i<6 then if i<3 then if i<1 then 0x910a005891844fd80a62a1000c51c77489c1030200c4502022004003dd80a51c19825e03040002100021c10003b505ac else if i<2 then 0x1021d88000303c041b402c00448a911c08d2e5f0a85cd48b6e8ac0e038b015dc2800062416da280000121e01043a001c else 0x35f828470002aa03621f620618f78c98880f406e500e572f681602204300a01021c0201018414810eaea17006596a06 else if i<4 then 0x97a058405198858cd8506032e180495b58c622ab80550006e86b3802740120ca00f005cc0322520000a160002cda4a06 else if i<5 then 0x10485c0f808d3030a040042510082aca8001680003150030038c3802800000700d185000e062a257af001c8186ce8eb5 else 0xe384240b6600f444320400307830453f80368041c0fb005df03eb0c0c4f81a0644105c5de435e0592e29803830af1139 else if i<9 then if i<7 then 0xa02b80cd01f36500fc1036000c3ade0001d080b08aa16c071c0004000d5ec02105b822030c5c30007047c2863e395400 else if i<8 then 0x2b9641a0638ba90216881c51f019703e408c283b0a1e13c0d019fe011bc0041c31650c508118511f20e240400036028 else 0x580031065b2e8038783723f8b3400435410000b40f241601b850012d03ce03685a7cef0b6d08001b430ac4e28002831 else if i<11 then if i<10 then 0x1460b51b87061bbd408b893710203e8c1400703c1200017ec958c10054181e83350ee19badc69e0309892c08e6000eb2 else 0xe851c0ec3e91bfc00e56118314730007ce841807b8001b330620030ab431918000088180400ef8d80969e1c640588900 else if i<12 then 0xe8319b4754040c0c389450102c300d782bc36c72a01c21b002b106c302c4408770226d601c0918d452070100e4410a00 else 0xa263410220384001a282f636686ec70050ae09a208fc00800180ad548ba0a835402182a8390ec0728002120618038021
private def w13x27 (i : Nat) : Nat := if i<20 then if i<16 then if i<14 then 0xff61b4cd166800600df2184d62000a58e05180080187300c299e48360a80839f0b2d00271f830082fc00431520e0468 else if i<15 then 0xfc003a01d000002118e05968028c30377013300c83667380400bd509b038b40b3dccaa00100fe8843120d58050051465 else 0xee054ae1803602818002b38f8401708c3e2dff21407011f2ad000100302022bfc30221f81dc3980b5800ac4147fd8f7b else if i<18 then if i<17 then 0x24a02001234180048000290911190086a2eeae202807a9ce002064c0a02a00345a80321102820e32010000092401000 else 0xd6187023a02a3ca07aec39d7e8f3eba0d1275c0aa607cc00c01870d0987840020006013028079d00082f39a28040800 else if i<19 then 0xcc330805ad1a0a0060124691dc3802100c18013f0b524080cdc0006003b985860c300003820ba0380cc10e05820d53 else 0x1b28102818cad5ca426e40f46f680180808028050286ba007180800000c280888788e1748900a01e801ea4141198db else if i<23 then if i<21 then 0x6009b7c01c389c0438083014f42669e80004208205a00013b03cc01e811843a00832ca10a11987d461c202ff93340602 else if i<22 then 0x63a280e28038ec6d7a8cc6c0a460143ba008e29006373403c000c5e01005e4517503c2441bf1801411334f29a04309ab else 0x80ea1420d0c10b601303c3740234182040e781d8b091c00cafc7553dc0cc0000a30000000428140a9c948688800062 else if i<25 then if i<24 then 0x78b40184b15120600560013022101200788482a5d0000010005302e1a0c3b00010c01c4b003c030089c3472980bc0018 else 0x521a0011aac0384c000c083d8300eb050302e169de03814201e1300cdc2069940da87037c4d83b7401806308305c4014 else if i<26 then 0xb1b3f1605a907028b1258704081f600195056c841410180001c6180aa817e110128c1b7c2000210000e10138ca1048 else 0xc009c0215bc2035680e371461980cc000e011601860b8038280010e54c4142a058158c04583f9bdb2e86ec0db4418980
private def w27x41 (i : Nat) : Nat := if i<34 then if i<30 then if i<28 then 0xc07e84211a90601062008a8a50c05710016b843c51f899f0d5752cfa341ee8afce808680aae40c2704d54086d006c1b else if i<29 then 0x187920690e800849430c0b98029c058030081f70188e0920016400c18006ec02c31549f6800b22174646000c10188100 else 0x240a007203f8fac9acd5b02158d4b2d0c087a208040295880341f063a08408048b0480100270c563c005473a80008558 else if i<32 then if i<31 then 0x510001b0430780dc20845a40ce2660621265c981e80000032a40e1ac28b98578047415ce7180001d0b2304e800f038 else 0x6033140018c12a021ddc1e1dfa9cc00e0115c812080598539aa16de8000180057f0aed101613078070ecad40014030 else if i<33 then 0xc4d00e2878151c31080d8c389c6aa0985096808f822539800c119868000202a1042c6d01580f4805fe20bd80807c0110 else 0xf03110244e8dbd8c290019502b198c800c7088038a25000de0c09cc807108d703c0203a2844b007a0305ee1060071b6 else if i<37 then if i<35 then 0xc15c602805b0e06381aa0001c8174a4bbc0927c84cc0c809e0020023e18d2616015c000800a020251f07d88e82139e8 else if i<36 then 0x193138622180100df1830b961f01a049800741b93d62413e1852804905ab013381020b2ff609400b0005c84003020e04 else 0x6000283b84c20c3d856004091800181c0007b33007807200088c2b642ea4168428144631206958000a3f029220bc5014 else if i<39 then if i<38 then 0xe118168f4023a230478040007f606200022c0787151403005071c8be36ba88298f0176440d5cb04945c044827c2440 else 0x1a0486b81102c02020528d54d44007241a001b51b9801c860020089071e21c96b65c3808e00ae4078c1127415c602013 else if i<40 then 0xf9e0d8cd1fce23803b828058025006172ec288616000718418763040718382a42818a106005a2218f0c002a612f40400 else 0xfaacd0f9862e400187d9c2804ba000020000547b08428e3a005f448356048750386c3406210039079218a5b3b8c0013a
private def w41x55 (i : Nat) : Nat := if i<48 then if i<44 then if i<42 then 0xe8a10000403b0d07ee5607049ad0091003ca5031611c87bf4c80478282df110aad020f4593b000c1088610b121a03b27 else if i<43 then 0x170001003a1f012800bda04ba0571d11000142e220c1d590c0001d7b7f4e82939896f14211831001af9a06a03001ad00 else 0xcc60e8b78082605010cd8e0f8047fb598c0e10603062d120630600cd8398d70006141c06e006075ce210015b70093010 else if i<46 then if i<45 then 0x1fc049f317f82ee9083807603158002412e02ee12e53612d80a98268f25fd80c4a889c68001202309996270086c0a00 else 0x2b406a0542c6e1d50192040ac5228fd3160188027002000860e000500106d90701d60b83b019a01d164f1f123c21bba else if i<47 then 0x24160c4400f11012a4743b02900051b27bae415d41e7400190a60874030027f21001bdc801c018f0914c48036002ab else 0xc0008036fd141400e189d801c301e007b01a24043930e1b1430078000571a001b140c0c00102a180e1786502094711a else if i<51 then if i<49 then 0x3a5e1697ea3254b8600f42341052b06263020606ef8200201bc0101a000ba542203ece8600800187a180c20b5158150 else if i<50 then 0x24c65a33046d6e294438905c302c81ed43861208fcc0818178925006288380ac590c2368c0183e003c09f0630610 else 0x86198b107235798035c122d02d2c000071076860b00202e0020dbc5821a061bc01b71400831c07ce620000bab3402a4 else if i<53 then if i<52 then 0x8030058860ec03e01a40179e6dc02812b483106e9b4c23ad42c6863430aa7d0018d36e86a20e196001183004050f2 else 0x9095701cc05df206c0803ed8e02301a2f84ab0ad0618034000c01202c1f9080aac02175c80a20e0109815002814e0c2 else if i<54 then 0xa03d4015ac80d557061c0c7520060616b3e6a3d100810207800a61a402d01ff01c306c30006000d58140184d1800e0f2 else 0x8c01460428c0216990ad51eae18750de0858dc5488aa660fc64208f858084848b300092002001ca00b6a6471da007145
private def w55x68 (i : Nat) : Nat := if i<61 then if i<58 then if i<56 then 0x4a07006039000ec3e003c1fe0c2a30418c85ab35c81c4b4074017e1ac0c600544626246e1b09048100f1a03cd260bc32 else if i<57 then 0xa0101d14db601ed360ac77b89601c7178405085c000000a0039004c30947090000e00035cd6f78000c10d0200a8c8043 else 0x202f0a101406387031c040220d003146a82e2d6e000aa07600a2843016c70113d198218028c6cf8002e48873ba23e00 else if i<59 then 0x1801e84eac850e8ae1037f26d2b3400c08c1a440f815b0c04001862000c0a0b09800082202898ccd0604038f4e543340 else if i<60 then 0x42c1803120041225f8007004007c01045e260004280259802300840002588147857de00002ee18c25df840d03a08a440 else 0x14b0034137bfb0302d1a09e40d8014020580040af8b8c800af161dbb8d40de0606b28040c18600681c33a02040fd0230 else if i<64 then if i<62 then 0x83800000842c08731061801c5020100d33830031b901843260800081b0860c0ad68820b8a2e0280080151369f7085806 else if i<63 then 0xd51b301701e0c384025048f000900ba4a40040c02ada0134e148301250f04980349331840c18190201905500300830c0 else 0x1102201505802aa40a301c69c0c1a000ad9f410f70006c8a08191bc302d0127b5803181106044190139f6003b429c2e else if i<66 then if i<65 then 0xf426048a0052048203c00047115282a60780086072dbdf5a017c304a5021386372000021482945394b6b1360f2002898 else 0x300000626c00703318a08b480200000001436200b0606028cf913363d96be012265f0970160013c44618018804808600 else if i<67 then 0x180814014a24cc6a2a22d2682c9003bc8aa9018438806e00430523026884283180c384cc804000628c1ec469b50c8b44 else 0xea0000c2efe290527401501d9c144c074c05d0fe2387a0d00502ea03607098010d41c071780058502c300792be00ab0
private def w68x82 (i : Nat) : Nat := if i<75 then if i<71 then if i<69 then 0xdc143c1fcb0c10175188990a05002440f804050ba00702263580000400c985000005010007ac81000c040c025320804 else if i<70 then 0xb83404ac1400575e042180ab0c6a9f055580a38186e3b0280c902441305a246f1d0050c817504848002e3d76188021c4 else 0x565da860ec834c01f4bbf13081000c003c1e503138006dafbedb28ac083673044013d222844000010810220b48008169 else if i<73 then if i<72 then 0x4bf0c0b916000221452420180459007b8af0014022600407ceb08001b4690408986480c0a374431985d075c96f2008c0 else 0x1a00869928146000001fc04e580045784340e9e798fed238dff140148c0019c131912e708c2c0b6e06060106c1158128 else if i<74 then 0x1802c6116e4b03d0f000422868043b5110e8c034390c50070b202903704172f9c5d8ba0d1b0b601580480c00307200c0 else 0x901881b001b58c00e8cc00201da700b38007000c37b060070021402180071e40104067766001688238911f8006571 else if i<78 then if i<76 then 0x784123f9c4021000a00f8781890ee8200006c31b19e92140028c30702fed480a4404505e40006502def802843e11b010 else if i<77 then 0x6104011404384287c441c740b70cd814c1ee00782fc876371811b41c8bb81af8393c0080b29954a117402f0ea48982c6 else 0x9c26860d6e033d8028a0002000000723110b620df816f0080c240f1f9a542e0c030401c2803bc2080ca0a29e20c00604 else if i<80 then if i<79 then 0x7036c701c130c688800c4061ce802e103588928046c26018bc60289c212869102a6161040429a6005c3897801d628c85 else 0x158010040400b011fb22d4811315281f08302271bf22e02801517ddf0482e280b0a40c8087bf02a02fbe04119881830f else if i<81 then 0x6002802a88881070020010301c87c0c3a013a041b808e08000607d0b058001060e1de7458a0c963b1636814180010e1a else 0xa200180074051360382028045f9fbd21eab00071780100284c0200183da66180120e0e35400068703a81e50140026018
private def w82x96 (i : Nat) : Nat := if i<89 then if i<85 then if i<83 then 0x195c284103c49df6068486d9167200ed800696d037ac09b0059194003d061857f0932632c0001d42a7d8a03e20c03b98 else if i<84 then 0x1600111434076d08d8018ac25a0d0019078c115441070a140840a20282e8000106cb0ea01520446ec0800060b06020b0 else 0x950e04789d1888ac4aca211c1189461c3578b96187a230b16ce1e8100643c000b5100137710001a05a0e601bc30e5e28 else if i<87 then if i<86 then 0x702045790184035745050db74300490c4c02a282081b39f8ec304042513202a01161002108412080406b0c7cc0007fa0 else 0x2500197d0530658305f24db60091b00105036285608084cac632120035944154408036026763810102202c127b7c82 else if i<88 then 0x3aa3ce440074100001c00007a040614815c4061d8cd018310d700100005a05b70e1f1f043b0070002e02e6158032e40 else 0xc234dc81a4e8c2700ac06fc74f80040aeb40e6b6c880b0300cea2006d7308005b562eccd69a0e808408f744c24e85a03 else if i<92 then if i<90 then 0x14011800fa080920b1140ac01c0100170200955340024373b66028902dff1c6906b009b0e07af0e0800662fbc7168 else if i<91 then 0x140ffe02de3fb281c3782b79e500805405b0007206d6e3801880250100441820a814d160ca01f8c00418903001945401 else 0x6801a404c00538608e060036083e0402180e31833122931c055772b10838c28c0000000824067c04003038238105a04 else if i<94 then if i<93 then 0x1d0c1a045c0437826ac173803803e0408041fa037ef019b733e12b841ddace13f010500d0600aa3105308b004d3c086 else 0xf007541a8a1a03c4401c07b0d58617a4780b880004386147b9c1401f14810aaa269e41d8b4376d585100d80604c030c0 else if i<95 then 0x603f3083c109db81ba600d80da020401003e6384c00080c01106359420048e0e0e0c72408110085d7340998003e08 else 0x96fea5c00930000806e0017918413001aa0e176681170e000181da1b007e1007b00d06101b839407300200f03e1c0131
private def w96x110 (i : Nat) : Nat := if i<103 then if i<99 then if i<97 then 0x6008287114c0107002cc2000187807133890cb8402a150a0b95dc80180100280029000048841ea4301058e1e33000026 else if i<98 then 0x402100f8b187100e1a98517e74809b83316c2c00004c0800ed07bf43102b83db18201022768000e0502f1c0306ae5048 else 0x8744058d00d31fc0ec58013c38420c3406004510a4369c04014594c11800319203009c62001381c00002903202e02e else if i<101 then if i<100 then 0x5048280201ffd98007783002005dd288280100c0801882a0050a22a2ac80c807120c4000820c28783000098558403930 else 0x19b20495a44708b4a00300a41e84bc0bdf80414f2a1201f4302d411c5c66bd80de0c190f11c001040e18885031af0984 else if i<102 then 0x1dbd828a80d834b81802519d170fc002f15660807248658000601a81e13c74320454f880f3680744401400b430218c00 else 0x600199f40f030c20aa1000d840602ae63c0e04e5e903cb7aa81a99b84c231f25033520a8020980c1a968000404015087 else if i<106 then if i<104 then 0x1a706cd9a0727f8000a11940178145d0308043f7451d17280186a01180800000400040983b0038203039c06c12d45004 else if i<105 then 0x2800109780382a3b6000060c0030144432daae0100ec001805fc156106183601c0800500602910c69d0004b8108018 else 0xed102dec5b400ec105002020f98100006603d80a20033c309da0b0628324f44c10022140087e405058fc0c5000900848 else if i<108 then if i<107 then 0x547a069a65b33d0f308dfa08740c041b521665811f5b4473026244f00cc010208e14d0951f0c2858842c5e80c261581c else 0x602001080008432d88b880b4528df267aa6e03898003800305b5a00403e910a6005288ab7c2188d861a0421c11d00f48 else if i<109 then 0x187824a2b1013785c9fc081e2000c7e009851b8527d1876d4390868001400e0008e2b14494cc4f107e0218e080032ae2 else 0xa10c000280844f021803007802e71ec2a6021e17c5618192a28fd0628c4000300043d2c0a948281f50200380081e1180
private def w110x123 (i : Nat) : Nat := if i<116 then if i<113 then if i<111 then 0x80021007810d44e405804945c34060901a417604f476ac4c4f0108f49b76b01c0cb1a209001ac5c003840d56b02ca14 else if i<112 then 0xb97a020c803f80c0fa806f251081c27400239035c7fcb1180061ca5d3008ac400a0050221312bb140104f0457c040929 else 0x800c06c20cf6e80040610804a16cef13adc0280846012188188bddf22097143646c010ebd04647142940e83428800e30 else if i<114 then 0x5a4656220c061fd027180fc1a060701380304030202802001908108471940c0020a1d0a80306c2042e00136024042e34 else if i<115 then 0xc002c60e6bb8e060808d481e05a8d702d83e003168014c00ab0c80e00038038a24e608026000004c750703131a19b080 else 0x160c00cc395880cad211609bf78118881b82e05c207068c4483b46898e205e25459fbaf4c00015240081001417cbc else if i<119 then if i<117 then 0x1425127c1540e00148b87a00878bc20b0000160010400d82138a0401bd40bd804076d022d674fe805238140040c80002 else if i<118 then 0xc62d00eae36f58783d407200101bc4670d67447204206c4c3880140b16c010e05a00148044d8164da927b0140808955 else 0x40485254400b141066845b40b26145070f1500020d43b3c7582550f05ac4061151617004a0280280402086a8e0e28080 else if i<121 then if i<120 then 0x944760e164c0d2a18003240061c008a0b0a803ca806100007ae554200a3ed83042d13838803545244a5db03038c08820 else 0xb809b0000b04b68c065ce040023820180821088a71387e0a20950a0402060d6042001acc9380eac0400005051815b40 else if i<122 then 0x9001c40021902a1421c016113e056e003e01400010914c0e187804ea60518308302073010820101d02e0d9800168128 else 0x4751584384d0173a00d7d8060057c0b72cba2010d30b01c6ae960e0c501800800300700c4008d40039d8144100036c02
private def w123x137 (i : Nat) : Nat := if i<130 then if i<126 then if i<124 then 0x614204380c447e0a08e10178600e3ad1cbf43931adb42030900ac001a608408ea0040ea30044e09c0a3681cc20084 else if i<125 then 0x4523c1bd6030fa1c28af19462478051207bd18115c67698d058b0ea8058d90200ac6446023a00c00ec4518040012178 else 0xa85c4e7180e66285a0400da09c67a86387bca86236a701174c46070181e0042023835204e064208840230003109d0423 else if i<128 then if i<127 then 0xc606304700b5c101001b840505063500e0986970e22e801b140e1040d015c2113870400301f632ef9ab4041580080d4a else 0x51b00000aab8138771818fc809c36b120d000c4a0be080c03715108b061ee302301d20030be102326030c8d0000c6a0d else if i<129 then 0x528438c3a3980309a6278033a0003c0033fea28006ac0881bc703008009c440801c1d1001de743470fc8c5dc68c281e8 else 0x1a5018005a23206ba1005d98aa44086180281e01b82401785808b0007606a96143400163618612081643a05a0343302a else if i<133 then if i<131 then 0x20c00014d0d0400605603200c4064538414507700794216e808000c805d6030831042600129046f401002b0205e0d698 else if i<132 then 0xe2000cd180a80aaefa4038020040bb7dc0ad4e288001c0000f24e40ab35c0417db415510415063b8206c0102c09408 else 0xe785008040615ca1d657ccd695e11eac0e300c8808318c90e470801009800d019301eafd6ec6001040c5b00cca1a30d8 else if i<135 then if i<134 then 0xac08c80239f55c044201a140886203012ab8db8168805e001b84960ef1096180400300801c34a8a2860001003db36437 else 0x9fa0009307409150280164170a15c2030f412463a8712ca0e1b00a184bb803090300601d02a146c3cc040a0182e1aa0b else if i<136 then 0xc00506e04026e0340443f0100e2dc0785ce85004c6581101034a373970003d8201037010f00004140007609688408020 else 0xa86e02208ab160a4016a1eea10c04206940041c3ea0212e180028c2a080084203424cc04020bb6ba033028c3c140096
private def w137x151 (i : Nat) : Nat := if i<144 then if i<140 then if i<138 then 0xe00000008e46fc0b46e00be0fa88204538a8123667200028806cf81c001060011575d0110063c04101f5db81b8018c84 else if i<139 then 0x11e404800fe40c40d4e23a03c003060b8aa03400921a98cb406200206cc00000f0050084604f6800a003a13030c0d else 0x40320790801219e47f6476788c66d110060002d61d0431e0caea2283b000043d40104418683881183220c87e2e030180 else if i<142 then if i<141 then 0x5b50c00207822c1814601e7c67e71501bf0c001e8160c000450919bf2f001400380d5660748015a03881d0c560a030 else 0xc2374702e14d1441b2143c8001218500719fc1c8159701fc046ac08e667e400a6e0583884047a0d800bf17883b21d1e2 else if i<143 then 0x6558b8c68402158028304000c0002f1070971000c00235a000094e000d873c3d140b8100838030690aa9c06171038bbc else 0x3d1506187002281902160c0d2a6037c0406b40802808f03000000e04406837946180805d80380600ee0f800781a0380 else if i<147 then if i<145 then 0x160010270c70e8000dc14010c5188f06040920bc0e01ceca08028e1c0220f0801000de994d0220292e41820f4188a3b else if i<146 then 0x985797c92a10de09c4886846043445965a00003c0809c1e52100e11d00281e8e1b3e706d85fc3e963c1800600b600ace else 0x29f822c021a0039b28008f7016cc460c5c28a1aa15cd8e07a4040001000400001603b1803603d0000778166c10006010 else if i<149 then if i<148 then 0x40015881812c4c2010102804c0100702eec8e00c368c05c201a6b3e2d001f0018319e6000080031c0028c3d941202bc8 else 0x132010035be0020a27380445008b783ed0406089376300d4904d0223f400d901b0db804164ca60e008d84cb0301b5185 else if i<150 then 0x8000000d8002140a44b607a63c0ee20050001071807270000063031a95c00e0025604801201210010a33e840d28b6190 else 0xa04e0678d11dd64a801827831448000092a0e29cdd380688a268680c019b000168da9080235144b134076c002b380416
private def w151x165 (i : Nat) : Nat := if i<158 then if i<154 then if i<152 then 0x902a05c2cba655b12c84435e03afc2a81f61a00088482c0048502c7c4fbb82ac1d42284306e011d45067ec119aac6140 else if i<153 then 0x840dc207b066828c40c0647c600160201187fc2018084173a3810406c800e1053a809400f400140a8091628050038025 else 0x100400e35a17c600832389a06f2600bf409841900cd80e039fa9e00c0b80501d0004018072d08f000d8208b008236c44 else if i<156 then if i<155 then 0x70800183801a507a20403b82e25aa630005323fa601a0860131645b32030fe030ec0a34f1690410000304001ee040e6 else 0x410930002405a30a41d80102986181420005ab780681200223200210c6a00d228001ea01d84030c70141fe357a85221 else if i<157 then 0xa42f204c5005c05a8d882000cbec1f89c104030563407000983e40a33e1b0f88066004031be1db0b86b80c80fe03c0ed else 0x1c05000e63004b9aa3017bf200abd98c861b00c17c00c82c8d050396f0020185fc0f33040a000c0c86a027c0c2d020 else if i<161 then if i<159 then 0x58003130b41cd858284d082e46835838a31600ec00dacf28d00c81420a81e3d54c00112a020f71c002c601121404060 else if i<160 then 0x9ad2a4940e0000818070300008822820010300310d0e90206000c26349801000602d8b43005c41aec50102e1f8007000 else 0x60108a21ec1f0c11406b40178a274001c67c8bdd13877fff803b1c00041610079e97c010603283151044e0030c0081 else if i<163 then if i<162 then 0x650c3a200017433228dc65406061c3e234c316824094600a81b142601580c01006180124bec0000000b6a3122d01a042 else 0xc000280001a0039bc01fd060c4316b0a87b3c10163d9fd76d0040f00b18522b1c01a0c73600636a1098000509802d5c5 else if i<164 then 0xf80d18400006a27168018c00a207b0bc0003207b782435f80048245a431878400e198602142020020d801ea495ce0000 else 0x558ec003d75c0186f00c19c20230a5038106e810350c71400a700700c0a880501014d19010016301f1b1087280e1e005
private def w165x179 (i : Nat) : Nat := if i<172 then if i<168 then if i<166 then 0x354a300e219e140080cc0c7388102a807a080600a09be0801a7615c0ca00002a420808e88104040264c8198818171247 else if i<167 then 0x8a50d7dff008000303c846a02c00543966185034a07000e200da4180c00b4084bc473000f1456200058040ba1a8a38 else 0x6901a2d100141f06131b2c59918a380904009801bc1c33704009db0022a81c0e2463d20018810064002464100080704e else if i<170 then if i<169 then 0x188181f8606d2e94428199a0806021841450861053250008800063440070004640120f0104ebcc8581a5a0170ecc3b8 else 0x560950a11df5cd614000813f0a70011001f0ad15241bf12a0000a0600024216d88718e0ad030adf00063a78d00020cc8 else if i<171 then 0x8067970239430b8c30620700020e211e90b4f3d301000d85ddc5200e20850301978380a883b4a00242b0ba8082359026 else 0x6bc01cc3e2674344001a0086d820506800802b800240405240d00b271f51061fe0267da1205c3023e37368446a02300 else if i<175 then if i<173 then 0xb90a90903e28b40c005f5d88028011000433b03096590404126200b055200bebc81068bd1a9806087bc632473801a803 else if i<174 then 0x1a4c0d806c00290850050061407980057c181040142882aa08a00169170c18c9c1e4041700145a0ea2bf00587944 else 0xa42cf240079501aa0456ce0768065a018c10205c00f20c0d1707db5260121e040e10014300295608038e148000002832 else if i<177 then if i<176 then 0x35f24c30206c558c5380e840024044b5000a000080821391fd612c2b02ce8a100678e041b0000580903008399c00186 else 0x3502b4abfc6080434043e03f76080586aa40020eb0ece060000278006bf18101fb4002200b000d48c40408c10047020 else if i<178 then 0x892188dc061201b756bc0440416e062c58241070000c10c5c172a80e841a980a8203e03880000abd0130a0000a0c03f0 else 0xe28162dc18e8f84778ac2098144236606021028010500e050461484213c460700877855e3b00e0425ce826201c83e
private def w179x193 (i : Nat) : Nat := if i<186 then if i<182 then if i<180 then 0x2003310b32402b4f0540a180455908800031991404e81a101bf850179baa101800071c0043dd8e80c04a1d9c01404d0 else if i<181 then 0x904ec0200421428000ec60f077b54402001d185a02a8c028a00000188c0759701a1a00048f0ca8008018ba0f3fe221b0 else 0x6c7f060800b81806210030000301ee006802753800cb05a7a0100d98053842cc026801a90800f0603c5db4b540d00168 else if i<184 then if i<183 then 0xde770454005e27c0560897d040c05166103120194aa24011245080c20c01bc4055d00385048a86c21a88231431c7583 else 0x32e280337446304680306856a8000c80000e88f2a606a0323ad45006808007cc1144db3e10001498620087ec0693c2b else if i<185 then 0x1ea0c44105c5203d14880b45a44801c2c1854c019f4400788806c0b6702a830ba04bea020480c339810001fa26800702 else 0x1449c80b084082e1001ba40842000603f056028a1d10713900008281845dd20800c12a30400ee6180a1204c0009c0af1 else if i<189 then if i<187 then 0xc2801ca4812f1c502508474564200402e1d81e9035100f40984020c200a0b4023a400018404e2001d180ac51863e0b78 else if i<188 then 0x69a2a05828b0001e140160bec485e34926140fa5f58680d3010014d141860b80618c068207c0110037b2900d4c0140 else 0x1690c01650030fa180004006000226ccb0c42802058106318b0a2e0051c0040014400d6d400180805a028085f2650010 else if i<191 then if i<190 then 0xc326820705d00b0c21c30e43e200189c05c21600dd003084080c020f8280900182c3863de84a0f0284c3ac5045100b53 else 0x1c26c0b00c85157700bc0100c0714082d83b440077c071b0186a292448000c048606b034181160802c040070c9b466b0 else if i<192 then 0x1109464f81c5080090010c088c01f4f84818a47c0e800d8a182007e28a040199790be005e04a650034084b560c42b1e3 else 0x385c2a100056181300204a8bc9980c634380071867d01c22001877479900f804009060083868001f1f87751a5002a1e
private def w193x207 (i : Nat) : Nat := if i<200 then if i<196 then if i<194 then 0x3a1b8147150a1a0081dca18842200204d8274800859081c03801827e4189f5ec094821ae0134642a10640003ea040a8 else if i<195 then 0xeb61c481783f02f407ec0090007200940dd0f9b985007090c3a409e145663082308b0036000345582f0a17c2ffe0642c else 0x8041ed2050282ab02e43803ab802de0000080e040400943898658116d0851c0800182d7200780d7c51aa135db8026c2a else if i<198 then if i<197 then 0xdc0fc04a0b6e19842331de40233ff000343c9b11c0c17143b9501e20880180043e906ca801ad84743c1ceea0b8984086 else 0x748f28a8202b0130530ff2077865850350040eb08000a0071c60a30036e01870351314e09c0e043188840406aa002800 else if i<199 then 0x12ed000025535830009408a60808c097859040301936879218014008000042ea200c0030b4303c02b00417e000b00602 else 0x1bfcc3f00e1fe7854014300200060072ac000060060b796b03b5f560923c0dee00448805018100a82178210813150604 else if i<203 then if i<201 then 0x28046480080776006628c000200551181594300000408406c8328c1c088542b447b09bbdd463030200100e006202f3e else if i<202 then 0x7e2e802e001d12e743ed001e03e5c41c3ac10b003011adc00298f902e680148003380b70a01c841573e62038352089e8 else 0xc0002e3c80040d8cab0c11a9700000085a281507864588114c04091856d8b830430070c5a1800d0041fd0002380076c2 else if i<205 then if i<204 then 0x138b801908020284d6b07c1d581600c000c78ac2b01c0603e7c361005000c4d2d1c0044543f0c36040d2e00140703110 else 0x198627c394d0580000f0a0077d820542d9209761e510643ce4029c0140449980388a50c0a3cc1c9f81000078801fc16d else if i<206 then 0x3094b024027c31c381c800c0c8e1ccb065050000c02ca000456d3a2000003f1c3c1ee021b053e6c46105a43c051d0a4 else 0x64400504502498719192863d17850b4001c0a0b94513301860303838d04da2018342d0da148ba9d9609761963b1b8007
private def w207x221 (i : Nat) : Nat := if i<214 then if i<210 then if i<208 then 0xb81c03927b301041f617821dc0502303c0c0d264391a091a10055c143c4468002a87613e3081806ba631a03834408000 else if i<209 then 0xd0ecb1e802c681100040d80160f51005102a00140603a62a28142520d8802021ab40ba6008004557028001020ec6ca8 else 0x6b44a5208c808e0205000206028a1d6a4640100109978e100000801a8910818059000008808001180d000f07d375622d else if i<212 then if i<211 then 0x1260f840009e200a0463e181801004643167225082e236050038000353c5a05d380131a8fe806861960137d02d00792c else 0x850048e143075eba808800ebd34d8e2e0d8a2000563c47b87ac380208008358c0800884908100c0003201f080ac7037 else if i<213 then 0x43b021c00aaa000400030400b73020a88000e07fc1078998043b46fc0000fdc0120a4a00684ebd41063b6005c6640 else 0x80cc8038dc11e31340b8a28000147d0586001a640a39080a86145814402e63002e201c14202c17db0dd20202be07002 else if i<217 then if i<215 then 0x404012100140023e3203ab40230620a31c2100083200666b050808540d39c183180e540042460005b1a01aea00fc4a18 else if i<216 then 0x7001a09c0e10a1913f1812980000380a8d07402607189190cc0808e89da0f902026000004072f0b8201843c0205c2100 else 0x459e2f0045048401c00108b0b0637500302c8c09d06a7181080002d481c6a751d86042844802275951c6184406530030 else if i<219 then if i<218 then 0xcc06c0d6b606e38523000986040c03b290f00d5e01402084046030636020e3800300285a01004002d63da1e204051401 else 0x444008b051400005e0026000417e001780801725d030745932814e400128d58c2f10303740f20220200315c1827f81fa else if i<220 then 0x7289430021218010e20000a88f80190407f001403643c122f3335000002a1801820064034089f080010f82d14688002c else 0xc721081520064740400048320ec116060e2408100020633946a140055bb812e42086c38000f901b81701ac6081c0080
private def w0x221 (i : Nat) : Nat := if i<110 then if i<55 then if i<27 then if i<13 then w0x13 i else w13x27 i else if i<41 then w27x41 i else w41x55 i else if i<82 then if i<68 then w55x68 i else w68x82 i else if i<96 then w82x96 i else w96x110 i else if i<165 then if i<137 then if i<123 then w110x123 i else w123x137 i else if i<151 then w137x151 i else w151x165 i else if i<193 then if i<179 then w165x179 i else w179x193 i else if i<207 then w193x207 i else w207x221 i
private def w221x234 (i : Nat) : Nat := if i<227 then if i<224 then if i<222 then 0x22e687dc00f2e8365860802b0e8c00b40090622080004002f00640400000ecb020089005c00202900180640e38002103 else if i<223 then 0x1803c038f00042a007f4153b403280c10470901070090e87bdc401800e3c800f317ad28000181c108181bc480a04302 else 0x20002020076282190fd7c04c0a06c00bad4b3028fb71750c5810c4de835c80e0bc661d618140032629f82b4201b834 else if i<225 then 0x6501c6c11e8da8a1118e028368022025680003b85c3414049503d140020c356510ea63016a00059a618630c10e28d48 else if i<226 then 0x13b007991504c187989e2e58088471c188fe1827009059037c0150066181000e0411fe141056181400010208321809ff else 0x1a6084c020307477709559800c681ac5a4120388001866208c103051e0c80f0618029c228a8341a5b02b1807201b0170 else if i<230 then if i<228 then 0xaca873b000001900f3702f4900c80290020104c2000026178c82058887a78e80012027d4e973833a07028036404b40 else if i<229 then 0x3039e100023601197808613ce0782ff8002141c0c6e70107a80085366a8fc5eceab98180dc496a14540700bbb20306c1 else 0xbe6e672381c7882e04a278274fde210c50101404006028ac104616484e1c184f7d4304000051d0ea800ec5a01b106008 else if i<232 then if i<231 then 0x2bca482f780025e000404479d6603d388c0010f47836000c2a1468036c0186bb3cb888360710331b0001c6009021965 else 0xbf4c6080c0620707805f83820820082577f9bd7a002c03f108780cc8e00140407f26700a2881de080040010181c5006 else if i<233 then 0x1801cea000a7160018c0078090880ca80c031a08064348b08105b00dac3620002002b2d4684a05005106110a0e014800 else 0x1c2098eff000000a0e146770147035614c71000180dfa0b20054d00c807010081017a147670000df2d518c6a16006000
private def w234x248 (i : Nat) : Nat := if i<241 then if i<237 then if i<235 then 0x182002000012a0008f5426020381844023670300310161600db4062086011d500040313aa80004a805230f226f130b40 else if i<236 then 0x200a6cd262f7c083c1d0001009413004800015c000051a091316981e424000f06e391b018f946028243f509da09e190 else 0x91a981845aa1800e18700d0d80709f4fdb190dc50e6fa76210020f0ed0900f82020180838004aee198581a824c0fc0 else if i<239 then if i<238 then 0x8366c661abc511c0da1840209e8606004df8027205201165a088cb00000c0c7c41c153c4e58140dc4980095c3b082580 else 0xfe0a100103f31c68000d642edfdc41600207000a0101600081802d1801381970289ae03c100a99f2601a04bb4a0ef003 else if i<240 then 0xe5422004070060f8cae056a38e381815abf58080404150610780168e00a030b7181fd61b0f9860c1b6906e00c00137 else 0x103974001690871a7a19b90020a07083241043232f01ea7927a2a7abe026320c5fc0087030c781f15c00eea10140020 else if i<244 then if i<242 then 0x828dad804e0c00e200023123985c000001c8645101c3804a82962360561a1f88c040180d1650c05c0230005400820618 else if i<243 then 0x8d13810026802c48380003e0030e22f880835320d3804003d0e7e3f02600cc280e814f7854063d02041d0201013d2c else 0x1816980060dc0c2438180603a4326d2828d703d710800980180541140188df35400806f9028000f3cab5003006200005 else if i<246 then if i<245 then 0xa070f5941000ac0ae78cb0aaac01c2233145de8e288001406005430206cdcef00203a23e084165008010226802414039 else 0xe09159930cc6b40c80a2481801a2803a8637fa8a448330dd63301e03c000218c80821018a272b8f86388000c71c22e21 else if i<247 then 0x42197aea1810806b00af095007010c30200754400a0cbde23e0180df01260e4304baa2b8c014585d8304102ee613140 else 0xf740284c0027c000d0c00008cc0052d408139601e81c04a9902e421c47c0500002600a300300280401474040400f48e4
private def w248x262 (i : Nat) : Nat := if i<255 then if i<251 then if i<249 then 0x2f00360048e8a10e0102b2280025401060b04390107c012c828a38c230f80101b81ec1036847b002c9e6bd0e2c004018 else if i<250 then 0xff8180f730ef420b93e04805b94ae8f8e00c008150805420093108faa424c7e08200001614480203cff0008e061c0236 else 0xf38000b8360060201d003c50400038428157080208010e6d3380830028202382264091380400826005981c24ea000cc0 else if i<253 then if i<252 then 0x3b6688c0e098103f46e05c30d280051ce0c21c0028cc2010028d800488609804171c3026582fe80001bfa00160f98040 else 0xfce0058063444e2a101c780043d0400079c0d36c02004604030e160c0c35007190e302339c89b8e08cc10c80289f7005 else if i<254 then 0x100c00000600c5b1c011bf4497243800ea081ae64094175416082502e19e0022c1d2885800c1ee170008d00d06100071 else 0x9be0140110000b8122698d7867a15dc00300d0044102042017362c03018011fc0d111cf8c104020aecb6385c1971d440 else if i<258 then if i<256 then 0x6372570b8420010fc31ad7c8407625400d31426d00fdd14809c008c3d0800331c54060102a81c39c0030667609e15700 else if i<257 then 0x69a040058168046200403b060666009462181dbb8323b029f38838a28e24800039408000208a90040046106354143c19 else 0x6cd3200b220000800003d40dd4411f95943a0d0c735cd150180a205c1104080b1ed04c2a9001c206f008718a07290f80 else if i<260 then if i<259 then 0x80002018e5688a8b405704078291808060c50c80481003c01bc63a0e0a0790019c600068188e42180415bc0bbde20045 else 0xc20a3fba02aec12a610018145810480cb0a859adc1a830198e37f68000d89e201c36010e04101c14802d9dac0114c0 else if i<261 then 0x3451c0a26810c02120008e38e100d8c000388030c0a06c18004180010a287d0817551087e10c051c514002bd333a3013 else 0xab8e10010d420d8630880e2ffc0600fa3001102600b9602d42e15c801f98f869ac800130b70e3b8ec0000141a8400a00
private def w262x276 (i : Nat) : Nat := if i<269 then if i<265 then if i<263 then 0xabe040a720297451c8030830007465532a42400740e02080f5665e400e125380c023c92228001d414818027442adbe40 else if i<264 then 0x9fc00001d8084606ba704a1b107c98800000c00038414c87202aa8ec041881c53819807aa04c00808cf01d4d87ac7485 else 0x804804c000c11101a300040183a23e1941e07a81f4cc0a1d9fd02ad20178080bb882c04840340400600614d3f0018087 else if i<267 then if i<266 then 0x1c03d8220140960d7800a0a050080705084d3c286175000ec0d54c4600400088c01770414970d310c203681a8f07805 else 0x141df10010060c4a04036550c4401c627ead001a0186f32a205d011fa01da1e003f05600ac600042e0844050191f09d6 else if i<268 then 0x16900118095ad43e307a8002e0022e9071308180c0c30e04601e06e07803a677341f0600c3319001203602b000148040 else 0xc07878e392681804c8d84a5b0a027096e49a81b3c5859b1401701c00380dd487a40801b46cccb0eaa08301f4a0b14103 else if i<272 then if i<270 then 0x3010e60c2813a037440c6400107a107854c0ee200743c080080084dc86819a80809080c0100e05a9fa188334c0000084 else if i<271 then 0x27d043aea025b3403fdca2c0a02c03020805000aa0000e0083b100a46c25204018008c46188c0004600a04341e746000 else 0x3fb03002ee001c71c7997008e580186c7033c016021886003400690c99c2e0013f1465730404019e04f80840891909b0 else if i<274 then if i<273 then 0x101c0e828d2000100400173182001100c720d002643b12b00ff501c0b98220c12115760a1017cb85a7000416a0b00a8 else 0x2874604309960601a982800c061f803c6005f8030a30069140e280200016b6b43c20e28106006018002ea8398403000 else if i<275 then 0x1831a200862e0aa8602001331cb205740980e0808bc80a2d0e8ce0b40142fc6a00220e10e280061071c04323fa610bf2 else 0x206030b106c3130010c06b93084045590160780c007600356081f0c800c00600031a0a2e1c401a0064070139981f802b
private def w276x290 (i : Nat) : Nat := if i<283 then if i<279 then if i<277 then 0x188f40c83db0436b00b4e1c08c2f70698839f74430000412971b401c00000006070048901a80320046b541fd18045f43 else if i<278 then 0x1074b01c19000341060602f6104c00c06801c04480f070b5b261cd8381070ae1b040d9c4761ec0bb5140a8740000491d else 0xd40b3b01800303c142007170890a3230d790e2001b9f4165c2b00087f93dc068037b410001dc089020fc620a05787e22 else if i<281 then if i<280 then 0xa050b8417a000478cd5400a71f0785ac8096bc37866806d613502838403805d540890e730782c35278050b814808409d else 0xf88208170518808a34028c10085a20002c0000008000bcc4c100b01438000ed5a2a3008fb4300e70246b9c213e603a2d else if i<282 then 0x4000289c8033e1ac26004430041a108c4420418400880b007c06e09800c86c619151ba030084d00004223900170141e8 else 0x185c0a00498000230a02403c0041d612c10b03626a05a047bf0a0110945b855c6a04208000d68d260801709c71e9a06 else if i<286 then if i<284 then 0x906017a845a0010d3a0134274b0cb03a12801d801a00380c17860b188125006008601000d9defa038bc10041c00dde7d else if i<285 then 0x8d878016f4064091b001c004005d6c85e964102a107c0c87d826c6c46cc7df4fc8a701d892b780d18000d40b78146e02 else 0x140803001105e2314201f2009962a85a501902e0076a252efc0618e060008f0a82e004d01420846c8378042404641770 else if i<288 then if i<287 then 0xc40ae900a000280e000060001c3230180020e4691703280000703023b827140c40005428000ef14352161a00ba0ce900 else 0x7e8280bc2030a065456920015000382306c0dc00c02551ed80503ae1e05e3ea80842001005817d080407911a1d0338c0 else if i<289 then 0xa00823125528e05fecbf1ac5228033006cc80e0758d0f3800ffa00ec4c5ab02901b77c012020408189f6080a03c065c4 else 0x60062a197c24fef8058c094502f01f000c4c8367e6400a06806c06706bc04341d1890006014191ed242342840239c912
private def w290x304 (i : Nat) : Nat := if i<297 then if i<293 then if i<291 then 0x481e1e0361c1d201f61bbc38000600a51a008085c2a00c410300e8dc0ac60030000050c54004000405e051810d6bd007 else if i<292 then 0x911c200086301cda0017a1c6200054218028030cc80030000accd34006c34016036020a00481d4f731e605fa008351a4 else 0x6690000715801b434813145a411c01a043763a003e2a447118038d06546e40038cb054b406da5628690070ad8703150 else if i<295 then if i<294 then 0xdc0180018000d9004442e02010007c0c5028800029c2802b12f600844e58729710cc38fb0808e9630600a2fc86003010 else 0x628803e587c9b840be0c31111f0b03185e324010400002008d7b0044057ce240def006230108851660201431c0052 else if i<296 then 0xf02482e05006013c0418d15b5e807d06d819063ed400258b15d140e287b84c3db8dcb0e8c4302f806106006006418002 else 0x2811d0c0c57a00020001a38b4e00401110802602840713700041801770074202100448647a080497400080015b07b50 else if i<300 then if i<298 then 0x168903d84118c10885e2f801407028b9de0003c032c03f181c300496d358c020081d8100150a1d407c806000ee72591b else if i<299 then 0x3e01d6207f80291b009b100048822916cae0d9100006e0366000021000501cd80980e070d64d4001e0823841a368571 else 0x6da1200000001e7005a1342e100b9ba052300030180c70146c07804d6136cc00988109cd93974404161802ac080c8cc6 else if i<302 then if i<301 then 0xa79400e3c003ca06249c0208ce0c8019b018e20140730e184a7188a160281805800d0070182a00a00a05de3018046030 else 0x4aafa8118400e6ac25e25c019c00d2100c0480c003100b7a050a0403a02f3e8c2098063802913e0d81d5145184020606 else if i<303 then 0x7110cd1a3a70387011000f400043b83aeb0770040062f56e800040803b06a306001580401e4034e58026401a18591015 else 0x21c01f984f0781d0020c8a847a89200009c01e60809408058050506136a55a90896203d6cc00381ba600f4003bb5d002
private def w304x318 (i : Nat) : Nat := if i<311 then if i<307 then if i<305 then 0xba4c84d8921b21d3b0d705a8cf0e470061386c41431c1003060c11318f00040ff4c000307c020442802e9c00030e6118 else if i<306 then 0x2624c08a0a90106a0054683a2b0223d80006a1002afaebdc42a0200382936708021688a203c83a542c600c3a001f512b else 0x5a8e01d8603ea008783008c006bf58263087230021ac1018000680e03045407140c9876b1f5eb37c015042815900d900 else if i<309 then if i<308 then 0x986180e00006df0687ba00171e39d8540204f74c3e0211f01aa03802c1871b100050209017200f980e2c09d1000b8db0 else 0xa78cca1d66db18a60e1008c1d1640ba6403080081ee024324003b9e0076822840264583d1001700d2804400c958b2229 else if i<310 then 0xbda1808280805b66ae02a018c460400a0317ac8008c000004a0142606001580885bc2000d40183905086d3016ac0aa80 else 0x90e006038038fc00004308010c8c27404002037127718c204b803d00843000001800018815423022e09091c1fe500ab8 else if i<314 then if i<312 then 0x2000051000006cd7e08801a00b40c0d407e4008043ac306c60302002ae001a6000780026080c05ac6004b82106004cb8 else if i<313 then 0x2453ff200c041440060073b69c6600801b80fe9028c15692c0000562a4b603c03d021c1f4c10001661908c04d0000158 else 0xd40006b7da00a80198c0d4008e0e3d080e160051d5ac8e00d463000fb2bd0028000e0a20a1d007db5a40417204c08405 else if i<316 then if i<315 then 0x1001061871f87500320c5091047000c1e949048d063345729018181d8a008070000020341680a7003813bec138555800 else 0x583080e0e400e834110654c88030310fb6291c462c0271e7c32839403c034101f115800014142ffa90394107400c4815 else if i<317 then 0xa91038ac1604ec6c007ea8301c703e141423046946200170a10001a1b020a8004023ea202005731864a03f5b98601a56 else 0x3fa228018000b0e8f8147a188183ba0c3c026c01c0c8ce200206042b78eb000800a0681b62ee803e001d0060105a8618
private def w318x332 (i : Nat) : Nat := if i<325 then if i<321 then if i<319 then 0x830032434a0200375e98c81d2a88101fce281c10df420cb06020c851ee18d0fdd8500b999430c0003645015140480e08 else if i<320 then 0x105990c0500289c620140280c000009f278d2c70ef540604607150047204167000fd913004060500501c00007c52b1c1 else 0xf55026800125c00f00000e30b80c35504028433930c38120a30cee40f40a43e000eaf006340a061014406000c01a87c0 else if i<323 then if i<322 then 0xc010f71411a0a5d10562713e013118180502e1c1b00250005c10b816c000828800085600df0a20430c083420169c0450 else 0xe300038005a6002a28d2883455e5e1e1f2044c0407c04b00005180153d98081c80359e80cb61a403ced002b006a7007e else if i<324 then 0x11e6a8bab5636810ad84001000800587780030190001988f80f4300000605a18300000556ec2a825909b81703c0 else 0x360491c0dbf0c01781f7b650100c0f44e684f91c0e011681b8a120000c51930382b162207022c146a00180000004 else if i<328 then if i<326 then 0x7c0040002a840b2b580382000c08d61c0a20004c05404c1f0205c01c0fc10031508417c04000109340c414003802c140 else if i<327 then 0xf0156180057c033a1078800463801e00861051fe03f0200794ebd830402d3000c000d84c40ae0000820428860804c7 else 0xd43365403240686d870d5580124c001e0a1918000024002c0225300b6100180c00c1ae108f064162502a6020007e503e else if i<330 then if i<329 then 0x489605222003100030e261c48080280380c7e3c0801516063d242860002c118597a80ec0038021de31c1c91b41cb4001 else 0xa010835fdcbe0200350310076435931ea105046000f458c0bb8012193000601003000040a86400180002f40e70f43c00 else if i<331 then 0x20e68400a20003244dce028603c00040570543cae0000004165724c3932f421d2180a060c7050d0bb000004ad5b0000 else 0x2c18000760082a008c3860600300103a9806308900180851e80eedc9398441a590a30d01d60a4623046133ac0c11e30
private def w332x345 (i : Nat) : Nat := if i<338 then if i<335 then if i<333 then 0x4202071501510380052468001c001bd674c01445c041ae20c00002588c390851aa7f7b4489b9872b71d0900f3f0a2970 else if i<334 then 0x97f750a6e4ac0c70cd022bc61c22027b81bfe18007070d91005a1d005030c006ac43fa18401c10083038c30006003191 else 0x8965f3c0610014ff85c851c00e40405b81ec1c106013f785145c06140106001348020604104000b80ed8f87e06b04006 else if i<336 then 0x180c03003740033190fc4340e23d40803c27102043a0a1c0a2b5c6c407790150ff42066de10628000040d40e3d014300 else if i<337 then 0x145004d794050c021d0c00a8400c2a09818062b0101c5003a87e80e060301c01ae0001403d1a78d3c023a04002200e02 else 0x15a24006a180b3c0a06b1342008097c04840fc202880402d54059e8fe1c0494010ce934001070182f3c87f301ee181c0 else if i<341 then if i<339 then 0x8000c45c0075200a2b405a06b5a084199e000080818b0a351e0604020a20420e2cbd801e10817da300004640e7e50f38 else if i<340 then 0x5c2034bc0769602000ae427f007d00b840c0c064c00865ed1500ae002010d4603eb40104b740875b81f87c3a10a57438 else 0x1c0895e1802511f4c5a04bc3000180137085007da1f40180080026e00094181160004611a04ccb410008f1cfd8941185 else if i<343 then if i<342 then 0xb9805b610125634c23e0be30fcb05a0ccef45b3948038400240020d68e1210562842f0e70d3c801d50001a400000001c else 0x14315a55c0080100030308fee030396180f401561c004766020870013c0fa84800035a00895ad8558000200d187fe1fd else if i<344 then 0x10018130e001ad000000a40035a187590c76a87d42c0d30080120f44fa8db60c01558058e80da401c98a221c60830ec else 0xd1be3301323ec05ee0390e20e856c00c0fe2802200005af840603500782f336003f142058d4a30087140ab0504b70501
private def w345x359 (i : Nat) : Nat := if i<352 then if i<348 then if i<346 then 0x180f03442e8028d0c095e86034a40bae0180ae02114343003802decfc07c90204cc5e02f509a04c0c12030020702628 else if i<347 then 0x70987100000005105c0cf4e040e00230e8005eb1fc428e00009d20b3018dc04c0445202037a10e19046a002b90c0 else 0x261201305024608008833b50402030420072ac0a0004c020001407862c608502800001b00b13504400a0c4687004147 else if i<350 then if i<349 then 0x1902b8c35c2d80440835414010015590898193e2e79cc3704003caa80408390258f9f1c1202245818000380058c36c0 else 0x1ed0280385c0000810c20000f98007006130bd800083d187004342b070f242be007d9a001401c84636404008200c8027 else if i<351 then 0x180a230ab006ad098323f9b8845020a01f19141780e38890b1018903604e0065480106185508004000c4187c0582059d else 0x80ae8131cc3dbe500b46f47da80101221a0a800c803968082c05b023126002d620921e7a05147f001ec000cea003657 else if i<355 then if i<353 then 0x100070502185fa68a8060700091052658242065c00050100178bde00328230002fd055cc0021a041c6213a0000be070 else if i<354 then 0x2059440101e01a10056cccd003dc00a46384f00281c0616c486281d0211403a18013006558121240bc483104a72f900 else 0xa2082e44003813b23860413f1c2d463ab02a004027400a0022d04612d1007817e0585a190001f021004508580a4db2f0 else if i<357 then if i<356 then 0x2014091b5a85724c4fc6e002580061f8144e006069000b8ac54169658106f0607e57180000a0010012c6b002801a000 else 0xba0eabac0b21010a2e030072080017047b78e3de00168100800a1901fac6107a19f80060540fb6800000ec5cf4d4fbc0 else if i<358 then 0xf4451870681d400d78e1e2861840c71c0432002419ec0eb40c800600aa04d2bf58db9440403030080d049002fb045138 else 0x7830800100c001880301c400a240900eee040381a34833060300ad012c71f82d400a5240a0820003da80300400c06438
private def w359x373 (i : Nat) : Nat := if i<366 then if i<362 then if i<360 then 0x98f96cc2820512f900140288034140003e870c764032082c070007346cc8120c589a8c6a0c00f4618a18e030d843e else if i<361 then 0xc02f030047200922596d101e618602f042800805000268006004005170b94358a0366d400410b46c0314417b152 else 0x161e230584c037082860d01102d1431b0000340c32597b70044028fc5210400005b03720f50cd5cc0180a0460020223a else if i<364 then if i<363 then 0xc8a20680b001420064c17c4e290000080a0e18e800800860088900c51c0c98404fd80060700181820060902f0600a23 else 0xdfe00503860b0727c0400828410213df080161a00b03004102dc20018ac840514000acd942014060368400380000ba10 else if i<365 then 0x48b9bf1844001f8ae08f0a00136b6d8f4592e0015001480009e8ab408c2b79b814800105205b07760b2a610210ee4 else 0x148ce4a1f084d80f00803a296441810751f06001f6f08d00d007020160320237c878008a02401f0000010a00323447d1 else if i<369 then if i<367 then 0x1a2301800006200c3c07aca00830001d4c0003204c201052254100e8001c000275c0611000e0643640762b39d2c0e30 else if i<368 then 0x16d001030009c84a3278008a4b96c1040ec2c30c0190014500883003b026008000b855ed00215012aa58043407bc4216 else 0x9c3740000e062260c24051f300361c70000600020308018060c6a00a00a50007901042000e61bedea043c88bb69e01f8 else if i<371 then if i<370 then 0xc327c2600418e5b60360643e000687a6b785819a0000617f818000836000d0700092080a007805c00708d0660063f14f else 0xb10c407ad420818a05000c01005038658cc5df00800a31d01f40ee01002fa30e7d52141d080831824a20a300c5080b42 else if i<372 then 0x100a983c32b1600081a9854000042d0200814000001de0000c50c136d206081a02e70f00148c1dc011d0813d017c4000 else 0x3b8414002807006060097500700ae01600002436000500013cd0e30e8640061d006e6943bc000060420281c0808302
private def w373x387 (i : Nat) : Nat := if i<380 then if i<376 then if i<374 then 0x4430180c4a00a00404000e008150c31f4d40140a17a200438070f8020ae842058320200890042ae20c309809800e8e7c else if i<375 then 0xc40000000c402ee40b403832ee91404e1018405c00538a00000006a060066380c0558b84a408b70c3c070801c4703a45 else 0xc18a188390c0a30116278038002085830620170086e28d0102a81c6180081001454000081e7e00bdb0a983b8f40017c2 else if i<378 then if i<377 then 0x88138827c00a03f0012802a8304361c0d441280fd2189a7680ba9002827004a0620016f1631a6b5c010083ad41ca080 else 0xf7888d0154c9170006a1b0160841bba001e001a580029dc80b85b0ce07638046a00298022333460cbd086310060000a0 else if i<379 then 0x141d585c0180e25202818a061a8390138a18686070a443b4a20038e28c020186f80202f6a36a010101c2010e460071b1 else 0x2d030080c0e9c12180287424e0007aa8037fe07170000b21fbf85156080a01040004c0f4070985040f8bc6838800d12 else if i<383 then if i<381 then 0x5bc0636c00000c0a027c006d186123000e1d40442852266c12ff2880335b9071b8030a301c16775c70000987ae801706 else if i<382 then 0x38771ac388294b1d46061540151c22273888000001902060c0004d801a0b10a03cbc698390e05aa606d5cd52c0706ee else 0x101802958284cb824428480020013e000380551802c20139a503203c0048000c2a0083c0101010002004e8003e00040 else if i<385 then if i<384 then 0x11e3730200011e50c81c50321e24031bb4a8618b83036e286c7c001ea013a10a180360351c0496c020717028076a9001 else 0x490e141c0003800130148fc07c000210302d948014e9221800528020000f4400080d3af0608073803228157e20b23f44 else if i<386 then 0xc2e400000e248180c01800c4003dc00005cc1c4a000331980008ce2d870d8122006f366c08e025182085802b60029 else 0x8e2400050486302031426ff9c002acafc28000c1703864c8d06a8000420002f8502c403101180748410010fa5800c01
private def w387x401 (i : Nat) : Nat := if i<394 then if i<390 then if i<388 then 0x1260e2100a2899c1745e2367f1cf88128636440ec0dc001001f644c08020a44a001c7a02600c3d168c0700261049e0b0 else if i<389 then 0xb0704e10e0000e5007040556429c100008ead546408c0800007082c1a83800300401205f01315d4184e62d04062e6010 else 0x374e2ae44f03c66000e80100293e0002602172994e08217802e0a4b3e01f100400a3f8200961040de0c70002e0675050 else if i<392 then if i<391 then 0xe35070237000004449039578e070c01c39440c3877a2c16449a3db08c8056780030004bde200c5a200008c2bc0969a67 else 0xfc31311a8ac275c00080620008080008902de387cfa023807c8e820075805900047300e23a000a620040828140e3fcc5 else if i<393 then 0x3d92a3800021f9f0f689803c06e2107600010a1e8281a0180402c830048c374220415e544b80210fc012e0609c6887 else 0x1a00002075189408196c05010350070cb54020615013c2c1c85e081c0865d708048077f0f041800184854e8038a058a0 else if i<397 then if i<395 then 0x403e181100079407808800c41a0c0320ae97f00402630d47b6ab9081202861598183861f0114000000d1142080190140 else if i<396 then 0xe0001b0b0000029d2ba86cf6384dce038a0595843c1c3dc000bf6c020887770540e00c0694400001814214080d615d48 else 0x2072019844c0012a3401ee0408869a19c54080e144f3c6b0183205580e5112622c1a4a80dc602d0d8343000e2aa81106 else if i<399 then if i<398 then 0x600806780df80bc62d1e0538da0e3800379e0b003e685c00fdfc478388d6cd520814b44200095e00020df20c62782342 else 0x10f100165e3ffc661676c0007e3c35000e82e280d4200038803c008022ba190f0811c5b30c52281d600054415e01fbb0 else if i<400 then 0x40a11022d1c0ba01a89300200401854c2586a202000f0000036137e010ad003c0060618e0f8070b2001209ce37850968 else 0xac49f6480a265904058a89c0d2f030963200d402f0ac3560a00c06e044071b0cdf952fd86e0803fb000152752b9c6340
private def w401x415 (i : Nat) : Nat := if i<408 then if i<404 then if i<402 then 0x9a9d83008400af0b0040003b010dd47153300f01a8169141800fc0d400382c089081aa34eb40340d41005489470394c9 else if i<403 then 0x344e065851c00000020c076a3c6543038ad82048054400c31e483280000208f1401402d8a0ee3409800040b1701c71aa else 0x8000831aea630b8a68350dc412d8930966531c4680e02c03a280bc62e000000abc5eec57a030fdd21dc30f0830d2023c else if i<406 then if i<405 then 0xa1dc596040d8c000100c2e3862ce430000061ad004fa0f1888e804881800100004080000e000c02000006103c20c2637 else 0x11804482bc25c444044c0021038008b467531d0e4419bc86d000c5718d85d041a0ab28c6c25c782000c8c85a301a311a else if i<407 then 0x5028030f485800c0c100641d012f4b0c20142072c030026a004040101514043878013000194a810545e231da3c6b88 else 0x5c51001c06a0000b530b8407c801e9401187a889a0006440048c0ae0891ee0012dc88027107ab810b80038100ac361b0 else if i<411 then if i<409 then 0xbc02227c0001d8c029040c079a4180059138818018e07c0210800563f090a0b208722e0818338f50060181ca01018081 else if i<410 then 0x83e02c0000c0838a6c4006004311c78e5e00808bc00048c146c104000a05138efa600084f40800200028e807c0b6f987 else 0x207c40a3703c49818e6fecf0c6c0778c56306f0800022078148fba55e745710030195fc0038ae31d440501a000078ef5 else if i<413 then if i<412 then 0xd0400018020b0051938e1083d04e18080dc0c886aa36212c01b02000562d028d00003400500e0041f03b78020ed863c6 else 0x7042010e0a0a63c6dc10b0a21000140aa583102e400080018184760803008014380906b8083004e1302c414219c626 else if i<414 then 0xa3402c6060e41e8083202388a00c4018085f0180041481d400b0200000381acd176041f80001800155a84585601c1b97 else 0x20144748e03157130f469c04fb800d800000dcc50120000182c04016d9c8978295cfe18200234b78026b30003833510
private def w415x429 (i : Nat) : Nat := if i<422 then if i<418 then if i<416 then 0x9a930118a30213800cf8099640cb0e3742854d1b00100280a06000180c800080502c4238a0000004008028406880710 else if i<417 then 0x82084ac3882903e0f1139c05302810001140a00800d85e82003b237b843d907d00080820029800030165fb8820a00400 else 0x8805ea1c0a231e961d15c0d803523400d0100d8d90430cc6401910128de019020500579080213160201858602c80a781 else if i<420 then if i<419 then 0x2860900400048de060a003a43d0400ab1006114331599c298f120708d00204830000cdaafb2300210421c0e04160db3 else 0xef95fcc3d003018805999e000108230031c6800b80000b3023453c8102000c83b0ac010061911811e21016040016d035 else if i<421 then 0xa0e4180260e0bb80d1d4069412c2d6e48478102207029200116000b1fe0acf90573831171d9394147638833002b68898 else 0x261987025d5f00302038e601c8e2910217109801104300b3a44edd920a8e12b446c7d10000011a290061c5d78630003 else if i<425 then if i<423 then 0x783000210700bc01803404fdd170030036000cc22f08103c1404800402ac807734580a86c03185c18165022b180038c9 else if i<424 then 0x30c0a91196810a310300b0280f8108001283bd1c0005185d0005e001b81861b098060312117d41dc00086c05028748 else 0x81080c030014561801b0400004e5003568810a0c6100006a6170940a98430900100010e36cc76d013003d0101751b5 else if i<427 then if i<426 then 0xe2f701940b720000c50181010380d80287a0087cec079184002f501055e86c004104063e1a0141c10400f58e0ed0328f else 0x8839a00050c0b0f6f30c289c03c08c0c29828a57808760028c24582000080010bc0e02404010e4b02009f000006998 else if i<428 then 0x80000028300718080de45e0701090b8000e3b0201498201363f2058012441926400031425fef80218e94e00a18860e00 else 0x1000b80000e80f0496a30800900028a300004055c0e8092e02b033a8303dd90bc58380327a0a281421e02025789001b8
private def w429x443 (i : Nat) : Nat := if i<436 then if i<432 then if i<430 then 0x71a7b81388050298860186266031cc404028be000028880666083e43b8064061545c5a98010a301b85c319a187081c18 else if i<431 then 0x301d0b4838708046b742200150e25e7000092803517801b1c0a00004c050800808e01184d328411edc09400a58a0003 else 0x8041b8003170202001c00522097006480e0210616836d0003467900c20000081800401bbf85414183000cc1c001800f3 else if i<434 then if i<433 then 0x416b5902300c8c1c02a223c0800100d460269b006c0f10844e80c0a63c411e675f580244144e10dd8023104f42f20180 else 0x123cfa1e0110040a861f81360c0a16c301c00fe790cf7a00f92a44587182004a750f219132ef4211a019ea8653467a60 else if i<435 then 0xb78598ec1001c60505a0016871da054280a0401a0114b63a83801f006c07c605defc0287c0381501040663500241e1e8 else 0xa00e09020be8b8082a1080058229a8ea01e00a6099030018028a471407801b0bbc9a0ec7c00815dc2e00000a200440f2 else if i<439 then if i<437 then 0x544d072470206080021a91ca0b2185a030106005a89c21485a36040600036c0ec029002878080604026ea08037005404 else if i<438 then 0x640d549800134056750020020c34d81202c0918d06820160008245006182e28104f42fa0adb0901a4a08002c07606180 else 0x740128ef8e024b51b87c08007287080006e503ff20138030001052f4329fe300c30c87450110c1df80440030822002ff else if i<441 then if i<440 then 0x1aa0870100002340f282f002903052340c300620941a8006c007b901ad0c14002d9030010280e001bc9db87000dc0410 else 0x2038746145000e04ca2858a208c014248009bc00108004005268038745610412728d43d06bc66850000c0603e00044 else if i<442 then 0x406198c00a5b6ec1b862f01d018828a01f251c5fa8016910e3aea840aa31001a10c2008006c0083c06001b11f8630c00 else 0x101c220c009f145c002006093b8059c198030c00c2d15202200001b8201700cc800203dc06b0c8d628ac5024898
private def w221x443 (i : Nat) : Nat := if i<332 then if i<276 then if i<248 then if i<234 then w221x234 i else w234x248 i else if i<262 then w248x262 i else w262x276 i else if i<304 then if i<290 then w276x290 i else w290x304 i else if i<318 then w304x318 i else w318x332 i else if i<387 then if i<359 then if i<345 then w332x345 i else w345x359 i else if i<373 then w359x373 i else w373x387 i else if i<415 then if i<401 then w387x401 i else w401x415 i else if i<429 then w415x429 i else w429x443 i
private def w0x443 (i : Nat) : Nat := if i<221 then w0x221 i else w221x443 i
private def word (i : Nat) : Nat := w0x443 i
private def cell (i : Nat) : Nat := (word (i/128) >>> (3*(i%128)))%8
def keep (p : Nat) : Bool :=
  (cell (0+((p*778336783)%1000000007)%18899) ^^^ cell (18899+((p*22341340)%1000000009)%18899) ^^^ cell (37798+((p*146625205)%998244353)%18899)) == p%7+1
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
end PP77Admissibility

def excludesComposite (p : Nat) : Bool :=
  if PP77Admissibility.trial p then true else
  if PP77Admissibility.extended p then true else
  if PP77Admissibility.keep p then false else
  Core243Event.fermatReject 128 p 2 || Core243Event.fermatReject 128 p 3

theorem excludesComposite_sound {p : Nat} (h : excludesComposite p=true) : ¬p.Prime := by
  unfold excludesComposite at h
  split at h
  · exact PP77Admissibility.trial_sound (by assumption)
  · split at h
    · exact PP77Admissibility.extended_sound (by assumption)
    · split at h
      · cases h
      · rcases Bool.or_eq_true_iff.mp h with y|y
        · exact Core243Event.fermatReject_sound y
        · exact Core243Event.fermatReject_sound y

def choices (present : Bool) (s : Node) (lo hi : ℕ) : List ℕ :=
  let ps := Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes
  (ps.filter (fun p => !(excluded present).contains p && validShape s.parts p && !excludesComposite p)).insertionSort (· ≤ ·)


def smoothList (choices : List ℕ) (openPrimes : List ℕ) (j : ℕ) : List ℕ :=
  choices.filter (fun p => valuation 3 128 (p+1)==j && !openPrimes.any (fun r => (p+1)%r==0))



def after (s : Node) (p : ℕ) : Node :=
  let k := valuation 2 128 (p+1)
  let j := valuation 3 128 (p+1)
  let d := (p+1)/2^k
  ⟨(s.openPrimes.filter (fun r => (p+1)%r != 0)) ++ [p], s.parts.erase j,
    s.denominator/d*p, s.twos+k, p+1⟩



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




/-- Every genuine state with positive gap has a genuine next choice. It passes the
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

/-- The finite supplier list contains the least genuine remaining prime.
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

/-- Interface for a finite certificate at the C++ floor and horizon. A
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

/-- Sorting and interval facts plus completeness only for future primes with no future child. -/
structure Catalog (O S : Finset ℕ) (es : List Entry) (C : ℕ) : Prop where
  order : ordered es
  bounds : ∀ e∈es, 2≤e.p ∧ e.p≤C
  cover : ∀ p∈S, p≤C → used p ⊆ O → entry p ∈ es


def smoothList (es : List Entry) (j : ℕ) :=
  (es.filter fun e => decide (e.spent=∅ ∧ e.j=j)).map Entry.p

def smoothFloor (C j : ℕ) := max (C+1) (2*3^j-1)







/-- The smallest retained entry is a lower bound for every future prime: the actual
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

/-- Connect the executable node to the actual finite set of unexpanded primes. -/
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

/-! A faster rational upper bound for each of the four remaining distributions. -/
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

/-- If some ternary factors remain, any multiplier smaller than 23 is 3-smooth.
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

/-- Use a child in T whenever possible. Every starting vertex then has all its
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

/-! Bounds for one edge with a certified lower bound on the height of its parent. -/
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
def table : Tree := (.branch 620677663 1098122019 1053825597 (.branch 10682911 20475580 19309697 (.branch 786431 1507327 1442226 (.branch 144383 209185 206877 (.branch 24571 47095 47095 (.branch 127 244 215 (.branch 7 9 9 (.branch 3 6 5 .nil .nil) (.branch 31 39 39 .nil .nil)) (.branch 18047 33885 33885 (.branch 8191 10765 10765 .nil .nil) .nil)) (.branch 83471 159987 159987 (.branch 56767 108804 96121 (.branch 35327 56036 56036 .nil .nil) .nil) (.branch 131071 251220 251220 (.branch 113647 217824 217824 .nil .nil) .nil))) (.branch 524221 1004757 976136 (.branch 288767 553471 553471 (.branch 262111 344488 340036 (.branch 196583 369095 369095 .nil .nil) (.branch 288751 553440 553440 .nil .nil)) (.branch 445183 853268 853268 (.branch 393143 753525 753525 .nil .nil) .nil)) (.branch 576703 1105348 922725 (.branch 576671 1105287 1086288 (.branch 524287 689063 660745 .nil .nil) .nil) (.branch 786271 1507020 1486376 (.branch 770047 1475924 1311932 .nil .nil) .nil)))) (.branch 3079627 5902619 5902619 (.branch 1155071 1832182 1781314 (.branch 1048447 1377959 1321330 (.branch 909151 1742540 1742540 (.branch 908287 1740884 1547452 .nil .nil) (.branch 909247 1742724 1549088 .nil .nil)) (.branch 1153343 2210575 2210575 (.branch 1048573 2009765 1786458 .nil .nil) .nil)) (.branch 1816543 3481708 3094851 (.branch 1816063 3480788 3480788 (.branch 1572607 3014164 2667669 .nil .nil) .nil) (.branch 2306671 4421120 4421120 (.branch 2096893 4019045 3572485 .nil .nil) .nil))) (.branch 6152191 10337928 10316338 (.branch 3633151 6963540 6868149 (.branch 3145721 6029299 5693240 (.branch 3145327 6028544 6028544 .nil .nil) .nil) (.branch 4194271 7420634 7254955 (.branch 3636991 6970900 6970900 .nil .nil) .nil)) (.branch 7273087 13940084 13940084 (.branch 6291437 12058588 12058588 (.branch 6290681 12057139 12057139 .nil .nil) .nil) (.branch 9239071 17708220 17708220 (.branch 9226687 17684484 15719541 .nil .nil) .nil))))) (.branch 100663097 192937603 192937603 (.branch 33554167 64312154 55454791 (.branch 29061667 55701529 55701529 (.branch 19396213 37176075 32827283 (.branch 16777183 32156268 28583349 (.branch 12581357 24114268 24114268 .nil .nil) (.branch 18480127 35420244 35420244 .nil .nil)) (.branch 25161727 48226644 48226644 (.branch 21344767 40910804 36255332 .nil .nil) .nil)) (.branch 29094283 55764043 55764043 (.branch 29092351 55760340 53529926 (.branch 29064703 55707348 55707348 .nil .nil) .nil) (.branch 33548287 64300884 64300884 (.branch 29094431 55764327 55715962 .nil .nil) .nil))) (.branch 73814287 97013063 96047506 (.branch 49217527 64685892 64685892 (.branch 49211527 94322094 94322094 (.branch 49209343 94317908 94317908 .nil .nil) .nil) (.branch 67108351 118730160 118730160 (.branch 56983477 109218331 109218331 .nil .nil) .nil)) (.branch 98554111 129528260 129528260 (.branch 98435053 188667185 188667185 (.branch 77585077 148704731 148704731 .nil .nil) .nil) (.branch 100650623 188976680 188976680 (.branch 100646911 192906580 190264024 .nil .nil) .nil)))) (.branch 310377607 594890414 594890414 (.branch 197096191 377767700 377767700 (.branch 116391713 223084117 194691593 (.branch 116372917 223048091 223048091 (.branch 113967103 218436948 194166176 .nil .nil) (.branch 116391047 223082841 223082841 .nil .nil)) (.branch 196870111 377334380 356302627 (.branch 155170303 297409748 297409748 .nil .nil) .nil)) (.branch 232479151 445585040 427761638 (.branch 201326143 385875108 385875108 (.branch 201325001 319343105 319343105 .nil .nil) .nil) (.branch 310339423 594817228 594817228 (.branch 232783871 446169087 446169087 .nil .nil) .nil))) (.branch 465534463 892274388 892274388 (.branch 402651967 771749604 681791061 (.branch 402650111 771746047 771746047 (.branch 402603647 771656991 685917325 .nil .nil) .nil) (.branch 465042943 891332308 891332308 (.branch 455262133 872585755 872585755 .nil .nil) .nil)) (.branch 465567743 892338175 892338175 (.branch 465566707 892336189 892336189 (.branch 465564191 725964501 725260241 .nil .nil) .nil) (.branch 591291907 1133309489 1133309489 (.branch 536866807 1028994714 1028994714 .nil .nil) .nil)))))) (.branch 12882796543 24692026708 21948468185 (.branch 3153731551 5579678898 5579678898 (.branch 1576865791 3010566076 3010566076 (.branch 930955231 1564344863 1561077767 (.branch 805300007 1543491681 1368297357 (.branch 805203967 1543307604 1543307604 (.branch 682840063 1208101650 1208101650 .nil .nil) (.branch 805300003 1543491673 1543491673 .nil .nil)) (.branch 805304831 1543500927 1543500927 (.branch 805300211 1543492072 1543492072 .nil .nil) .nil)) (.branch 1073733343 2057988908 2057988908 (.branch 931135487 1784676351 1574366068 (.branch 931021823 1346562637 1346562637 .nil .nil) .nil) (.branch 1574961151 3018675540 3016384449 (.branch 1182728191 2266895700 2266895700 .nil .nil) .nil))) (.branch 1862267423 3569345895 3153287170 (.branch 1610407423 3086614228 3086614228 (.branch 1610283007 3086375764 3086375764 (.branch 1577046271 2015114679 2011912850 .nil .nil) .nil) (.branch 1610600063 3086983455 3086983455 (.branch 1610416127 2554453167 2484642025 .nil .nil) .nil)) (.branch 2147477503 4115998548 4115998548 (.branch 2147205121 4115476482 4115476482 (.branch 1862268607 3569348164 3569348164 .nil .nil) .nil) (.branch 3153539071 5579338357 5579338357 (.branch 2147483647 4116010324 4116010324 .nil .nil) .nil)))) (.branch 6441271103 12345769615 12176649483 (.branch 3720347647 7130666324 7130666324 (.branch 3221200127 6173966911 6173966911 (.branch 3220676611 4115309003 4115309003 (.branch 3154110403 6045378273 5347365981 .nil .nil) (.branch 3220827647 5882206323 5870875711 .nil .nil)) (.branch 3646942591 6989973300 6869822090 (.branch 3221219327 5109520312 5109520312 .nil .nil) .nil)) (.branch 4730212351 9066240340 9066240340 (.branch 4294148101 8198425428 8198425428 (.branch 3724530703 7138683848 7138683848 .nil .nil) .nil) (.branch 6299826583 12074667618 11828245830 (.branch 4966041727 9518246644 9518246644 .nil .nil) .nil))) (.branch 7448428543 14276154708 14080590945 (.branch 6442432511 10219030880 10219030880 (.branch 6442431487 8467195668 8467195668 (.branch 6441664507 12346523639 10927221468 .nil .nil) .nil) (.branch 7447641847 9788329284 9782991343 (.branch 7440687103 14261316948 14261316948 .nil .nil) .nil)) (.branch 12599687167 24149400404 24149400404 (.branch 8588877823 16462015828 16462015828 (.branch 7449083903 14277410815 14277410815 .nil .nil) .nil) (.branch 12879921631 24686516460 24672238544 (.branch 12614156287 24177132884 23170089890 .nil .nil) .nil))))) (.branch 103058112511 182333583674 182333583674 (.branch 29790568447 39153318530 39153318530 (.branch 19861779967 26104053671 26104053671 (.branch 14881390591 28522665300 28522665300 (.branch 12883310591 24693011967 24693011967 (.branch 12882804607 24692042164 24670626689 .nil .nil) (.branch 14568387991 27922743650 27352891739 .nil .nil)) (.branch 14898167743 26358296776 26358296776 (.branch 14897119231 28552811860 28552811860 .nil .nil) .nil)) (.branch 25769730043 49391982583 49391982583 (.branch 25229852671 33159234939 33159234939 (.branch 19864184671 38073020620 38073020620 .nil .nil) .nil) (.branch 25769752831 49199839387 48715423160 (.branch 25769730047 36650282733 36650282733 .nil .nil) .nil))) (.branch 59592595423 114219141228 112624139509 (.branch 50465480671 89285081187 89285081187 (.branch 39723540991 76136786900 76063194219 (.branch 29796335551 57109643140 57109643140 .nil .nil) .nil) (.branch 51539607551 98784247807 98784247807 (.branch 51539200463 98783467555 98783467555 .nil .nil) .nil)) (.branch 79456738687 152292082484 135370739985 (.branch 68718952447 131711325524 131711325524 (.branch 59592671231 114219286527 109650515065 .nil .nil) .nil) (.branch 100931600383 176870614005 176706996415 (.branch 100797496831 193195202260 193195202260 .nil .nil) .nil)))) (.branch 412249747423 790145349228 790145349228 (.branch 206156853887 395133969951 395133969951 (.branch 137437872127 263422588244 227142830581 (.branch 119017570303 228117009748 202770675331 (.branch 103078428671 197566988287 197566988287 .nil .nil) (.branch 137422045183 240815774416 240815774416 .nil .nil)) (.branch 206116487167 395056600404 395056600404 (.branch 201595027327 386390469044 386390469044 .nil .nil) .nil)) (.branch 206158430111 395136991047 395136991047 (.branch 206157807103 395135796948 395135796948 (.branch 206156857343 387070017869 387070017869 .nil .nil) .nil) (.branch 274842779647 526781994324 505710714551 (.branch 238370684927 456877146111 456877146111 .nil .nil) .nil))) (.branch 2199006445567 4214762354004 4214762354004 (.branch 824633720831 1580547964927 1580547964927 (.branch 635655159511 1218339055730 1169605493501 (.branch 412316045311 790272420180 758661523373 .nil .nil) .nil) (.branch 1614905606143 3095235745108 3093445556707 (.branch 1099503239167 2107381208404 2107381208404 .nil .nil) .nil)) (.branch 26388279066623 50577534877695 44957808780173 (.branch 8796067856383 16859130058068 16859130058068 (.branch 3298534881791 6322191856767 6322191856767 .nil .nil) .nil) (.branch 2305843009213693951 4419532434326246740 4358990894129996784 (.branch 70359751589887 134856190547284 134856190547284 .nil .nil) .nil)))))))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem correct : checked table=true := by decide +kernel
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


/-! The charge is attached to the root prime. Distinct roots can have the same certified path bound. -/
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

/-! The guided prefix and chunk proofs are adapted from the registered
37/23/31 two-and-two certificate. The candidate catalogue may retain
composites, and any rejected candidate must pass a sound compositeness check.
The original cut uses the unshifted weight when the parent estimate is
disabled, including states with an open 19. -/



/-! Bound all dyadic rows formed by adjoining any subset of later prime suppliers. -/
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

private def B0 : Cache := (row 9017 45 [2,4,10,16] (row 6007 53 [13,29] (row 3547 43 [9,25,33] (row 3061 47 [1,33] .nil (row 3337 45 [1,5,9] .nil (row 3407 40 [2,6,20,26] (leaf 3371 35 [30]) .nil))) (row 4699 54 [1,3,15] (row 4331 39 [6,30] .nil (row 4513 43 [] .nil (leaf 4583 34 [4,6,12,20]))) (row 5969 46 [28,36] (row 5843 33 [2,4,6,10,12] .nil (leaf 5853 21 [7,14,16])) .nil))) (row 8191 54 [1,5,7,37,41] (row 6143 51 [2,8,12,14,38,42] (row 6121 49 [1,7,11,19,33,35,37] (leaf 6091 49 [5,11,19,23,29,43]) .nil) (row 7067 58 [14,20] (leaf 6673 43 []) (row 7103 44 [2,4,34,40] .nil (leaf 7747 37 [1,13,37])))) (row 8977 50 [] .nil (leaf 9007 41 [1,13,25])))) (row 18013 46 [3] (row 15607 49 [5] (row 12241 47 [1,3,5,7,13,17,19,37] (row 9397 45 [1,9] .nil (leaf 11651 37 [])) (row 13627 33 [1,13,17,25] (leaf 13561 49 [7,19,21,27,43]) (row 15583 42 [7,31] (row 14207 40 [2,6,8,20,30] (leaf 14171 45 [6,26]) (leaf 15493 36 [7])) .nil))) (leaf 16381 48 [11,43,47])) (row 27253 42 [] (row 24481 50 [9,13,15] (row 19951 33 [1,5,23,29] (row 18793 46 [3] (row 18021 28 [3,5,6,14,15,17,18,27] .nil (leaf 18047 39 [4,10,16,22,26,28])) .nil) (row 24257 54 [4,12,34] (leaf 20831 33 [14]) .nil)) (row 24571 61 [5,23,35,49,61] .nil (row 24573 24 [3,16,24] .nil (leaf 27193 27 [7,11,15])))) (row 31231 46 [45] (row 28157 40 [12,14,20] (row 27823 45 [23,43] (leaf 27787 34 []) .nil) (row 28351 42 [1,7] .nil (leaf 28411 40 [1,5,21,37]))) (row 36067 49 [9,13,21,33,37] (row 34577 32 [] (leaf 31453 25 [3]) (leaf 35687 29 [4])) .nil)))))
private def B1 : Cache := (row 2927 37 [4,32] (row 71 57 [2,14] (row 3 46 [1,2,3,4,6,7,11,18,34,38,43] (leaf 1 62 [1,2,3,5,7,13,17,19,31,61]) (row 37 65 [1] .nil (row 47 60 [4,14] .nil (leaf 61 50 [3,5,9,13,17,19,25,39])))) (row 751 47 [3,13,21,31,39] (row 127 63 [25] (leaf 111 36 [2,3,6,7,21,22,23,26,29,31]) (row 191 63 [] .nil (row 383 50 [2,8,12,16,38,46] (row 281 39 [2,38] (leaf 213 36 [4,10,19,30,36]) (leaf 381 33 [1,2,7,9,11,17,21,27])) (row 487 46 [5,29] (leaf 443 42 [6,10,34]) (leaf 563 41 [2,4,14,16,18,20]))))) (row 1951 57 [3,7,11,17,21,23,27,29,33,51] (row 1523 44 [2,14,24] (row 761 54 [22,30,38] .nil (row 887 45 [2,6,10,12,22,24,34] .nil (leaf 1123 41 [7,19]))) (row 1531 47 [1,5,7,11,21,25] .nil (leaf 1739 54 [4,8,16,36]))) (row 2627 50 [6,10,22,28,30,46] (row 2257 38 [1,5] (leaf 2251 41 [5]) .nil) (leaf 2867 37 [2,6,14,18,20,32]))))) B0)
private def B2 : Cache := (row 72187 47 [9,45] (row 53321 35 [22] (row 37591 47 [1,7,13,23,29,41,47] .nil (row 48767 40 [6,26,40] (row 45811 34 [1,7,11,21] (row 39901 31 [1,19,25,29] .nil (leaf 39973 34 [7,19,23])) (leaf 46821 29 [19,22,23])) (row 48991 41 [9,21,39] .nil (leaf 49143 30 [3,23,24])))) (row 56767 39 [5,9] (row 56351 38 [] (row 54031 42 [1,7,13,17] .nil (row 56261 35 [] (leaf 54101 32 [30]) .nil)) (row 56701 37 [5,37] (leaf 56647 27 [9,13]) .nil)) (row 56827 46 [17] (leaf 56821 43 [7,9,19,25,27]) (row 71501 30 [6,14] (row 62977 35 [] (leaf 61849 36 []) .nil) (row 72031 34 [1] (leaf 71581 29 [5,7,11]) (leaf 72073 30 [7,19])))))) (row 97927 44 [9,21,33] (row 83287 31 [29] (row 75181 46 [5,7,19,31] (row 72223 36 [23] .nil (leaf 73443 27 [6,11])) (leaf 79801 26 [5,7,19])) (row 91697 45 [2] .nil (row 95377 38 [1] (row 92903 34 [10,12,14,22,28,34] .nil (leaf 93497 41 [2,6,22])) .nil))) (row 108133 34 [23,27] (row 106783 35 [3,15,27] (leaf 98047 44 []) (leaf 108061 41 [21])) (row 113257 37 [5,9] (row 108701 39 [2,26] (leaf 108201 22 [1,13,15,21,22]) (leaf 112649 35 [])) (row 123469 39 [1,7,13,17] (leaf 113647 30 []) (leaf 126059 34 [4,8]))))))
private def B3 : Cache := (row 131071 49 [5,9,19,23,45,49] B2 (row 138521 39 [10,18,30] (row 136847 26 [2] .nil (leaf 137311 30 [9,25,29])) (row 144103 40 [7,11] (row 144061 41 [37] (leaf 143867 29 [8,12]) .nil) .nil)))
private def B4 : Cache := (row 249727 47 [9,13] (row 195967 51 [] (row 150343 52 [3] (row 144271 37 [19,35,37] .nil (row 146683 41 [3,7,15,19,35] .nil (leaf 146891 43 [2,6,14,30,38]))) (row 190753 30 [23] (row 168127 45 [1,13] (leaf 160247 28 [6]) (leaf 186721 36 [5,21])) (row 194911 43 [7,25,37] (leaf 194437 38 [9]) .nil))) (row 222259 46 [1,3,25,31,37] (row 218047 39 [] (row 217331 36 [] (row 216401 33 [] (leaf 196583 38 [4,12,24,36]) .nil) .nil) (row 218111 35 [6,18] .nil (leaf 220853 35 [2,6,10,24,30]))) (row 247777 51 [5,25,41] (row 226477 41 [1,9,13,17,21,25,41] (row 225367 43 [13,21] .nil (leaf 225527 30 [10])) (row 227291 35 [] .nil (leaf 246937 30 [1,5,9]))) .nil))) (row 332149 44 [3,9,15,29] (row 262111 46 [1,21,31] (leaf 251837 30 [8,10]) (row 303067 35 [9] (row 288721 36 [5] (row 285877 27 [] (leaf 277183 40 []) (leaf 287687 28 [])) (row 290893 36 [19,31] .nil (row 291463 34 [] .nil (leaf 293311 30 [9,21,29])))) (leaf 320423 25 [2,4,16]))) (row 384977 35 [8,12,16,24] (row 366787 35 [5] (row 336253 40 [31] (row 333629 37 [28] .nil (leaf 333841 39 [5,17])) (leaf 366427 25 [5])) (leaf 372641 49 [10])) (row 391711 39 [1,11,17,27,37] (row 388111 41 [1,3,9,11,15,29] .nil (leaf 388747 36 [])) (row 393213 22 [10,18,19] (leaf 393143 38 [28,34]) (leaf 423799 29 [3,5,15,21]))))))
private def B5 : Cache := (row 144167 41 [4,6,16,34] B3 B4)
private def B6 : Cache := (row 770047 44 [17,21] (row 524287 49 [1,5,29] (row 499423 50 [7] (row 441659 33 [8] (row 434591 35 [26] (row 432461 42 [2,22,26,34] (leaf 431087 27 [2,6,12]) (leaf 432689 27 [20,24])) (row 436153 43 [11,39] (leaf 434803 26 [19,23]) .nil)) (row 445183 35 [] (leaf 444517 41 []) (row 452917 37 [1] (leaf 450469 29 [1,5,9,11]) (row 453631 37 [15,25,35] (leaf 452953 34 []) .nil)))) (row 524221 47 [19,27] (row 499711 43 [7,27,31,33] (leaf 499651 32 [13,17,25,27,29]) (row 501757 38 [9,17,33] .nil (leaf 504313 35 [11]))) .nil)) (row 606097 42 [13,25] (row 577459 38 [13,23,37] (row 576671 39 [26] (row 571511 28 [10,18] (leaf 550037 27 []) (leaf 573151 27 [7,9,11,15,17,27])) .nil) (leaf 581561 35 [])) (row 762889 39 [5,7,13,23] (row 667187 34 [4,6,20] (row 637367 35 [18] .nil (row 639497 35 [4,16] (leaf 638431 28 [1]) (leaf 666777 23 [6,8,9,12]))) (row 733529 38 [20] .nil (leaf 746701 28 [21]))) (leaf 769907 33 [2,8,12,14,16,20])))) (row 1048447 49 [1,13,17] (row 786431 44 [] (row 783487 41 [33] (row 783421 44 [3,19,25] (row 777367 36 [1,9] (leaf 776221 36 [7,9,27,33]) (leaf 780161 39 [2,6,30,38])) .nil) (row 786271 48 [11,17,25] .nil (leaf 786333 21 [7,15]))) (row 905797 40 [5] (row 869111 39 [6] (row 854263 36 [23] (row 847471 31 [1,13,19,25,27] (leaf 827221 31 [1]) .nil) .nil) (row 897509 47 [8,12] .nil (row 902081 31 [2,22] (leaf 900937 33 [1,13,33]) .nil))) (row 909151 40 [19,25,33] (row 909127 36 [21] (row 905833 31 [3] .nil (leaf 908287 42 [9,13])) .nil) (row 1040257 34 [17] (row 999241 31 [5,9] (leaf 909247 42 [9,29]) .nil) .nil)))) (row 1048573 44 [11,23] .nil (row 1146373 28 [3,11] (row 1108097 38 [38] (row 1100003 29 [4,10] (leaf 1098793 27 []) (leaf 1106393 25 [2,14])) (row 1140079 37 [33] .nil (leaf 1143889 25 [1,11,17,23]))) (row 1154837 36 [12,18,28] (row 1153343 35 [6] (leaf 1149781 34 [5,15,33]) .nil) (leaf 1155547 38 [5,13,29]))))))
private def B7 : Cache := (row 426497 42 [] B5 B6)
private def B8 : Cache := (row 36671 31 [2,14,22,30] B1 B7)
private def B9 : Cache := (row 2298811 33 [3,27] (row 2096893 45 [] (row 1994623 30 [7,11] (row 1972877 22 [8] (row 1814431 34 [11,17] (row 1812667 31 [] (leaf 1804379 30 []) .nil) (row 1816543 34 [23] (leaf 1816063 40 []) .nil)) (row 1982089 37 [] (row 1975433 37 [8,22] .nil (leaf 1979041 27 [23])) .nil)) (row 2080387 39 [5,13] (row 2012921 34 [10] (leaf 1999147 26 [17]) .nil) .nil)) (row 2217401 36 [6,26,30] .nil (leaf 2290591 26 [7,19]))) (row 3109087 33 [] (row 2668961 39 [22] (row 2405791 36 [1,9,13,25,33] (row 2306671 34 [] (leaf 2300681 31 [18]) (leaf 2350263 18 [4,6])) (row 2657191 35 [13] (row 2640557 25 [8,10] .nil (leaf 2645537 21 [4,10])) (leaf 2665147 26 [1,9,13]))) (row 2996537 35 [2,8,14,24] (row 2690047 38 [1] .nil (row 2980937 30 [4,10,16,26] .nil (leaf 2986981 25 [3,9]))) (row 3104887 37 [1] (leaf 3079627 33 []) .nil))) (row 3145341 17 [1,7] (row 3121087 31 [] (leaf 3120517 35 [1]) (row 3135487 36 [5] (leaf 3128771 30 []) (leaf 3145327 34 [9]))) (row 3471613 38 [] (row 3145721 34 [6,30] (leaf 3145719 20 [1,11,13]) (row 3392789 36 [16] .nil (leaf 3437411 23 [10]))) (row 3489789 21 [3,9,16,19] (leaf 3478361 32 [22,26]) (row 3533507 31 [12,14,24] .nil (leaf 3533521 35 [15,17,35])))))))
private def B10 : Cache := (row 1778071 44 [5,7,29] (row 1173463 32 [] (row 1163263 49 [7] .nil (leaf 1173313 44 [7])) (row 1566847 46 [] (row 1334479 42 [3,5,9,13,27,35,37,39] (row 1278923 39 [] (row 1202743 36 [3,27,35] (leaf 1175123 29 [2,14]) (leaf 1274543 27 [6,8])) (row 1334303 34 [6,8,18,24] (row 1279491 18 [] .nil (leaf 1332497 28 [12])) .nil)) (row 1554607 35 [1] (row 1484711 30 [2,6,14,18,30] (row 1465201 32 [1,3,19,25,29,31] (leaf 1356673 28 []) .nil) (leaf 1498269 21 [1,15,16])) (row 1564481 38 [22] (leaf 1554733 36 [7]) .nil))) (row 1722247 36 [9] (row 1572607 36 [13] (leaf 1568767 44 [5,17]) (row 1708543 43 [] (leaf 1572861 21 [1,9,11,19]) .nil)) (row 1735807 40 [1] (row 1723343 26 [8,10,14] .nil (leaf 1729843 35 [3,7])) (row 1744541 33 [10] (leaf 1738151 36 [22]) .nil))))) B9)
private def B11 : Cache := (row 9306041 36 [2] (row 7250779 34 [3,5,11] (row 6291437 35 [6,10,18] (row 6267367 38 [5] (row 6233351 31 [10,18] (row 6209773 34 [15] .nil (leaf 6221857 33 [13,17,21,25])) (leaf 6241033 34 [])) (leaf 6290681 35 [26])) (row 7179881 31 [22] (row 6915967 32 [] (row 6780737 26 [2,4,6,10,14,22,24] (leaf 6510487 25 []) (row 6894101 25 [14,18] (leaf 6888797 24 [10,14,18]) .nil)) (row 6952817 38 [20] .nil (leaf 6961337 31 [6]))) (row 7211707 33 [5] (row 7209409 32 [] (leaf 7201027 27 []) .nil) (row 7217029 34 [25] .nil (leaf 7246663 28 []))))) (row 9196717 33 [5,17] (row 7995391 32 [1,5,11,19,21] (row 7273087 33 [] (leaf 7257853 35 [35]) (row 7995331 28 [5,23] (leaf 7928863 29 [19]) .nil)) (row 9148661 28 [2,18] (leaf 8006837 27 [6,18]) (row 9167749 35 [1,11,13,33] .nil (leaf 9170983 30 [11])))) (row 9239899 40 [3,15] (row 9226687 32 [5,25] (leaf 9224191 29 [9]) (row 9233407 36 [29] .nil (leaf 9239071 35 [9]))) .nil))) (row 11719657 33 [17,29] (row 9698107 34 [1,5,29] (row 9623161 40 [3,7,13,39] (leaf 9621943 34 []) (leaf 9623167 37 [13])) (row 10674353 37 [2,30] (row 10235857 32 [1] (leaf 10231313 24 [10,22]) (row 10414493 35 [] .nil (leaf 10668407 27 [10,20]))) (row 10675831 29 [1,3,5,21,25] (leaf 10674991 33 [9,31]) (row 10763041 30 [13,21] .nil (leaf 11645519 30 []))))) (row 12436729 33 [15,23] (row 11942071 28 [7,11] (row 11737169 30 [4,20] .nil (leaf 11737183 37 [11])) (row 11986147 40 [9] (leaf 11984993 28 [10]) (leaf 12319217 32 [8]))) (row 12535807 35 [9] (row 12534271 41 [13,17,25,37] (row 12474367 35 [17,25] (leaf 12451969 31 [3,13,17,23]) .nil) .nil) (leaf 12581357 33 [20])))))
private def B12 : Cache := (row 6160337 39 [8] (row 4194271 42 [3,15] (row 3995647 40 [37] (row 3627739 26 [1,9,19,23] (row 3623299 36 [13,17,19] (row 3600577 33 [1] .nil (leaf 3608197 32 [13])) (leaf 3624223 29 [7])) (row 3633151 37 [29] (leaf 3628927 35 [1,17]) (leaf 3966337 35 [9,33]))) (row 4000921 23 [1,5] (leaf 3998257 28 [9]) (leaf 4034717 39 [4,14,28]))) (row 4849627 38 [17,33] (row 4811263 37 [] (row 4603061 21 [] (row 4574341 33 [33] (leaf 4571327 41 [2,4,10,18,20,24,28,34]) (leaf 4596871 32 [1,5,13])) (row 4693061 36 [18] .nil (leaf 4700491 31 [7,11,17]))) (row 4811647 44 [] (leaf 4811581 35 [1,5,23,25]) .nil)) (row 6152191 40 [3,5,11,17,23,27] (row 5338027 23 [] (row 5314193 35 [2,10,14,34] (leaf 5125277 30 [18]) (leaf 5337851 31 [26])) (row 5380093 36 [19] .nil (leaf 6151441 31 [3]))) .nil))) B11)
private def B13 : Cache := (row 3589463 26 [6,10,22] B10 B12)
private def B14 : Cache := (row 31959331 34 [1,5,11,13,15,19,21,33] (row 25161727 37 [] (row 24948607 37 [5] (row 24412447 37 [9,33] (row 23454481 27 [25] (row 21517757 27 [4,10,16] (leaf 21352129 23 [1,17]) .nil) (row 23766791 25 [2] (row 23472881 25 [10,14] .nil (leaf 23486417 19 [2,18])) (leaf 23882191 25 [5,11]))) (row 24641489 33 [] (leaf 24638387 31 []) (row 24948263 27 [2] (leaf 24887809 26 [3,15]) .nil))) (row 25034561 37 [18] (leaf 24952831 31 [23]) (row 25083391 35 [5] (row 25072651 26 [1,3,21] .nil (leaf 25079311 31 [13,23])) (leaf 25100287 28 [1])))) (row 28986577 31 [5] (row 27811481 31 [] (row 27555881 29 [6] (row 27333367 27 [] (leaf 26457511 24 [9,13,19,21]) (leaf 27555761 28 [])) (row 27691969 30 [11,21] (leaf 27601037 26 []) (leaf 27701897 30 [8,10,16]))) (row 28491739 38 [1,7,11,15,25,31] (row 28226893 31 [] (leaf 27918311 26 []) .nil) (row 28720177 24 [1] .nil (leaf 28772083 27 [])))) (row 29097947 27 [6] (row 29092027 40 [9,29] (leaf 28989019 27 [11,23]) .nil) (row 31715329 32 [31] (leaf 31560707 32 [26,30]) .nil)))) (row 33554167 37 [5] (row 33548287 40 [37] (row 33288097 33 [] (row 31981567 34 [] (leaf 31981507 31 [5]) .nil) (leaf 33292033 40 [23])) .nil) (row 36768847 32 [9] (row 35459033 31 [14] .nil (row 35479481 34 [6] .nil (leaf 36482387 27 [6]))) (row 36954737 40 [14] (leaf 36901001 34 [2,14]) (row 36977503 37 [35] (leaf 36959743 35 []) .nil)))))
private def B15 : Cache := (row 21351661 35 [9,15] (row 16777183 45 [] (row 15980641 35 [9,13,15,25] (row 14359571 33 [6,10,18,30] (row 13913657 32 [4,18,30] (leaf 13838681 28 []) (row 14244149 27 [4,8] (leaf 13959103 30 [27]) .nil)) (row 14493307 29 [] (row 14383639 22 [] (leaf 14360107 29 [13]) (leaf 14434943 30 [4,6,12,28])) (leaf 15780389 35 []))) (row 16646017 36 [1,9] (row 15990781 34 [] .nil (leaf 16001057 37 [12])) .nil)) (row 18478651 38 [3,9,25] (row 18387427 29 [9] (row 17730617 31 [4,24] (row 17514127 37 [17] .nil (leaf 17592167 28 [4,8,26])) (row 18285307 34 [5,9,25] (leaf 18241217 34 [4]) .nil)) (row 18466303 40 [3] (leaf 18445183 36 [7,31]) .nil)) (row 19396177 34 [5] (row 18609881 34 [6] .nil (leaf 18775423 26 [])) (row 19398619 41 [13] (leaf 19396213 39 []) (row 20653403 27 [4,26] (row 20395553 27 [6,10,26] .nil (leaf 20499191 30 [6,22])) (row 21256771 30 [3,9,11] .nil (leaf 21336827 28 [4]))))))) B14)
private def B16 : Cache := (row 67108351 49 [3,15] (row 63926143 35 [7] (row 55836601 29 [25] (row 55623103 26 [] (row 55391431 31 [9] (row 55111691 27 [6,14] (leaf 54961703 25 [12,14]) (leaf 55145711 29 [10])) (leaf 55622891 29 [])) (row 55825241 33 [14,30] (leaf 55627577 31 [2,12,14,22]) .nil)) (row 57885797 26 [2] (row 56898271 35 [9] (leaf 56538241 27 [5,9]) (row 56983477 32 [21] .nil (leaf 57519037 26 [1,13,25]))) (row 63216091 28 [11] (row 57973339 32 [] .nil (leaf 58006231 30 [21])) (row 63426721 30 [] .nil (leaf 63463297 36 [21]))))) (row 66576067 31 [5] (row 64224859 25 [13,15] (row 63963007 28 [1,5,21] (leaf 63962953 25 [3]) .nil) (row 64549721 27 [18,22] (leaf 64548017 27 [10]) (leaf 66572383 27 []))) (leaf 66584449 32 [23]))) (row 74448683 36 [4,8,34] (row 73912529 29 [] (row 73531687 30 [] (row 73337293 25 [] (leaf 70959043 27 [11]) (row 73340041 28 [1] .nil (leaf 73530607 22 [5]))) (row 73813951 30 [5,17] .nil (leaf 73858247 21 []))) (row 74439737 34 [2,10] (leaf 73919191 33 [3,7,27]) .nil)) (row 77585077 35 [25] (row 77585041 35 [9] (row 76974319 30 [3] (row 74613767 25 [2] .nil (leaf 76970827 26 [])) (leaf 76985287 26 [])) .nil) (row 83305223 36 [34] (row 81993427 24 [9] (row 81582929 29 [28] .nil (leaf 81887353 26 [19])) (leaf 82043837 22 [4,10])) (row 84751867 21 [17] (row 83421433 28 [] (leaf 83315873 21 []) .nil) (row 85394753 22 [] (leaf 85029953 27 [14,26]) (leaf 85395391 27 [9,27])))))))
private def B17 : Cache := (row 54673361 40 [14] (row 47773027 22 [5,13] (row 38797201 36 [3,7] (row 37224377 37 [16,26] (leaf 37224163 34 [3,15]) (row 38792539 40 [1,9,15] (row 38489509 24 [15] (leaf 37604207 28 [6,14]) .nil) .nil)) (row 43040731 43 [1,9,33] (row 42699967 29 [] (row 40999589 25 [] (leaf 40943641 33 [3]) (row 42673691 27 [] .nil (leaf 42673727 26 [4,8,10]))) (row 42728969 24 [8] (row 42703327 29 [] .nil (leaf 42704131 23 [])) (leaf 43032887 30 [16]))) (row 47697857 31 [20] (leaf 47325407 41 [2,14,16,38]) .nil))) (row 49217527 33 [1] (row 49209343 37 [] (row 47938021 32 [1] (leaf 47814661 29 [1,3]) (leaf 49203337 28 [])) .nil) (row 50138623 38 [] (row 49282931 30 [18] (leaf 49277009 40 []) (row 50063201 36 [18] (leaf 49938431 25 []) (leaf 50137111 36 [3,11,13,15,21,25,27]))) (row 54673337 35 [14,16] (row 50331549 17 [1,16] (row 50142241 27 [15,25] .nil (leaf 50200543 38 [])) (leaf 54165119 32 [4,8])) .nil)))) B16)
private def B18 : Cache := (row 37219691 36 [6,30,34] B15 B17)
private def B19 : Cache := (row 13787717 40 [16,38] B13 B18)
private def B20 : Cache := (row 115036219 24 [9,11,15] (row 99356287 35 [33] (row 97795969 27 [1,7,15] (row 93751249 37 [5,23] (row 86081461 35 [9,11,21,23,33,35] .nil (leaf 86782411 20 [1,7])) (row 95876041 32 [9] (row 95598091 27 [17] (leaf 95067163 27 []) .nil) (leaf 97649791 34 [23,29]))) (row 98435053 32 [] (row 98400667 32 [] .nil (leaf 98434321 27 [7,27])) (row 98553971 29 [14,22] .nil (leaf 98554111 34 [1,5,9])))) (row 100278271 33 [9,19,25] (row 99856417 40 [33] (row 99502849 27 [5,13,15,25] (leaf 99356671 28 [7,25]) (leaf 99745031 26 [22])) (row 100138817 33 [12,16,22] (leaf 100126211 27 [2,10,26]) (leaf 100266031 31 []))) (row 110856521 30 [14,18,22] (row 100646911 32 [7,31] (leaf 100335583 32 [11]) (row 100663097 35 [8,12] (leaf 100650623 27 [4,6,18]) .nil)) (row 111655097 23 [10,20,22] (row 111078151 23 [21] (leaf 110869477 25 [1,13,17]) (leaf 111246137 26 [6,10,22])) (row 113946199 27 [3,5,9,13,17,21] (leaf 113072177 28 []) (row 114880819 28 [23] (leaf 113967103 24 [15,19]) .nil)))))) (row 133168771 30 [11] (row 127860223 31 [7,19] (row 115785727 32 [] (row 115459129 19 [] (leaf 115352449 35 []) (leaf 115462177 30 [])) (row 127836937 27 [] (row 127640353 28 [19] (leaf 126263377 27 [9]) .nil) .nil)) (row 133152769 32 [5,11,23,25] (row 128449681 27 [13,23] (row 127926013 31 [7,23] .nil (leaf 127944647 23 [4,12,20])) (row 128974553 26 [] (leaf 128824601 27 [2]) .nil)) .nil)) (row 147544483 25 [] (row 147078977 32 [2] (row 146378161 23 [3,7,23] (row 141845503 30 [] (row 140728319 26 [24] .nil (leaf 141618233 23 [])) (row 141913663 28 [] .nil (leaf 145929689 29 []))) (row 147057367 38 [13] (leaf 146678131 24 [5,19]) .nil)) (leaf 147171217 27 [])) (row 147734401 41 [5,13,21] (row 147730423 36 [] (row 147707477 29 [14,28] (leaf 147628029 18 [9,12,16]) .nil) .nil) (row 147838939 33 [27] (leaf 147829207 30 [5]) .nil)))))
private def B21 : Cache := (row 200253377 35 [22] (row 155188027 30 [] (row 148897663 36 [31] .nil (row 150184063 28 [7] (leaf 150177761 38 []) (row 153970591 26 [3] (row 153933463 30 [11,15] (leaf 150411263 29 [4,6]) .nil) (row 155170303 29 [7] (leaf 153976831 29 [19]) .nil)))) (row 191055577 29 [9,21] (row 173643257 26 [] (row 163773641 28 [2,18] (row 163165811 26 [26] (leaf 163164233 26 [2,14,26]) .nil) (row 170811161 25 [14] (row 170054167 24 [5,13] .nil (leaf 170664877 25 [5,13,21])) (leaf 170916689 30 [8]))) (row 187795409 34 [] (row 187604617 29 [17,21] (leaf 173903731 23 [17]) .nil) (row 190228021 24 [5,15,21] .nil (leaf 191045287 22 [9])))) (row 196870111 32 [9,15] (row 191164951 34 [33] .nil (row 195591937 30 [1] .nil (leaf 196845361 28 [9,25]))) (row 198689087 27 [] (row 197130737 30 [] (leaf 197108221 41 [21,31]) .nil) (row 199466471 30 [10,14] (leaf 198712831 25 [1]) (leaf 199721089 25 [5])))))) (row 222183233 41 [16] (row 200555743 42 [3] (row 200277443 35 [4] .nil (leaf 200548351 35 [19,27])) (row 216654469 34 [5] (row 201261061 40 [17,19,29] (leaf 200776643 31 [14]) .nil) (row 220497133 33 [19,27] (row 220447489 25 [1,3,7,13,21,25] (leaf 216984961 29 [3,9]) .nil) (row 220573867 21 [] .nil (leaf 220745177 27 []))))) (row 255719521 35 [13] (row 227898193 27 [27] (row 225809137 29 [13] (row 223229323 25 [] (leaf 222619577 24 [4,12,20]) .nil) (row 227631067 28 [1] (leaf 227593087 28 [17]) .nil)) (row 230700961 24 [5,11] (row 229761601 25 [9,19] (leaf 227932469 33 [4,16]) (row 230045113 30 [] .nil (leaf 230432737 23 [5,17,21]))) (row 232783871 27 [6,26] (row 232024927 27 [5,17] (leaf 230918221 24 []) .nil) (leaf 255311743 30 [7])))) (row 255721471 37 [1,33] .nil (row 255852511 28 [1,25] (leaf 255813121 33 [5]) (row 255888533 24 [2,4,14] .nil (leaf 257402437 30 [])))))))
private def B22 : Cache := (row 148879403 33 [8,10,22] B20 B21)
private def B23 : Cache := (row 338518309 22 [5,21] (row 297793241 29 [2] (row 295122943 31 [] (row 283690937 33 [8,16] (row 283689871 35 [1,3,7] (leaf 281609927 29 [2,8,20]) .nil) (row 293328551 25 [6] (leaf 293302351 21 [7,9,17]) (leaf 295070953 24 [15]))) (row 295460863 40 [31] (row 295253983 28 [27] .nil (leaf 295256063 28 [])) (leaf 297758947 33 [5,33]))) (row 307945471 27 [7,17] (row 300367937 23 [16] (leaf 297793303 26 [3]) (leaf 307848133 30 [])) (row 310377607 33 [] (leaf 310339423 33 [19]) (row 326331713 35 [2] .nil (leaf 333207331 21 [15]))))) (row 398982407 33 [2,12,14] (row 382889893 19 [] (row 341626937 27 [14] (row 341359789 32 [] .nil (leaf 341599673 29 [4,10])) (row 344323517 27 [2,8,22,26] (row 341635969 24 [9,15] .nil (leaf 341636059 23 [13])) (row 381584383 27 [7,15] .nil (leaf 382074967 24 [])))) (row 397425151 29 [3,5,11] (row 393689971 27 [9,21] (leaf 391183873 32 []) (leaf 393739537 26 [25])) (row 398932181 29 [] (leaf 397425661 33 [13]) .nil))) (row 436805561 24 [] (row 400506563 35 [4,6,12,28] .nil (row 401023261 29 [] .nil (leaf 401208331 25 [5,11,17]))) (row 461551579 28 [5] (row 444983057 27 [2,10] (row 440893883 25 [4,6] .nil (leaf 441793633 21 [])) (row 459506081 26 [18,22] (leaf 452288849 26 [8]) .nil)) (row 463824859 25 [1,5] (leaf 463768027 25 [25]) (row 465469957 25 [1,5] .nil (leaf 465567743 28 [6,8,20])))))))
private def B24 : Cache := (row 507447169 28 [3,27] B23 (row 591353527 29 [9] (row 536866807 40 [17] (row 511442941 46 [39] (leaf 511378561 27 [1,7,13]) (row 532672417 26 [] (row 532610821 32 [5,13,17] (leaf 511705021 29 [1,9]) .nil) .nil)) (row 588315907 28 [] (row 588247489 31 [11] (row 567379741 35 [9,15,29] .nil (leaf 588208757 22 [2])) .nil) (row 590938111 28 [1,5,7] (leaf 590512127 34 [4,12,24]) .nil))) (row 688565597 23 [2,8,20] (row 620755771 36 [5,7,17,27] (row 615902629 29 [3] (leaf 596018747 25 [10]) (leaf 620677663 28 [3])) (row 683244857 25 [2] (row 683157953 22 [10] (leaf 674902511 28 [6]) (leaf 683244431 33 [])) (row 683253211 27 [9,11] .nil (leaf 683253247 29 [])))) (row 788527601 36 [2] (row 787343497 36 [9,17] (leaf 763168577 27 []) (leaf 787478323 27 [3])) (row 798353461 27 [9,15] (row 797964053 28 [10,14,22] (leaf 797868167 22 [2,6,12,20]) .nil) (leaf 798355423 33 [3]))))))
private def B25 : Cache := (row 1073733343 34 [15] (row 874664407 25 [1] (row 802285591 28 [9,13,19] (row 802193407 33 [] .nil (leaf 802224127 33 [])) (row 802668511 29 [5] (row 802582351 25 [3] (leaf 802321771 23 [9]) .nil) (row 805169153 30 [2] (leaf 802683397 28 [13]) (leaf 833339993 28 [4])))) (row 1022883937 28 [21] (row 926278757 30 [2,10] (row 921747331 25 [1,13,23] (leaf 890042297 29 [2]) (leaf 923254747 23 [1,13])) (row 1022755171 35 [17] (row 1022698591 30 [7,11] (leaf 931135487 27 [12]) .nil) .nil)) (row 1073602561 24 [1,21] (row 1023410041 27 [5,7,9] .nil (leaf 1027597763 26 [10])) .nil))) (row 1191179993 31 [10] (row 1181876221 24 [11] (row 1176624367 31 [13] (row 1135345451 21 [] .nil (leaf 1173467173 27 [])) (row 1181723761 24 [19,23] .nil (leaf 1181867207 24 [6]))) (row 1191172963 25 [] (row 1191032383 28 [] (leaf 1182601169 23 []) .nil) (leaf 1191178927 33 []))) (row 1241286619 29 [1] (row 1193831687 28 [6,26] (row 1193050231 23 [3] (leaf 1192037303 23 [4,6]) (leaf 1193634997 29 [1])) (row 1231764607 24 [] (leaf 1231459513 22 []) (row 1231764991 28 [13,27] .nil (leaf 1231805221 33 [1])))) (row 1367325269 35 [4] (row 1241504179 25 [] .nil (leaf 1309607993 21 [2])) (row 1377296383 39 [] (leaf 1377128567 21 []) (leaf 1377301949 20 [4]))))))
private def B26 : Cache := (row 2022913469 17 [] (row 1604452351 32 [17,31] (row 1574961151 32 [7,31] (row 1534014721 32 [11,13] (row 1528578967 21 [1,5,13,17] (leaf 1502361697 28 []) (row 1530219529 26 [3,7,23] (leaf 1530037921 26 [5,7,9]) .nil)) (leaf 1574500777 27 [])) (row 1604142187 28 [9] (row 1591852417 27 [] (leaf 1577045849 24 [20]) (row 1596976679 24 [] (leaf 1596516001 20 []) .nil)) (row 1604440111 24 [1] (leaf 1604381431 25 [7]) (leaf 1604445943 32 [19])))) (row 1786482617 24 [20] (row 1610283007 29 [] (row 1604842507 24 [] (leaf 1604640481 19 []) (row 1605365263 19 [] .nil (leaf 1610147873 28 [22]))) (row 1773753601 24 [11] (leaf 1733283737 24 [12]) (leaf 1777453831 27 []))) (row 1821048499 28 [3,17] (leaf 1820745691 27 []) (row 1838023751 33 [] (leaf 1823249333 34 []) (row 1838024897 24 [] .nil (leaf 1855129051 22 [9,19])))))) (row 2147074051 27 [1,25] (row 2045763583 35 [15,23] (row 2045520097 31 [13,21,29] (leaf 2022914357 34 [18]) (leaf 2045625097 26 [])) (row 2130702241 31 [21,31] (leaf 2045765923 22 [11]) .nil)) (row 2147477503 33 [15] (leaf 2147205121 24 [7]) .nil)))
private def B27 : Cache := (row 1500110089 34 [3,7,21,31] B25 B26)
private def B28 : Cache := (row 801105761 34 [10,34] B24 B27)
private def B29 : Cache := (row 266305411 29 [1,17,19] B22 B28)
private def B30 : Cache := (row 3149392009 32 [1] (row 2381928377 29 [10] (row 2357113867 22 [5] (row 2269526113 37 [19,31,35] (row 2269518967 27 [1] (leaf 2241801953 26 []) .nil) (row 2353007977 27 [5] (leaf 2352970447 23 [1]) .nil)) (row 2363454887 26 [4,20] (row 2362048511 23 [] (leaf 2361599627 23 [6,10,22]) .nil) (leaf 2365267291 26 [15]))) (row 2754270269 29 [] (row 2483008987 26 [] (row 2382345857 28 [4] (leaf 2382060223 33 [3,23]) (leaf 2463217303 27 [])) (leaf 2708128459 29 [17,23,29])) (row 3000033961 31 [7] .nil (leaf 3148995547 27 [])))) (row 3209166847 26 [1,5] (row 3204441953 31 [10,16] (row 3179389247 28 [2,26,28] (row 3154110403 39 [7,19] (leaf 3154092497 30 [8]) .nil) (row 3193438207 27 [1,25] (leaf 3193030111 29 [9,11]) (leaf 3204439087 39 [17,21]))) (row 3208500751 24 [7,19] .nil (leaf 3208756741 24 [13]))) (row 3537129367 22 [13] (row 3493863353 26 [2] (row 3220545541 25 [5] .nil (leaf 3220695041 25 [])) (leaf 3494444417 27 [])) (row 3640824679 26 [13,15,21] (row 3559842233 31 [4,14,16] (leaf 3547413517 21 [21]) .nil) (row 3646788433 23 [] (row 3642096961 20 [1,13] (leaf 3641038747 20 [13]) .nil) (row 3705136229 22 [] (leaf 3694687429 31 [5,13,15,19,25]) .nil))))))
private def B31 : Cache := (row 4764692921 29 [] (row 4294434817 23 [] (row 4093478401 26 [1,9,25] (row 4091038243 23 [3] (row 4090773793 28 [7] .nil (leaf 4090777987 26 [])) (leaf 4091543551 32 [5,17,21])) (row 4261412863 36 [] (leaf 4260888607 26 []) .nil)) (row 4727337757 24 [9] (row 4706406409 28 [7,11,21,27] (row 4538756153 21 [14] .nil (leaf 4706009947 30 [])) (row 4724091017 32 [10,12] (leaf 4721405443 18 [7]) .nil)) (row 4730398721 28 [2,6] (leaf 4727500831 32 [3,9,11,23]) (row 4730544127 29 [1,5] (leaf 4730404817 23 [2]) (leaf 4730828251 25 [13]))))) (row 6087265441 20 [15,19] (row 5466172837 34 [17] (row 4966041727 34 [33] (row 4925852023 19 [19] (leaf 4805889857 22 [10]) (row 4965146623 25 [19] (leaf 4926724939 21 [5]) .nil)) (row 5461270057 24 [1] (leaf 5441122579 27 [15]) (leaf 5466025651 29 []))) (row 5509213531 26 [13] (leaf 5508537911 19 []) (row 5560438123 23 [] (leaf 5556577157 30 [18]) (leaf 5564897629 28 [11])))) (row 6298778011 31 [13] (row 6249586687 30 [29] (row 6249586561 24 [13] (row 6120245377 23 [13] (leaf 6113566687 32 [5]) .nil) .nil) (leaf 6298021129 27 [5])) (row 6307454977 29 [1,21] (leaf 6298784017 29 [1,5,17,29]) (row 6387874733 20 [16] (leaf 6386843383 26 []) (leaf 6408845897 23 [10,20]))))))
private def B32 : Cache := (row 4090766377 26 [5,17] B30 B31)
private def B33 : Cache := (row 8185988641 26 [5,23] (row 7058354767 30 [] (row 6442450941 13 [5,9] (row 6440329381 17 [13] (row 6418333183 30 [] (row 6417809407 36 [33] (leaf 6417542017 17 [1,9]) .nil) (leaf 6418333693 26 [7])) (row 6441383939 29 [] (leaf 6440609921 27 [6,26]) (leaf 6441656321 19 []))) (row 6987720841 32 [3,5,13,23,31] (row 6943516847 26 [10,26] (leaf 6937576819 23 [9,11,19,21]) (leaf 6986447357 23 [2,8])) (row 6998190161 24 [6,14] (leaf 6988888763 21 [12]) .nil))) (row 7446835621 22 [17] (row 7409374949 30 [] (row 7145930681 23 [22] (row 7119757241 20 [10] (leaf 7109856007 23 []) .nil) (leaf 7292714353 27 [7])) (row 7420288987 30 [] .nil (leaf 7446659257 19 []))) (row 8182546303 33 [] (row 8181517147 23 [] (leaf 7448428543 30 [15,19]) .nil) (leaf 8182547209 27 [])))) (row 9443981731 26 [13] (row 8588861443 28 [] (row 8588345347 25 [] (row 8220779621 34 [14,18,34] (leaf 8186956801 25 [7,21]) (leaf 8522760577 24 [])) .nil) (row 9000104297 17 [6] (leaf 8588877823 31 []) (row 9411908719 30 [5,9] (leaf 9078075833 22 []) (leaf 9412049929 33 [31])))) (row 10442607367 26 [21] (row 9528287233 28 [15] (row 9461622277 24 [1] (leaf 9453557437 26 [1,21]) (leaf 9461694427 28 [5,21])) (row 9852925591 21 [7,15,21] (leaf 9851685253 17 [11]) (leaf 9853014601 22 [1,19]))) (row 11124458689 20 [1,5] (row 10442611951 29 [] .nil (row 10932051931 30 [23,27] .nil (leaf 10938591493 17 []))) (row 12018909137 31 [14] (row 12018123529 29 [9] .nil (leaf 12018817487 28 [2,6,10,16])) (row 12226851547 22 [13] .nil (leaf 12227881609 19 [3,15])))))))
private def B34 : Cache := (row 18155045641 29 [1] (row 14238932921 24 [2,10] (row 12834043777 20 [9] (row 12597568033 35 [7] (row 12596036251 30 [] (leaf 12496884709 25 []) .nil) (row 12817695041 26 [] (row 12614139907 22 [] (leaf 12599687167 28 []) .nil) .nil)) (row 12882255877 26 [17] (row 12880634191 17 [15] (row 12838663531 21 [13,17] .nil (leaf 12841080001 20 [1])) (leaf 12881213699 30 [])) (row 12882804607 24 [5] (leaf 12882526211 22 []) .nil))) (row 16366174207 30 [1] (row 16363112329 26 [5,21] (row 14722830853 18 [] (row 14288393611 19 [9] .nil (leaf 14585400883 21 [])) (row 14837860657 19 [] .nil (leaf 14895117823 29 [11,15]))) (row 16365078811 28 [9,23] .nil (leaf 16366108543 35 []))) (row 16374007297 25 [21] (leaf 16371946051 21 [1,13,21]) (row 17176674313 28 [11] .nil (leaf 18012689341 28 [5,9,15]))))) (row 24037818227 20 [14] (row 18923388817 22 [] (row 18910003201 22 [] (row 18823808461 21 [1,5] (row 18156224441 27 [6] .nil (leaf 18312323831 19 [2,14])) (leaf 18909459229 25 [3,19,21])) (leaf 18920824837 27 [13,21])) (row 19864071859 28 [7,25] (row 19055411203 26 [3] .nil (row 19072575647 28 [14,16,22,24] .nil (leaf 19708472617 21 []))) (row 22216288033 18 [7] (leaf 19864184671 27 [9,25]) (leaf 24001851529 26 [5])))) (row 25685590657 22 [1] (row 25194985897 29 [9] (row 24453781129 20 [] .nil (leaf 24469082497 17 [17])) (row 25547179681 23 [1] (leaf 25469640577 22 [5,17]) (leaf 25670115613 25 []))) (row 28439453633 24 [8,24] (row 28217270591 34 [2] (row 25764487183 18 [] .nil (leaf 25769730047 28 [2,20])) (leaf 28435982083 20 [15])) (row 28582535173 26 [] .nil (leaf 28901256841 25 [7,9,25]))))))
private def B35 : Cache := (row 12273828617 21 [8] B33 B34)
private def B36 : Cache := (row 6417001411 23 [] B32 B35)
private def B37 : Cache := (row 51522757903 20 [] (row 35868923119 18 [17] (row 32732284033 26 [] (row 32726209051 20 [3] (row 29681156059 27 [15] (row 29175521237 30 [18] (leaf 29131709389 21 [1,11,13]) .nil) (leaf 29758453507 20 [])) (row 32728344577 19 [5,13] .nil (leaf 32731967617 20 []))) (row 34355150881 25 [21] (row 32744048257 24 [] (leaf 32732348413 33 [19]) (leaf 32747983363 26 [])) (leaf 34355273761 20 []))) (row 43535101579 24 [] (row 38117543297 27 [2] (row 36312448811 28 [] .nil (row 37648073569 25 [1] (leaf 36329866753 17 []) .nil)) (row 38440862651 23 [] (leaf 38196123937 21 [13]) (row 39728133691 26 [] (leaf 39723559933 30 []) .nil))) (row 50465467121 22 [] (row 44073659741 26 [] (leaf 44068341763 19 [3]) (row 48842800961 28 [2,22] (leaf 44073708031 40 [7,17]) .nil)) (row 51342474751 27 [5] (leaf 51341853049 22 []) (row 51354957163 23 [] .nil (leaf 51365106337 17 [])))))) (row 75693252571 20 [15] (row 68706353251 24 [] (row 65452693507 24 [1,5,13] (row 57152517217 20 [17] (leaf 56955731897 20 [2]) (row 57806364169 24 [1,5] .nil (leaf 58256528749 17 [5,7,15]))) (row 65459987497 21 [] (leaf 65459872033 20 []) (row 65488065283 17 [11] .nil (leaf 68182084489 21 [])))) (row 68718952447 37 [] (leaf 68718821377 27 [9]) (row 75095374729 20 [] .nil (leaf 75293365897 21 [1,5])))) (row 79456894939 27 [3] (row 78822880441 27 [15,21] (row 76235067353 23 [] (leaf 76226290687 26 [1,25]) (leaf 78819589507 17 [1])) (row 79456667611 26 [11,13,17] (leaf 78832934911 24 [1,17,19]) (leaf 79456738687 26 [21]))) (row 97685601731 26 [26] (row 88135610083 17 [11] (leaf 85301003023 17 []) .nil) (leaf 98177042437 17 [])))))
private def B38 : Cache := (row 137421389857 23 [1] (row 103057326241 23 [1,13,19] (row 100931731409 28 [8] (row 100780538281 27 [5,21] .nil (row 100931442641 21 [] (leaf 100930830337 24 [1,5]) (leaf 100931600383 22 [3]))) (row 102691306507 18 [17] (row 102189303457 24 [] (leaf 101878562689 19 [17]) (leaf 102541560137 21 [])) (row 102730016707 29 [] .nil (leaf 102742950529 25 [3])))) (row 116702084911 34 [3,7,11,13,19] (row 103062235169 22 [] (row 103058112511 31 [3,11,15,23] (leaf 103057432741 20 []) .nil) (row 111001256557 25 [21] (leaf 110927082121 26 [21]) (row 116512835239 17 [5] (leaf 112869082363 25 [7,15,19]) (leaf 116527504333 27 [3,15])))) (row 130929393631 32 [1,11,19] (row 130904261953 21 [] (leaf 118564352261 26 [14]) (leaf 130912137667 21 [9])) (row 130991277601 19 [] .nil (row 137420996737 24 [] (leaf 132194265103 22 []) .nil))))) (row 152471338937 26 [] (row 137437872127 29 [13] (row 137422045183 31 [3] (leaf 137421905953 20 []) (leaf 137437511683 23 [3])) (row 152470044673 25 [7] (row 150608771791 26 [19] (leaf 145249214393 24 [6,16,20,24]) .nil) (leaf 152470902713 26 [2,8,14,24]))) (row 205083068513 23 [4] (row 176270883913 17 [15] (row 157672275931 28 [] (row 152580332383 17 [] .nil (leaf 157655188651 21 [3,15])) (leaf 168025684483 17 [])) (row 201524560009 27 [15] (leaf 192277120589 22 [4]) (leaf 201559881169 24 [1,5,19,23]))) (row 223605547141 21 [] (row 206132215841 17 [2,10] (row 205343261731 22 [1,7,13,15] .nil (leaf 205360561057 17 [])) (row 223578683837 20 [8] (leaf 222192539057 26 []) .nil)) (row 227961160321 18 [] (row 227515378663 21 [] (leaf 225228821317 17 []) .nil) (row 238298477761 22 [1,5] .nil (leaf 261808024483 19 [7,11])))))))
private def B39 : Cache := (row 100143005327 22 [2,10] B37 B38)
private def B40 : Cache := (row 412315549697 17 [] (row 317788479451 26 [1] (row 274827034723 21 [] (row 272729642881 19 [7,19] (row 261856989571 20 [] (leaf 261841495081 17 []) (leaf 261858787327 27 [])) (leaf 272730423169 24 [])) (row 290498179201 27 [1,9,17] (row 274842517603 26 [19] .nil (leaf 274842779647 26 [])) (row 304904028193 18 [7] (row 302560313273 21 [] (leaf 301182708361 17 []) .nil) (row 315293600119 19 [] (leaf 304904872007 17 []) .nil)))) (row 408707511523 18 [] (row 403073728513 17 [7] (row 391258466083 20 [] (leaf 389586955777 20 [5]) (row 392761729313 17 [] .nil (leaf 400572021181 28 []))) (row 403677257681 25 [10,18,22] (leaf 403119864457 20 [1]) (leaf 403726131583 25 []))) (row 410685460993 17 [3] (row 410169376577 25 [] (leaf 410168203073 24 [2,4,8,12,20]) .nil) (row 410772048769 22 [7,11] (leaf 410687834017 20 [1]) (leaf 410921830531 18 [1,3]))))) (row 821477513089 17 [7] (row 609883668481 21 [19] (row 549684503041 28 [7,21,25] (row 523968202273 20 [] (leaf 523650798211 19 []) .nil) (row 602435086973 32 [] (leaf 580960297249 17 [7,17]) (leaf 609772519637 17 []))) (row 782519429281 19 [7] (row 768010216201 22 [5,9,11] (leaf 705086561929 17 []) (leaf 779169945217 22 [1])) (row 813929856833 23 [22] (leaf 806098247683 17 []) (leaf 821320783363 20 [7])))) (row 1099373740291 21 [13] (row 902952658721 22 [] (row 824464900087 26 [25] .nil (leaf 894428261641 23 [1,13,21,23])) (row 1047236592739 22 [17] (leaf 914639962273 28 []) (leaf 1047435149311 33 [9]))) (row 1204693944457 23 [] (row 1099376361463 27 [3,19] .nil (row 1099503239167 24 [] .nil (leaf 1162554518087 17 [2,8,14]))) (row 1219620757633 17 [7] (leaf 1210240212991 25 [1,5,7,9,15]) .nil)))))
private def B41 : Cache := (row 17590038552577 23 [] (row 4397476016137 17 [17] (row 2439092617603 17 [7] (row 1649061658883 23 [16] (row 1537112585737 18 [5] (leaf 1536856991233 17 []) (row 1640475664193 21 [18] .nil (leaf 1642888405891 20 []))) (row 2095860910081 18 [1] (leaf 2094865778689 17 [7]) (row 2198745383689 23 [13] .nil (leaf 2323845826441 19 [1])))) (row 3074225140243 17 [11,15] (row 2439238041859 23 [7] .nil (row 2522683970689 17 [] .nil (leaf 2542601240539 29 [1,13]))) (row 3229790765009 21 [] (row 3141793986563 21 [] (leaf 3129958114057 20 []) .nil) (row 4189229129731 25 [9,15] (leaf 3285182537731 20 []) .nil)))) (row 9681642600961 17 [1,9,15] (row 6935677722901 20 [11] (row 4650222913153 17 [] (leaf 4647988316161 18 [7]) (row 4879045623737 21 [] .nil (leaf 5597210924161 17 []))) (row 8378911065409 17 [9] (leaf 8378444224771 17 [15]) (row 8727306960769 27 [9,27] .nil (leaf 8795010891703 26 [7,23])))) (row 13191992043521 20 [] (row 13140730200067 18 [5] (leaf 13125319917377 27 [2,14]) (row 13191954300929 18 [] (leaf 13144747403287 18 [1]) .nil)) (row 17588930746369 17 [3,13,15] (leaf 13194096803873 17 [6]) (row 17589988227073 17 [] (leaf 17589987184801 24 [9,23]) .nil))))) (row 37183766688001 19 [] (row 28416377999437 17 [] (row 19516276228129 24 [] (leaf 17592013553929 18 [9]) (row 25799818813441 17 [5,7,13] (leaf 24576277709089 17 []) (leaf 26287028236801 18 [17]))) (row 35177929621507 17 [] (row 33515777278729 18 [] (row 33511653253123 17 [] .nil (leaf 33515681389321 18 [13])) (row 35177828976643 17 [7] (leaf 33533766035233 17 [3]) .nil)) (leaf 35179957592419 17 [1,7,17]))) (row 78065109041281 17 [11] (row 67035700922401 17 [17] (row 39032320966921 17 [] (leaf 39025480980481 19 [3]) (row 52572547162207 17 [] .nil (leaf 57243407966209 17 [7]))) (row 67068061779457 17 [] (leaf 67067869896193 17 []) (leaf 70359497903131 17 [15]))) (row 600082651433533 17 [] (row 268142885208067 17 [] (row 157472795916617 18 [10] (leaf 134071442866177 17 []) (leaf 223067373045973 17 [])) (row 536284648714369 17 [1] .nil (leaf 562944400171561 17 []))) (row 2251522787246209 18 [7,17] (row 1072502725435681 19 [19] (leaf 917264982722063 17 []) .nil) (row 2498088269660161 17 [] .nil (leaf 4503043427008771 17 [])))))))
private def B42 : Cache := (row 1219766173699 17 [17] B40 B41)
private def B43 : Cache := (row 261840986401 17 [17] B39 B42)
private def B44 : Cache := (row 28903563529 29 [] B36 B43)
private def B45 : Cache := (row 2147483647 44 [] B29 B44)
private def B46 : Cache := (row 85406647 30 [] B19 B45)
private def B47 : Cache := (row 1163051 38 [] B8 B46)
def table : Cache := B47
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
private theorem v1 : validate B1=true := checked_row (by decide +kernel) (by decide +kernel) v0
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v2 : validate B2=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v3 : validate B3=true := checked_row (by decide +kernel) v2 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v4 : validate B4=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v5 : validate B5=true := checked_row (by decide +kernel) v3 v4
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v6 : validate B6=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v7 : validate B7=true := checked_row (by decide +kernel) v5 v6
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v8 : validate B8=true := checked_row (by decide +kernel) v1 v7
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v9 : validate B9=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v10 : validate B10=true := checked_row (by decide +kernel) (by decide +kernel) v9
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v11 : validate B11=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v12 : validate B12=true := checked_row (by decide +kernel) (by decide +kernel) v11
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v13 : validate B13=true := checked_row (by decide +kernel) v10 v12
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v14 : validate B14=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v15 : validate B15=true := checked_row (by decide +kernel) (by decide +kernel) v14
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v16 : validate B16=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v17 : validate B17=true := checked_row (by decide +kernel) (by decide +kernel) v16
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v18 : validate B18=true := checked_row (by decide +kernel) v15 v17
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v19 : validate B19=true := checked_row (by decide +kernel) v13 v18
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v20 : validate B20=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v21 : validate B21=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v22 : validate B22=true := checked_row (by decide +kernel) v20 v21
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v23 : validate B23=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v24 : validate B24=true := checked_row (by decide +kernel) v23 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v25 : validate B25=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v26 : validate B26=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v27 : validate B27=true := checked_row (by decide +kernel) v25 v26
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v28 : validate B28=true := checked_row (by decide +kernel) v24 v27
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v29 : validate B29=true := checked_row (by decide +kernel) v22 v28
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v30 : validate B30=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v31 : validate B31=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v32 : validate B32=true := checked_row (by decide +kernel) v30 v31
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
private theorem v36 : validate B36=true := checked_row (by decide +kernel) v32 v35
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v37 : validate B37=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v38 : validate B38=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v39 : validate B39=true := checked_row (by decide +kernel) v37 v38
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v40 : validate B40=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v41 : validate B41=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v42 : validate B42=true := checked_row (by decide +kernel) v40 v41
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v43 : validate B43=true := checked_row (by decide +kernel) v39 v42
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v44 : validate B44=true := checked_row (by decide +kernel) v36 v43
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v45 : validate B45=true := checked_row (by decide +kernel) v29 v44
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v46 : validate B46=true := checked_row (by decide +kernel) v19 v45
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v47 : validate B47=true := checked_row (by decide +kernel) v8 v46
theorem all_checked : validate table = true := v47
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

def group (row : Nat→Nat→Nat) (x m : Nat) : List Nat → Nat → Nat → Nat
  | [],_,c=>c
  | q::qs,d,c=>
    if c ≤ max x (2*d*m-1) then c else
    let cut:=group row x m qs d c
    let e:=d*q
    if cut ≤ max x (2*e-1) then cut else
    group row x m qs e (row e cut)


theorem group_le {row : Nat→Nat→Nat} (low : ∀d c,row d c≤c) (x m : Nat) (qs : List Nat) (d c : Nat) :
    group row x m qs d c≤c := by
  induction qs generalizing d c with
  | nil=>rfl
  | cons q qs ih=>
    unfold group
    split
    · rfl
    · dsimp only
      split
      · exact ih _ _
      · exact (ih _ _).trans ((low _ _).trans (ih _ _))

theorem group_good {row : Nat→Nat→Nat} (low : ∀d c,row d c≤c) {x m p v}
    (lo : x≤p) (large : p≤v)
    (good : ∀d c k,1≤k → p+1=2^k*d → row d c≤v)
    {us qs : List Nat} (sub : us.Sublist qs) (positive : ∀q∈us,0<q)
    (bounded : ∀q∈us,m≤q) (d c k : Nat) (hk : 1≤k)
    (seed : p+1=2^k*d → c≤v) (form : p+1=2^k*(d*us.prod)) :
    group row x m qs d c≤v := by
  have h2 : 2≤2^k := by simpa using Nat.pow_le_pow_right (by decide : 0<2) hk
  have enough {e : Nat} {rs : List Nat} (pos : ∀u∈rs,0<u) (eq : p+1=2^k*(e*rs.prod)) : 2*e≤p+1 := by
    rw [eq,←Nat.mul_assoc]
    exact (Nat.mul_le_mul_right e h2).trans (Nat.le_mul_of_pos_right _ (List.prod_pos pos))
  induction sub generalizing d c with
  | slnil=>exact (group_le low ..).trans (seed (by simpa using form))
  | @cons us qs q sub ih=>
    unfold group
    split
    · rename_i cut
      cases us with
      | nil=>exact seed (by simpa using form)
      | cons t ts=>
        have pos : ∀u∈ts,0<u := fun u h=>positive u (List.mem_cons_of_mem _ h)
        have eq : p+1=2^k*((d*t)*ts.prod) := by simpa [Nat.mul_assoc] using form
        have bound : 2*d*m≤p+1 := (Nat.mul_le_mul_left _ (bounded t List.mem_cons_self)).trans
          (by simpa only [Nat.mul_assoc] using enough pos eq)
        omega
    · dsimp only
      have pass:=ih positive bounded d c seed form
      split
      · exact pass
      · exact (group_le low ..).trans ((low _ _).trans pass)
  | @cons_cons us qs q sub ih=>
    have pos : ∀u∈us,0<u := fun u h=>positive u (List.mem_cons_of_mem _ h)
    have eq : p+1=2^k*((d*q)*us.prod) := by simpa [Nat.mul_assoc] using form
    have qr:=enough pos eq
    have bound : 2*d*m≤p+1 := (Nat.mul_le_mul_left _ (bounded q List.mem_cons_self)).trans
      (by simpa only [Nat.mul_assoc] using qr)
    unfold group
    split
    · omega
    · dsimp only
      split
      · omega
      · exact ih pos (fun u h=>bounded u (List.mem_cons_of_mem _ h)) (d*q) _
          (good (d*q) _ k hk) eq
def limits (row : Nat→Nat→Nat) (x m : Nat) (seed : Nat→Nat) : List Nat→List (Nat×Nat)
  | [] => []
  | r::rs => (r,max 2 (group row x m rs r (seed r))) :: limits row x m seed rs

theorem keys (row : Nat→Nat→Nat) (x m : Nat) (seed : Nat→Nat) (rs : List Nat) :
    (limits row x m seed rs).map Prod.fst=rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [limits,ih]

theorem charge {row : Nat→Nat→Nat} (h : ∀d c,row d c≤c) {x m p v}
    (lo : x≤p) (large : p≤v) (v2 : 2≤v)
    (good : ∀d c k,1≤k → p+1=2^k*d → row d c≤v)
    (seed : Nat→Nat) (seedGood : ∀d k,1≤k → p+1=2^k*d → seed d≤v)
    {us qs : List Nat} (sub : us.Sublist qs) (bounded : ∀q∈us,m≤q)
    (pos : ∀q∈us,0<q) (ne : us≠[]) (k : Nat) (hk : 1≤k)
    (form : p+1=2^k*us.prod) :
    ∃pair∈limits row x m seed qs,pair.1∈us ∧ pair.2≤v := by
  induction sub with
  | slnil=>exact (ne rfl).elim
  | cons q sub ih=>
    obtain ⟨e,mem,inside,le⟩:=ih bounded pos ne form
    exact ⟨e,List.mem_cons_of_mem _ mem,inside,le⟩
  | @cons_cons us qs r sub ih=>
    refine ⟨_,List.mem_cons_self,List.mem_cons_self,max_le v2 ?_⟩
    exact group_good h lo large good sub (fun q hq=>pos q (List.mem_cons_of_mem r hq))
      (fun q hq=>bounded q (List.mem_cons_of_mem r hq)) r (seed r) k hk
      (seedGood r k hk) (by simpa using form)

theorem fold_min_le (xs : List Nat) (b : Nat) : xs.foldl min b≤b := by
  induction xs generalizing b with
  | nil=>rfl
  | cons r rs ih=>exact (ih _).trans (min_le_left ..)

theorem fold_min_mem (xs : List Nat) (b : Nat) {r} (h : r∈xs) : xs.foldl min b≤r := by
  induction xs generalizing b with
  | nil=>simp at h
  | cons a xs ih=>
    rcases List.mem_cons.mp h with rfl|mem
    · exact (fold_min_le xs (min b r)).trans (min_le_right b r)
    · exact ih _ mem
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
    (seedGood : ∀p∈S,∀d k,1≤k → p+1=2^k*d → seed d≤PP77DeepHeight.fast s p)
    (low : ∀d c,row d c≤c)
    (sound : ∀p∈S,∀d c k,1≤k → p+1=2^k*d → row d c≤PP77DeepHeight.fast s p) :
    let P := limits row x (s.openPrimes.foldl min 1000000) seed os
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
      seed (seedGood p mem) (List.filter_sublist (l:=os) (p:=fun r=>decide (r∈used p)))
      (fun q h=>fold_min_mem _ _ (perm.mem_iff.mp (List.mem_filter.mp h).1))
      (fun q h=>((used_iff.mp (eq ▸ List.mem_toFinset.mpr h)).1).pos) ne _
      (Nat.prime_two.factorization_pos_of_dvd (by omega) even) shape
    have inP : (v.1,v.2)∈P := hv
    have lookup := PP77DyadicGroups.lookup_of_member (P:=P) (by rw [show P.map Prod.fst=os from keys _ _ _ _ _]; exact nd) inP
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

/-! Use one table of checked dyadic primality tests for the catalogue and the root weights. -/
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

def exponent (x d : Nat) := max 1 (Nat.log2 (x/d)+1)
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
        have small := PP77ZeroBudget.dyadic_start pos (least p mem) one form
        change exponent x d≤k at small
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

private def B0 : Prices := (.branch 487 [(6,501124257108)] (.branch 127 [(26,307067158182115810375368703),(3,8167707988)] (.branch 61 [(20,3923072340),(18,61298004),(14,10508228),(10,957780),(6,59860)] (.branch 47 [(15,106351628499626801583444),(6,1475924)] (.branch 37 [(5,357842042605930235713028095)] .nil .nil) .nil) (.branch 71 [(15,2682304162269958481379327),(3,2229588)] .nil .nil)) (.branch 383 [(17,201783290189140)] (.branch 281 [(3,148044659381588)] (.branch 191 [(5,461809663092788344737759231)] .nil .nil) .nil) (.branch 443 [(11,14587140592980),(7,869460)] .nil .nil))) (.branch 1523 [(15,48974091604),(3,47826260)] (.branch 761 [(23,1566141928788),(1,6117741908)] (.branch 751 [(22,3091123754324),(14,3018675540),(4,10337928)] (.branch 563 [(5,17679700)] .nil .nil) .nil) (.branch 887 [(13,7130666324)] .nil .nil)) (.branch 1951 [(30,29650471918984),(24,501896009044),(22,21509828957),(18,7811611034),(12,336091076),(8,7658324),(4,478644)] (.branch 1739 [(17,211428685462290),(9,218436948)] (.branch 1531 [(12,5680539489),(8,6009684)] .nil .nil) .nil) (.branch 2251 [(6,1297613153435006271487)] .nil .nil))))
private def B1 : Prices := (.branch 6007 [(30,14183627731298979399335935),(14,6181218506068),(1,94317908)] (.branch 3547 [(10,228117009748),(1,3480788)] (.branch 3337 [(10,57609295833385489748),(6,3274708)] (.branch 3061 [(2,34557552290317)] (.branch 2627 [(23,1351594890580),(11,21118670164),(7,3535490),(1,220967)] .nil .nil) .nil) (.branch 3407 [(7,6847288660)] .nil .nil)) (.branch 4699 [(16,1297961431806189589844),(4,295122260),(2,49098)] (.branch 4513 [(1,10406269500581400805375)] (.branch 4331 [(7,8913220359508),(1,531268)] .nil .nil) .nil) (.branch 5969 [(1,3071058203988)] .nil .nil))) (.branch 7067 [(21,533967422951036523603034111),(15,14203049300),(1,221922644)] (.branch 6143 [(15,3236435382850900),(13,192906580),(9,48226644),(3,3014164)] (.branch 6121 [(20,100776396805460),(12,4217762141),(8,24026964),(2,1501684)] (.branch 6091 [(20,97932105044),(12,4197090215),(6,23909204)] .nil .nil) .nil) (.branch 6673 [(1,15386890400482979741695)] .nil .nil)) (.branch 8191 [(8,2157711396787540),(6,1377959),(2,344488)] (.branch 7747 [(2,112281441)] (.branch 7103 [(5,233888170726740)] .nil .nil) .nil) (.branch 8977 [(1,2649542744795050317709311)] .nil .nil))))
private def B2 : Prices := (.branch 2257 [(6,162633989743603351551)] B0 B1)
private def B3 : Prices := (.branch 16381 [(12,276170199610512724),(1,64300884)] (.branch 13561 [(22,3488576001364),(8,9344400002),(1,2281346)] (.branch 11651 [(1,371336339367801207570)] (.branch 9397 [(10,41530346285363740628308),(2,9221588)] (.branch 9017 [(17,1216153685312492884),(11,776661517),(5,17697364),(3,276520),(1,69129)] .nil .nil) .nil) (.branch 12241 [(20,3224581273113940),(18,12300801364),(14,3075200340),(8,192200020),(6,3003124)] .nil .nil)) (.branch 15583 [(8,64139788899668),(1,3823028)] (.branch 15493 [(8,279097076107404378111)] (.branch 13627 [(2,213962068)] .nil .nil) .nil) (.branch 15607 [(6,2303186678067079776567295),(1,957228)] .nil .nil))) (.branch 24571 [(6,395056600404),(1,1507020)] (.branch 24257 [(13,547705028360834),(5,190433620)] (.branch 18793 [(4,346669661377223603519487)] (.branch 18013 [(4,1243891214679979414868)] .nil .nil) .nil) (.branch 24481 [(16,6762160845296302904660),(14,1537537364),(10,384384340),(1,24024020)] .nil .nil)) (.branch 27823 [(1,408999126005)] (.branch 27787 [(1,1873863948862051668)] (.branch 27253 [(1,31420569765050400636927)] .nil .nil) .nil) (.branch 28157 [(1,221051220)] .nil .nil))))
private def B4 : Prices := (.branch 54031 [(8,848358740),(2,13255604)] (.branch 37591 [(14,604394313044),(8,590228820),(2,9222324)] (.branch 36067 [(22,593808577615188),(14,144972797268),(10,566299988),(1,32671152)] (.branch 31231 [(1,1944107066788090800)] (.branch 28411 [(6,114199188820)] .nil .nil) .nil) (.branch 36671 [(3,1062985096)] .nil .nil)) (.branch 48991 [(10,196921349460),(1,48076500)] (.branch 48767 [(7,6272671110484),(1,5982084)] (.branch 39901 [(2,40095929684)] .nil .nil) .nil) (.branch 53321 [(1,391910333136)] .nil .nil))) (.branch 56821 [(2,13940084)] (.branch 56701 [(6,10242131446786573),(1,3477660)] (.branch 56351 [(1,4060517481631277121535)] (.branch 56261 [(1,506754037270982950911)] .nil .nil) .nil) (.branch 56767 [(10,3828179896536225108)] .nil .nil)) (.branch 71501 [(1,8770788)] (.branch 62977 [(2,16589694864545108)] (.branch 56827 [(18,1048273125476692689682431),(3,14276154708)] .nil .nil) .nil) (.branch 72031 [(2,18974741743621460)] .nil .nil))))
private def B5 : Prices := (.branch 28351 [(8,327753986586870695),(2,4769447)] B3 B4)
private def B6 : Prices := (.branch 9007 [(2,130543299)] B2 B5)
private def B7 : Prices := (.branch 108061 [(2,297843878413)] (.branch 92903 [(1,182337620)] (.branch 83287 [(1,85702537991508)] (.branch 75181 [(8,75548284244),(6,18444404),(1,2654666)] (.branch 72223 [(1,1161213334868)] .nil .nil) .nil) (.branch 91697 [(3,49469954300587627860)] .nil .nil)) (.branch 98047 [(1,105791478659273807188)] (.branch 97927 [(10,393621624148),(1,96099028)] (.branch 95377 [(2,6431911392040015188),(1,365610)] .nil .nil) .nil) (.branch 106783 [(4,6706541908),(1,1637338)] .nil .nil))) (.branch 123469 [(2,20194039)] (.branch 113257 [(1,6946428)] (.branch 108701 [(3,13981701199188)] (.branch 108133 [(1,1738580251988)] .nil .nil) .nil) (.branch 113647 [(1,31988786678235922431)] .nil .nil)) (.branch 143867 [(1,70590740)] (.branch 138521 [(11,69598860628),(1,271870548)] (.branch 131071 [(24,8838997431939323220),(20,2107381208404),(10,131711325524),(6,118730160),(1,7420634)] .nil .nil) .nil) (.branch 144061 [(1,37949220062582100)] .nil .nil))))
private def B8 : Prices := (.branch 195967 [(1,54130157034850724697428)] (.branch 168127 [(14,1550697870440282892271615),(2,2639818068)] (.branch 146683 [(8,9212474708),(4,35986228),(1,2249138)] (.branch 144271 [(1,144975811924)] (.branch 144167 [(7,18108912980),(5,17684484),(1,4421120)] .nil .nil) .nil) (.branch 150343 [(4,177493686033517767590674431),(1,2127930)] .nil .nil)) (.branch 194437 [(1,190807508)] (.branch 190753 [(1,3066958271828)] (.branch 186721 [(6,750532777300)] .nil .nil) .nil) (.branch 194911 [(8,8595596662724),(1,47818164)] .nil .nil))) (.branch 218111 [(7,109588272468),(1,26754948)] (.branch 217331 [(1,3915087242464229064703)] (.branch 216401 [(1,487291731481301352447)] (.branch 196583 [(5,1543307604)] .nil .nil) .nil) (.branch 218047 [(2,31423884414376145321983)] .nil .nil)) (.branch 226477 [(2,222249428)] (.branch 225367 [(1,3266365281)] (.branch 222259 [(4,14294067795284),(2,3407970),(1,851991)] .nil .nil) .nil) (.branch 227291 [(1,490488255141819798868)] .nil .nil))))
private def B9 : Prices := (.branch 144103 [(12,2429458169493542228),(8,565652308),(2,35353268)] B7 B8)
private def B10 : Prices := (.branch 332149 [(4,325948884)] (.branch 285877 [(1,294168170943828)] (.branch 262111 [(22,1078851582383444),(2,1053565998420),(1,1004757)] (.branch 251837 [(1,73225493)] (.branch 249727 [(14,68979786014186913748308),(10,3921046868),(1,245065428)] .nil .nil) .nil) (.branch 277183 [(1,79892560352859916337151)] .nil .nil)) (.branch 291463 [(1,1312632658192286875647)] (.branch 290893 [(1,292314109268)] (.branch 288721 [(6,1216899703951938900),(1,17708220)] .nil .nil) .nil) (.branch 303067 [(10,2729784856536588222463),(1,297409748)] .nil .nil))) (.branch 372641 [(11,54992105266969608189902847),(1,731370068)] (.branch 336253 [(1,1384020819924308)] (.branch 333841 [(1,20475580)] (.branch 333629 [(1,171652551103828)] .nil .nil) .nil) (.branch 366787 [(6,96620741068674388),(1,22496268)] .nil .nil)) (.branch 388747 [(1,7003043377365592834047)] (.branch 388111 [(4,261165435),(2,4080708)] (.branch 384977 [(9,3010566076),(1,129528260)] .nil .nil) .nil) (.branch 391711 [(12,98023256355),(2,1537596244),(1,1386053)] .nil .nil))))
private def B11 : Prices := (.branch 452917 [(2,16318054659438103494655)] (.branch 434803 [(1,436927157588)] (.branch 432461 [(3,3476589729108)] (.branch 426497 [(1,491717562950306414723071)] (.branch 423799 [(1,6498250)] .nil .nil) .nil) (.branch 434591 [(1,55899407603028)] .nil .nil)) (.branch 444517 [(1,256246604231660898615295)] (.branch 441659 [(1,216707348)] (.branch 436153 [(12,459573824364827988),(1,1712045908)] .nil .nil) .nil) (.branch 445183 [(1,4009851985823359041535)] .nil .nil))) (.branch 501757 [(1,492390868)] (.branch 499423 [(8,147403652248387926347481087),(1,122525108)] (.branch 453631 [(1,28490446164)] (.branch 452953 [(1,2039918962016348274687)] .nil .nil) .nil) (.branch 499711 [(8,128550977230164),(1,84065666)] .nil .nil)) (.branch 524221 [(20,134856190547284),(1,526781994324)] (.branch 504313 [(1,1979596628)] .nil .nil) (.branch 524287 [(6,539492676359508),(2,32156268),(1,2009765)] .nil .nil))))
private def B12 : Prices := (.branch 393143 [(1,202272580916564)] B10 B11)
private def B13 : Prices := (.branch 247777 [(6,15935198287188),(1,15196988)] B9 B12)
private def B14 : Prices := (.branch 72187 [(10,4868054013621654868),(1,70839508)] B6 B13)
private def B15 : Prices := (.branch 746701 [(1,3001395533140)] (.branch 606097 [(14,38979711096148),(1,9516531028)] (.branch 577459 [(14,9284481275220),(1,6217286567)] (.branch 576671 [(1,74174493447508)] (.branch 573151 [(1,140613044)] .nil .nil) .nil) (.branch 581561 [(1,5238235805786426048511)] .nil .nil)) (.branch 667187 [(7,1340892861780),(5,81841604),(1,20460400)] (.branch 639497 [(1,11621475)] (.branch 637367 [(1,320240375124)] .nil .nil) .nil) (.branch 733529 [(1,1474225067348)] .nil .nil))) (.branch 777367 [(2,762856148)] (.branch 770047 [(18,3095235745108),(1,176870614005)] (.branch 769907 [(3,377767700)] (.branch 762889 [(14,12265855472980),(8,11978374484),(6,187162100),(1,46790524)] .nil .nil) .nil) (.branch 776221 [(10,199683353171284),(1,190432884)] .nil .nil)) (.branch 783487 [(1,12899362327057748)] (.branch 783421 [(4,787248272724),(1,12012454)] (.branch 780161 [(7,1605575365711188),(1,5981233)] .nil .nil) .nil) (.branch 786271 [(18,50567180539220),(12,182333583674),(1,3086375764)] .nil .nil))))
private def B16 : Prices := (.branch 1048573 [(12,16859130058068),(1,4115998548)] (.branch 909127 [(1,3654273553748)] (.branch 897509 [(1,440377748)] (.branch 869111 [(7,117219978440237995348),(1,106610948)] (.branch 854263 [(1,13734981752148)] .nil .nil) .nil) (.branch 905797 [(6,261078210027092042579967),(1,55555548)] .nil .nil)) (.branch 1040257 [(1,261334750548)] (.branch 999241 [(6,980588500),(1,61286780)] (.branch 909151 [(1,913592505684)] .nil .nil) .nil) (.branch 1048447 [(18,154723467870788466105122815),(14,240815774416),(2,16462015828),(1,4019045)] .nil .nil))) (.branch 1140079 [(1,18770307742782804)] (.branch 1106393 [(1,8482345)] (.branch 1100003 [(1,33733424)] (.branch 1098793 [(1,38660341760603979775)] .nil .nil) .nil) (.branch 1108097 [(1,583800152764274004)] .nil .nil)) (.branch 1154837 [(1,9066240340)] (.branch 1153343 [(7,10388390210060739936255),(1,140926247)] (.branch 1149781 [(1,70519900)] .nil .nil) .nil) (.branch 1155547 [(6,18143628628),(1,70873548)] .nil .nil))))
private def B17 : Prices := (.branch 786431 [(1,3626772847157869096730623)] B15 B16)
private def B18 : Prices := (.branch 1564481 [(1,12576992089428)] (.branch 1278923 [(1,184312228679537819385855)] (.branch 1173463 [(1,1321201882383266086911)] (.branch 1173313 [(8,5410951157339093783805951),(1,287852788)] (.branch 1163263 [(8,171667318811324753131864063),(1,285387188)] .nil .nil) .nil) (.branch 1202743 [(4,309406412920148),(1,18442058)] .nil .nil)) (.branch 1356673 [(1,95467375269743951871)] (.branch 1334479 [(10,20953099604),(6,1309568724),(4,81848044),(1,14031092)] (.branch 1334303 [(1,163674500)] .nil .nil) .nil) (.branch 1465201 [(1,5616602)] .nil .nil))) (.branch 1722247 [(1,1690098388)] (.branch 1572607 [(1,24692026708)] (.branch 1568767 [(6,394107737428)] (.branch 1566847 [(1,28903225611659589820874751)] .nil .nil) .nil) (.branch 1708543 [(1,3939631932490992305831935)] .nil .nil)) (.branch 1738151 [(1,13973139576148)] (.branch 1735807 [(2,500312304536774307217407)] (.branch 1723343 [(1,845586964)] .nil .nil) .nil) (.branch 1744541 [(1,3423952468)] .nil .nil))))
private def B19 : Prices := (.branch 1999147 [(1,463595422955)] (.branch 1816543 [(2,29206678689108)] (.branch 1814431 [(1,7122246484)] (.branch 1812667 [(1,1020440803218349359103)] (.branch 1804379 [(1,507887537002196762623)] .nil .nil) .nil) (.branch 1816063 [(1,523444521605206084943871)] .nil .nil)) (.branch 1982089 [(1,71412282254521272369151)] (.branch 1979041 [(1,31819348399444)] (.branch 1975433 [(1,664648541)] .nil .nil) .nil) (.branch 1994623 [(1,489347508)] .nil .nil))) (.branch 2290591 [(1,385342850)] (.branch 2096893 [(1,19340424260476521408364543)] (.branch 2080387 [(14,8768403837633779028),(6,32664849748),(1,127597068)] (.branch 2012921 [(1,3950692948)] .nil .nil) .nil) (.branch 2217401 [(7,285213919106388),(1,272001188)] .nil .nil)) (.branch 2306671 [(1,151908506450351444)] (.branch 2298811 [(1,35248434)] .nil .nil) (.branch 2405791 [(10,37774126420),(2,2360882900),(1,6148131)] .nil .nil))))
private def B20 : Prices := (.branch 1778071 [(8,1829639648793940),(6,436220084),(1,109055020)] B18 B19)
private def B21 : Prices := (.branch 1163051 [(1,156864673378771227988)] B17 B20)
private def B22 : Prices := (.branch 3121087 [(1,1757015781273862406143)] (.branch 2996537 [(3,1357200757)] (.branch 2980937 [(1,91415400)] (.branch 2690047 [(2,193838314668945930452991),(1,10311845)] (.branch 2668961 [(1,21455998113108)] .nil .nil) .nil) (.branch 2986981 [(1,31405970)] .nil .nil)) (.branch 3109087 [(1,7001041527331226648575)] (.branch 3104887 [(2,111865343489819977711615)] (.branch 3079627 [(1,6934703504820059242495)] .nil .nil) .nil) (.branch 3120517 [(2,13152338116995274068),(1,11961980)] .nil .nil))) (.branch 3471613 [(1,250156080210793115680767)] (.branch 3145721 [(7,6473910058308948),(1,385875108)] (.branch 3135487 [(6,56483912339300137566207),(1,192309868)] (.branch 3128771 [(1,880670744357975883775)] .nil .nil) .nil) (.branch 3392789 [(1,426170488148)] .nil .nil)) (.branch 3533521 [(1,221923964244)] (.branch 3533507 [(1,27740385620)] (.branch 3478361 [(1,27962831623508)] .nil .nil) .nil) (.branch 3600577 [(2,948480774986093908)] .nil .nil))))
private def B23 : Prices := (.branch 4603061 [(1,2530559546431111167)] (.branch 3966337 [(10,65301936183006548),(1,3892298708)] (.branch 3628927 [(2,841535888776)] (.branch 3624223 [(1,889142708)] (.branch 3623299 [(1,56890625364)] .nil .nil) .nil) (.branch 3633151 [(1,3738521757373780)] .nil .nil)) (.branch 4571327 [(1,35046839)] (.branch 4194271 [(16,4835665232048864672874495),(4,263422588244),(1,64312154)] (.branch 3995647 [(1,1052551955736778068)] .nil .nil) .nil) (.branch 4574341 [(1,75312139150382420)] .nil .nil))) (.branch 4849627 [(1,1218329761108)] (.branch 4811581 [(6,77361394832724),(2,272409507)] (.branch 4811263 [(1,173344018031851637571583)] (.branch 4693061 [(1,2357994083668)] .nil .nil) .nil) (.branch 4811647 [(1,5191706537848774939988)] .nil .nil)) (.branch 5338027 [(1,11738445511764475903)] (.branch 5337851 [(1,686582807221588)] (.branch 5314193 [(3,10429989460)] .nil .nil) .nil) (.branch 5380093 [(1,5406376547668)] .nil .nil))))
private def B24 : Prices := (.branch 3608197 [(1,56653503828)] B22 B23)
private def B25 : Prices := (.branch 6952817 [(1,13973567657300)] (.branch 6267367 [(6,451611386972706294464511),(1,354829392)] (.branch 6233351 [(1,12233990228)] (.branch 6209773 [(1,390006863188)] (.branch 6160337 [(9,887798125365653734948863),(1,2015114679)] .nil .nil) .nil) (.branch 6241033 [(1,28107113893206968762367)] .nil .nil)) (.branch 6894101 [(1,216493155668)] (.branch 6291437 [(1,771749604)] (.branch 6290681 [(1,809140873418068)] .nil .nil) .nil) (.branch 6915967 [(1,7786686601026661777407)] .nil .nil))) (.branch 7250779 [(6,28461724500),(1,111178610)] (.branch 7211707 [(6,486333816426965849428),(1,442318028)] (.branch 7209409 [(1,8117072921490375049215)] (.branch 6961337 [(1,853924004)] .nil .nil) .nil) (.branch 7217029 [(1,464146341909844)] .nil .nil)) (.branch 7928863 [(1,7967598138708)] (.branch 7273087 [(1,16377535951516599320575)] (.branch 7257853 [(1,441207107265253059)] .nil .nil) .nil) (.branch 7995331 [(1,336260776)] .nil .nil))))
private def B26 : Prices := (.branch 10231313 [(1,20080656980)] (.branch 9306041 [(3,167642731119578231865343),(1,65230914)] (.branch 9233407 [(1,9501199637501268)] (.branch 9226687 [(6,593392796259668),(1,565903468)] (.branch 9148661 [(1,70139733)] .nil .nil) .nil) (.branch 9239899 [(4,580314936660),(1,130780107)] .nil .nil)) (.branch 9623167 [(1,151096552788)] (.branch 9623161 [(14,10139911689816331604),(8,103609000168),(4,2360882164),(1,147555134)] (.branch 9621943 [(1,43333378909380152393727)] .nil .nil) .nil) (.branch 9698107 [(6,9979377137046868),(2,594817228),(1,37176075)] .nil .nil))) (.branch 10763041 [(1,115881664744)] (.branch 10674991 [(1,9669899538)] (.branch 10674353 [(3,21967873582126420),(1,81836705)] (.branch 10414493 [(1,93805413588105277997055)] .nil .nil) .nil) (.branch 10675831 [(2,163696074)] .nil .nil)) (.branch 11737169 [(5,23589017965908),(1,359939848)] (.branch 11719657 [(1,2944227857748)] .nil .nil) (.branch 11737183 [(1,46072355668)] .nil .nil))))
private def B27 : Prices := (.branch 7995391 [(6,31384574804),(2,289815233)] B25 B26)
private def B28 : Prices := (.branch 6152191 [(12,1545561625940),(6,24149400404),(4,377334380),(1,64685892)] B24 B27)
private def B29 : Prices := (.branch 2657191 [(1,41721441620)] B21 B28)
private def B30 : Prices := (.branch 571511 [(1,1121685588)] B14 B29)
private def B31 : Prices := (.branch 13913657 [(1,426685480)] (.branch 12534271 [(1,196804767060)] (.branch 12436729 [(1,781092910420)] (.branch 12319217 [(1,6044629140)] (.branch 11986147 [(1,11762405588)] .nil .nil) .nil) (.branch 12474367 [(1,3133827110228)] .nil .nil)) (.branch 13787717 [(1,1731884324180)] (.branch 12581357 [(1,25187254532442)] (.branch 12535807 [(10,845373621016754214228),(1,12301805268)] .nil .nil) .nil) (.branch 13838681 [(1,973810603045299421183)] .nil .nil))) (.branch 15780389 [(1,142137108040322948005887)] (.branch 14383639 [(1,236812826559468884)] (.branch 14359571 [(1,1761440708)] (.branch 13959103 [(1,3590988255024468)] .nil .nil) .nil) (.branch 14493307 [(1,2039751625142693789695)] .nil .nil)) (.branch 16646017 [(10,299867983833611766857727),(2,16335291348),(1,63809730)] (.branch 15990781 [(1,72016075352963207397375)] (.branch 15980641 [(1,15682335700)] .nil .nil) .nil) (.branch 16777183 [(1,154742200539395318154788863)] .nil .nil))))
private def B32 : Prices := (.branch 19396213 [(1,2795288884454360650612735)] (.branch 18466303 [(4,5322549459821483033362431),(1,283149978)] (.branch 18387427 [(1,18044195028)] (.branch 18241217 [(1,559397320)] (.branch 17730617 [(5,570151583176020),(1,372849544)] .nil .nil) .nil) (.branch 18445183 [(1,4525218228)] .nil .nil)) (.branch 18775423 [(1,330300734478607187967)] (.branch 18609881 [(7,83811453137009273470975),(1,2282812068)] (.branch 18478651 [(4,18133716180),(1,283339314)] .nil .nil) .nil) (.branch 19396177 [(6,87352615509612184993791),(1,1098122019)] .nil .nil))) (.branch 21352129 [(1,56125595)] (.branch 21336827 [(1,448682989)] (.branch 20395553 [(1,2501854500)] (.branch 19398619 [(1,304584183124)] .nil .nil) .nil) (.branch 21351661 [(1,20953096660)] .nil .nil)) (.branch 23472881 [(1,46069441108)] (.branch 23454481 [(1,1508420093302100)] (.branch 21517757 [(1,578523073)] .nil .nil) .nil) (.branch 23766791 [(1,182212063)] .nil .nil))))
private def B33 : Prices := (.branch 17514127 [(1,4061466772715)] B31 B32)
private def B34 : Prices := (.branch 25161727 [(1,106051510410463761748)] (.branch 25034561 [(1,12578431587668)] (.branch 24948607 [(6,105153253391035880788),(1,1412474979)] (.branch 24641489 [(1,55487700339127088054271)] (.branch 24638387 [(1,202823710583117140)] .nil .nil) .nil) (.branch 24952831 [(1,275105651899010)] .nil .nil)) (.branch 25083391 [(6,108258652429088934155604),(1,1538447980)] (.branch 25079311 [(1,262519081186)] (.branch 25072651 [(1,84262424)] .nil .nil) .nil) (.branch 25100287 [(2,1766275674688945389567)] .nil .nil))) (.branch 27811481 [(1,15656471933527703683071)] (.branch 27555881 [(1,3380188068)] (.branch 27555761 [(1,1939064296429850722303)] (.branch 26457511 [(1,25963637460)] .nil .nil) .nil) (.branch 27601037 [(1,485562577922809659391)] .nil .nil)) (.branch 28491739 [(2,6989973300),(1,109218331)] (.branch 28226893 [(1,15890328099578357743615)] (.branch 27918311 [(1,491144121157865701375)] .nil .nil) .nil) (.branch 28720177 [(1,101625240)] .nil .nil))))
private def B35 : Prices := (.branch 33548287 [(1,8837446124111746388)] (.branch 31715329 [(1,130540621635343700)] (.branch 29097947 [(1,3569348164)] (.branch 29092027 [(10,29935770879219028),(1,28548975828)] (.branch 28989019 [(1,113791562580)] .nil .nil) .nil) (.branch 31560707 [(1,4059506121463124)] .nil .nil)) (.branch 33288097 [(1,74958130622536462893055)] (.branch 31981567 [(1,144032173223924551647231)] (.branch 31959331 [(6,125451027284),(2,1960172300),(1,122510767)] .nil .nil) .nil) (.branch 33292033 [(1,535274810856788)] .nil .nil))) (.branch 36768847 [(1,36082495188)] (.branch 35479481 [(1,4352149668)] (.branch 35459033 [(1,1113508193620)] (.branch 33554167 [(6,579272380325388342351188),(1,2057988908)] .nil .nil) .nil) (.branch 36482387 [(1,4475172804)] .nil .nil)) (.branch 36959743 [(1,159516389602404743861588)] (.branch 36954737 [(1,1160477287764)] .nil .nil) (.branch 36977503 [(1,2435196546448708948)] .nil .nil))))
private def B36 : Prices := (.branch 28986577 [(1,1777843388)] B34 B35)
private def B37 : Prices := (.branch 24412447 [(1,23956747988)] B33 B36)
private def B38 : Prices := (.branch 42703327 [(1,6009958986396263776255)] (.branch 38797201 [(8,698908239866472939126783),(4,9518246644),(1,594890414)] (.branch 38489509 [(1,2417346442580)] (.branch 37224377 [(1,4675778811220)] (.branch 37224163 [(4,2337875965268),(1,526865075)] .nil .nil) .nil) (.branch 38792539 [(10,2436378342740),(2,26104053671),(1,148704731)] .nil .nil)) (.branch 42673691 [(1,1501447022547841318911)] (.branch 40999589 [(1,86402422609112552788)] (.branch 40943641 [(1,430493138)] .nil .nil) .nil) (.branch 42699967 [(1,6009486108435389874175)] .nil .nil))) (.branch 47325407 [(1,362828119)] (.branch 43032887 [(1,5405389624660)] (.branch 42728969 [(1,19352936112)] (.branch 42704131 [(1,93907377177139085311)] .nil .nil) .nil) (.branch 43040731 [(10,708624372823577940),(2,42237304020),(1,164989467)] .nil .nil)) (.branch 47938021 [(2,50512227689483818324),(1,183762412)] (.branch 47773027 [(1,2930078988)] (.branch 47697857 [(1,95861753861460)] .nil .nil) .nil) (.branch 49203337 [(1,3462377034040389664767)] .nil .nil))))
private def B39 : Prices := (.branch 54673361 [(1,1716889331028)] (.branch 50063201 [(1,25153888212308)] (.branch 49282931 [(1,24761847272788)] (.branch 49277009 [(1,14203130839701284974493695)] (.branch 49217527 [(2,110828018128648662941695),(1,188667185)] .nil .nil) .nil) (.branch 49938431 [(1,439263084459115675647)] .nil .nil)) (.branch 50200543 [(1,3617330347977544982069247)] (.branch 50142241 [(1,3149200160084)] (.branch 50138623 [(1,3462332352514936630760788)] .nil .nil) .nil) (.branch 54673337 [(1,1716888577364)] .nil .nil))) (.branch 55836601 [(1,3591000410117460)] (.branch 55627577 [(1,426478089)] (.branch 55622891 [(1,7828225974402178613247)] (.branch 55111691 [(1,6180907362)] .nil .nil) .nil) (.branch 55825241 [(1,1753061434708)] .nil .nil)) (.branch 57885797 [(1,443791109)] (.branch 56983477 [(1,229047441118548)] (.branch 56898271 [(1,51541079944)] .nil .nil) .nil) (.branch 57973339 [(1,65272176979455860801535)] .nil .nil))))
private def B40 : Prices := (.branch 49209343 [(1,1772953430383575405953023)] B38 B39)
private def B41 : Prices := (.branch 66576067 [(6,37478993816624146939903),(1,4083332108)] (.branch 63963007 [(2,3923064428)] (.branch 63926143 [(8,575795507588066082553855),(1,15683213748)] (.branch 63426721 [(1,17853034816308275838975)] (.branch 63216091 [(1,248144229204)] .nil .nil) .nil) (.branch 63962953 [(1,980765278)] .nil .nil)) (.branch 64549721 [(1,32432533951828)] (.branch 64548017 [(1,86870565506)] (.branch 64224859 [(1,1008415919444)] .nil .nil) .nil) (.branch 66572383 [(1,4046955556579130130)] .nil .nil))) (.branch 73813951 [(6,16257437097047),(1,3104403880)] (.branch 73337293 [(1,4829712883519935828)] (.branch 67108351 [(16,18536720866165638426875220),(4,4214762354004),(1,1028994714)] (.branch 66584449 [(1,734095391760616)] .nil .nil) .nil) (.branch 73531687 [(1,19370059707595445588)] .nil .nil)) (.branch 74439737 [(11,335246771814757723799551),(3,100183124903),(1,570704649)] (.branch 73912529 [(1,9735191441135981908)] (.branch 73858247 [(1,40604000691825934335)] .nil .nil) .nil) (.branch 74448683 [(9,2451452383483745620),(5,36529487124),(1,2283092944)] .nil .nil))))
private def B42 : Prices := (.branch 83421433 [(1,5493815673313645908)] (.branch 77585077 [(1,4989702781621588)] (.branch 76985287 [(1,20279823116208002388)] (.branch 76974319 [(4,21666344647843605643263)] (.branch 76970827 [(1,1354085108576558252031)] .nil .nil) .nil) (.branch 77585041 [(1,76136786900)] .nil .nil)) (.branch 83305223 [(1,2743081264177567060)] (.branch 82043837 [(1,2516011000)] (.branch 81582929 [(1,41974522266867028)] .nil .nil) .nil) (.branch 83315873 [(1,45803385570904244223)] .nil .nil))) (.branch 93751249 [(6,1507348081628500),(1,5750076604)] (.branch 85406647 [(1,5759543556572760593748)] (.branch 85394753 [(1,93892523874559459327)] (.branch 85029953 [(1,2670167270740)] .nil .nil) .nil) (.branch 86081461 [(1,84474607060)] .nil .nil)) (.branch 95876041 [(1,94086354900)] (.branch 95598091 [(1,24016279885140)] .nil .nil) (.branch 97649791 [(1,1076591646489218)] .nil .nil))))
private def B43 : Prices := (.branch 74613767 [(1,572038879)] B41 B42)
private def B44 : Prices := (.branch 58006231 [(1,215223178241889)] B40 B43)
private def B45 : Prices := (.branch 37219691 [(7,76598316230858068),(1,4214414241)] B37 B44)
private def B46 : Prices := (.branch 100138817 [(1,786156472660)] (.branch 99356287 [(1,1635806012715128148)] (.branch 98435053 [(1,110828017002748756099071)] (.branch 98434321 [(1,24149220084)] (.branch 98400667 [(1,110789301808552065630207)] .nil .nil) .nil) (.branch 98553971 [(1,2856791538450)] .nil .nil)) (.branch 99856417 [(1,1644040173691163988)] (.branch 99502849 [(1,6102841404)] (.branch 99356671 [(1,16714630823)] .nil .nil) .nil) (.branch 100126211 [(1,767634283)] .nil .nil))) (.branch 100663097 [(1,49199839387)] (.branch 100335583 [(1,393850608468)] (.branch 100278271 [(10,100768163779924),(1,97722479824)] (.branch 100266031 [(1,56444757481189825052671)] .nil .nil) .nil) (.branch 100646911 [(8,414263724888905044),(1,24692042164)] .nil .nil)) (.branch 113072177 [(1,7956747096924543254527)] (.branch 111655097 [(1,219141737044)] (.branch 111246137 [(1,13646192804)] .nil .nil) .nil) (.branch 113967103 [(1,7157741892948)] .nil .nil))))
private def B47 : Prices := (.branch 128449681 [(1,1861690391944)] (.branch 127640353 [(1,128263918671188)] (.branch 115462177 [(1,32499713582036640858111)] (.branch 115459129 [(1,15868581858548645887)] (.branch 115036219 [(1,112888876244)] .nil .nil) .nil) (.branch 115785727 [(1,130363139243005494427647)] .nil .nil)) (.branch 127926013 [(1,31384515188)] (.branch 127860223 [(8,128484862809428),(1,31368374708)] (.branch 127836937 [(1,4497862358104574787583)] .nil .nil) .nil) (.branch 127944647 [(1,3923635840)] .nil .nil))) (.branch 141845503 [(1,39925959653436285779967)] (.branch 133168771 [(1,522731815764)] (.branch 133152769 [(6,522669002580),(1,8166703164)] (.branch 128974553 [(1,271800623028864636244)] .nil .nil) .nil) (.branch 140728319 [(1,4525306359928148)] .nil .nil)) (.branch 147057367 [(1,2308996738388)] (.branch 145929689 [(1,20537777906334136532991)] (.branch 141913663 [(1,9986286246962221023231)] .nil .nil) .nil) (.branch 147078977 [(3,165596206502808437915647),(1,1127605489)] .nil .nil))))
private def B48 : Prices := (.branch 114880819 [(1,1847072801510740)] B46 B47)
private def B49 : Prices := (.branch 153933463 [(1,604240153428)] (.branch 147829207 [(1,8369407410)] (.branch 147730423 [(1,39849816649489511175508)] (.branch 147707477 [(1,4638408664404)] (.branch 147544483 [(1,1297814997381586878463)] .nil .nil) .nil) (.branch 147734401 [(6,1590601422788),(1,8364039932)] .nil .nil)) (.branch 148897663 [(1,612864318326003028)] (.branch 148879403 [(1,73050160404)] (.branch 147838939 [(1,38031662463145300)] .nil .nil) .nil) (.branch 150177761 [(1,10821448135662966507831295)] .nil .nil))) (.branch 163164233 [(1,1084936197)] (.branch 155170303 [(1,38068447668)] (.branch 153976831 [(1,106099926270887)] (.branch 153970591 [(4,633744542353675604)] .nil .nil) .nil) (.branch 155188027 [(1,43681546285597654515711)] .nil .nil)) (.branch 170811161 [(1,5363925951828)] (.branch 163773641 [(1,1255597913)] (.branch 163165811 [(1,20987255088043348)] .nil .nil) .nil) (.branch 173643257 [(1,3054764482502340902911)] .nil .nil))))
private def B50 : Prices := (.branch 197130737 [(1,55487369606029453033471)] (.branch 191164951 [(1,2905243983352027292)] (.branch 191045287 [(1,187479108308)] (.branch 190228021 [(1,11667318620)] (.branch 187795409 [(1,845755333994289890852863)] .nil .nil) .nil) (.branch 191055577 [(1,173066959595)] .nil .nil)) (.branch 196870111 [(1,193195202260)] (.branch 196845361 [(1,193170914260)] (.branch 195591937 [(2,55054235911867095580671)] .nil .nil) .nil) (.branch 197108221 [(1,543280896993805)] .nil .nil))) (.branch 200548351 [(1,201528096544084)] (.branch 200253377 [(1,1609853451982164)] (.branch 199466471 [(1,391486193748)] (.branch 198689087 [(1,6990750766998312976383)] .nil .nil) .nil) (.branch 200277443 [(5,1803938835331031505043455),(1,6141841584)] .nil .nil)) (.branch 201261061 [(1,50561072092500)] (.branch 200555743 [(4,221590652769724779902358868),(1,3075188058)] .nil .nil) (.branch 216654469 [(6,975724985856552677146623),(1,13288140764)] .nil .nil))))
private def B51 : Prices := (.branch 187604617 [(1,47130282022228)] B49 B50)
private def B52 : Prices := (.branch 147171217 [(1,5178126859694237548543)] B48 B51)
private def B53 : Prices := (.branch 230918221 [(1,59403861371475284)] (.branch 227593087 [(1,57176238773588)] (.branch 223229323 [(1,1963545890392515805183)] (.branch 222183233 [(1,27908584019284)] (.branch 220573867 [(1,226971078517675348)] .nil .nil) .nil) (.branch 225809137 [(1,3545504529748)] .nil .nil)) (.branch 230045113 [(1,64751942824075227824127)] (.branch 227898193 [(1,58626957219550548)] (.branch 227631067 [(2,16018112320611693887487)] .nil .nil) .nil) (.branch 230700961 [(1,14149658940)] .nil .nil))) (.branch 255813121 [(1,15689871420)] (.branch 255719521 [(1,2379340704627)] (.branch 255311743 [(1,62636480948)] (.branch 232783871 [(1,26358296776)] .nil .nil) .nil) (.branch 255721471 [(2,4210208860181714260),(1,980265637)] .nil .nil)) (.branch 257402437 [(1,72452344959841098268671)] (.branch 255888533 [(1,1810903463)] (.branch 255852511 [(2,16454555891225940)] .nil .nil) .nil) (.branch 266305411 [(2,45875383148776),(1,1020837407)] .nil .nil))))
private def B54 : Prices := (.branch 297793303 [(4,5238835189157145346047),(1,4566163978)] (.branch 295253983 [(1,75954277663987028)] (.branch 295070953 [(1,18532029560148)] (.branch 293302351 [(1,71956843444)] (.branch 283690937 [(1,139197686420)] .nil .nil) .nil) (.branch 295122943 [(1,166139447015410516361215)] .nil .nil)) (.branch 297758947 [(6,4902315601249523028),(1,18262548748)] (.branch 295460863 [(1,1216119962839897428)] (.branch 295256063 [(1,20776798364151245176831)] .nil .nil) .nil) (.branch 297793241 [(3,2510274672169938408788),(1,2283081513)] .nil .nil))) (.branch 310377607 [(1,698908237614673125441535)] (.branch 307945471 [(1,51805226663)] (.branch 307848133 [(1,5190066561280365647188)] (.branch 300367937 [(1,25871600099560)] .nil .nil) .nil) (.branch 310339423 [(1,311855534527828)] .nil .nil)) (.branch 341359789 [(1,384336954634917784846335)] (.branch 338518309 [(1,20762456284)] (.branch 326331713 [(1,2193425942)] .nil .nil) .nil) (.branch 341626937 [(1,10727996826964)] .nil .nil))))
private def B55 : Prices := (.branch 283689871 [(4,69598581684)] B53 B54)
private def B56 : Prices := (.branch 401023261 [(1,1650615882974844244)] (.branch 393739537 [(1,25322437496624468)] (.branch 391183873 [(1,412189916255202137428)] (.branch 382889893 [(1,52623986188926058495)] (.branch 381584383 [(1,93615368628)] .nil .nil) .nil) (.branch 393689971 [(1,356622546037)] .nil .nil)) (.branch 398982407 [(1,3058865119)] (.branch 398932181 [(1,56144713178053102010367)] (.branch 397425661 [(1,4278934476740)] .nil .nil) .nil) (.branch 400506563 [(1,12282201264)] .nil .nil))) (.branch 463768027 [(1,29826156057679188)] (.branch 441793633 [(1,242878618280451375103)] (.branch 436805561 [(1,1921091173586875449343)] (.branch 401208331 [(1,24607444300)] .nil .nil) .nil) (.branch 459506081 [(1,230875460687188)] .nil .nil)) (.branch 532672417 [(1,9370872260592740073471)] (.branch 511442941 [(1,538906733049560782164)] (.branch 507447169 [(1,7780856590)] .nil .nil) .nil) (.branch 536866807 [(1,134872395076948)] .nil .nil))))
private def B57 : Prices := (.branch 683244857 [(1,5238210569)] (.branch 596018747 [(1,802139058818)] (.branch 590512127 [(1,18109038560)] (.branch 588315907 [(1,605378586942461268)] (.branch 588247489 [(1,2309067476820)] .nil .nil) .nil) (.branch 590938111 [(2,33456188437)] .nil .nil)) (.branch 683157953 [(1,1340811342420)] (.branch 674902511 [(1,76419730475)] (.branch 620755771 [(8,155947092464980),(6,152292082484),(1,38073020620)] .nil .nil) .nil) (.branch 683244431 [(1,1538529682427283282853887)] .nil .nil))) (.branch 787343497 [(1,772646418388)] (.branch 688565597 [(1,5279002909)] (.branch 683253247 [(1,96159345893402545750015)] (.branch 683253211 [(1,670499151060)] .nil .nil) .nil) (.branch 763168577 [(1,6282419485803894100)] .nil .nil)) (.branch 788527601 [(3,1701622708975080758924628),(1,6045378273)] (.branch 787478323 [(1,12074667618)] .nil .nil) (.branch 797868167 [(1,4077992852)] .nil .nil))))
private def B58 : Prices := (.branch 567379741 [(1,556788652500)] B56 B57)
private def B59 : Prices := (.branch 341635969 [(1,335258764244)] B55 B58)
private def B60 : Prices := (.branch 220497133 [(1,221574334993748)] B52 B59)
private def B61 : Prices := (.branch 97795969 [(2,23992611060),(1,257063688)] B45 B60)
private def B62 : Prices := (.branch 11984993 [(1,23522546260)] B30 B61)
private def B63 : Prices := (.branch 802683397 [(1,11633722686856)] (.branch 802224127 [(1,1806448139712410729578495)] (.branch 801105761 [(1,1572303573588)] (.branch 798355423 [(4,13459616417193414448468)] (.branch 798353461 [(1,783450863060)] .nil .nil) .nil) (.branch 802193407 [(1,1806378964422134318759935)] .nil .nil)) (.branch 802582351 [(1,12306262714)] (.branch 802321771 [(1,787345097940)] (.branch 802285591 [(1,787309593300)] .nil .nil) .nil) (.branch 802668511 [(1,49230335340)] .nil .nil))) (.branch 1022883937 [(1,4111524263974228)] (.branch 890042297 [(1,4679079503)] (.branch 805169153 [(3,424202822065650488660)] (.branch 803102977 [(1,201756600685908)] .nil .nil) .nil) (.branch 1022755171 [(1,256937917732180)] .nil .nil)) (.branch 1135345451 [(1,624162762458543423487)] (.branch 1073733343 [(1,67436180518228)] (.branch 1073602561 [(2,4315389869512020),(1,4115476482)] .nil .nil) .nil) (.branch 1176624367 [(1,18474571394388)] .nil .nil))))
private def B64 : Prices := (.branch 1231764991 [(1,19340352712020)] (.branch 1191179993 [(1,2337889266260)] (.branch 1191172963 [(1,10477668188087128162303)] (.branch 1191032383 [(1,83811453066640529293311)] (.branch 1181876221 [(1,4639258126164)] .nil .nil) .nil) (.branch 1191178927 [(1,5020574477159916459348)] .nil .nil)) (.branch 1231459513 [(1,1354004053678870233087)] (.branch 1193050231 [(1,18293436874)] (.branch 1192037303 [(1,36555810624)] .nil .nil) .nil) (.branch 1231764607 [(1,5417358032317739696127)] .nil .nil))) (.branch 1377296383 [(1,198489327272241022134910975)] (.branch 1367325269 [(1,38705822998)] (.branch 1241504179 [(1,10920386245943971807231)] (.branch 1241286619 [(2,174695561087136963756031),(1,4758265371)] .nil .nil) .nil) (.branch 1377128567 [(1,11070850392741204)] .nil .nil)) (.branch 1502361697 [(1,105719305918514156535807)] (.branch 1500110089 [(1,23001688030)] (.branch 1377301949 [(1,42237259768)] .nil .nil) .nil) (.branch 1534014721 [(1,6021519118164)] .nil .nil))))
private def B65 : Prices := (.branch 1181723761 [(1,814283571757991)] B63 B64)
private def B66 : Prices := (.branch 1604640481 [(1,3713296545114605)] (.branch 1596976679 [(1,7023577711390402543615)] (.branch 1591852417 [(1,56008327750234557906943)] (.branch 1577045849 [(1,3169500487308628)] (.branch 1574961151 [(1,386390469044)] .nil .nil) .nil) (.branch 1596516001 [(1,18024072259682420091)] .nil .nil)) (.branch 1604445943 [(1,1612284196246868)] (.branch 1604381431 [(1,393608244404)] (.branch 1604142187 [(1,1574198199508)] .nil .nil) .nil) (.branch 1604452351 [(1,403072658888020)] .nil .nil))) (.branch 1733283737 [(1,13607432857940)] (.branch 1610147873 [(1,12944111856604500)] (.branch 1605365263 [(1,105723199975031395668)] (.branch 1604842507 [(1,7058171988782746697727)] .nil .nil) .nil) (.branch 1610283007 [(1,226627185946445056311295)] .nil .nil)) (.branch 1820745691 [(1,479629316093579187540)] (.branch 1786482617 [(1,3590420360156500)] (.branch 1777453831 [(1,62538596960623910715391)] .nil .nil) .nil) (.branch 1821048499 [(1,27922743650)] .nil .nil))))
private def B67 : Prices := (.branch 2147074051 [(1,8198425428)] (.branch 2045520097 [(1,29646824199718)] (.branch 1855129051 [(1,1820499975380)] (.branch 1838024897 [(1,8083718985573138956287)] (.branch 1823468447 [(1,3578860738644)] .nil .nil) .nil) (.branch 2022913469 [(1,69506777535943278591)] .nil .nil)) (.branch 2045765923 [(1,8030313169748)] (.branch 2045763583 [(1,118601412693699)] (.branch 2045625097 [(1,1943034004849154204)] .nil .nil) .nil) (.branch 2130702241 [(1,8564445726725460)] .nil .nil))) (.branch 2269518967 [(2,79851599797589632876543)] (.branch 2147483647 [(1,9903520309671356180765605887)] (.branch 2147477503 [(1,134873040401748)] (.branch 2147205121 [(1,526780989684)] .nil .nil) .nil) (.branch 2241801953 [(1,18454559971800864084)] .nil .nil)) (.branch 2357113867 [(1,144569650508)] (.branch 2269526113 [(1,2280613504570708)] .nil .nil) (.branch 2361599627 [(1,289689554244)] .nil .nil))))
private def B68 : Prices := (.branch 1823249333 [(1,61476971153695645717844)] B66 B67)
private def B69 : Prices := (.branch 1574500777 [(1,55397821192123097022463)] B65 B68)
private def B70 : Prices := (.branch 3148995547 [(1,110795431031723056431103)] (.branch 2382345857 [(1,73058606280)] (.branch 2381928377 [(1,4674931427924)] (.branch 2365267291 [(1,148551400633684)] (.branch 2363454887 [(1,72479283200)] .nil .nil) .nil) (.branch 2382060223 [(1,36524923418)] .nil .nil)) (.branch 2708128459 [(1,680339642307924)] (.branch 2483008987 [(1,43681556049260909166591)] (.branch 2463624613 [(1,604409238388)] .nil .nil) .nil) (.branch 3000033961 [(1,736008331764)] .nil .nil))) (.branch 3204439087 [(1,805023460021588)] (.branch 3154110403 [(8,3169519283688788)] (.branch 3154092497 [(1,1547608051860)] (.branch 3149392009 [(2,207406880441060644180),(1,8278401851)] .nil .nil) .nil) (.branch 3193030111 [(1,3133426882260)] .nil .nil)) (.branch 3209166847 [(2,196828899948)] (.branch 3208756741 [(1,50381759176020)] (.branch 3204441953 [(1,6289251406420)] .nil .nil) .nil) (.branch 3220545541 [(1,182332424474)] .nil .nil))))
private def B71 : Prices := (.branch 4090773793 [(1,1003603170548)] (.branch 3640824679 [(1,57165801893204)] (.branch 3544882741 [(1,55659385544020)] (.branch 3494444417 [(1,29456730729831260837204)] (.branch 3493863353 [(1,26786285705)] .nil .nil) .nil) (.branch 3559842233 [(1,109168495144)] .nil .nil)) (.branch 3705136229 [(1,119143585744770388)] (.branch 3646788433 [(1,15010218844534166868)] (.branch 3641038747 [(1,57169163046228)] .nil .nil) .nil) (.branch 4090766377 [(1,250900337788)] .nil .nil))) (.branch 4261412863 [(1,76766789527514554084360191)] (.branch 4093478401 [(2,4017066804180),(1,15691667202)] (.branch 4091543551 [(6,1027883026273620),(1,172078631629)] (.branch 4090777987 [(1,71965727413705577070591)] .nil .nil) .nil) (.branch 4260888607 [(1,74958345088876530368511)] .nil .nil)) (.branch 4706009947 [(1,1324624040231940476895231)] (.branch 4538756153 [(1,131565273742098)] (.branch 4294434817 [(1,9443562032035197353983)] .nil .nil) .nil) (.branch 4706406409 [(1,1154638372340)] .nil .nil))))
private def B72 : Prices := (.branch 3220695041 [(1,414262938859558228)] B70 B71)
private def B73 : Prices := (.branch 4926724939 [(1,302172462924)] (.branch 4730828251 [(1,68566441210800)] (.branch 4727337757 [(1,4639094118868)] (.branch 4724097023 [(1,9271827757140)] (.branch 4724091017 [(1,6357816664706)] .nil .nil) .nil) (.branch 4730398721 [(1,36266390193)] .nil .nil)) (.branch 4925852023 [(1,4949916452083028)] (.branch 4805889857 [(1,9432359826004)] (.branch 4764692921 [(1,40164403732231455331668)] .nil .nil) .nil) (.branch 4926104737 [(1,77346412510548)] .nil .nil))) (.branch 5469643841 [(1,171761402324308)] (.branch 5461270057 [(1,20934868550)] (.branch 4966041727 [(1,81761116097472714068)] (.branch 4965146623 [(1,4989403019302228)] .nil .nil) .nil) (.branch 5466025651 [(1,769274721407536650518527)] .nil .nil)) (.branch 5556577157 [(1,2791861444302164)] (.branch 5509213531 [(1,86501998054740)] (.branch 5508537911 [(1,757087685648677076991)] .nil .nil) .nil) (.branch 5560438123 [(1,12227532743534912208895)] .nil .nil))))
private def B74 : Prices := (.branch 6408845897 [(1,12578428213844)] (.branch 6298778011 [(1,98899213143380)] (.branch 6249586687 [(1,6430840833189434708)] (.branch 6249586561 [(1,98126841789780)] (.branch 6120245377 [(1,96096012746068)] .nil .nil) .nil) (.branch 6298021129 [(1,386278629244)] .nil .nil)) (.branch 6386843383 [(1,112358537030283273699327)] (.branch 6307454977 [(1,24178577410)] (.branch 6298784017 [(2,386325419708)] .nil .nil) .nil) (.branch 6387874733 [(1,802385203795284)] .nil .nil))) (.branch 6418333693 [(1,1574631199348)] (.branch 6417809407 [(1,105663079140933588308)] (.branch 6417542017 [(1,24600577730)] (.branch 6417001411 [(1,14111135333698997583871)] .nil .nil) .nil) (.branch 6418333183 [(1,1806600183206155594498047)] .nil .nil)) (.branch 6440609921 [(1,790048150308)] (.branch 6440329381 [(1,101121758387540)] .nil .nil) (.branch 6441383939 [(1,906544197107209304276991)] .nil .nil))))
private def B75 : Prices := (.branch 6087265441 [(1,382312735110484)] B73 B74)
private def B76 : Prices := (.branch 4721405443 [(1,1158318135348)] B72 B75)
private def B77 : Prices := (.branch 2362048511 [(1,1244443655707420874068)] B69 B76)
private def B78 : Prices := (.branch 7362427339 [(1,1930016152354815)] (.branch 7058354767 [(1,1986750243656872757297151)] (.branch 6987720841 [(1,107145052894)] (.branch 6986447357 [(1,53562763069)] (.branch 6937576819 [(1,6808075385044)] .nil .nil) .nil) (.branch 6998190161 [(1,858444659748)] .nil .nil)) (.branch 7145930681 [(1,57446727474828628)] (.branch 7119757241 [(1,13973710211668)] (.branch 7109856007 [(1,15634738703019083300863)] .nil .nil) .nil) (.branch 7292714353 [(1,1789145921268)] .nil .nil))) (.branch 8182546303 [(1,137951007009448320652628)] (.branch 7446659257 [(1,1023461055144661090303)] (.branch 7420288987 [(1,2088625669802162202345471)] (.branch 7409374949 [(1,2085553641210292987756543)] .nil .nil) .nil) (.branch 8181517147 [(1,2155213379452397770068)] .nil .nil)) (.branch 8186956801 [(1,2008533401844)] (.branch 8185988641 [(1,463452895366)] (.branch 8182547209 [(1,287897785635889781669887)] .nil .nil) .nil) (.branch 8220779621 [(1,258154402178388)] .nil .nil))))
private def B79 : Prices := (.branch 9453557437 [(1,36238636840)] (.branch 9076422527 [(1,71255967785300)] (.branch 8588877823 [(1,4835108370399189612363775)] (.branch 8588861443 [(1,604387393659869071409151)] (.branch 8588345347 [(1,75543884579059244466175)] .nil .nil) .nil) (.branch 9000104297 [(1,1104012793764)] .nil .nil)) (.branch 9442792873 [(1,2475371494899711)] (.branch 9412049929 [(1,38740094690316866900)] (.branch 9078075833 [(1,9981449936215797137407)] .nil .nil) .nil) (.branch 9443981731 [(1,148283105152340)] .nil .nil))) (.branch 9852925591 [(1,2417251078324)] (.branch 9528287233 [(1,598427255764308)] (.branch 9461694427 [(1,580317258188)] (.branch 9459269867 [(1,198914932059)] .nil .nil) .nil) (.branch 9851685253 [(1,38671148513108)] .nil .nil)) (.branch 10932051931 [(1,175767338379203924)] (.branch 10442611951 [(1,42981898613765264724)] (.branch 10442607367 [(1,41974491939427668)] .nil .nil) .nil) (.branch 10938591493 [(1,2813959720611960148)] .nil .nil))))
private def B80 : Prices := (.branch 8522760577 [(1,37483497420649563947007)] B78 B79)
private def B81 : Prices := (.branch 12599687167 [(1,12965110618835473748)] (.branch 12227881609 [(1,128567440916)] (.branch 12018909137 [(1,377425797326164)] (.branch 12018123529 [(1,11793785223124)] (.branch 11124458689 [(1,42643758306)] .nil .nil) .nil) (.branch 12226851547 [(1,191977871756628)] .nil .nil)) (.branch 12596036251 [(1,3545469010396803713990655)] (.branch 12496884709 [(1,12859326624186062164)] (.branch 12273828617 [(1,6022358574740)] .nil .nil) .nil) (.branch 12597568033 [(1,3090603357428)] .nil .nil))) (.branch 12880634191 [(1,808972523910484)] (.branch 12834043777 [(1,12594474959828)] (.branch 12817695041 [(1,225491275821860368941055)] (.branch 12614139907 [(1,13869393502139771256831)] .nil .nil) .nil) (.branch 12838663531 [(1,138229121591821)] .nil .nil)) (.branch 12882526211 [(1,14164487364123595636735)] (.branch 12882255877 [(1,3236297497761108)] (.branch 12881213699 [(1,3625739325931008026476543)] .nil .nil) .nil) (.branch 12882804607 [(1,790145349228)] .nil .nil))))
private def B82 : Prices := (.branch 16366174207 [(2,4606668503757863929249791)] (.branch 14837860657 [(1,15268196917517309268)] (.branch 14722830853 [(1,236716108629235028)] (.branch 14585400883 [(1,234506486849819988)] (.branch 14288393611 [(1,14021676930260)] .nil .nil) .nil) (.branch 14818742831 [(1,3884644520689663)] .nil .nil)) (.branch 16365078811 [(1,16059597339860)] (.branch 16363112329 [(1,1003604222844)] (.branch 14895117823 [(1,58468302494548)] .nil .nil) .nil) (.branch 16366108543 [(1,147412800671519782423494655)] .nil .nil))) (.branch 18155045641 [(1,69594341622)] (.branch 17176674313 [(1,67424172236628)] (.branch 16374007297 [(1,60753229959316715)] (.branch 16371946051 [(1,62759126527)] .nil .nil) .nil) (.branch 18012689341 [(1,1104778279580)] .nil .nil)) (.branch 18823808461 [(1,72157932432)] (.branch 18156224441 [(1,2227163531428)] .nil .nil) (.branch 18909459229 [(1,198819457035)] .nil .nil))))
private def B83 : Prices := (.branch 14238932921 [(1,109165152393)] B81 B82)
private def B84 : Prices := (.branch 11108145547 [(1,10900793496788)] B80 B83)
private def B85 : Prices := (.branch 24453781129 [(1,6721804173606205259775)] (.branch 19864071859 [(1,4873318962740)] (.branch 19055411203 [(1,292182971778)] (.branch 18923388817 [(1,19472215940267332948)] (.branch 18920824837 [(1,297082177707348)] .nil .nil) .nil) (.branch 19708472617 [(1,1267504324814394708)] .nil .nil)) (.branch 24001851529 [(1,1472113560444)] (.branch 22216288033 [(1,5450395997428)] (.branch 19864184671 [(1,19493386557140)] .nil .nil) .nil) (.branch 24037818227 [(1,754851593176404)] .nil .nil))) (.branch 25670115613 [(1,225796724822781936533503)] (.branch 25469640577 [(1,1562137955388)] (.branch 25194985897 [(1,24724679493588)] (.branch 24469082497 [(1,6147155530339668)] .nil .nil) .nil) (.branch 25547179681 [(1,97930855442)] .nil .nil)) (.branch 28217270591 [(3,127079289319040055441883135)] (.branch 25764487183 [(1,1770522077587138674687)] (.branch 25685590657 [(1,98461430850)] .nil .nil) .nil) (.branch 28435965973 [(1,7454317864026111)] .nil .nil))))
private def B86 : Prices := (.branch 32728344577 [(1,1852927816050)] (.branch 29175521237 [(1,14659026691708244)] (.branch 28903563529 [(1,1903477854788671329620)] (.branch 28901256841 [(1,7090441678324)] (.branch 28582535173 [(1,502829276384480060243967)] .nil .nil) .nil) (.branch 29131709389 [(1,111671552656)] .nil .nil)) (.branch 29762200129 [(1,7801982190616575)] (.branch 29758453507 [(1,8179941413894496452607)] (.branch 29681156059 [(1,1864134900004180)] .nil .nil) .nil) (.branch 32726209051 [(1,501801872114)] .nil .nil))) (.branch 32747983363 [(1,576108615901335947051007)] (.branch 32732348413 [(1,32892256845780308)] (.branch 32732284033 [(1,2155622704825142433108)] (.branch 32731967617 [(1,8997294748719747432447)] .nil .nil) .nil) (.branch 32744048257 [(1,144009847196119862345727)] .nil .nil)) (.branch 35868923119 [(1,9011038691186004)] (.branch 34355273761 [(1,9443505743911802896383)] (.branch 34355150881 [(1,138091948979082580)] .nil .nil) .nil) (.branch 36312448811 [(1,2555261420845778289557503)] .nil .nil))))
private def B87 : Prices := (.branch 28439453633 [(1,13954291915924)] B85 B86)
private def B88 : Prices := (.branch 50465467121 [(1,55487367900686918352895)] (.branch 38440862651 [(1,84532350933029305188351)] (.branch 38117543297 [(1,292234498609)] (.branch 37815016081 [(1,96638374428)] (.branch 37648073569 [(1,144317615346)] .nil .nil) .nil) (.branch 38196123937 [(1,599730073976148)] .nil .nil)) (.branch 44073659741 [(1,775352021821959497056255)] (.branch 44068341763 [(1,675714573698)] (.branch 39728133691 [(1,10465370142616260531540)] .nil .nil) .nil) (.branch 48842800961 [(1,374461474033)] .nil .nil))) (.branch 56955731897 [(1,299424419114)] (.branch 51365106337 [(1,52854827011234157908)] (.branch 51354957163 [(1,112930745089313761918975)] (.branch 51341853049 [(1,52830899317857670484)] .nil .nil) .nil) (.branch 51522757903 [(1,14162467852359074578431)] .nil .nil)) (.branch 65452693507 [(1,250901991775)] (.branch 58256528749 [(1,3573067096604)] (.branch 57152517217 [(1,14357931578611028)] .nil .nil) .nil) (.branch 65459872033 [(1,17993472613253122097151)] .nil .nil))))
private def B89 : Prices := (.branch 78819589507 [(1,302141759775)] (.branch 75095374729 [(1,1236373351077359474004)] (.branch 68706353251 [(1,4524736950353846949204)] (.branch 68182084489 [(1,4384971308741776724)] (.branch 65488065283 [(1,257062485590868)] .nil .nil) .nil) (.branch 68718952447 [(1,2475861189068800274198429695)] .nil .nil)) (.branch 75693252571 [(1,4753939958805844)] (.branch 75551403523 [(1,19805347125133311)] (.branch 75293365897 [(1,288624569270)] .nil .nil) .nil) (.branch 76235067353 [(1,167642685997820051193855)] .nil .nil))) (.branch 79456894939 [(1,1218339055730)] (.branch 78832934911 [(2,19804515018921300)] (.branch 78822934903 [(1,20662959447212031)] (.branch 78822880441 [(1,4950497280390484)] .nil .nil) .nil) (.branch 79456667611 [(1,311893905929044)] .nil .nil)) (.branch 88135610083 [(1,345961648112468)] (.branch 85301003023 [(1,2930920146398257086463)] .nil .nil) (.branch 97685601731 [(1,12564842042537366868)] .nil .nil))))
private def B90 : Prices := (.branch 65459987497 [(1,35987008703511538958335)] B88 B89)
private def B91 : Prices := (.branch 36329866753 [(1,149534106673332180308)] B87 B90)
private def B92 : Prices := (.branch 18910003201 [(1,20791768400780880510975)] B84 B91)
private def B93 : Prices := (.branch 6441656321 [(1,885334503384533696511)] B77 B92)
private def B94 : Prices := (.branch 103057432741 [(1,26511591079018845524)] (.branch 102189303457 [(1,449433309541206776086527)] (.branch 100931731409 [(1,49523836211348)] (.branch 100931442641 [(1,811396211056923988)] (.branch 100780538281 [(1,6181206347900)] .nil .nil) .nil) (.branch 101878562689 [(1,25594068356814164)] .nil .nil)) (.branch 102730016707 [(1,14457964530044063392464895)] (.branch 102691306507 [(1,25798246942430548)] (.branch 102541560137 [(1,824340078710314324)] .nil .nil) .nil) (.branch 102742950529 [(1,1575391908110)] .nil .nil))) (.branch 130904261953 [(1,71965379071379467403263)] (.branch 110927082121 [(1,445875991571420500)] (.branch 103062235169 [(1,13574567171441158346068)] (.branch 103058112511 [(4,404537444309844),(1,1580224391834)] .nil .nil) .nil) (.branch 111001256557 [(1,446174138782799188)] .nil .nil)) (.branch 130929393631 [(2,513941513132884)] (.branch 130928619649 [(1,34322152069267455)] (.branch 130912137667 [(1,128468444430548)] .nil .nil) .nil) (.branch 130991277601 [(1,18003304107441674780671)] .nil .nil))))
private def B95 : Prices := (.branch 152470044673 [(1,37405984293108)] (.branch 137422045183 [(4,77361733934831283099140095),(1,1945050485666)] (.branch 137421389857 [(1,526781994450)] (.branch 137420996737 [(1,604383935251597018267647)] (.branch 136364134561 [(1,133818670715860)] .nil .nil) .nil) (.branch 137421905953 [(1,2209492124334118228)] .nil .nil)) (.branch 150608771791 [(1,151344545844122964)] (.branch 145249214393 [(1,16446680275883)] (.branch 137437872127 [(1,2157957842890068)] .nil .nil) .nil) (.branch 151151812481 [(1,296660623962708)] .nil .nil))) (.branch 168025684483 [(1,5773318557939997343743)] (.branch 152580332383 [(1,5242620300782357970943)] (.branch 152471338937 [(1,2682304161020913272225791)] (.branch 152470902713 [(1,1168943587465)] .nil .nil) .nil) (.branch 157672275931 [(1,11095200048898587895005183)] .nil .nil)) (.branch 201524560009 [(1,12656817166218580)] (.branch 192277120589 [(1,5896498364728)] (.branch 176270883913 [(1,11070751621117268)] .nil .nil) .nil) (.branch 201559881169 [(1,772646211146)] .nil .nil))))
private def B96 : Prices := (.branch 132194265103 [(1,544112960113799943508)] B94 B95)
private def B97 : Prices := (.branch 261808024483 [(1,64230235339828)] (.branch 223578683837 [(1,109702607536020)] (.branch 205360561057 [(1,7056135149024209534975)] (.branch 205343261731 [(1,787149169967)] (.branch 205083068513 [(1,6289214101064)] .nil .nil) .nil) (.branch 206132215841 [(1,1580346988113)] .nil .nil)) (.branch 233025146257 [(1,61086143940395007)] (.branch 227961160321 [(1,938290489656203367764)] (.branch 225228821317 [(1,7738803373385141190655)] .nil .nil) .nil) (.branch 238298477761 [(1,913477498082)] .nil .nil))) (.branch 272729642881 [(1,66909672386804)] (.branch 261856989571 [(1,67362879552183686484)] (.branch 261841495081 [(1,8996805264869118967807)] (.branch 261840986401 [(1,65780041724974420)] .nil .nil) .nil) (.branch 261858787327 [(1,9213337008043493439832063)] .nil .nil)) (.branch 274842181897 [(1,16856987156348)] (.branch 274827034723 [(1,151087760152568501633023)] (.branch 272730423169 [(1,12027441833530000295)] .nil .nil) .nil) (.branch 274842517603 [(1,276185214915663188)] .nil .nil))))
private def B98 : Prices := (.branch 391258466083 [(1,107548308231015054180351)] (.branch 304904872007 [(1,2451155471533692244)] (.branch 302560313273 [(1,155667671683469497684)] (.branch 301182708361 [(1,10348559060249606094847)] (.branch 290498179201 [(1,1113576353602)] .nil .nil) .nil) (.branch 304904028193 [(1,74803121583348)] .nil .nil)) (.branch 317768777839 [(1,19957574015104340)] (.branch 315293600119 [(1,43333622436774614663167)] (.branch 315253184299 [(1,309368458192084)] .nil .nil) .nil) (.branch 389586955777 [(1,23894666620988)] .nil .nil))) (.branch 403677257681 [(1,792283897741908)] (.branch 403073728513 [(1,98887421395188)] (.branch 392761729313 [(1,13495190260157916381183)] (.branch 391291428001 [(1,98300754264315220)] .nil .nil) .nil) (.branch 403119864457 [(1,1426424135769)] .nil .nil)) (.branch 408707511523 [(1,6571266943242032468)] (.branch 403726131583 [(2,3551212608900255149195263)] .nil .nil) (.branch 410168203073 [(1,3144622890225)] .nil .nil))))
private def B99 : Prices := (.branch 274842779647 [(1,4835085312514455242801151)] B97 B98)
private def B100 : Prices := (.branch 204378412003 [(1,50140837078068)] B96 B99)
private def B101 : Prices := (.branch 549684503041 [(1,92472638683010)] (.branch 410921830531 [(1,1575200350367)] (.branch 410722217023 [(1,1612221609220948)] (.branch 410687834017 [(1,1453203104982)] (.branch 410685460993 [(1,6297177068558)] .nil .nil) .nil) (.branch 410772048769 [(1,100776075964660)] .nil .nil)) (.branch 523681473379 [(1,2055624343503700)] (.branch 523650798211 [(1,23093058131844833512)] (.branch 412315549697 [(1,14167054412647021674495)] .nil .nil) .nil) (.branch 523968202273 [(1,144027282746012663283711)] .nil .nil))) (.branch 609883668481 [(1,612863153496085844)] (.branch 605838269989 [(1,158816867447996415)] (.branch 580960851839 [(1,152295401544482815)] (.branch 580960297249 [(1,97734120862916)] .nil .nil) .nil) (.branch 609772519637 [(1,1225502923305866580)] .nil .nil)) (.branch 705086561929 [(1,24226589794673069391871)] (.branch 635536949581 [(1,155918398297204)] (.branch 630582519241 [(1,2417232990422)] .nil .nil) .nil) (.branch 768010216201 [(1,47104626593660)] .nil .nil))))
private def B102 : Prices := (.branch 1099373740291 [(1,17261633554222420)] (.branch 821477513089 [(1,201535816544500)] (.branch 813929856833 [(1,6543249403948651860)] (.branch 806098247683 [(1,3317908710696334742868)] (.branch 782519429281 [(1,191978099983604)] .nil .nil) .nil) (.branch 821295614047 [(1,215297717448736767)] .nil .nil)) (.branch 1047236592739 [(1,263088173143348564)] (.branch 894428261641 [(1,3428641669622)] (.branch 824464900087 [(1,53023531900515734868)] .nil .nil) .nil) (.branch 1047930189577 [(1,274708611616473087)] .nil .nil))) (.branch 1204693944457 [(1,2649149999683612404875263)] (.branch 1162554518087 [(1,8912917971999)] (.branch 1099503239167 [(1,4835666384965971233210367)] (.branch 1099376361463 [(4,1104747181447533908),(1,16857104209098)] .nil .nil) .nil) (.branch 1204693925983 [(1,18471973531738)] .nil .nil)) (.branch 1219766173699 [(1,306431284511561044)] (.branch 1219620757633 [(1,276197193113195)] (.branch 1209357618577 [(1,1186782943030228)] .nil .nil) .nil) (.branch 1536856991233 [(1,52806004127797549727743)] .nil .nil))))
private def B103 : Prices := (.branch 779169945217 [(1,2986818123330)] B101 B102)
private def B104 : Prices := (.branch 2198745383689 [(1,23673074869322663)] (.branch 1774833404041 [(1,4665276376335)] (.branch 1642953459331 [(1,430690391642865663)] (.branch 1642888405891 [(1,451593726353882799407103)] (.branch 1640475664193 [(1,824244967318902100)] .nil .nil) .nil) (.branch 1649061658883 [(1,207139734346732884)] .nil .nil)) (.branch 2094865778689 [(1,342626936247799)] (.branch 2094614568961 [(1,8222060388028244)] (.branch 1820121564931 [(1,7144583849542484)] .nil .nil) .nil) (.branch 2095860910081 [(1,8034133488642)] .nil .nil))) (.branch 2408946728827 [(1,631490931281625087)] (.branch 2402855401249 [(1,36843782819150)] (.branch 2323845826441 [(1,8908075668022)] (.branch 2323560842621 [(1,609107533528039423)] .nil .nil) .nil) (.branch 2403047179681 [(1,9211680855442)] .nil .nil)) (.branch 2522482644481 [(1,661253690354827263)] (.branch 2439238041859 [(1,598426399602740)] (.branch 2439092617603 [(1,598390722185268)] .nil .nil) .nil) (.branch 2522683970689 [(1,162240519857950250324)] .nil .nil))))
private def B105 : Prices := (.branch 4188973416451 [(1,1027694811502644)] (.branch 3285510506371 [(1,861276866182119423)] (.branch 3141793986563 [(1,25257141579616179540)] (.branch 3130067229241 [(1,820528343742152703)] (.branch 3129958114057 [(1,860356335214377784311807)] .nil .nil) .nil) (.branch 3285182537731 [(1,211278831967274358100)] .nil .nil)) (.branch 3769562014081 [(1,57799950882574)] (.branch 3639801547651 [(1,954152136907423743)] (.branch 3285899042329 [(1,861378718552293375)] .nil .nil) .nil) (.branch 3805197975811 [(1,997509818170998783)] .nil .nil))) (.branch 4650222913153 [(1,159780442648815865954303)] (.branch 4397476016137 [(1,1104739788075291988)] (.branch 4189715579041 [(1,1027876888724724)] (.branch 4189229129731 [(1,4095033959571444)] .nil .nil) .nil) (.branch 4647988316161 [(1,1140306466898164)] .nil .nil)) (.branch 5044659629641 [(1,1322427253952610303)] (.branch 4840955255809 [(1,296911922356284)] .nil .nil) (.branch 5596764231169 [(1,5492291298853844)] .nil .nil))))
private def B106 : Prices := (.branch 3074225140243 [(1,12067358417167188)] B104 B105)
private def B107 : Prices := (.branch 1537112585737 [(1,94276238591868)] B103 B106)
private def B108 : Prices := (.branch 410169376577 [(1,3607887991232355176022015)] B100 B107)
private def B109 : Prices := (.branch 9688116496837 [(1,37137779904540)] (.branch 8377913067649 [(1,2196219643205779455)] (.branch 6935677722901 [(1,27224846954960724)] (.branch 6935672032129 [(1,1818144809190424575)] (.branch 5640740723971 [(1,1478686336344653823)] .nil .nil) .nil) (.branch 7279600998409 [(1,446482194569084)] .nil .nil)) (.branch 9222496443169 [(1,2417622107598094335)] (.branch 8378911065409 [(1,5436834807748951)] (.branch 8378444224771 [(1,526210982351484244)] .nil .nil) .nil) (.branch 9681642600961 [(1,37112963303682)] .nil .nil))) (.branch 13144704777121 [(1,50388034978962)] (.branch 13140730200067 [(1,805964785604108)] (.branch 13125319917377 [(1,100627452699889)] (.branch 10091025657253 [(1,2475664961246068)] .nil .nil) .nil) (.branch 13141997990731 [(1,3445095921282187263)] .nil .nil)) (.branch 13194096803873 [(1,1618475874608420)] (.branch 13191992043521 [(1,3626187161344953836109823)] (.branch 13191954300929 [(1,906544196685065558687743)] .nil .nil) .nil) (.branch 14522473134593 [(1,111338960698545)] .nil .nil))))
private def B110 : Prices := (.branch 22565695733797 [(1,5915461742440480767)] (.branch 17589988227073 [(1,17675921182891660628)] (.branch 17588930746369 [(1,269696938110990)] (.branch 17454580105471 [(1,4282190319208884)] (.branch 16767519817729 [(1,4113631528616180)] .nil .nil) .nil) (.branch 17589987184801 [(1,17261640757351380)] .nil .nil)) (.branch 19516276228129 [(1,85833490574864681235644415)] (.branch 17592013553929 [(1,17263629300922324)] (.branch 17590038552577 [(1,38680903843173064459157503)] .nil .nil) .nil) (.branch 19684099489601 [(1,570584506066563386)] .nil .nil))) (.branch 26247610629953 [(1,3296979869635482964)] (.branch 25799818813441 [(1,1460666665130197)] (.branch 25040381514529 [(1,6290678031255328084)] (.branch 24576277709089 [(1,844434472143608455626751)] .nil .nil) .nil) (.branch 25804109578249 [(1,6764392501280505855)] .nil .nil)) (.branch 28664538574369 [(1,109880731201746)] (.branch 26287278852001 [(1,403071609064014)] (.branch 26287028236801 [(1,6603862283020129620)] .nil .nil) .nil) (.branch 29121951691681 [(1,111634148151442)] .nil .nil))))
private def B111 : Prices := (.branch 16757722745641 [(1,16444911921055700)] B109 B110)
private def B112 : Prices := (.branch 38721861496579 [(1,148433802403551)] (.branch 35177828976643 [(1,8630294042269748)] (.branch 33515777278729 [(1,2303186676994574903148543)] (.branch 33515681389321 [(1,526240885387525460)] (.branch 33511653253123 [(1,1151451638056442358923263)] .nil .nil) .nil) (.branch 33533766035233 [(1,514184412540238)] .nil .nil)) (.branch 37183766688001 [(1,597846748525772494164)] (.branch 35179957592419 [(1,134856504104271)] (.branch 35177929621507 [(1,1208704458122897785880575)] .nil .nil) .nil) (.branch 38699752824833 [(1,10144908004513021951)] .nil .nil))) (.branch 45131410797601 [(1,173003741390802)] (.branch 39032320966921 [(1,1341140336319206342524927)] (.branch 39025480980481 [(1,598390708367374)] (.branch 38747753931343 [(1,10157491206577979391)] .nil .nil) .nil) (.branch 45125968032421 [(1,172982877457612)] .nil .nil)) (.branch 52572547162207 [(1,1806378965832773377458175)] (.branch 52572396750943 [(1,13781538373879201791)] (.branch 50082338050177 [(1,13128784425825599487)] .nil .nil) .nil) (.branch 57243407966209 [(1,14043716087709940)] .nil .nil))))
private def B113 : Prices := (.branch 100162150836289 [(1,263283367912529)] (.branch 70359497903131 [(1,4418951718972110164)] (.branch 67068061779457 [(1,2304441055591003037106175)] (.branch 67067869896193 [(1,67395518796592534868)] (.branch 67035700922401 [(1,11547975885709811944)] .nil .nil) .nil) (.branch 69806204108803 [(1,18299277569898053631)] .nil .nil)) (.branch 77453140283401 [(1,304029393325776724)] (.branch 74362917548449 [(1,291899239016845140)] (.branch 73779971045929 [(1,18100686229934580)] .nil .nil) .nil) (.branch 78065109041281 [(1,306431574690041684)] .nil .nil))) (.branch 134071442866177 [(1,4606659699502101756379135)] (.branch 116659383290881 [(1,30581557373404708863)] (.branch 103203887843611 [(1,1582459613602034)] (.branch 103186726871299 [(1,27049781328949805055)] .nil .nil) .nil) (.branch 134047112306689 [(1,32886224885907700)] .nil .nil)) (.branch 157472795916617 [(1,309066607452346964)] (.branch 154906289479681 [(1,26685095715294697412)] .nil .nil) (.branch 161422514498689 [(1,42315943640744329215)] .nil .nil))))
private def B114 : Prices := (.branch 58324405006849 [(1,57235682780054484)] B112 B113)
private def B115 : Prices := (.branch 29179028325121 [(1,28634353129718740)] B111 B114)
private def B116 : Prices := (.branch 393786878564237 [(1,103228867494343344127)] (.branch 268142885208067 [(1,17244982565329289172308)] (.branch 236777987617921 [(1,907648952535362)] (.branch 200329352949889 [(1,52515137899695702015)] (.branch 196623163729921 [(1,3014888510525454)] .nil .nil) .nil) (.branch 241249354942081 [(1,14796627103114300)] .nil .nil)) (.branch 309812544764449 [(1,1187614754930386)] (.branch 308413012409881 [(1,17460921317974800)] (.branch 297471325519873 [(1,77980323157081587711)] .nil .nil) .nil) (.branch 312222467261059 [(1,19149644658678284)] .nil .nil))) (.branch 562944400171561 [(1,19342622305625530274152447)] (.branch 536463310342147 [(1,526449328549093588)] (.branch 536284648714369 [(1,2055757820071746)] (.branch 420543933606499 [(1,1612085078824911)] .nil .nil) .nil) (.branch 562845750335521 [(1,8837428741268127060)] .nil .nil)) (.branch 716442993480961 [(1,703069390935983060)] (.branch 594942649876483 [(1,155960646009220759551)] (.branch 594942500472961 [(1,155960606843983888383)] .nil .nil) .nil) (.branch 722102220440773 [(1,189294764475225997311)] .nil .nil))))
private def B117 : Prices := (.branch 1651462897795699 [(1,25322431099534050)] (.branch 1072502725435681 [(1,1077742258750342780244)] (.branch 908714638268929 [(1,2388621334878326)] (.branch 841184853439009 [(1,220511562219915575295)] (.branch 825731457286441 [(1,35561375601390186845)] .nil .nil) .nil) (.branch 909322275236293 [(1,238373378519542792191)] .nil .nil)) (.branch 1650889162045441 [(1,25313633818030094)] (.branch 1600282846931261 [(1,3140821800910421588)] (.branch 1125684824561929 [(1,4315125160820726)] .nil .nil) .nil) (.branch 1651178512982281 [(1,432846540107227070463)] .nil .nil))) (.branch 2498083340423329 [(1,9805809805608374100)] (.branch 2467288696754689 [(1,646784928122061193215)] (.branch 2251522787246209 [(1,552373590471069940)] (.branch 1682064914188801 [(1,412666592280985844)] .nil .nil) .nil) (.branch 2478567080972383 [(1,649741488874424369151)] .nil .nil)) (.branch 3727608759572639 [(1,977170270669409878015)] (.branch 3364778309851009 [(1,882056445257582903295)] (.branch 2498088269660161 [(1,85833659365692964232757247)] .nil .nil) .nil) (.branch 4290285915996193 [(1,1124672711162906017791)] .nil .nil))))
private def B118 : Prices := (.branch 825594152820769 [(1,216424553597047668735)] B116 B117)
private def B119 : Prices := (.branch 9007128383586337 [(1,2361164662986856726527)] (.branch 7327156170465409 [(1,115046121417867541844)] (.branch 4996137050211721 [(1,1309707350890701389823)] (.branch 4995261531953281 [(1,840345711432597671)] (.branch 4957143911251969 [(1,311335075727483663700)] .nil .nil) .nil) (.branch 7269717056942089 [(1,1905712708175026978815)] .nil .nil)) (.branch 8579017301170177 [(1,2248937911397954879487)] (.branch 7465523790738049 [(1,29304669386577088340)] (.branch 7328374748939401 [(1,1797894605073133044)] .nil .nil) .nil) (.branch 8580571815215203 [(1,538905673045195896148)] .nil .nil))) (.branch 27016012690229281 [(1,72717843529174860125)] (.branch 17161041853285147 [(1,4498664155587581575167)] (.branch 13458545590632481 [(1,3528076975310761099263)] (.branch 9991123783016449 [(1,2619113152975064006655)] .nil .nil) .nil) (.branch 20825292762414277 [(1,20436553964182543828)] .nil .nil)) (.branch 38076329410822273 [(1,583837050965941518)] (.branch 36028726135226401 [(1,138110116851701202)] (.branch 30546983654368453 [(1,468387082700316278)] .nil .nil) .nil) (.branch 39475410517401601 [(1,9917065264062320072020)] .nil .nil))))
private def B120 : Prices := (.branch 317248667556892681 [(1,83164834708034074968063)] (.branch 107671872975598081 [(1,422647992053547667284)] (.branch 92429083595663173 [(1,24229729690101526822911)] (.branch 76152658672746883 [(1,19962962555108558897151)] (.branch 72057024921207049 [(1,17677990114002796020)] .nil .nil) .nil) (.branch 105676259372113921 [(1,27702397336843431706623)] .nil .nil)) (.branch 144097175001112609 [(1,37774209843491663773695)] (.branch 137280346708283521 [(1,35987219207496275329023)] (.branch 118873256728076449 [(1,7290893079322022204)] .nil .nil) .nil) (.branch 274578299680718881 [(1,71979053791502370340863)] .nil .nil))) (.branch 18444474670973460481 [(1,4835108368147666824331263)] (.branch 1098315352171085827 [(1,287916779679537123033087)] (.branch 549157677159284737 [(1,143958390121243538096127)] (.branch 430690178404434721 [(1,112902846127652135501823)] .nil .nil) .nil) (.branch 9151314436407951361 [(1,2245122475065417400564)] .nil .nil)) (.branch 35146091473485692929 [(1,134726683981695156226)] (.branch 35145950461119496321 [(1,9213300037679709243572223)] .nil .nil) (.branch 147572826618903134209 [(1,9051133365959392231484)] .nil .nil))))
private def B121 : Prices := (.branch 71494503441104929 [(1,274062263190902226)] B119 B120)
private def B122 : Prices := (.branch 4503043427008771 [(1,154723394011763476401225727)] B118 B121)
private def B123 : Prices := (.branch 172058247786661 [(1,45104037307786461183)] B115 B122)
private def B124 : Prices := (.branch 5597210924161 [(1,89992882644200019284)] B108 B123)
private def B125 : Prices := (.branch 98177042437 [(1,5828332505500685232)] B93 B124)
private def B126 : Prices := (.branch 797964053 [(1,1566137448020)] B62 B125)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C0 : B0.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C1 : B1.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C2 : B2.valid=true := branch_valid (by decide +kernel) C0 C1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C3 : B3.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C4 : B4.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C5 : B5.valid=true := branch_valid (by decide +kernel) C3 C4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C6 : B6.valid=true := branch_valid (by decide +kernel) C2 C5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C7 : B7.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C8 : B8.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C9 : B9.valid=true := branch_valid (by decide +kernel) C7 C8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C10 : B10.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C11 : B11.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C12 : B12.valid=true := branch_valid (by decide +kernel) C10 C11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C13 : B13.valid=true := branch_valid (by decide +kernel) C9 C12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C14 : B14.valid=true := branch_valid (by decide +kernel) C6 C13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C15 : B15.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C16 : B16.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C17 : B17.valid=true := branch_valid (by decide +kernel) C15 C16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C18 : B18.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C19 : B19.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C20 : B20.valid=true := branch_valid (by decide +kernel) C18 C19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C21 : B21.valid=true := branch_valid (by decide +kernel) C17 C20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C22 : B22.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C23 : B23.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C24 : B24.valid=true := branch_valid (by decide +kernel) C22 C23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C25 : B25.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C26 : B26.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C27 : B27.valid=true := branch_valid (by decide +kernel) C25 C26
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C28 : B28.valid=true := branch_valid (by decide +kernel) C24 C27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C29 : B29.valid=true := branch_valid (by decide +kernel) C21 C28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C30 : B30.valid=true := branch_valid (by decide +kernel) C14 C29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C31 : B31.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C32 : B32.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C33 : B33.valid=true := branch_valid (by decide +kernel) C31 C32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C34 : B34.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C35 : B35.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C36 : B36.valid=true := branch_valid (by decide +kernel) C34 C35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C37 : B37.valid=true := branch_valid (by decide +kernel) C33 C36
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C38 : B38.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C39 : B39.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C40 : B40.valid=true := branch_valid (by decide +kernel) C38 C39
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C41 : B41.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C42 : B42.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C43 : B43.valid=true := branch_valid (by decide +kernel) C41 C42
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C44 : B44.valid=true := branch_valid (by decide +kernel) C40 C43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C45 : B45.valid=true := branch_valid (by decide +kernel) C37 C44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C46 : B46.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C47 : B47.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C48 : B48.valid=true := branch_valid (by decide +kernel) C46 C47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C49 : B49.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C50 : B50.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C51 : B51.valid=true := branch_valid (by decide +kernel) C49 C50
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C52 : B52.valid=true := branch_valid (by decide +kernel) C48 C51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C53 : B53.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C54 : B54.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C55 : B55.valid=true := branch_valid (by decide +kernel) C53 C54
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C56 : B56.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C57 : B57.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C58 : B58.valid=true := branch_valid (by decide +kernel) C56 C57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C59 : B59.valid=true := branch_valid (by decide +kernel) C55 C58
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C60 : B60.valid=true := branch_valid (by decide +kernel) C52 C59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C61 : B61.valid=true := branch_valid (by decide +kernel) C45 C60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C62 : B62.valid=true := branch_valid (by decide +kernel) C30 C61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C63 : B63.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C64 : B64.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C65 : B65.valid=true := branch_valid (by decide +kernel) C63 C64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C66 : B66.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C67 : B67.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C68 : B68.valid=true := branch_valid (by decide +kernel) C66 C67
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C69 : B69.valid=true := branch_valid (by decide +kernel) C65 C68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C70 : B70.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C71 : B71.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C72 : B72.valid=true := branch_valid (by decide +kernel) C70 C71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C73 : B73.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C74 : B74.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C75 : B75.valid=true := branch_valid (by decide +kernel) C73 C74
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C76 : B76.valid=true := branch_valid (by decide +kernel) C72 C75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C77 : B77.valid=true := branch_valid (by decide +kernel) C69 C76
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C78 : B78.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C79 : B79.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C80 : B80.valid=true := branch_valid (by decide +kernel) C78 C79
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C81 : B81.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C82 : B82.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C83 : B83.valid=true := branch_valid (by decide +kernel) C81 C82
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C84 : B84.valid=true := branch_valid (by decide +kernel) C80 C83
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C85 : B85.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C86 : B86.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C87 : B87.valid=true := branch_valid (by decide +kernel) C85 C86
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C88 : B88.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C89 : B89.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C90 : B90.valid=true := branch_valid (by decide +kernel) C88 C89
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C91 : B91.valid=true := branch_valid (by decide +kernel) C87 C90
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C92 : B92.valid=true := branch_valid (by decide +kernel) C84 C91
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C93 : B93.valid=true := branch_valid (by decide +kernel) C77 C92
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C94 : B94.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C95 : B95.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C96 : B96.valid=true := branch_valid (by decide +kernel) C94 C95
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C97 : B97.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C98 : B98.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C99 : B99.valid=true := branch_valid (by decide +kernel) C97 C98
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C100 : B100.valid=true := branch_valid (by decide +kernel) C96 C99
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C101 : B101.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C102 : B102.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C103 : B103.valid=true := branch_valid (by decide +kernel) C101 C102
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C104 : B104.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C105 : B105.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C106 : B106.valid=true := branch_valid (by decide +kernel) C104 C105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C107 : B107.valid=true := branch_valid (by decide +kernel) C103 C106
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C108 : B108.valid=true := branch_valid (by decide +kernel) C100 C107
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C109 : B109.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C110 : B110.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C111 : B111.valid=true := branch_valid (by decide +kernel) C109 C110
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C112 : B112.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C113 : B113.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C114 : B114.valid=true := branch_valid (by decide +kernel) C112 C113
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C115 : B115.valid=true := branch_valid (by decide +kernel) C111 C114
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C116 : B116.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C117 : B117.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C118 : B118.valid=true := branch_valid (by decide +kernel) C116 C117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C119 : B119.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C120 : B120.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C121 : B121.valid=true := branch_valid (by decide +kernel) C119 C120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C122 : B122.valid=true := branch_valid (by decide +kernel) C118 C121
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C123 : B123.valid=true := branch_valid (by decide +kernel) C115 C122
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C124 : B124.valid=true := branch_valid (by decide +kernel) C108 C123
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C125 : B125.valid=true := branch_valid (by decide +kernel) C93 C124
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C126 : B126.valid=true := branch_valid (by decide +kernel) C62 C125
def table := B126
theorem valid : table.valid=true := C126
end PP77DyadicPrices


namespace PP77ZeroBudget
open Finset ElevenForest OMA.ElevenCensusReplay OMA.ElevenPartitionBridge
open OMA.ElevenReplaySound OMA.ElevenParentRapid OMA.ElevenReplayCap PP77DyadicGroups
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
def initial (key : Nat) (side : Bool) (s : Node) (x d : Nat) := PP77DyadicPrices.value PP77DyadicPrices.table side s x d (if key=0 then 2^180 else x*2^key)
def ordered (key : Nat) (side : Bool) (s : Node) (x : Nat) :=
  s.openPrimes.insertionSort (fun a b=>initial key side s x a ≤ initial key side s x b)
def weights (key : Nat) (side : Bool) (s : Node) (x : Nat) :=
  limits (PP77DyadicPrices.value PP77DyadicPrices.table side s x) x (s.openPrimes.foldl min 1000000) (initial key side s x) (ordered key side s x)
def upper (key : Nat) (side : Bool) (s : Node) (x : Nat) :=
  (weights key side s x).foldl (fun v u=>includePath v u.2) (PP77RootHeight.tail s x)
def kills (key : Nat) (side : Bool) (s : Node) (x : Nat) :=
  let v:=upper key side s x
  decide (2^s.twos*v.numerator*(threshold+1)<s.denominator*v.denominator*(2*threshold))

theorem limits_two {row : Nat→Nat→Nat} {x m : Nat} {seed : Nat→Nat} (xs : List Nat)
    {u : Nat×Nat} (h : u∈limits row x m seed xs) : 2≤u.2 := by
  induction xs with
  | nil => simp [limits] at h
  | cons r rs ih =>
    rcases List.mem_cons.mp h with e|t
    · subst u; exact le_max_left _ _
    · exact ih t

theorem upper_sound (key : Nat) {a s S x} {side : Bool} (st : Realizes side a s S)
    (empty : s.parts=[]) (least : ∀p∈S,x≤p) :
    (∏p∈S,AW p) ≤ val (upper key side s x) := by
  let os:=ordered key side s x
  let P:=weights key side s x
  let F:=fun r=>max 2 ((P.lookup r).getD 2)
  have perm : os.Perm s.openPrimes := List.perm_insertionSort _ _
  have keysEq : P.map Prod.fst=os := keys _ _ _ _ _
  have nd := perm.nodup_iff.mpr st.nodup
  have initialBound := grouped st empty least os perm (PP77DyadicPrices.value PP77DyadicPrices.table side s x) (initial key side s x)
    (fun _ hp d k hk form=>PP77DyadicPrices.value_good PP77DyadicPrices.table PP77DyadicPrices.valid st least hp d (if key=0 then 2^180 else x*2^key) k hk form)
    (PP77DyadicPrices.value_le PP77DyadicPrices.table side s x) (fun _ hp=>PP77DyadicPrices.value_good PP77DyadicPrices.table PP77DyadicPrices.valid st least hp)
  change (∏p∈S,AW p) ≤ (∏r∈s.openPrimes.toFinset,BW (F r))*val (PP77RootHeight.tail s x) at initialBound
  have vals (u) (h : u∈P) : F u.1=u.2 := by
    have eq := lookup_of_member (P:=P) (keysEq ▸ nd) (show (u.1,u.2)∈P from h)
    simp [F,eq,max_eq_right (limits_two os h)]
  have mp : P.map (fun u=>BW u.2)=os.map (fun r=>BW (F r)) := by
    rw [←keysEq,List.map_map]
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

theorem no_kill (key : Nat) {a s S x} {side : Bool} (st : Realizes side a s S) (ha : 262≤a)
    (empty : s.parts=[]) (least : ∀p∈S,x≤p) : kills key side s x=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  let v:=upper key side s x
  let W:=(∏p∈S,ElevenForest.AW p)
  have h:=upper_sound key st empty least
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

namespace OMA.ElevenParentRapid.GuidedFull
open Finset ElevenCensusReplay ElevenReplayCap ElevenReplaySound

private theorem choice_bounds {present s lo hi p} (h : p∈choices present s lo hi) :
    lo ≤ p ∧ p ≤ hi := by
  have raw := (List.mem_filter.mp ((List.mem_insertionSort _).mp h)).1
  have limits : lo-1<p ∧ p≤hi := of_decide_eq_true (List.mem_filter.mp raw).2
  omega

/-- Zero requests the reference test, one keeps the candidate, and a larger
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

/-- A certificate can replace this lookup with numeric hints. The proof of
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
  if s.parts=[] then PP77ZeroBudget.kills (codes.headD 0/2) true s x else
  let ps:=x::xs
  let P:=getPrices s ps scan codes
  let v:=upper s ps x scan P
  2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold) &&
    valid s ps scan P rich

def leafCut (tag : Nat) (side : Bool) (s : Node) (count : Nat) : Bool :=
  if tag%2=1 ∧ count=0 ∧ s.parts=[] then PP77ZeroBudget.kills (tag/2) side s (floor s) else false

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
    exact Bool.false_ne_true ((PP77ZeroBudget.no_kill (codes.headD 0/2) rt ha empty lo).symm.trans yes)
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

/-- If the suffix above the first n candidates fails the forest bound, the least
physical prime must be one of those n candidates. -/
theorem nextPrefix {a C n : Nat} {s : Node} {S : Finset Nat} {rich : Bool} {codes : List Nat}
    (real : Realizes true a s S) (ha : 262≤a)
    (gap : 2^s.twos<threshold*(2*s.denominator-2^s.twos))
    (wide : ceiling s≤C) (shortC : C+1<2^128)
    (cut : (match (choicesWith hints true s (floor s) C).drop n with
       | []=>true | x::xs=>ceiling s<x || failure s C rich codes x xs)=true) :
    ∃p∈(choicesWith hints true s (floor s) C).take n,p∈S ∧ (∀q∈S,p≤q) ∧ p+1<2^128 := by
  obtain ⟨p,may,hp,least,short⟩:=next_live real ha (below_two real ha) gap (by omega)
  obtain ⟨low,top⟩:=choice_bounds may
  have raw:=mem_candidates real.state hp least s.openPrimes real.nodup rfl low (top.trans wide) shortC.le
  have mem:=choice_mem real hp raw short
  have cat:=choices_catalog (present:=true) real.state real.nodup (real.first_two.trans (le_max_left _ _))
    (fun q hq=>low.trans (least q hq)) shortC (fun q hq rw lim=>choice_mem real hq rw lim)
  exact ⟨p,take_covers real ha hp least top wide n _ (transfer_mem hints real hp mem)
    (transfer_catalog hints real (real.first_two.trans (le_max_left _ _)) cat) cut,hp,least,short⟩

end OMA.ElevenParentRapid.GuidedFull

namespace OMA.ElevenGuidedFullChunks
open ElevenCensusReplay ElevenParentRapid ElevenParentRapid.GuidedFull

abbrev Point := Nat × Node

inductive Tree where
  | ref (index : Nat)
  | step (scale : Nat) (rich : Bool) (codes : List Nat) (kids : List Tree)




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

abbrev Box := Point × Tree
open ElevenPartitionBridge
theorem samePool (side : Bool) (s : Node) (lo hi : Nat) :
    tableChoices side s lo hi = choicesWith hints side s lo hi := by
  rw [tableChoices_correct]
  rfl

end OMA.ElevenGuidedFullChunks

namespace PP77BoundedScan
open Finset OMA.ElevenCensusReplay OMA.ElevenReplaySound OMA.ElevenPartitionBridge
open OMA.ElevenParentRapid.GuidedFull OMA.ElevenGuidedFullChunks
private theorem bounds {side s lo hi p} (h : p∈choices side s lo hi) : lo≤p ∧ p≤hi := by
  have raw := (List.mem_filter.mp ((List.mem_insertionSort _).mp h)).1
  have limits : lo-1<p ∧ p≤hi := of_decide_eq_true (List.mem_filter.mp raw).2
  omega

theorem next_below {side : Bool} {s : Node} {a C : Nat} {S : Finset Nat}
    (real : Realizes side a s S) (ha : 262≤a) (empty : s.parts=[])
    (gap : 2^s.twos<threshold*(2*s.denominator-2^s.twos))
    (short : ceiling s+1<2^128) (upper : C≤ceiling s)
    (cover : ceiling s≤C ∨ PP77ZeroBudget.kills 0 side s (C+1)=true) :
    ∃p∈tableChoices side s (floor s) C,p∈S ∧ (∀q∈S,p≤q) ∧ p+1<2^128 := by
  obtain ⟨p,old,hp,least,lt⟩:=next_live real ha (below_two real ha) gap short
  obtain ⟨lo,hi⟩:=bounds old
  have pc : p≤C := by
    rcases cover with h|h
    · exact hi.trans h
    · by_contra! greater
      have no:=PP77ZeroBudget.no_kill 0 real ha empty (fun v hv=>Nat.succ_le_of_lt (lt_of_lt_of_le greater (least v hv)))
      rw [h] at no
      contradiction
  have raw:=mem_candidates real.state hp least s.openPrimes real.nodup rfl lo pc (by omega : C+1≤2^128)
  have inside:=choice_mem real hp raw lt
  rw [tableChoices_correct]
  exact ⟨p,by simpa only [choicesReference,choices] using inside,hp,least,lt⟩
end PP77BoundedScan

namespace PP77TightScan
open Finset OMA.ElevenCensusReplay OMA.ElevenReplaySound OMA.ElevenPartitionBridge
open OMA.ElevenParentRapid.GuidedFull OMA.ElevenGuidedFullChunks

def scan (s : Node) (n scale : Nat) (rich : Bool) (codes : List Nat) : Option (List Nat) :=
  let hi:=ceiling s
  let lo:=floor s
  let wide:=max hi (scale*hi)
  let normal:=fun (_ : Unit) =>
    let all:=tableChoices true s lo wide
    if (match all.drop n with | []=>true | q::qs=>hi<q || failure s wide rich codes q qs)
      then some (all.take n) else none
  if s.parts.isEmpty then
    let c:=min hi (max lo (hi/4))
    let ps:=tableChoices true s lo c
    match ps.drop n with
    | q::_=>if PP77ZeroBudget.kills (codes.headD 0/2) true s q then some (ps.take n) else none
    | []=>if hi≤c then some ps else normal ()
  else normal ()

def check (refs : List Point) : Nat → Node → Tree → Bool
  | 0,s,.ref i=>refMatch refs i (0,s)
  | 0,_,.step _ _ _ _=>false
  | k+1,s,.ref i=>refMatch refs i (k+1,s)
  | k+1,s,.step scale rich codes kids=>
    if 2*s.denominator≤2^s.twos then true else
    if threshold*(2*s.denominator-2^s.twos)≤2^s.twos || 2^128 ≤ max (ceiling s) (scale*ceiling s)+1 then false else
    if leafCut (codes.headD 0) true s kids.length then true else
    match scan s kids.length scale rich codes with
    | none=>false
    | some ps=>ps.length==kids.length && (kids.zip ps).all (fun (t,p)=>check refs k (after s p) t)
abbrev good (x : Box) (rs : List Box) := check (rs.map Prod.fst) x.1.1 x.1.2 x.2=true
end PP77TightScan

namespace PP77TightScan
open Finset OMA.ElevenCensusReplay OMA.ElevenReplaySound OMA.ElevenPartitionBridge
open OMA.ElevenParentRapid.GuidedFull OMA.ElevenGuidedFullChunks

private theorem table_bounds {s lo hi p} (h : p∈tableChoices true s lo hi) : lo≤p ∧ p≤hi := by
  rw [tableChoices_correct] at h
  have raw := (List.mem_filter.mp ((List.mem_insertionSort _).mp h)).1
  have lim : lo-1<p ∧ p≤hi := of_decide_eq_true (List.mem_filter.mp raw).2
  omega
private theorem table_order (s lo hi) : (tableChoices true s lo hi).Pairwise (·≤·) := by
  rw [tableChoices_correct]
  exact List.pairwise_insertionSort ..
abbrev Physical (S : Finset Nat) (p : Nat) := p∈S ∧ (∀q∈S,p≤q) ∧ p+1<2^128

theorem below_suffix {key : Nat} {s a c n q qs} {S : Finset Nat} (real : Realizes true a s S)
    (ha : 262≤a) (empty : s.parts=[]) (gap : 2^s.twos<threshold*(2*s.denominator-2^s.twos))
    (short : ceiling s+1<2^128) (bound : c≤ceiling s)
    (suffix : (tableChoices true s (floor s) c).drop n=q::qs)
    (dead : PP77ZeroBudget.kills key true s q=true) :
    ∃p∈(tableChoices true s (floor s) c).take n,Physical S p := by
  let ps:=tableChoices true s (floor s) c
  have sub : List.Sublist (ps.drop n) ps := List.drop_sublist ..
  have qm : q∈ps := sub.subset (by rw [show ps.drop n=q::qs from suffix];simp)
  have qc:=(table_bounds qm).2
  obtain ⟨p,hpchoice,hp,least,small⟩:=next_live real ha (below_two real ha) gap short
  have raw := (List.mem_filter.mp ((List.mem_insertionSort _).mp hpchoice)).1
  have low : floor s-1<p ∧ p≤ceiling s := of_decide_eq_true (List.mem_filter.mp raw).2
  have pq : p<q := by
    by_contra! eq
    have no:=PP77ZeroBudget.no_kill key real ha empty (fun v hv=>eq.trans (least v hv))
    rw [dead] at no
    contradiction
  have cand:=mem_candidates real.state hp least s.openPrimes real.nodup rfl (by omega : floor s≤p)
    (by omega : p≤c) (by omega : c+1≤2^128)
  have mem:=choice_mem real hp cand small
  have member : p∈ps := by
    dsimp [ps];rw [tableChoices_correct];exact mem
  have sep : p∉ps.drop n := by
    have sorted:=List.Pairwise.sublist sub (table_order s (floor s) c)
    change (ps.drop n).Pairwise (·≤·) at sorted
    rw [show ps.drop n=q::qs from suffix] at sorted ⊢
    intro h
    rcases List.mem_cons.mp h with eq|past
    · omega
    · have := (List.pairwise_cons.mp sorted).1 _ past
      omega
  refine ⟨p,?_,hp,least,small⟩
  rw [← List.take_append_drop n ps] at member
  exact (List.mem_append.mp member).resolve_right sep
end PP77TightScan

namespace PP77TightScan
open Finset OMA.ElevenCensusReplay OMA.ElevenReplaySound OMA.ElevenPartitionBridge
open OMA.ElevenParentRapid.GuidedFull OMA.ElevenGuidedFullChunks

private theorem normal_sound {s a n scale rich codes ps} {S : Finset Nat} (real : Realizes true a s S)
    (ha : 262≤a) (gap : 2^s.twos<threshold*(2*s.denominator-2^s.twos))
    (short : max (ceiling s) (scale*ceiling s)+1<2^128)
    (yes : (let c:=max (ceiling s) (scale*ceiling s)
            let w:=tableChoices true s (floor s) c
            if (match w.drop n with | []=>true | q::qs=>ceiling s<q || failure s c rich codes q qs)
            then some (w.take n) else none)=some ps) : ∃p∈ps,Physical S p := by
  let c:=max (ceiling s) (scale*ceiling s)
  let w:= tableChoices true s (floor s) c
  let tail : Bool := match w.drop n with | []=>true | q::qs=>ceiling s<q || failure s c rich codes q qs
  change (if tail then some (w.take n) else none)=some ps at yes
  by_cases cut : tail=true
  · rw [if_pos cut] at yes
    cases yes
    dsimp only [tail,w] at cut ⊢
    rw [samePool] at cut ⊢
    exact nextPrefix real ha gap (le_max_left ..) short cut
  · rw [if_neg cut] at yes
    cases yes

theorem scan_sound {s a n scale rich codes ps} {S : Finset Nat} (real : Realizes true a s S)
    (ha : 262≤a) (gap : 2^s.twos<threshold*(2*s.denominator-2^s.twos))
    (short : max (ceiling s) (scale*ceiling s)+1<2^128)
    (yes : scan s n scale rich codes=some ps) : ∃p∈ps,Physical S p := by
  have base : ceiling s+1<2^128 := by have := le_max_left (ceiling s) (scale*ceiling s);omega
  unfold scan at yes
  dsimp only at yes
  split at yes
  · rename_i emp
    have empty : s.parts=[] := List.isEmpty_iff.mp emp
    let c:=min (ceiling s) (max (floor s) (ceiling s/4))
    cases suffix : (tableChoices true s (floor s) c).drop n with
    | nil =>
      rw [show (tableChoices true s (floor s) c).drop n=[] from suffix] at yes
      by_cases cap : ceiling s≤c
      · rw [if_pos cap] at yes
        cases yes
        exact PP77BoundedScan.next_below real ha empty gap base (min_le_left ..) (Or.inl cap)
      · rw [if_neg cap] at yes
        exact normal_sound real ha gap short yes
    | cons q qs =>
      rw [show (tableChoices true s (floor s) c).drop n=q::qs from suffix] at yes
      dsimp only at yes
      by_cases dead : PP77ZeroBudget.kills (codes.headD 0/2) true s q=true
      · rw [if_pos dead] at yes
        cases yes
        exact below_suffix real ha empty gap base (min_le_left ..) suffix dead
      · rw [if_neg dead] at yes
        cases yes
  · exact normal_sound real ha gap short yes
end PP77TightScan

namespace PP77TightScan
open Finset OMA.ElevenCensusReplay OMA.ElevenReplaySound OMA.ElevenPartitionBridge
open OMA.ElevenParentRapid.GuidedFull OMA.ElevenGuidedFullChunks

abbrev Excludes (s : Node) := ∀a S,262≤a → ¬Realizes true a s S

private theorem ref_eq {p q : Point} (h : same p q=true) : p=q := by
  rcases p with ⟨k,⟨os,ps,d,z,f⟩⟩
  rcases q with ⟨k',⟨os',ps',d',z',f'⟩⟩
  simp only [same,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩:=h
  rfl

private theorem zip_has (ts : List Tree) (ps : List Nat) {p} (same : ps.length=ts.length) (h : p∈ps) :
    ∃t,(t,p)∈ts.zip ps := by
  induction ts generalizing ps with
  | nil=>simp_all
  | cons t ts ih=>
    cases ps with
    | nil=>simp at h
    | cons q qs=>
      rcases List.mem_cons.mp h with rfl|more
      · exact ⟨t,List.mem_cons_self⟩
      · obtain ⟨u,inZip⟩:=ih qs (by simpa using same) more
        exact ⟨u,List.mem_cons_of_mem _ inZip⟩

theorem excludes (refs : List Point) (known : ∀y∈refs,Excludes y.2) :
    ∀k s t,check refs k s t=true → Excludes s := by
  have hit (k : Nat) (s : Node) (i : Nat) (ok : refMatch refs i (k,s)=true) : Excludes s := by
    unfold refMatch at ok
    cases e : refs[i]? with
    | none=>simp [e] at ok
    | some q=>
      rw [e] at ok
      have eq:=ref_eq ok
      subst q
      exact known _ (List.mem_of_getElem? e)
  intro k
  induction k with
  | zero=>
    intro s t ok
    cases t with
    | ref i=>exact hit 0 s i ok
    | step=>simp [check] at ok
  | succ k ih=>
    intro s t ok
    cases t with
    | ref i=>exact hit (k+1) s i ok
    | step scale rich codes kids=>
      intro a S ha real
      have below:=below_two real ha
      simp only [check,not_le_of_gt below,if_false] at ok
      split at ok
      · cases ok
      rename_i fit
      simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at fit
      have wide:=Nat.lt_of_not_ge fit.2
      have gap:=Nat.lt_of_not_ge fit.1
      have lim : ceiling s+1<2^128 := by have := le_max_left (ceiling s) (scale*ceiling s);omega
      have stay : leafCut (codes.headD 0) true s kids.length=false := by
        unfold leafCut
        split
        · rename_i h
          obtain ⟨p,listed,hp,least,small⟩:=next_live real ha below gap lim
          have raw:=(List.mem_filter.mp ((List.mem_insertionSort _).mp listed)).1
          have lower : floor s-1<p ∧ p≤ceiling s:=of_decide_eq_true (List.mem_filter.mp raw).2
          exact PP77ZeroBudget.no_kill (codes.headD 0/2) real ha h.2.2 (fun q hq=>(by omega : floor s≤p).trans (least q hq))
        · rfl
      simp only [stay,Bool.false_eq_true,if_false] at ok
      cases e : scan s kids.length scale rich codes with
      | none=>simp [e] at ok
      | some ps=>
        simp only [e,Bool.and_eq_true,beq_iff_eq] at ok
        obtain ⟨p,hp,inside,least,small⟩:=scan_sound real ha gap wide e
        obtain ⟨t,mem⟩:=zip_has kids ps ok.1 hp
        exact ih _ t (List.all_eq_true.mp ok.2 (t,p) mem) a (S.erase p) ha (after_realizes real inside least small)

abbrev Certificate := {b : Box // Excludes b.1.2}
def issue (b : Box) (rs : List Certificate) (ok : good b (rs.map Subtype.val)) : Certificate := by
  refine ⟨b,excludes _ ?_ b.1.1 b.1.2 b.2 ok⟩
  intro y member
  obtain ⟨v,hv,rfl⟩:=List.mem_map.mp member
  obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hv
  exact t.property
end PP77TightScan

namespace PP77CapPacking
open OMA.ElevenGuidedFullChunks
private def symbol (b : Nat) : Nat × Nat × Nat × Nat := (if b/1%2=0 then (if b/2%2=0 then (if b/4%2=0 then (if b/8%2=0 then (0,0,13,16) else (if b/16%2=0 then (if b/32%2=0 then (3,0,6,64) else (if b/64%2=0 then (if b/128%2=0 then (1,0,20,256) else (if b/256%2=0 then (5,1,0,512) else (1,0,0,512))) else (if b/128%2=0 then (2,2,0,256) else (31,0,0,256)))) else (if b/32%2=0 then (0,0,21,64) else (b/64%32,b/2048%256,b/524288%64,33554432)))) else (0,0,9,8)) else (if b/4%2=0 then (1,0,6,8) else (1,0,8,8))) else (if b/2%2=0 then (if b/4%2=0 then (if b/8%2=0 then (1,0,10,16) else (if b/16%2=0 then (if b/32%2=0 then (3,0,8,64) else (if b/64%2=0 then (if b/128%2=0 then (if b/256%2=0 then (if b/512%2=0 then (3,0,14,1024) else (31,2,0,1024)) else (4,0,10,512)) else (if b/256%2=0 then (3,0,12,512) else (if b/512%2=0 then (2,0,0,1024) else (6,1,0,1024)))) else (2,0,12,128))) else (if b/32%2=0 then (0,0,17,64) else (if b/64%2=0 then (if b/128%2=0 then (if b/256%2=0 then (31,1,0,512) else (if b/512%2=0 then (0,2,0,1024) else (if b/1024%2=0 then (6,0,6,2048) else (2,4,0,2048)))) else (4,0,6,256)) else (if b/128%2=0 then (1,2,0,256) else (3,1,0,256)))))) else (0,0,11,8)) else (if b/4%2=0 then (if b/8%2=0 then (if b/16%2=0 then (if b/32%2=0 then (if b/64%2=0 then (if b/128%2=0 then (if b/256%2=0 then (if b/512%2=0 then (5,0,8,1024) else (4,0,4,1024)) else (if b/512%2=0 then (if b/1024%2=0 then (6,2,0,2048) else (3,3,0,2048)) else (if b/1024%2=0 then (1,4,0,2048) else (4,0,12,2048)))) else (4,0,8,256)) else (if b/128%2=0 then (3,0,4,256) else (1,0,16,256))) else (2,0,10,64)) else (2,0,6,32)) else (if b/16%2=0 then (if b/32%2=0 then (if b/64%2=0 then (if b/128%2=0 then (if b/256%2=0 then (4,1,0,512) else (0,0,25,512)) else (if b/256%2=0 then (3,2,0,512) else (if b/512%2=0 then (2,0,16,1024) else (2,3,0,1024)))) else (1,1,0,128)) else (2,0,4,64)) else (2,0,8,32))) else (if b/8%2=0 then (1,0,4,16) else (if b/16%2=0 then (if b/32%2=0 then (if b/64%2=0 then (1,0,14,128) else (0,0,7,128)) else (0,0,15,64)) else (if b/32%2=0 then (if b/64%2=0 then (if b/128%2=0 then (3,0,10,256) else (if b/256%2=0 then (if b/512%2=0 then (if b/1024%2=0 then (0,0,33,2048) else (2,0,20,2048)) else (5,0,6,1024)) else (if b/512%2=0 then (4,2,0,1024) else (1,3,0,1024)))) else (if b/128%2=0 then (2,1,0,256) else (if b/256%2=0 then (if b/512%2=0 then (0,1,0,1024) else (if b/1024%2=0 then (5,2,0,2048) else (1,0,24,2048))) else (2,0,14,512)))) else (1,0,12,64)))))))
private def decode : Nat → Nat → List Tree → List Tree
  | 0,_,s=>s
  | k+1,b,s=>
    let (n,e,t,w):=symbol b
    if n=31 then decode k (b/w) (.ref e::s)
    else decode k (b/w) (.step (2^e) true (if t=0 then [] else [t]) (s.take n)::s.drop n)
def unpack (n b : Nat) := (decode n b []).headD (.ref 0)
end PP77CapPacking

namespace PP77Classify283

open Finset

theorem next_filter {U S F : Finset Nat} {p : Nat} (remaining : U=F∪S)
    (mem : p∈S) (least : ∀q∈S,p≤q) (previous : ∀q∈F,q≤p) :
    U.filter (·≤p)=insert p F := by
  rw [remaining]
  ext q
  simp only [Finset.mem_filter,Finset.mem_union,Finset.mem_insert]
  constructor
  · rintro ⟨prev|rest,le⟩
    · exact Or.inr prev
    · exact Or.inl (le_antisymm le (least q rest))
  · rintro (rfl|prev)
    · exact ⟨Or.inr mem,le_rfl⟩
    · exact ⟨Or.inl prev,previous q prev⟩

theorem advance {U S F : Finset Nat} {p : Nat} (remaining : U=F∪S) (mem : p∈S) :
    U=insert p F∪S.erase p := by
  rw [remaining]
  ext q
  by_cases eq : q=p
  · subst q;simp [mem]
  · simp [eq]


open OMA.ElevenCensusReplay OMA.ElevenPartitionBridge OMA.ElevenReplaySound OMA.ElevenGuidedFullChunks
open OMA.ElevenParentRapid.GuidedFull
def desired (U : Finset Nat) : Prop :=
  U.filter (·≤283)=({283}:Finset Nat) ∨ U.filter (·≤487)=({383,487}:Finset Nat) ∨ U.filter (·≤6121)=({383,751,1531,1951,3061,6121}:Finset Nat)
def st0 : Node := ⟨[37, 47, 61, 71, 127],[2],2212417675359,42,128⟩
def st1 : Node := ⟨[37, 47, 61, 71, 127],[1, 1],2212417675359,42,128⟩
def st2 : Node := ⟨[37, 47, 61, 71, 127, 383],[1],282451989887499,49,384⟩
def st3 : Node := ⟨[37, 61, 71, 127, 383, 751],[1],4513222221393867,53,752⟩
def st4 : Node := ⟨[37, 61, 71, 127, 751, 1531],[1],18041105015545719,55,1532⟩
def st5 : Node := ⟨[37, 71, 127, 751, 1531, 1951],[1],577019604677536029,60,1952⟩
def st6 : Node := ⟨[37, 71, 127, 751, 1951, 3061],[1],1153662318692317299,61,3062⟩
def no0 : Node := ⟨[37, 47, 71, 127, 487],[2],17663072260653,45,488⟩
def no1 : Node := ⟨[37, 47, 61, 71, 127, 191],[1],140857258664523,48,192⟩
def no2 : Node := ⟨[37, 61, 71, 127, 281],[1],4409144445219,43,282⟩
def no3 : Node := ⟨[47, 61, 71, 127, 383, 443],[],1127263347028487,51,444⟩
def no4 : Node := ⟨[37, 61, 71, 127, 383, 563],[],1127804753947957,51,564⟩
def no5 : Node := ⟨[37, 61, 71, 383, 751, 761],[],9014598715172527,54,762⟩
def no6 : Node := ⟨[61, 71, 127, 383, 751, 887],[],36065118111498739,56,888⟩
def no7 : Node := ⟨[37, 61, 71, 383, 751, 1523],[],18041043157960261,55,1524⟩
def no8 : Node := ⟨[37, 127, 751, 1951, 3061, 3407],[],18453180844059741961,65,3408⟩
def no9 : Node := ⟨[37, 71, 127, 1951, 3061, 6007],[1],9227762381337882843,64,6008⟩
def no10 : Node := ⟨[37, 71, 127, 751, 1951, 3061, 6143],[],2362315874575635055919,72,6144⟩
def no11 : Node := ⟨[37, 127, 751, 1531, 1951, 3407],[],9229604662612043431,64,3408⟩
def no12 : Node := ⟨[37, 71, 127, 751, 1531, 2927],[],288559094975422511,59,2928⟩
def no13 : Node := ⟨[37, 61, 71, 127, 751, 3061],[1],36070426161061689,56,3062⟩
def no14 : Node := ⟨[37, 71, 127, 383, 751, 1951],[1],144349123835072697,58,1952⟩
def no15 : Node := ⟨[37, 47, 61, 71, 383, 761],[],564162635969519,50,762⟩
def no16 : Node := ⟨[47, 61, 71, 127, 383, 887],[],2257071306578483,52,888⟩
def no17 : Node := ⟨[37, 47, 61, 71, 383, 1523],[],1129066615744517,51,1524⟩
def no18 : Node := ⟨[47, 61, 71, 127, 443],[1],8829739010667,44,444⟩
def no19 : Node := ⟨[37, 47, 71, 127, 487],[1, 1],17663072260653,45,488⟩
def no20 : Node := ⟨[37, 61, 71, 127, 563],[1],8833979795937,44,564⟩
structure Exclusions : Prop where
  h0 : PP77TightScan.Excludes (no0)
  h1 : PP77TightScan.Excludes (no1)
  h2 : PP77TightScan.Excludes (no2)
  h3 : PP77TightScan.Excludes (no3)
  h4 : PP77TightScan.Excludes (no4)
  h5 : PP77TightScan.Excludes (no5)
  h6 : PP77TightScan.Excludes (no6)
  h7 : PP77TightScan.Excludes (no7)
  h8 : PP77TightScan.Excludes (no8)
  h9 : PP77TightScan.Excludes (no9)
  h10 : PP77TightScan.Excludes (no10)
  h11 : PP77TightScan.Excludes (no11)
  h12 : PP77TightScan.Excludes (no12)
  h13 : PP77TightScan.Excludes (no13)
  h14 : PP77TightScan.Excludes (no14)
  h15 : PP77TightScan.Excludes (no15)
  h16 : PP77TightScan.Excludes (no16)
  h17 : PP77TightScan.Excludes (no17)
  h18 : PP77TightScan.Excludes (no18)
  h19 : PP77TightScan.Excludes (no19)
  h20 : PP77TightScan.Excludes (no20)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 60000 in
private theorem case6 {a : Nat} (ha : 262≤a) (U S : Finset Nat) (rem : U=({383,751,1531,1951,3061}:Finset Nat)∪S)
    (real : Realizes true a st6 S) (exc : Exclusions) : desired U := by
  obtain ⟨p,item,inS,least,small⟩:=nextPrefix (C:=224264) (n:=4) (rich:=true) (codes:=[]) real ha
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
  have items : (choicesWith hints true st6 (floor st6) 224264).take 4=[3407, 6007, 6121, 6143] := by decide +kernel
  rw [items] at item
  have next:=after_realizes real inS least small
  simp only [List.mem_cons,List.not_mem_nil,or_false] at item
  rcases item with rfl|rfl|rfl|rfl
  · exact (exc.h8 a _ ha next).elim
  · exact (exc.h9 a _ ha next).elim
  · have pref:=next_filter rem inS least (by decide : ∀q∈({383,751,1531,1951,3061}:Finset Nat),q≤6121)
    rw [show insert 6121 ({383,751,1531,1951,3061}:Finset Nat)=({383,751,1531,1951,3061,6121}:Finset Nat) by decide] at pref
    exact (Or.inr ∘ Or.inr) pref
  · exact (exc.h10 a _ ha next).elim
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 60000 in
private theorem case5 {a : Nat} (ha : 262≤a) (U S : Finset Nat) (rem : U=({383,751,1531,1951}:Finset Nat)∪S)
    (real : Realizes true a st5 S) (exc : Exclusions) : desired U := by
  obtain ⟨p,item,inS,least,small⟩:=nextPrefix (C:=74348) (n:=2) (rich:=true) (codes:=[]) real ha
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
  have items : (choicesWith hints true st5 (floor st5) 74348).take 2=[3061, 3407] := by decide +kernel
  rw [items] at item
  have next:=after_realizes real inS least small
  simp only [List.mem_cons,List.not_mem_nil,or_false] at item
  rcases item with rfl|rfl
  · have perm : insert 3061 ({383,751,1531,1951}:Finset Nat)=({383,751,1531,1951,3061}:Finset Nat) := by decide
    have more:=advance rem inS
    rw [perm] at more
    exact case6 ha U _ more next exc
  · exact (exc.h11 a _ ha next).elim
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 60000 in
private theorem case4 {a : Nat} (ha : 262≤a) (U S : Finset Nat) (rem : U=({383,751,1531}:Finset Nat)∪S)
    (real : Realizes true a st4 S) (exc : Exclusions) : desired U := by
  obtain ⟨p,item,inS,least,small⟩:=nextPrefix (C:=48644) (n:=3) (rich:=true) (codes:=[]) real ha
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
  have items : (choicesWith hints true st4 (floor st4) 48644).take 3=[1951, 2927, 3061] := by decide +kernel
  rw [items] at item
  have next:=after_realizes real inS least small
  simp only [List.mem_cons,List.not_mem_nil,or_false] at item
  rcases item with rfl|rfl|rfl
  · have perm : insert 1951 ({383,751,1531}:Finset Nat)=({383,751,1531,1951}:Finset Nat) := by decide
    have more:=advance rem inS
    rw [perm] at more
    exact case5 ha U _ more next exc
  · exact (exc.h12 a _ ha next).elim
  · exact (exc.h13 a _ ha next).elim
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 60000 in
private theorem case3 {a : Nat} (ha : 262≤a) (U S : Finset Nat) (rem : U=({383,751}:Finset Nat)∪S)
    (real : Realizes true a st3 S) (exc : Exclusions) : desired U := by
  obtain ⟨p,item,inS,least,small⟩:=nextPrefix (C:=67552) (n:=5) (rich:=true) (codes:=[]) real ha
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
  have items : (choicesWith hints true st3 (floor st3) 67552).take 5=[761, 887, 1523, 1531, 1951] := by decide +kernel
  rw [items] at item
  have next:=after_realizes real inS least small
  simp only [List.mem_cons,List.not_mem_nil,or_false] at item
  rcases item with rfl|rfl|rfl|rfl|rfl
  · exact (exc.h5 a _ ha next).elim
  · exact (exc.h6 a _ ha next).elim
  · exact (exc.h7 a _ ha next).elim
  · have perm : insert 1531 ({383,751}:Finset Nat)=({383,751,1531}:Finset Nat) := by decide
    have more:=advance rem inS
    rw [perm] at more
    exact case4 ha U _ more next exc
  · exact (exc.h14 a _ ha next).elim
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 60000 in
private theorem case2 {a : Nat} (ha : 262≤a) (U S : Finset Nat) (rem : U=({383}:Finset Nat)∪S)
    (real : Realizes true a st2 S) (exc : Exclusions) : desired U := by
  obtain ⟨p,item,inS,least,small⟩:=nextPrefix (C:=10410) (n:=7) (rich:=true) (codes:=[]) real ha
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
  have items : (choicesWith hints true st2 (floor st2) 10410).take 7=[443, 487, 563, 751, 761, 887, 1523] := by decide +kernel
  rw [items] at item
  have next:=after_realizes real inS least small
  simp only [List.mem_cons,List.not_mem_nil,or_false] at item
  rcases item with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (exc.h3 a _ ha next).elim
  · have pref:=next_filter rem inS least (by decide : ∀q∈({383}:Finset Nat),q≤487)
    rw [show insert 487 ({383}:Finset Nat)=({383,487}:Finset Nat) by decide] at pref
    exact (Or.inr ∘ Or.inl) pref
  · exact (exc.h4 a _ ha next).elim
  · have perm : insert 751 ({383}:Finset Nat)=({383,751}:Finset Nat) := by decide
    have more:=advance rem inS
    rw [perm] at more
    exact case3 ha U _ more next exc
  · exact (exc.h15 a _ ha next).elim
  · exact (exc.h16 a _ ha next).elim
  · exact (exc.h17 a _ ha next).elim
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 60000 in
private theorem case1 {a : Nat} (ha : 262≤a) (U S : Finset Nat) (rem : U=(∅:Finset Nat)∪S)
    (real : Realizes true a st1 S) (exc : Exclusions) : desired U := by
  obtain ⟨p,item,inS,least,small⟩:=nextPrefix (C:=11900) (n:=7) (rich:=true) (codes:=[]) real ha
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
  have items : (choicesWith hints true st1 (floor st1) 11900).take 7=[191, 281, 283, 383, 443, 487, 563] := by decide +kernel
  rw [items] at item
  have next:=after_realizes real inS least small
  simp only [List.mem_cons,List.not_mem_nil,or_false] at item
  rcases item with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (exc.h1 a _ ha next).elim
  · exact (exc.h2 a _ ha next).elim
  · have pref:=next_filter rem inS least (by decide : ∀q∈(∅:Finset Nat),q≤283)
    rw [show insert 283 (∅:Finset Nat)=({283}:Finset Nat) by decide] at pref
    exact (Or.inl) pref
  · have perm : insert 383 (∅:Finset Nat)=({383}:Finset Nat) := by decide
    have more:=advance rem inS
    rw [perm] at more
    exact case2 ha U _ more next exc
  · exact (exc.h18 a _ ha next).elim
  · exact (exc.h19 a _ ha next).elim
  · exact (exc.h20 a _ ha next).elim
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 60000 in
private theorem case0 {a : Nat} (ha : 262≤a) (U S : Finset Nat) (rem : U=(∅:Finset Nat)∪S)
    (real : Realizes true a st0 S) (exc : Exclusions) : desired U := by
  obtain ⟨p,item,inS,least,small⟩:=nextPrefix (C:=5288) (n:=2) (rich:=true) (codes:=[]) real ha
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
  have items : (choicesWith hints true st0 (floor st0) 5288).take 2=[283, 487] := by decide +kernel
  rw [items] at item
  have next:=after_realizes real inS least small
  simp only [List.mem_cons,List.not_mem_nil,or_false] at item
  rcases item with rfl|rfl
  · have pref:=next_filter rem inS least (by decide : ∀q∈(∅:Finset Nat),q≤283)
    rw [show insert 283 (∅:Finset Nat)=({283}:Finset Nat) by decide] at pref
    exact (Or.inl) pref
  · exact (exc.h0 a _ ha next).elim
private theorem profiles {U : Finset Nat} (total : ∑r∈U,cost r = 2) :
    (∀j, 0<j → ([2]:List Nat).count j = count U j) ∨
    (∀j, 0<j → ([1,1]:List Nat).count j = count U j) := by
  have small (r : Nat) (hr : r∈U) : cost r≤2 := by
    rw [←total]
    exact Finset.single_le_sum (f:=cost) (fun _ _=>Nat.zero_le _) hr
  have high (j : Nat) (hj : 2<j) : count U j=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r h
    obtain ⟨mem,eq⟩:=Finset.mem_filter.mp h
    have := small r mem
    omega
  have sum := (partition_value U (fun p hp=>(small p hp).trans (by decide))).trans total
  change count U 1+2*count U 2+3*count U 3+4*count U 4+5*count U 5=2 at sum
  rw [high 3 (by decide),high 4 (by decide),high 5 (by decide)] at sum
  by_cases one : count U 2=1
  · left
    have zero : count U 1=0 := by omega
    intro j hj
    rcases (show j=1 ∨ j=2 ∨ 2<j by omega) with rfl|rfl|large
    · rw [zero];decide
    · rw [one];decide
    · rw [high _ large];simp [show 2≠j by omega]
  · right
    have zero : count U 2=0 := by omega
    have two : count U 1=2 := by omega
    intro j hj
    rcases (show j=1 ∨ j=2 ∨ 2<j by omega) with rfl|rfl|large
    · rw [two];decide
    · rw [zero];decide
    · rw [high _ large];simp [show 1≠j by omega]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem classify (closed : Exclusions) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro p U prime large pr bal no total
  have hp : Odd p := prime.odd_of_ne_two (by omega)
  have dvd : 257 ∣ (2:Nat)^(8*p)+1 := by
    have h := hp.nat_add_dvd_pow_add_pow (256:Nat) 1
    rw [one_pow] at h
    rw [pow_mul,show (2:Nat)^8=256 by decide]
    exact h
  have restored : (2^(8*p)+1)*2^42*(∏ r∈U,(r+1)) =
      2^(8*p+1)*2212417675359*(∏r∈U,r) := by
    calc
      _ = ((2^(8*p)+1)/257*257)*2^42*(∏r∈U,(r+1)) := by rw [Nat.div_mul_cancel dvd]
      _ = 257*(((2^(8*p)+1)/257)*2^42*(∏r∈U,(r+1))) := by ring
      _ = _ := by rw [bal];ring
  let O := ([37,47,61,71,127] : List Nat).toFinset
  have disj : Disjoint O U := by
    apply Finset.disjoint_left.mpr
    intro r slot mem
    have h : ∀q∈O,q≤127 := by decide
    exact (h r slot).not_gt (pr r mem).1
  have den : denominator 2 O=2212417675359 := by decide
  have state : State (8*p) 42 2 O U :=
    ⟨by decide,fun r h=>⟨(pr r h).2.1,by have := (pr r h).1;omega⟩,
     disj,no,total,by simpa only [den] using restored⟩
  have fixed : Disjoint (excluded true).toFinset U := by
    apply Finset.disjoint_left.mpr
    intro r old mem
    have h : ∀q∈(excluded true).toFinset,q≤127 ∨ q∈({257,331,661}:Finset Nat) := by decide
    rcases h r old with low | bad
    · exact low.not_gt (pr r mem).1
    · exact (pr r mem).2.2 bad

  obtain h|h:=profiles total
  · have st : Realizes true (8*p) st0 U :=
      ⟨state,den.symm,by decide,by decide,h,by decide,fun r hr=>(pr r hr).1,fixed,by decide⟩
    exact case0 (by omega) U U (by simp) st closed
  · have st : Realizes true (8*p) st1 U :=
      ⟨state,den.symm,by decide,by decide,h,by decide,fun r hr=>(pr r hr).1,fixed,by decide⟩
    exact case1 (by omega) U U (by simp) st closed

end PP77Classify283

namespace PP77Classify283
open OMA.ElevenGuidedFullChunks OMA.ElevenCensusReplay
open PP77CapPacking (unpack)
open PP77TightScan (good Certificate issue Excludes)
private def box0 : Box := ((81,⟨[37, 47, 71, 127, 487],[2],17663072260653,45,488⟩),unpack 3 0x12e5cf)
private def box1 : Box := ((75,⟨[37, 47, 61, 71, 191, 1523, 16381, 131071, 1048573],[],1267651438504705171287907276307,101,1048574⟩),unpack 156 0x300278dcfbf471459b21e329e4f948fba40f906c8d363727b3ee94463b23d3f9c0e0de69bdbf138cbe0ef71112c91841c46e4ddeeecdd1ae5ef2ba7ec00ae55b08fa49c005e2facff64f851268869fa663247e4791cb333f916c)
private def box2 : Box := ((75,⟨[37, 61, 71, 191, 1523, 16381, 131071, 524287, 770047],[],10384597002119280307739291653662433,114,770048⟩),unpack 96 0x3e3001f800d0ebdef7b2cda01dea2aae0ae3869cb1ced215a138343af7b8296cc044757f7cc92160aa909dd4759de0c576556cac)
private def box3 : Box := ((76,⟨[37, 47, 61, 71, 191, 1523, 16381, 131071, 524287],[],633826323717391502679377632433,100,524288⟩),unpack 138 0x18015c740e653865601eef59428bd6c13e93d8677bbbf213eb609c89a309243311fbd50007c28003e00029459ccc698fdaf5131f6edb86e71ed6f946a66355d6f14bd2bd0df34f3064231fc7e87f7212520b427c)
private def box4 : Box := ((74,⟨[37, 47, 71, 1951, 8191, 131071, 388111, 786271],[],20282434026904600859787518902403,105,786272⟩),unpack 175 0x94cc400371460047106f23c83ff9989463e8ac632a4fa0eea9b4a7d6106082541eeb8f83fb30a443fae3e8c117c99ea4c8fc62c71bd498a659927d000271724ed874f066f046f60ed3ad7cacffd073be5377c442eebc96c14bd84ebf9463b90de3b8c28d)
private def box5 : Box := ((74,⟨[37, 47, 71, 1951, 8191, 24571, 131071, 388111, 524287],[],332307187907167593036417492635146961,119,524288⟩),unpack 160 0xfab9af2b1c72d19ef2d377f003ac3bfa3dfd260d34f8f9b5b7edbb674d04001c462f21a48c007e0800efa2366da29487c93bc2253bd2d773ea40e9b49f373183301b62550dbf1373f7dedaa7fc19f8add9b756028ec7fa700)
private def box6 : Box := ((72,⟨[37, 127, 191, 1951, 24571, 131071, 524287, 770047, 1048447, 1163263],[],713623870009457308098405022844291893140151207,150,1163264⟩),unpack 138 0x1c008e2b62c9da6356d1a35dec5bd02a7f28bebd20013c4a62a0c41dac5e8e82dd7ff4eb16e70f9d7b6b22e09784ef1586e9743bb76ef7a70e07a41ded8e69ef5fd1a8684fa4d601aee6ca6306fff869b9ec)
private def box7 : Box := ((71,⟨[37, 127, 191, 1951, 8191, 24571, 770047, 1048573, 1163263, 67108351],[],5708990875658726032327708991650279091001959029,153,67108352⟩),unpack 173 0x20017c4180111dffcd21104cec77bd398bafbc4055a3001f8ded5217df49fed817d7aed5fa80323fbfea1cef868475131d663a2174b8f1fd9dff5018007e3bf7a1f60c689f53d7ebd864034040690fd04775d210b10617e087dff94146008e4686f07b87eceb235875944fe6c364)
private def box8 : Box := ((73,⟨[37, 71, 127, 191, 1951, 8191, 24571, 131071, 770047, 1048573],[],680565341528507532608112162755799226253,130,1048574⟩),unpack 141 0x2a46004f0493acc6209827a4a532b7633605fee554924dbffb076de3e8d60c57bfa3fc3d8faf9ffd2ea527f0cf488e1a6d6ee7d8383cc662c2f94d60c2fc2683f0d936615d86772ebb836911a18eeb776d)
private def box9 : Box := ((69,⟨[37, 127, 191, 1951, 131071, 1048447, 1163263, 3154110403, 103058112511],[],23384026197625245655581236876472650079763038753649,165,103058112512⟩),unpack 108 0x13724d920c3f8448ee1999f29f2800dc0cefdb4fd8468e56224163af5d1e67ba87a000138b918457668bbb2f367907baec79baec79a76080038d5d9de71aaf66cf1f3d5)
private def box10 : Box := ((70,⟨[37, 47, 191, 1951, 131071, 786271, 1048447, 16777183, 4727500831],[],1427247692890600031847559404477900050737329653,151,4727500832⟩),unpack 126 0x60047049334e40e0601a80000f897f82ceebc0d912e9abe7b07ae82ea7c77409c71d8093ed373d141d29f108c434601bfcf349172d4d09b9689341d670bf940088b33fff7102d7c)
private def box11 : Box := ((70,⟨[37, 127, 191, 1951, 131071, 786271, 1048447, 1163263, 3154110403],[],178405961592499900959684428429101089330985489,148,3154110404⟩),unpack 101 0x14005e003af4b19cdade86f6d457ef414f6729200353493f0a014001f149965da66cd6695086f71c2d0469e0ed0581f851f8a5fd1b7b9a6c6c49f4)
private def box12 : Box := ((70,⟨[37, 47, 127, 191, 131071, 786271, 1048447, 1163263, 16777183, 4091543551],[],93536104798203057009400569962293694479259168636363,167,4091543552⟩),unpack 77 0x1800fc2784daefbf7ee9e11a6471c9527d129bb90efe547efd2c0eb369b97ed0bdef62f78a62c8a3c55f65fa42d9)
private def box13 : Box := ((72,⟨[37, 47, 127, 191, 1951, 131071, 524287, 786271, 1048447, 1163263],[],1393796658460217123857967024563591908180107,141,1163264⟩),unpack 183 0x6723003f8e8779baeddee4d878fae03ec20e5725d4723001f8ca32387bb204a300238debfdfb3ddc1807151f24ddba4401648786d9ded1dbd4b279825f148a48786dc167d8694f806c525e0f647e92048e49ece6f21e12ab0a4fbb93e7cf95cf53e7d83a126cb2ad97dd63764f)
private def box14 : Box := ((72,⟨[37, 47, 71, 127, 191, 1951, 131071, 524287, 786271, 2096893],[],170141258782017164130197013948676575961,128,2096894⟩),unpack 114 0x2800dc6da0003e3fda69b8f3d46cdfe9246fc3f62f47d5866f088274c041be6a7f0fd9b561a500178dc9c9a71ef4494991720a59f29d36d93d9d96953156742fb99ec)
private def box15 : Box := ((73,⟨[37, 47, 71, 127, 191, 1951, 131071, 524287, 786271, 1048447],[],85070669960856157028905465697795791219,127,1048448⟩),unpack 174 0x6001f8e88f69d327c9b2ddbaf5ef8c980f77bebb6609a7c5900f06c68ba0d25147ad805926b1cee6729128cd75ef8a1cb9e0fd80ed637fd5a172748b7005b407c98edd4361bbb6292eab97cee77bb477fdc3769fe0f85f6f74b6c98b4733c1a6e60c8dfaf)
private def box16 : Box := ((74,⟨[37, 47, 71, 127, 191, 1951, 8191, 131071, 524287, 786271],[],664615242973057085597807680818053107,120,786272⟩),unpack 154 0x8003f037a0a00370ce6b39043dc7cdedf72be9bfaf4be4537b99214dac8de23512375d5d5169efdb31782f767dd7a200178c938eaed9b3149f3e4fdd1026e4038cc1f1d89a49d999dca37bdc9355306ddc7e48c8fc1bfd8d435f24f)
private def box17 : Box := ((74,⟨[37, 71, 127, 191, 1951, 8191, 24571, 131071, 524287, 770047],[],340282995284025650811635719663532924207,129,770048⟩),unpack 148 0xa9226c000b8dec2307bff710743eb62ba841de6f466126da31800271d1c0f81dc8641e1fade86ec3985fde6f76d2552519d5daa13aee37cdd81c0ff663d420c7fbb58ffbe76eb0862d64c6d30623d89009e1704b75e86a39)
private def box18 : Box := ((75,⟨[37, 47, 71, 127, 191, 1951, 8191, 24571, 131071, 524287],[],20769252757752715857794237006554207,115,524288⟩),unpack 135 0x1c0fa073bb90a3ee87db738b13bb929f3800dc0fdea9001c76db4470048f7b835acc2e791dc65cea8fef6ff01adefbec6ac7add9460009c4682b8a164d57fa3479421a1b677122fbd41c39a7bf0d5827f6fcf)
private def box19 : Box := ((75,⟨[37, 71, 127, 191, 8191, 24571, 131071, 366787],[],158456693628289275552247885331,98,366788⟩),unpack 116 0x960005c5e4a9b1b7ed29170d337375e5e0a000f89d3ece664c725b3d4e3c24896040000dc4180419a94005e2c28832409ea3d2498d07aa4b46933d347edf7ada4f4885e92a866819)
private def box20 : Box := ((75,⟨[37, 47, 71, 127, 191, 8191, 24571, 131071, 249727],[],5070607715912653414772883880897,103,249728⟩),unpack 93 0x5001b8247ec8b7df89681bcf7eb86003f080023865f25b0d286eda7eff6bc7ae3c566b99deecd6d5a270de83e07063e1df5dd84e11336f)
private def box21 : Box := ((75,⟨[37, 47, 71, 1951, 8191, 24571, 131071, 388111],[],633826869457315540985028224303,100,388112⟩),unpack 70 0x10006e2740fdac07768effbf85cdaeffd8b49385bc073731ddd09ee4dacf64caef37ca5d365a2db4)
private def box22 : Box := ((75,⟨[37, 47, 71, 127, 191, 24571, 249727, 262111],[],1237946058723663476059401247,91,262112⟩),unpack 89 0x832000dc4af742d7b5013a627568c115ead34bc5492000dc21ec2dbfca42df6e11920a43bad183f1e8ed9dd63929aa5bab1ecbc)
private def box23 : Box := ((75,⟨[37, 47, 71, 1951, 24571, 262111, 388111],[],154743478280810876123763953,88,388112⟩),unpack 146 0x4464d82b426ff36742d7fb8c6e0c9aea6e0b5425109aea0e55b6aad83b5ec13a8f7efe21fef8f6b47ed238e31a981ff8f741b112922dbb8d6f441b719a6d8d5792333087e352c63eba176a2b1c2f)
private def box24 : Box := ((76,⟨[47, 127, 191, 1951, 8191, 24571, 168127],[],19342943371092904360097291,85,168128⟩),unpack 146 0x8006e20e5ae265df400f41b53d7be0de283f7d594cf76876d6f2ee6d098309afd6fc157b20269e860daede6129baa75d78707ee77de967775b78f5dd265d61fbe3b749ff58dd77a8f39a27536daf)
private def box25 : Box := ((76,⟨[37, 47, 71, 127, 191, 1951, 8191, 24571, 131071],[],39614281410282375603046112161,96,131072⟩),unpack 136 0x10009e37e2e1d07001b8083d46dcc1d9054b24d95d92309b64d940db3b8b2398a48efec6ec6a4360c5c35d68f548dccee91c2b982ab3d310d50cc668001ff8d891403df56a1ce3c46e53dfd43fd)
private def box26 : Box := ((76,⟨[37, 47, 71, 127, 191, 8191, 24571, 249727],[],38685961928364423974585407,86,249728⟩),unpack 133 0x7fa08220e0116baaa7e312d07c7c7ed758bf4e9b7886c9b5c71d7ad131b8d0df4d8c0570049b1e093075e57155a3336431f6d3798fd4ec24a05307772ebb0a42974d8dfea77c3fc)
private def box27 : Box := ((76,⟨[127, 191, 1951, 8191, 24571, 246937],[],604468127782780282227043,80,246938⟩),unpack 105 0x26e608005e161eabf520274e1b8f262b75daf37add6b7e5994ecaa5000271273be49ee833372e56b993199c5aa756731c927bdef4847fc4be93b59)
private def box28 : Box := ((74,⟨[71, 127, 191, 6143, 27823, 131071, 249727, 262111],[],649038398735051568655787947653097,110,262112⟩),unpack 173 0x3bf1c1bddb377589a1cc9dc05482534d8cfef74b3ee67bfbe45d76aa8b0d98e94ef88b8560c8fca70ca7d52300238a448ac6f28d830093ecf96f26329ee587df149efeab86c1ba79b41638e99d91b5a3a1b71543ac75d94db516b23a534a010)
private def box29 : Box := ((75,⟨[71, 127, 191, 6143, 8191, 27823, 131071, 249727],[],20282527341617892415272762605257,105,249728⟩),unpack 150 0x87d0453e4eba765793837a3197f1cac571c7a5d95c37f8c7ee6cf36af3b39d816360fe3a184a19d88d893323f1eeea323e30973c0df51be380014936b04854cd38009c0d26d6090a980afa6d4e2b6ebdce9c46e11e10b)
private def box30 : Box := ((69,⟨[71, 191, 1951, 6143, 131071, 770047, 1048447, 1048573, 4811581],[],22300747657886727203679311547513304003773727,145,4811582⟩),unpack 193 0x23f4fc19248691f411348ca5ba0f2448b268ec9b9ec478fbc76187f1b1b083316181f830d8fb67466a8250793b648b6f669240f90bdb7434d733cdcb8412ae4207e537f0b3f1f771d0d02bcfa069a03a6861d7cf21175aebb5481fa1307939bc79b181279cd564f39814)
private def box31 : Box := ((71,⟨[191, 1951, 6143, 75181, 131071, 524287, 770047, 1048447, 1163263],[],2854497748372629276406008857229050829493235789,152,1163264⟩),unpack 78 0x3e9d6de900bbdfebb62d059ed1a1f786f4c951df41384408601874fe9d6b18ff7edfb22d7a0a76ed86519d9)
private def box32 : Box := ((72,⟨[71, 191, 1951, 6143, 75181, 131071, 524287, 770047, 1048447],[],174224865859617884025217537962836098882213,138,1048448⟩),unpack 180 0x7c0ea56308f633648fdecbee80ffecb50f7ffa99c8ff73815bc7bb2487b52bdfb617bfd80d53a072405287d32861aa586e98f8d9670d4ec0461b5dd61b207d97f63256c1f0c27836f4a017f3ac128600847f59c4fd75261d2c95422854c090dd4194c35)
private def box33 : Box := ((71,⟨[47, 191, 1951, 6143, 75181, 131071, 1048447, 1048573, 1163263],[],348449552370163537644423899824395534132631,139,1163264⟩),unpack 128 0x207edd7ec9d182c367a7a6bfb7ea4ec9230eeee9b4ff81db9aedc3d3daa09098d6d00db1db70ddefeab3d1e1dddd704f4ea46bbb6ec35f770ea5f8e98ee98757f7fff0f0)
private def box34 : Box := ((73,⟨[47, 71, 191, 1951, 6143, 75181, 131071, 524287, 1048447],[],10633855719718459456611381232903052213,124,1048448⟩),unpack 171 0x94ca7a153b9dba6d248b565bb5536d1c1a3aedee02b75eb5f4c8533d8b384f63e4e7af0ee1d4fb7fd1a965b8ed8ebd9b187c98f1e8ea2356c427bbefb97f47fff7f4476eb676cabe43f8e9b379f67da8adeebbf30f9210ceb04f)
private def box35 : Box := ((74,⟨[47, 71, 191, 1951, 6143, 75181, 131071, 262111],[],5070612704620704228158068332587,103,262112⟩),unpack 183 0x1800fc6f6d07e875e311aa777d1216e5833503f5e2937cea2859389dc18db728f30cf78f671282046410006e371cb5e61b641a7e32175dc83454f6fe6db67aa9a9543c2333cc7766dbdc7ace214002703fb0f34179a6938ee0fffdf869da64daa64990571fffdfd)
private def box36 : Box := ((74,⟨[47, 71, 191, 6143, 8191, 75181, 131071, 249727],[],20282446981155118131352046181419,105,249728⟩),unpack 146 0x3391ace7f83bd7f679f6b9f54ee933af5aec6398570cf54ee55cb3d1ef04decc19f3134a8adee42800bc593f1eb95742353831d2ca5729568000f01b1e9b7aca002f0e21249527fed5856eb4f1311d0)
private def box37 : Box := ((75,⟨[47, 71, 191, 1951, 6143, 8191, 75181, 131071],[],158457251559637666228592991947,98,131072⟩),unpack 171 0x107d039d88006e2301dcf0eccbd17dbeaeead9c995e0931a7ce95baff74e0d9f2db0e6ffd31328c6488f79e4ed55b3b0fad63ebb9b1733ddce549d3ebdf3e5729d77edfbc7486e9838a498c3bf6cc7e851e3eed3dfb7fb97ffa57a43f8aa001ff8)
private def box38 : Box := ((76,⟨[47, 71, 191, 1951, 6143, 8191, 75181],[],1208942111982342899867957,81,75182⟩),unpack 124 0xb9b9515e4c07afab4cf9303eafde9556c65b112601d1d659c3a1563ce002f0f7a8004e30a56dc03eedee43ec11e457bb1c8f290b3dc7bdfb1dafa67f7fab3ff527dbcea2594)
private def box39 : Box := ((77,⟨[37, 47, 71, 127, 191, 1951, 8191, 24571],[],302235287823258963485791,79,24572⟩),unpack 172 0xc009e15293ba6603d8cdc79fad72b9e0de8a7d0e33a40772fa1124be7c1a224f84592caaffca33e831c2d5deeb74eeb671d6f5aedbb78e629000ffc0531931caed54daec79ef9f8c5925fc5f93ae47678127dec8009fe32c3ab5165538edb77bdce92cb4)
private def box40 : Box := ((77,⟨[71, 127, 191, 1951, 6143, 8191, 27823],[],1208946901894905052086871,81,27824⟩),unpack 165 0x11722446a8bdf1ee7788dec0b90400457ab5fe03dc708746c82247875b8d49dd5fb0650eb7376f845f471b27c7946674ff8603f6bf7ffe40ca2492688f5947fdd1dbbbc5f6b5754d9ca358b0cc69d366c2e65c1d2d8468eaef704b3888d)
private def box41 : Box := ((78,⟨[47, 71, 191, 1951, 6143, 9397],[],18448017792067834499,65,9398⟩),unpack 150 0x43ae6200178d375416e41378ea0933af1dd574ee042d233800bc57639dd8067f60ea85d733c59e4ff9a649a3b91fd84706133d99c4c92301f26f60aefd2c9d84eb643617fb01484e499f64aa684101f23d375db3d9)
private def box42 : Box := ((78,⟨[37, 127, 191, 1951, 6673, 8191],[1],73791869035231582527,67,8192⟩),unpack 182 0x2a00003f0eee9467e6f67c93d505001f8b5c7d1dde425e2b64d249f208f83bc8be002838970002470ffa8f2eae49680019389c5fffbbaabf25fcfcc92470d44751de02c0204f44a1da961e3e21e795275987cf17f6ab9b49aae69ef4e96b93c2eb8fa5849fbfb8e4dc9fff25b44f972ec)
private def box43 : Box := ((76,⟨[47, 71, 127, 191, 1951, 7103, 16381, 131071],[],618974169007338296899073339,90,131072⟩),unpack 195 0x248537cf26aac37b0003e2a5fbc28b5e7bb3dae6a716f70264ce9e8ea0daaa4ee67b9feff8536f57821e3f75f008a1a4cee6622160309b3a6c7e39def1ee43e0e7bd02537faedb71bd986f66b4354d99a650ee68c0fdccaeec3e79d7b60187e8b2d0776ada6592d19)
private def box44 : Box := ((74,⟨[47, 71, 127, 191, 8191, 56821, 131071, 249727],[],316916119558513694655213226531,99,249728⟩),unpack 186 0x27bd91bdfed30f75998ee21ce6e6e4d7f8526d9144b0ece61b9dd9f3358d4b3c74a00d6f165592488d06ca19223c3bfcefb38ecf77e0259d7f7ed784f64fb485e827b7adf0f7fdfb6b7acaa4c469628011c5924a6dccd1f960f8591a95264561ab69bdffb2eaf)
private def box45 : Box := ((76,⟨[47, 71, 127, 191, 1951, 8191, 56821],[],18889892489614099640893,75,56822⟩),unpack 155 0x1045cd69d5c863fea9046cbfd5f2ad8b0bfffeec2c57b6bb7afecbcc8aeeabbd9eef77653cdb69b827bd36a1af9255679883a50b23bfb74cee8ba64883b9cede2acf6ec11b920e89a151d1d53ed96e85)
private def box46 : Box := ((77,⟨[47, 71, 127, 191, 7103, 8191, 15607],[],18889679492677583412143,75,15608⟩),unpack 181 0x339d2a554847787f60c97ab4cce99d558001f11d06e9f183998a7c6553b7eb0003e2893a2527ac7228003e32918fa83e166e39ac0242fd8fe9e93e7180060005c5d4fcb66126136f60faee3b04f91371e4c7d4e0c5904cc1e11747019b202ba83371c0c051a385b0002e2067c398ce4cb4)
private def box47 : Box := ((72,⟨[47, 71, 8191, 131071, 146683, 150343, 249727],[],5070623496107727981890433083387,103,249728⟩),unpack 156 0xb97595e500178a7f63f072ee778fa9d975b098c4eebf84ffad7702d33e1d771924daf75ceb0f4c3d70fcf6e775ff9759ad3757da0f656c30478777bccc806eb2b992dbc121c2e0a8f80303ee0de98e00dceacf2d59)
private def box48 : Box := ((75,⟨[47, 71, 1951, 8191, 18793, 36671, 131071],[],1237966820531060235844268497,91,131072⟩),unpack 170 0x9ee03e8b98e48315a9158315ce42f59e9a8f0c365373660c57bac6bbd85dda3ec8ddbbac312d6b04e98dfa7059c757d904240967a8549cc1f68947b7dad9d7a929e899c2812c23a3635715fee68a04fd573e43b9dd5d7f95)
private def box49 : Box := ((77,⟨[47, 71, 191, 8191, 9397, 15607],[1],590322769882165519473,70,15608⟩),unpack 188 0x68208ac4fe7972f1f4aec5773783eafde4e523ed3f071dd23b7fbbf00b9af74cb03d61bde797eac1e3b14f853e3ea4ec4603efdd7dd90b214ebef8021c803637edd51745133e887ace20ce9a1a858dcc48beb11faf57a749f5f86ac2af79d787ee9acba0586badad)
private def box50 : Box := ((77,⟨[47, 71, 191, 1951, 8191, 18793],[1],147582295482131318541,68,18794⟩),unpack 131 0x3e66a57210864a1c6eee1b65a0e939ec6ed9751d94b0fa871d5304c7cc60ec1f6495490ea8a359a1932392b0777844832bd39a9944aa65ff5b9138adc9d0e9d3e1e3f0e4)
private def box51 : Box := ((78,⟨[47, 71, 191, 1951, 8191, 9397],[1],73795074264118980489,67,9398⟩),unpack 123 0x54742fee75e89f72d7fa893e8a3dc1b53a6fa22648d4dcffa0edaed470dfb136c73aa1b249066c7cee17e55baaea8d79d796ed72eda3a74bfb1d0e3e4313c1cc)
private def box52 : Box := ((79,⟨[37, 47, 71, 127, 1951, 4583],[],36033122790962203,56,4584⟩),unpack 163 0x412310dc22778a9d9378fc6a279c71d94f128fa117b2e99da4f776a276bee3c79c727fc5a653b099debfae54ffe791e921f47ba266b9d6af9d78e9ddddeb906b9852186ea9f3ee674ea8ce6ab718f9de8bd59f0c64f)
private def box53 : Box := ((79,⟨[37, 47, 71, 127, 191, 1951, 8191],[1],36901463655112811463,66,8192⟩),unpack 148 0x3a9e8101fc91fae42241973ad9a564c2ffd34e7268fb9e57bc7fc4860d59f02071cebb9c3ef37abb21bb9fe4183dbe04f6640cf675a7dc72277bd27c5133e51ffad12ef599971f0fae7fd7c97f13a49d84e5991a2c)
private def box54 : Box := ((79,⟨[37, 47, 71, 127, 191, 1951, 6143],[],9224990486849713133,64,6144⟩),unpack 131 0x5cd94f40e6fdc52a7590858423541c3f77fcfa34e09380a9ec6e403d2346cf698642c649c75aa29c6fbaf7aae2da9b4155ddb536b3dc9063aefbeaff38cd37abd7e34003ff1b43412c)
private def box55 : Box := ((80,⟨[37, 47, 71, 127, 191, 1951],[1],4505123141876793,53,1952⟩),unpack 188 0x11f8ac99b8cecf7ce0351d28eb449572ed8f446ef0893c77fddc3a0720019387fd0d4d35dc3b0e44b48a7e65af8500009c4092e5cb93ee1f000ffc4a74cde59c220003e06ce5786f7bf4c1dbaa56b060004ff02b0e90441db1e1af4862c5386187fabce9064ffe62c6d4b3dea7fc11bb3e78002ff880037f896bf25cf)
private def box56 : Box := ((80,⟨[37, 47, 61, 71, 191, 1523],[],563059330567109,50,1524⟩),unpack 165 0x137335568de318fb59aae0cd8b933c0bbca75bc7aef7cf9f0bef94005e13841a1a4879de549f30954921df5d92000dc3d2638fc413d1e3ac23fb9a4b37a2749df3cb3fa1a909f1eea9ce44c249e0ef8392cdc674c8a016bde70488f13c)
private def box57 : Box := ((81,⟨[37, 47, 61, 71, 127, 191],[1],140857258664523,48,192⟩),unpack 44 0x27e3a07392cb3e1bd6a295de93a4e9d4d384d44a2f85558)
private def box58 : Box := ((76,⟨[71, 281, 6143, 8191, 9397, 15583],[],37779441269295303026341,76,15584⟩),unpack 108 0xdb83ddef9315b3aa121a777dda1d277c9badd8699e8eeba1e376441e7a3f02ceb07607e8b2bb8e55f825959cf49357f5d0f1ba8ac0b2cfaf)
private def box59 : Box := ((77,⟨[37, 71, 127, 281, 6143, 8191, 15583],[],18891730820944836535147,75,15584⟩),unpack 133 0x368000f8249537af6edaaadc6c5aac3088fb72d80b3b4645586f658d3e2649b6732ccfa37714e7dfae4242bff6b43addd8cf66b302aa74eeef7a4b75e99dd3bdec2d3c2cee7813c8e8d)
private def box60 : Box := ((79,⟨[37, 71, 127, 281, 487, 6143],[],72079657361964013,57,6144⟩),unpack 132 0x15c0707d0e94fda646983436e5defecd74e94daa95c999ce611ea741b24955441b985409601fc7ad27a9efa7b4dd6210bd860e764cd8114a7199eb6748559ea7a49e6e2a3cc35)
private def box61 : Box := ((79,⟨[37, 71, 127, 281, 5843],[],140779404335599,48,5844⟩),unpack 97 0x698fcd678c913d3fff721248c9b3abaa413a6f59675d4d5dfaf4233a8264103e31726824b0f1f0c161ae90f1ef15714db8a71d9)
private def box62 : Box := ((80,⟨[37, 71, 127, 281, 487],[1],35200874505273,46,488⟩),unpack 188 0x3a9da1cd0d0e727aa761683e05690e8e8f53291427a1ab9aaeacf7eaefcf5335808115e8e34ef36ce4ef36e06d939021bc1976954daab946a9d7a27514e3c2eb4ef2b9d1af93c9d71dd2ad3ac30674e81cbe5b7999beaffc72342fed25cb5f5fe2eb4ef81ef927cf)
private def box63 : Box := ((81,⟨[37, 61, 71, 127, 281],[1],4409144445219,43,282⟩),unpack 118 0x370e44dd4d1e8ab81b24679efd3498bc795d4f9c133d1b4c9f766ea7d75df5cd4633934e09ef7593ddc4813ee633559f5f5a7b377caba9e9004cb4312e7cf)
private def box64 : Box := ((78,⟨[47, 71, 127, 1531, 1951, 28351],[],9223460517196323533,64,28352⟩),unpack 125 0x6360338009c6e53f83327185a65968f92169358a7de9b4a25249ae0852793fa337f7cc6637e7783f6974c76d273939291383e5dbf38e49ec95ae799e452b55b29f3c590d)
private def box65 : Box := ((76,⟨[47, 61, 71, 127, 6121, 56701],[],2305876184117291783,62,56702⟩),unpack 167 0x5cd7bddf1dde4c7b821b019245749898d9e0a6f6b453277d7130635ef7745b5d93d125d027d200ab0a637a3f78fa9c3333e6d211bff8e3054dd2be89d27db52924ee678f0f0e0eb7de8037f86534c453a7718999ffabed9e5)
private def box66 : Box := ((73,⟨[61, 71, 127, 3061, 16381, 28351, 131071, 524287, 770047],[],10633839113743501798951205938953439861,124,770048⟩),unpack 165 0x26c000f885c06148e7429857c3000bc274c145a45cd4ab0bfb56c0347d030223a7f1b5954ec7d726bf733dfb62e878c175f8f84beeb4977edb5a9afef96e6520346c61749f1f4a06ce3ce11efe8d6ec5e3f768164360eef80bd439d85e8eab9671170)
private def box67 : Box := ((77,⟨[47, 61, 71, 127, 443, 3061, 16381],[],147580967146655428249,68,16382⟩),unpack 169 0x173073aa0e50846636c001385bc812ca17a4a26dea57ffc36f93738230b1dcb0eb318fd083a2da29b92864e3af0551e86bc2f7d13249647c5878fafdbe07562db8a765f463dd2119828a9a85d71c979bb184f92a4e5a0536a1b9e7f30c32f)
private def box68 : Box := ((79,⟨[47, 61, 71, 127, 443, 3061],[],9009277037217229,54,3062⟩),unpack 162 0x1373018c9d5671dc1983232964f6fb0b26b6b679c9aa53a2791307da568971bd3c5189ee13b829ffe39a1c8f1d26027380009c571fdc61a65206d8c2ce56b9aa6cfe24f0679e27001ccf7a727e86dbf2841b5fed94c243f6ed655)
private def box69 : Box := ((81,⟨[47, 61, 71, 127, 383, 443],[],1127263347028487,51,444⟩),unpack 82 0x369b9e8d92ee35b8d4adc841aefeca75b322a7f86c2a4e9de46fa6e71ff898da19ba1753f749dd81d8642039)
private def box70 : Box := ((76,⟨[37, 71, 127, 563, 3061, 8191, 15607],[],18889697267398874937323,75,15608⟩),unpack 177 0x14001f046e31af74764c92763f3c1b6b47657677d94785cf4d280fc7493fbd78a4cddbf67bef9331ab59861c587bec56c2cc893b08c6169ed06152820994b175f6c133855b631ae1b4dbfc7f8ddfc796711a0ac7156e9e304a1db66f7faf96da18b5774)
private def box71 : Box := ((75,⟨[71, 1531, 8191, 9007, 9397, 15607],[],302268164395350557375911,79,15608⟩),unpack 143 0x3738eb914f765e4bbd9d53534cee3108005e20343272fe45b58dd3b99c223781cda793cec3daddde0b0b73af0daf9f4d89f41000bc31722a63b2eccd5de07989263de904def55dd55b619fb0002e2ddb3c)
private def box72 : Box := ((78,⟨[37, 71, 127, 563, 1531, 1951, 8191],[],1181067442795122839069,71,8192⟩),unpack 121 0x34f7d19130690c853aa2513193bed77b77dafeb0fb6fab1bb67fd78a0278369b9b37a718a766c695cc84089eaffa4b678fa8bc9beeb77aabac15bbe89950b)
private def box73 : Box := ((78,⟨[37, 71, 127, 563, 1951, 3061],[],288287565656358029,59,3062⟩),unpack 117 0x1731e9cfc7c5e4de2779b21df48315ac7f9cf5714dbfa5efab1893e83fd0411ffe114e3d2ffab9d09bf57d3f0bde893fd1774281ffbb2760367b34b1df15300d)
private def box74 : Box := ((76,⟨[37, 61, 71, 127, 2251, 12241],[],144118304784682003,58,12242⟩),unpack 170 0x2525001b8da49e0de4c6c59fc7792b7d05c37b4e704fa6f6fa414343a484dd68942e3d6127d4370ae93040fcba472a40f92f760337559e9af45993fa75c8b3cc486c15cf2ecae79fd726c67aa7dcd200ceccf7ba0e3050d71cc35f4f)
private def box75 : Box := ((72,⟨[61, 71, 9007, 12241, 16381, 18793],[],37779385690180829030857,76,18794⟩),unpack 162 0x54d80d4d3248549364253a624dcddefa969ee0c5a4d3aa92d2537db76e72476bb8ffe674f85f4c94e4fdcdb060fdd939ce8d612cc61dbfc7c6041db688fd72f51580ef22564deaea4e6629fd44d956cf5afdc64774)
private def box76 : Box := ((69,⟨[61, 71, 8191, 12241, 18793, 131071, 144103, 524287],[],20769209593927569312878883378177691,115,524288⟩),unpack 152 0x2e49ae3010dab9526036488e706ea1967a9de3b6d918fe90093daabf5a3e1be6dc0396e0dfd8c7c98a2b27a74dbf86efcfecda1ef5faee328bf4d8ef9bdda88aa3b656e76b160e1fb1881fa86af005b7face4598)
private def box77 : Box := ((70,⟨[61, 71, 8191, 12241, 18013, 131071, 150343],[],39614210491418188858809821353,96,150344⟩),unpack 102 0x41d1f799031e26683129d38f4d0ddc69e7651409eedae51beefc1ad6d603533dfb8753d60090ebd0ed6713eb59cffafbe81e8f8b54854)
private def box78 : Box := ((70,⟨[61, 71, 8191, 12241, 144103, 150343],[],2417861195307777572137333,82,150344⟩),unpack 113 0x8006e3f9d4fb6907efb07e3ce231d426a566a3f063e7675b09805bb664e09aa0f5c49d7e19643afb1bebb6c2182b6ebafb57db2f524f3aef4eef53c)
private def box79 : Box := ((71,⟨[61, 71, 8191, 12241, 18013, 18793, 131071],[],4951809247954490885665531303,93,131072⟩),unpack 168 0x29fb953fc745081000bc543fe76ee6ec2419fe8fed45fbcfc60cbbf8ec3e15a74619a0c981cc1d769223abaf476a0ed23dce0ebe7bd49d1cb5e8aa57ada8562e44c12978e8220e22b25aed1df7fea7b8ffd88e6276bb7261f5cb5)
private def box80 : Box := ((73,⟨[61, 71, 8191, 9397, 12241, 18013],[],18890802466496132295397,75,18014⟩),unpack 169 0x349c004e29fb10ed1afab3d1018e552872e84112384ebe97b5b29d41ad243ffa4bd43bf69d335c49efcea0cfd47018f0d84b9dd9104b0f0efcfb08de877286f13c9c7a41327f7747dda1b0092d34ad1325db47db54b7b7b3699ffff7bb5262f)
private def box81 : Box := ((75,⟨[61, 71, 6121, 8191, 9007, 9397],[],4723348630977834037423,73,9398⟩),unpack 142 0xd923f7241173989bdf355ac021533c9477d52ce3d917c23e13fd61b27b10ad3487fba9ef7d90d210c64ddd8fdf473461ebd52793de82f09b73f8087fb51bf8f890ea9d679d1472390b1920)
private def box82 : Box := ((78,⟨[71, 127, 563, 3061, 4513],[],18023214481930871,55,4514⟩),unpack 177 0xd5cc8834342989790404fff067373a59ef85f63d427679137629dfc421b5262b74f93a55df4728fd1017cfb45baea8e13f73ff452739c77a86e4a21cfe6fe4e73437dc2856b137d329b226ccf7199461d42d3e890f4db38f32d30dee93d71d8)
private def box83 : Box := ((79,⟨[37, 61, 71, 127, 1531, 2251],[],18025089831333073,55,2252⟩),unpack 162 0x1380f60b9e875956a6d2ba9279a1dc37bf3cc5e25b5e97f27aa6b19dbb7e4d7a0daf6e136b0704ebfb957ca3fe83ec1f3e4f50e355b9134eb2899223b481f005638d058336157b2ea77609d6b0d961dc7ffabbdd20b64)
private def box84 : Box := ((79,⟨[37, 61, 71, 127, 563, 3061],[],9013604051787719,54,3062⟩),unpack 133 0x27d15ce6398f2486ae5a922df1f7f2729bc9bd54f6bd70677648719a242ce98d16638904ad3773c7bdecd076873caed4debe556dee31a2376c55a644dc767f86c8fd76cac832bcf)
private def box85 : Box := ((81,⟨[37, 61, 71, 127, 383, 563],[],1127804753947957,51,564⟩),unpack 107 0x188208b9224dede431409aded69c36e4437662fe776b5edae61f3c435c89f6151a1e17d63349df38eab3b2eeb27de9a716ebb7be8e4e81cc52001ff8)
private def box86 : Box := ((76,⟨[37, 71, 751, 761, 1531, 31231, 131071, 262111],[],633826993651801252991110588889,100,262112⟩),unpack 164 0x11ac64daf3d201a0d614c1feb0fa3fb8c5e0fbae271b27b8864f4b426b4adf190a2b68cca104a1f6f53ef8069bd853299ff70c831dd0d36fe5efa6c98b1128e51f9a778808223928cb676935f3e1d554f7b99d9586c4e94)
private def box87 : Box := ((77,⟨[37, 61, 71, 751, 761, 8191, 48991, 131071],[],1237962439207381785501682319,91,131072⟩),unpack 98 0x1dceb8810acb6b4bb75c74ffcebd96756b54e8c0b033db177867bf0eab3b2eb75c9cd84ea24ecee2273821d869dce0f87eae5)
private def box88 : Box := ((78,⟨[37, 61, 71, 751, 761, 8191, 48991],[],9444975923029364127089,74,48992⟩),unpack 156 0x253b527fd75eea55c7869bd8faebdd62c8b397f7afc74e51934fab8ed3eaf9ebb04560929a5dc37fde4691ce98ff63ec86ab4ddaee513cae38e540cadbaeac81d20003e10518e731c02308efe18f9fba7964dc5478ecfe8)
private def box89 : Box := ((72,⟨[37, 383, 761, 6007, 131071, 249727, 524221, 524287, 1163263],[],174224586084751674464992838621680532662673,138,1163264⟩),unpack 141 0x3e4001f81ae5fb1e3948c5a236ee32d7b807a7cbf9a943a55b3b4cabbc4909b854a8fa1ddd6faadeba3ba64474ca6f1d613e9defe06500178fc68d42ef7b234a002f1b8eee6eb28f6cae83dec8d83d342fac8d)
private def box90 : Box := ((76,⟨[37, 71, 383, 761, 6007, 8191, 131071, 249727],[],316915366449864425521247942653,99,249728⟩),unpack 173 0xd91b1bff7d6394f44f81923ef78dcce7814bd9091e4046b40257bd33fb82f7f49349646aa9ebe5153bbbaf5af63949306c00c0d885d659a70effc8ba08e8e98c3436ffddfee3daecb5c813ef687defebd5596e3db18d207bcf6cb7e3e41b2f)
private def box91 : Box := ((77,⟨[37, 71, 761, 1951, 6007, 8191, 98047],[],4835751664930583737034531,83,98048⟩),unpack 190 0x53ea0fc00ffdfefa3b46fdabbefef703519c1deb6f267b1f37f1d9da75706fbeb526de8587434f06edb665901c1e9b98ef11000bc20d07dd524f2fd58627bb31afb262698bdfc7a74f33dcc5c7cea0ec73e836407597bb3087b193c94bd6c6bd48375ab9c1f6c464)
private def box92 : Box := ((80,⟨[37, 71, 383, 751, 761, 1951],[],288319378578714757,59,1952⟩),unpack 182 0x75cf410a9aee929af51b860375bb20371e72136bcde474b41cffd209fd6f6cc9b0e9f5ad218f5b974804c40fd06f65ddba6f05385b0b71e59f21d55820971f28fdb47c5e525f6ff938c00bc48466a39d9f6dfd7b9b8e4eee59eff8ef58d9ddbb0d774)
private def box93 : Box := ((81,⟨[37, 61, 71, 383, 751, 761],[],9014598715172527,54,762⟩),unpack 118 0x375cc50c9e3f075d4933291743baee8fb4cbb22d6ce77a3329555a348bddc629baf496a939c91ea74a742db5efce56967d1d67dc72691c74af42bf18396629)
private def box94 : Box := ((74,⟨[71, 127, 887, 6007, 31231, 48991, 131071, 262111],[],649038560364754189607782360728521,110,262112⟩),unpack 168 0x13b94e0d80720db86d52fd880e92638eea00198006e2727e31000271185d306ebfff07d43015db695323c24729d77c0c8264725e06016d8ae996ab792493fff1a96b01040748f93737e9b4b78de4ee7a0c94ea36ff37b6fd861dfba2958ee2b4758)
private def box95 : Box := ((75,⟨[71, 127, 1531, 6007, 8191, 31231, 56767, 131071],[],40565178204839478132901107978181,106,131072⟩),unpack 189 0x4ce3aef9c764f0d8dd310446f7e9a1b7350007c0dca84c255bd343fceea4e378c7c5f877c7006bd893f5a71897f5103c0c8da1804001b81814c81df904686cec64b3b3002b00ef75443f01d748fde3f95217fb9e5fc7f6e507c37219b47631cf7e9837cf775ec1cda099efe106f)
private def box96 : Box := ((77,⟨[61, 887, 1531, 6007, 8191, 36067],[],37780382157253241278051,76,36068⟩),unpack 99 0x2b9deb63f27dbfdec86a1afaf43b4cdc89dad9bf75ea74f5ee5eced7a86ebdce96ae34fb3bbc238f764aaaa71f799585ed76caf)
private def box97 : Box := ((79,⟨[61, 71, 127, 887, 1531, 6007],[],1153138495384842311,61,6008⟩),unpack 181 0x153e40132bea32037722d71f0693971001a8006e2e56bec8cc8e5e3f6c55df27022c20004a2ede9424cc70794db99b5af531365b6eee71c47fbe131d75eed3dcf773e81c22f18fdb661bbf1a8003e19ac22094e184f609e598003c5faf1ba7104639aeb676fee74cc52e95)
private def box98 : Box := ((79,⟨[61, 71, 127, 751, 887, 3061],[],288238450494249713,59,3062⟩),unpack 154 0x1734fbc53e575c79aba859de1c184cf4c7eb836ba2ffcff758ebc650208deebdbc7f5c163c14800371a5d278f7ea3a1134e1bad27a1a6620bfbd31b0fefff4bc7b1a1c4a3b8b23ad227bbb338ec5712d371f72279b0f14)
private def box99 : Box := ((78,⟨[71, 127, 383, 751, 1951, 3547, 8191],[],37782377921733661221779,76,8192⟩),unpack 195 0x13d910687ae5f865a10ea461b7bac64bafeb1a88111ed3a59ee71f49cb68861ee4ea2cb60e1b7c070fa24fee2307fdcddde085d3c3b97e8c371833a17b6d5d24b26108bd759f693759d3148d3c960441236b0ba77ddcdc06adc7bd24acf7aa51d71b14)
private def box100 : Box := ((81,⟨[61, 71, 127, 383, 751, 887],[],36065118111498739,56,888⟩),unpack 54 0x4c7fa0898fff329f5ce3efc79a699d0c725d5f5ed7b0f536aec8e60000f13584229)
private def box101 : Box := ((74,⟨[751, 1531, 1951, 8191, 131071, 168127, 194911],[],20282564817367659184641313093739,105,194912⟩),unpack 168 0x5c8c6fbb056ceccf6bebdd7dfbe70614ba80350001f15f51f7c71df75dad4b6af7bb63d36ec0926322591f56edd9f78756ed43de9f8883ba9e99d67fcfac7f8083ed3e5364ffd7c23f29556d38f69ee7ab6cdc3a775bbd2e83ff10)
private def box102 : Box := ((70,⟨[37, 71, 751, 131071, 194911, 195967, 249727, 1048447, 1048573],[],696898760226373105936693781755078745272711,140,1048574⟩),unpack 121 0x46a0e531c6ef66f6d26d777be41800fc6c7d1a46e4fae80e79dbabbef00e64df7841fffdbf0d55c6243962437cf5f3d0c1b1b27cfd31d3f117a47ffe7a46ff52293e73e7c7ad)
private def box103 : Box := ((74,⟨[37, 71, 751, 1951, 8191, 131071, 194911, 195967],[],40565163911472548929892063303923,106,195968⟩),unpack 170 0x4e631eb7f23a34e31f1c9d9a2b217a49461f02d719c004e20c6b2af4a6346e967f586c18ed56a46d54a64eb75d75bb4e8ab77847dfb0ab457d6829b98f46140288ed20c08aa17328bb58f75d5307860dd73613d4832fc124b662c2dd99)
private def box104 : Box := ((69,⟨[37, 751, 6091, 131071, 195967, 249727, 524221, 1048573, 1163263],[],178405993756311273369115718598537624949041089,148,1163264⟩),unpack 157 0x310006e04002f19c285d491fb6ca6c1efee9aab3928000f81fb68fdb775aacbdf846ed9d8d777580e734c8faeaea03793acd5b1dbc9b94f52b7e630ca2b00fdfefdbfd24811bf7b7d0bde27f69a5afe517642dd556c151efa849cc78ffc2c)
private def box105 : Box := ((75,⟨[751, 1531, 1951, 6091, 8191, 131071, 168127],[],633833402437966108088564719559,100,168128⟩),unpack 99 0xb9e82261fe9cebbee343574cf7fb85ee431dac58c7af9464cd7eef528eeb5b6bb6557da7fc64920034900d76037f11fc13b0b3b8c)
private def box106 : Box := ((76,⟨[37, 71, 751, 1951, 6091, 8191, 48991],[],2417866022389269787557169,82,48992⟩),unpack 114 0x20004e07f716c2514c622d719595de607d6fc2abf7f8f55eefeb35260c994cd0909018572497c0001e27fc742f669e6c9c371dd2d8377d29b10fd301b8f7064d30c)
private def box107 : Box := ((78,⟨[37, 71, 1523, 1531, 1951, 6007],[],18449440128992634299,65,6008⟩),unpack 141 0x189d8d208a24dbf5cc4e6a9f4de04923ee10455dd60caaf63fc78c9d5dd6ff9d911ffdce223e3b7571f6722db3d90ce508dede7db3d66bef805f823ed8045579ee71fead88ba0d0bc3bfae4)
private def box108 : Box := ((74,⟨[37, 71, 3061, 6007, 6091, 8191, 31231, 131071],[],2535316520128634108656551445693,102,131072⟩),unpack 168 0x4002f0a920193581216a770a4401027706d2531baacd34944cd74b6c44b13a59dc44239ce25764a520cc6cfd9deea560e0f407fed425fa03d7d97a183774fc746c746eac2cdd9664da17ed805b93ee0e213aeb558814b6bacf)
private def box109 : Box := ((77,⟨[37, 61, 71, 1523, 6007, 6121],[],2306231745298479899,62,6122⟩),unpack 129 0xaffefd3f69fb74a1e16e49083242ec245deed9a1035c8ddb395548660b67b6661f868549d24f747a402696a9c4a2a19a74819d8763dd24ffd93d21a3aca655eef7cecd)
private def box110 : Box := ((70,⟨[37, 751, 6121, 31231, 131071, 194911, 524287, 1048447, 1163263],[],22300751691188005331027232102134703910892003,145,1163264⟩),unpack 193 0xd240f92f5543428f9450b4883289e180601d0b3a120e8541b701bfbd97eecf6f355d2432d1f8365386caa74375ba90800138531bb1bc6beb9a4001b86a55ba8db253ea00138636bece060164ff93f58a41b339ddd4196f608320d7f9edb5d21394c71da3446a1b6dfbf41b2189660)
private def box111 : Box := ((71,⟨[37, 71, 751, 6121, 8191, 31231, 131071, 194911, 1048573],[],21267672409633203362889856981442514337,125,1048574⟩),unpack 162 0x4f7734f9246d37fbb4dfd07eb51ec2fc402f1f3987385a7d956cf764514b3b9b9dc1c73937fb349831f75d6c76c94a0003e2d620c7dd75b185811e182d35e2ff12c33aef72a1e2acdececcef5488343777e28bc89d07c3bc2ddaa9af498)
private def box112 : Box := ((72,⟨[37, 71, 751, 6121, 8191, 31231, 131071, 194911, 524287],[],10633846346062089422023487584774309003,124,524288⟩),unpack 170 0x4edcc7697165ff9baf50edfbee482000dc6054d7b5e1d62336b7c1c73a376b3a7f48393f02bbe0d7a01d93f0277dfeaa3fbb34d7002c1fedfaa0b943959867fecc5c72b14bb6f87207ab5e8993bb499561f8371ff502c37a4b02000e16c3feeaa39)
private def box113 : Box := ((72,⟨[37, 71, 751, 6091, 6121, 31231, 131071, 524221],[],40564957927281743160867078933259,106,524222⟩),unpack 158 0x341893b59f72384eedffe9e5da8003e0a002f0374da4ceb233d2c613ac698d59ea03e0acc1851eddc41dd3c1fe739aaca666236fd35d9833ded7faedd0c17dfca3fa83dd4998c126341fead8738c91f61086af7484edf9f5dac)
private def box114 : Box := ((74,⟨[37, 71, 751, 6091, 6121, 8191, 31231, 131071],[],633831094867173879395640852889,100,131072⟩),unpack 185 0x4911ada5e877645baee745d0c60dc310bec7d5ff4fee1e9ac19ae86f614557496766e48a7e164d83f754234c06dd5ecc6cc5d89fbd3fbffc9f0e996bd0b2cf7299dd9da03ef227f8a7ac5ceed214b2f6f09fef53ada8e762271ced63c6deec6d8ec6d04e950)
private def box115 : Box := ((79,⟨[37, 61, 71, 751, 1523, 3061],[],144187031609703287,58,3062⟩),unpack 188 0x5c9323ddd74fde46932647893d1ef2730d6a219378efbc8926ee765fe0484fbce049ba1ef30b21a8260f7df31fe8efe91c7fe0a1ce44412ca9ac8929073abfc88a7686138ea2495198921a67ba21cfa2d39bd7fc481e0944b08e7ab3badaa5bfd867fef)
private def box116 : Box := ((81,⟨[37, 61, 71, 383, 751, 1523],[],18041043157960261,55,1524⟩),unpack 140 0xd1e9e8c48e498a63000ffc6dedf8bf8d29fb8f2fc77df22db30fe88ab73c796c2fc1964240009fe32d917373a4d351fecf6e72bdb06bdd7babd35b349c64d90fffd9ef7baed43efd5c7fe259efc967a002ff8)
private def box117 : Box := ((79,⟨[37, 127, 751, 1951, 3407, 6121, 8191],[],302250629298169543721011,79,8192⟩),unpack 127 0x5647e87ad49c1535eebb0148c7d53f86813ba29eba2c1b6dd723b91a5f946121ac77a75d2d77bd72dacf71a1f26d76faedfbad877ba75c3575eff6f596553a4b758)
private def box118 : Box := ((80,⟨[37, 127, 751, 1951, 3407, 6121],[],36900333206955139021,66,6122⟩),unpack 156 0x173d0879ef5b60096c35fe0a9674eeb95472e17a9e913add4ff9b4589b54593be704875c784add9baa3edff73cf76fc3167d5c3573226c3c47766f0886fd0c9ca7eac574de78ea2539cb1d694d85e4)
private def box119 : Box := ((80,⟨[37, 127, 751, 1951, 3061, 3407, 8191],[],151150004293693346402551,78,8192⟩),unpack 147 0x6c978c48d47cf4ce844229d949d8d5d079bdad271b7bce3ac9f49ed47c2877e4321ef5bd31ff34042af6239c76b17e5b11735ff83617bd35deb764eb1956193ea927652ff6d51f856ee189d24e99)
private def box120 : Box := ((81,⟨[37, 127, 751, 1951, 3061, 3407],[],18453180844059741961,65,3408⟩),unpack 106 0x20383538c9b66e318c7431c56af9ff9abadb9cd3a4f7ffb4e93e5995fa647beea5aa17fea1bdc2e20b0f7caeac7755d9f5e81cba4fb5)
private def box121 : Box := ((76,⟨[37, 71, 127, 6007, 6143, 12241, 499423],[],19342851666558742315908779,85,499424⟩),unpack 123 0x29f40007c14006e064efdace673914240300d024ff8a4b9673393ece466c9ec76449606ab7f2d759f765d8483b3f7d24733a63bf1e1ce000e3f8e38bbc626a90026471f32840069baefb34)
private def box122 : Box := ((77,⟨[37, 71, 127, 1951, 6007, 12241, 24571],[],302239726983007081975831,79,24572⟩),unpack 121 0x4a8413a7f82ec4e7814ae62404db3dfbdc9bbf6c193ace32790f0fbe7dc5a6da8c61bfde936dfa92c18761167d1259ecf0d7b76e490ed70edb555)
private def box123 : Box := ((78,⟨[37, 71, 127, 1951, 6007, 6121, 6143, 8191],[],309493576103693944832120333,89,8192⟩),unpack 127 0x77c855d7389e47b7fc0054e713cdfd4450c9dff5377d308358e7bb9dde3c2b0fe89200960d840072597f67fc7b8f5507e3948a08ebafea1a29eddbef9857adff72ab2c98)
private def box124 : Box := ((74,⟨[71, 127, 1951, 6007, 6121, 28411, 131071, 262111, 524287],[],85070687672712789846293648183453059981,127,524288⟩),unpack 166 0x2e47c800370ea10ec48a001780d152812dc55554b8a55df720be01fb4926076967e92776c0cb3eee1f20e301a4e9b60775d56642631f908c11dd61625f3b94ef8bedc1c28feebb3832800dc5b6baa2b75e8c19a13a69a3e7a251fdda8d)
private def box125 : Box := ((75,⟨[71, 127, 1951, 6007, 6121, 28411, 131071, 262111],[],162259769310917092825673053467763,108,262112⟩),unpack 125 0x5c90498006e1de0f8a000f817663c3033d6ce18f2793b93f7dfc01fd8304e7bc7e27d44637d416561387f4d4b87720c60a211b9bd23560009c05aab0003e34d33d71a330cc869d02295f90c)
private def box126 : Box := ((77,⟨[71, 127, 1951, 6007, 6121, 8191, 28411],[],38686186389615289063910893,86,28412⟩),unpack 169 0x9220e7a64fc7aed6639c02f7cb786c2e3bf21bf73822ef5e4f542d3cc21d1b98fdc73d7d4af1223b5867586e1cf6a00178b3754257ec57a33ae1fcfff56e5a7564e370ff31bfa1deca002f16dbfb0500178b6dfd8623d8fc8c679b1b1dabf5a63b47bc)
private def box127 : Box := ((71,⟨[71, 6007, 9397, 131071, 499423, 524221, 524287, 783487],[1],43556205303623677670317436231240134637763,136,783488⟩),unpack 138 0x64e2636f05cc3619ec5f0580065e14206bf3e7aa3e4595fb2e54412e0c000f80d18b749255ff97c127cb7e75164fe728bb2de6555a15799ce69bfc5cc259bf1a001838c921bf3bf66b1feee63441996bff31db40d16179fa8b71b7bcc92de6d)
private def box128 : Box := ((75,⟨[71, 6121, 8191, 9397, 15607, 131071, 144167],[],2535314900226253037579163474251,102,144168⟩),unpack 182 0x44f6300660ee1a6e49b375637cf46d54dcdd000991da4e79d6c61ac0c4e04917298c7c355dcddd6e30b9eea86b7cf73a7da847b83f6ddceaa29debc3ac6efd3d8721a96a3b98419bbcc1b8c9d8dbe7850213fbf9ccf77f78ffa63c39660ef98)
private def box129 : Box := ((75,⟨[71, 6007, 6121, 9397, 15607, 131071, 262111],[1],10141291253912987862730896429873,104,262112⟩),unpack 117 0x7cf1740c0042f138d4eb1b86bce757f2163a618e0e8ac77baf86cbb194ffdb176d5a1123443468cf3aece53c326f9dffd5fdfc284ba8bdf834655ebffc3bde6f8f3f38417f21b2c23cc)
private def box130 : Box := ((73,⟨[71, 6121, 8191, 131071, 144167, 150343, 249727],[],649040748208554504932111868396209,110,249728⟩),unpack 150 0x6fbe202fabbd0dd248fc7bbf3e17a1bda7ae56c7df08e8d4b04f5c0b61bbde97d5e712861136d9eaf551edebdd5db9218e76aa3e61bfd57b8e5dcffab44b5fe3dbdae5fc6ed985fcf609c6ec2f99)
private def box131 : Box := ((75,⟨[71, 1951, 6121, 8191, 18793, 131071, 144167],[],633835609661692108036729224767,100,144168⟩),unpack 106 0x33e8ae773baeb8ad731cecce31565a91ac6a6e0912ae18f41acf6c6ebee49e4d5343faf0f019ced5df97b0b2c20961d67b9efe8943deb7e36f)
private def box132 : Box := ((77,⟨[71, 6007, 6121, 8191, 9397, 15607],[1],2417899922737390221029103,82,15608⟩),unpack 133 0xa8ea7a32c3abce860cd97c86ec893e4b02ec8a549605814a7f1df7882d90dd904ba83b54cb5ecae11b6ef69701ffd496576b2dabbadb7f508cd3e59d96473a8973dd275b293e4f)
private def box133 : Box := ((77,⟨[71, 1951, 6007, 6121, 8191, 18793],[1],604481546451072483607251,80,18794⟩),unpack 114 0x45be590fe00be800009c5ff4f6890d1da3c17e3e6e6e3631f41d6e78650860cb02fb0c7b09996bed0cfcf73a88d233ffee93d5eca2fffeb40a7dd6cabf84b96acaf327f171e64bd44b9f3e4)
private def box134 : Box := ((72,⟨[71, 127, 1951, 6007, 56827, 97927, 131071, 524287, 1048447],[],10889036595396069392434547423787219801283,134,1048448⟩),unpack 119 0x19c934e00271725148aa72a4f2f81295748efec6cf67b0c29542349ac6a3f0bdd7c490c61c36e91b3af6f7b86620a9dbf21bb9920f46f4e093d1764474e7fe6278aa99)
private def box135 : Box := ((75,⟨[71, 127, 1951, 6007, 8191, 12241, 56827, 131071],[],20282676343401013900802353777291,105,131072⟩),unpack 139 0x103f379d758825aacf7ace3c3693cf0551d334aac891efa869ab4c61e3b287653138fbea3fc2ad3ad518be9bd2ce1def8a1c6adb614b4917a8003e09bbb5961893ec303b0e7aeab21ae787fcaad19)
private def box136 : Box := ((76,⟨[1951, 6007, 8191, 12241, 14207, 36067],[],154744153227997613654163211,88,36068⟩),unpack 181 0x418d0a63b60f614dd36e8ef537786711dd7a8d694de8f7bffbb07c98b18553ad4ebe7713e87cd6c03ae77cac64babd3a789d3a5264daf266e75b0cf53339ec6a9e791ad5ce44a69b9f7c91f756f6098ed83924224610cde9b1057755d24e95)
private def box137 : Box := ((72,⟨[37, 127, 6007, 24481, 1048447, 1163263, 63926143],[1],41538375398807983129858179133487289,116,63926144⟩),unpack 101 0x89e150994ead05920987bf4dd139979e4000cbc3caf86f017a3b37501280048e34ea4463869d48bc2648003078000145c7f75b2ed89536ed02d93e7cf3eecd80cfd927cf)
private def box138 : Box := ((73,⟨[37, 127, 6007, 24481, 499423, 1048447, 1163263],[1],324518562879648148937488085232729,109,1163264⟩),unpack 114 0xb38b40013f0cfc961a6224a0021f8dcaa805c9682e05af19fbc0051f13e7cf14001c4f9fb96723bca090fa5312a59b6ffcbde4df67f297d967c684fabaf4346a0000070bf40050f179f969cb4344bbe34460724b799cfc)
private def box139 : Box := ((71,⟨[37, 71, 127, 15607, 1048447, 1048573, 49209343, 200548351],[1],43556143141824581492751373386620578038579,136,200548352⟩),unpack 111 0x25f0000a38777000009c02c22fc9f3e45f9f00013f040de650abf27cf00009c493e7dbefa8b922188b00007c596bf24b9e9cc5f94df9f2c003270bebf6445fcc939cdbe2b45c37abb16595a3d6b57c6b466000407127cf)
private def box140 : Box := ((73,⟨[37, 71, 127, 6007, 15607, 24481, 1048447, 1048573],[1],649037126364249175486207629151701,110,1048574⟩),unpack 195 0x8ce013cc64e42089b0dc779b1844179ad7f88658a012d3cc8b2002c3818312d48b923f97f7b723e6a1fbd25e4e608242e6446d07722613ce2a0b940051710dfa4a65eb8cedc7d884fe84a4f6353090a088b79b6a2eefe1bf3ecf9bad0e3b776cbd80544bf900001c4b00001c6a2279cb2000a0e1170bdac967cf)
private def box141 : Box := ((74,⟨[37, 71, 127, 6007, 15607, 24481, 524287, 1048447],[1],324518872668028937869025179234119,109,1048448⟩),unpack 134 0x4fc741017a0207780029e16fad56eaaeceb1c280068e2c68e2c2c6072c9c5a733f0400101c1be6fd0018fc00084e1e4df00183c29bcfc338ba97c7fd5016d0001838b7cb09bf91503ac971399f65a97e5d1338f99910d49e22fe5e40000717f3e6fe197800a2e1262c)
private def box142 : Box := ((75,⟨[37, 71, 127, 6007, 8191, 24481, 499423],[1],154742789924460686059563729,88,499424⟩),unpack 132 0xea5226f9c09eead737530c2f60ea60e322612e46849e947432e764c77d30cb9965cf1577e8ebc8ec4e85fcf7405d0392d7e580080e01e8bbbaa9d2c06ffce55d8d404ca6449a6e47979ac1df4)
private def box143 : Box := ((75,⟨[37, 71, 127, 6007, 8191, 15607, 24481, 524287],[1],2535306110870482752189843876807,102,524288⟩),unpack 90 0x13f033af2b28043ed7fb2b6183a0163f7ad0018dc5e001278000cbc5687d43c065a15b139b84d76cedadf481bc92e480028b837e5c086fd606f2ce7ef79b825bcd)
private def box144 : Box := ((74,⟨[37, 6007, 15607, 36067, 97927, 262111],[1],2475887354542785409552801077,92,262112⟩),unpack 121 0x752000038f923754ae3e705a4c46f53509eafa7d2f059038b7de02c17249719f92da2496bd7e8c80047e0a280003e3e60493da90585924de3c9e196fa117c003070bf39f6427cb97a891ce693beec75ca800a0e24)
private def box145 : Box := ((70,⟨[37, 6007, 36067, 131071, 262111, 499423, 1048573, 1566847],[1],174224575241734075454949960754106322475839,138,1566848⟩),unpack 189 0xc9c0004be320ea59617d7de5f6fb2e00028e39f1f3e47dd36d97cbecb973a9542dfa165cd44dbf63b46d0bedf2f51268a2e28ac6158600abaf72b35c741937e0006be34171bc0023f12eed547cd976d922df1b64927aa2cf905db65c93f8bb27a2ec5fb014d1432b4bee3d7bc81d6b3e8ab434503b6c68b3c2db7cbb3c6c)
private def box146 : Box := ((70,⟨[12241, 36067, 131071, 262111, 499423, 1048573, 1778071],[1],10889036778183812777105703925559631857373,134,1778072⟩),unpack 166 0xbeb7c00051f0f20b5f74ab967c82d512f92491a222d7d496ccf9e9d253e41700032708bd17dc63df27c8a2fcf9f9d2565d9725a2e76aa419679f966ff3f4160bf9f90be82c194e15f71e472b434052f77fb2f77fd7bcfcb9764bbc5c6afbc731a350f1b2de6df9ff02fabe5afcbb3c24)
private def box147 : Box := ((71,⟨[37, 6007, 36067, 131071, 262111, 499423, 524287, 1566847],[1],87112370697856070314655584374085677861141,137,1566848⟩),unpack 78 0xd00000f89afd89d9dcabc7b7aaed3417d7c17d4822f6fa31a272a8c16afe8cfb1afcde2e84b6c93cc6d65bcc799f2e4b9718)
private def box148 : Box := ((71,⟨[37, 6007, 12241, 36067, 131071, 262111, 499423, 524287, 786431],[],178406022197082550239813347615648700645340471,148,786432⟩),unpack 76 0x201d1fdee8d719dd46ee61733193a486772e18d1d63dd701aace7997cf76bb153c3708d49eed98)
private def box149 : Box := ((72,⟨[37, 6007, 12241, 36067, 131071, 262111, 499423, 524287],[1],680565830430447999531351183825340178523,130,524288⟩),unpack 147 0x3a9e8f98f3caf5d81614f57f62118d05f6845b455f91ebc68f95f7ad00f2e36d60725afaf800c2e2366f173e400141c02c7314ce0c7ce5d93a65ddbfd9c2f7b8ae939f7e0259d85a64f3989f70624b535cb8471cb94d07f639908ab78007fe25c)
private def box150 : Box := ((73,⟨[37, 6007, 15607, 36067, 131071, 262111, 391711],[1],1298078067389427716346258298076931,111,391712⟩),unpack 154 0x33706ff164333feb410b5b5737607c4b3e78b38e7d79f5fb2c0ef4582d17c5affcc67384dbbc779f911dba6d793c78b8c0580083e11773a96361896d4b4479b6f68f99902f361ab8b428d5d5ab2ebf8d146c973e5800a0e363b299c41e6ce7ff8d69b4)
private def box151 : Box := ((73,⟨[37, 6007, 12241, 15607, 36067, 131071, 524221],[1],81129931565670963691240633309671,107,524222⟩),unpack 87 0x3e550bfdce71d1bae70daaf8eaf2c34503e2f9cd9ed0a7c80064e17e445db62fc9e319db0ce733c3bf2dd762cb9a1e37474a22d85996f342f)
private def box152 : Box := ((68,⟨[37, 6007, 36067, 131071, 499423, 524287, 2096893, 6267367],[1],2787593168955789989367902032781590223973063,142,6267368⟩),unpack 103 0x97c22e378ee187fcb40045f11d8a8b7c792ecd0e3b2fd3bfa6d09b8dd5d72fc32b982b1e21a903bd6fd9b4a127cf9f19f9f3e7cf9e280038ba80049e35bf3b36c927c93e4f)
private def box153 : Box := ((69,⟨[37, 6007, 36067, 131071, 499423, 524287, 783421, 2096893],[1],348449201716847593137691023746301468360669,139,2096894⟩),unpack 109 0x1978e805fc80060e1e5f94e5e6cbbbdda9c25cb97a808ee60b8ca93d206efd3381698e3df8281aa08a03c3fa8b547cb84b972edf59607600083e277a7ceab42fcbdaf9e12ec6800185c073f27cb8c4f)
private def box154 : Box := ((69,⟨[36067, 131071, 499423, 524287, 783421, 1048447, 1778071],[1],1393796687682244008203051666281319982012819,141,1778072⟩),unpack 82 0x3e7a9f937ed45fcd7ba035579a6fcf945ea3e6597401a199698a013a90f95fa167a2da2d78bf202d4a07f26fdacbccc1cfcb2e2ce9c7a0)
private def box155 : Box := ((70,⟨[37, 6007, 36067, 131071, 499423, 524287, 783421, 1048447],[1],174224683945448675007467114809262339851551,138,1048448⟩),unpack 182 0xcbc740e491fbace324cc1274b21a3fb2b9f6fac6842b2800bc4834661ccef53a5951de900d3576ab21938ee4437af749e8cb3d72d74d0ebb3414f524357c164b1747712ba436e0f0755f00185c22f8b777260c178f36f79972c17c6f795f5fb2ec972ec972e5c5b0bd)
private def box156 : Box := ((71,⟨[37, 6007, 8191, 36067, 131071, 499423, 524287, 783421],[1],1361131641558581499099299380324105868703,131,783422⟩),unpack 192 0x16fec922c741077f04768ebb2058efb8031b738ef1ba748002d99e845afadf8bed0eb670dceb18ecbbb09dd05f9685fb9ed70972818342a25fa892ec971695674fbad5bdef8f79519b9824e90ff7718dcb1a5d5f7355574994eebf9cabed1b2351fdb01bbfb95fffbe7ab12c00407017bcd)
private def box157 : Box := ((71,⟨[37, 6007, 36067, 131071, 391711, 499423, 524287, 1048447],[1],87112453167525054773678457699054480803541,137,1048448⟩),unpack 135 0x50367e69822320801aeb1bfe8dd5917d9c6cf7bf79abefededfaf115bb6a9f2878d68fd7f3690dd6346f3dff08a717bf33dec4454ebb22f7ed0f1a969b3eefdacb9ef75ecd9312dfcfbcd)
private def box158 : Box := ((73,⟨[8191, 15607, 36067, 131071, 391711, 444517],[1],81130006224013363645468922578293,107,444518⟩),unpack 114 0x7ca2da35714e9ecbf95f5fe7f0e56a41e63c8577d7e7e6b71a9dd905bafdeb46dc01e57d1778b760255fad5eb0ee7592b38b79c0f2ea77fd0a1896bff2001938f9b7d63eab78bbe4624b9f2d9)
private def box159 : Box := ((74,⟨[37, 6007, 8191, 15607, 36067, 131071, 391711],[1],40565094368366083165499356072611,106,391712⟩),unpack 181 0x83e3a281aa2b1fc7fe9ffaaf1cee39a1d672caf7c0437bd21bbaeeb8faebee2d16fd065dfa2cc532ea7d3dd5bc378aa76181a1d5d440ddd7d77a204588a1de1911cfd3c57d14e985ffe31dcf145f9e38edd76a87cf086cfabcafec39ff5249312e5f3ef2b6e3aae62f)
private def box160 : Box := ((74,⟨[37, 6007, 12241, 15607, 36067, 131071, 196583],[],10141247894160602147640758012311,104,196584⟩),unpack 148 0x2e7465176a713e8b45870bdeee63aee93dd899bf2dd79c19422f3170a9f2cfbf1b4fd83b322210bd47a6e5e2b3b3bdbfa901234962ca3411ea5619d474b2cf30ff0c3fc72e49c6fbb43a8fdd49270)
private def box161 : Box := ((74,⟨[37, 6007, 12241, 15607, 36067, 131071, 262111],[1],40565043164256262080448462838061,106,262112⟩),unpack 121 0xb7fa3e65cb5acb67e70d979684efa60960cfb3e88bb274aa36741ecc78dcf724e0bf3cf1f651a9d1804b972e5bcbccf5379b255d4f5e40050f0f3b5dca0e59d22945eeadaedc75dacbd45)
private def box162 : Box := ((74,⟨[37, 8191, 12241, 15607, 36067, 131071, 144167],[],10141229138151170480933619533407,104,144168⟩),unpack 76 0x5cadcc89ec2bbd9dfddd69f7227195e0d6256bd56939dbb7f73bc54c3bf1a87dffcf6774b459ddef)
private def box163 : Box := ((75,⟨[37, 6007, 8191, 15607, 36067, 97927],[1],77371775015394070793087637,87,97928⟩),unpack 148 0x2077bf2f4347cbc83c96ef5a3f8bf2da2d77d3e56fd73db83cddef650ec761bc059ecebddcf6326eebb39c37a6bc003c216fbb9dc016a8209be2bb449eede1dfa2fe708bf1cdeb91f4dc77ca49474972e7afcbe7c9ce6d)
private def box164 : Box := ((75,⟨[37, 6007, 8191, 12241, 15607, 36067, 131071],[1],1267662435221806954690773600141,101,131072⟩),unpack 129 0x14f1d0200178c0f908f9869ea7054734fcddef0b98aad729dfb489d77fe3a71fe6dac62846ef4b8d702fcac52001ff86072d7e63df7554f955f68f96851e72ad57e479be5cb8f28bfd2c906184b972e3cc)
private def box165 : Box := ((73,⟨[71, 6007, 12241, 15607, 75181, 524287, 1048447],[1],2596153432806065001818736748136721,112,1048448⟩),unpack 165 0x33e0001787bde516a8de9b34948f83fb9203fed9ef726892cf1574f67073bc4220bed1bd768c62a157f6a9ccf92669ae770d9ec5f0096f214ee81368147f65800c1e007d3281efcfccb5fb1c5295a9e7dd6940060f0ee46cf46e7c0bf2da9abfc5df937d7eb1025d)
private def box166 : Box := ((74,⟨[71, 6007, 8191, 12241, 75181, 499423],[1],1237943488344783549117186711,91,499424⟩),unpack 121 0x52f0a8705f00051c5530dff3df99fcfc9f3e5cb9f2e7cb5406e45f665c795f927cb972c00001f037cd46a17e3c9bf099677ebb2bdabee3b4a200083e07dec7bf2d480353c5d713c4a6ad4adc7162efbe5d5f79d473f65b3b3c)
private def box167 : Box := ((72,⟨[71, 6007, 15607, 37591, 131071, 262111, 391711, 524287],[1],1361132441392461023685413050353084240723,131,524288⟩),unpack 74 0x5bf9651162bfa0bb301e504abf8d1f070013d72f5ff9fde17c5d5f79b2f92e6d532be35a1e52ca301b2d261f20)
private def box168 : Box := ((72,⟨[71, 6007, 12241, 37591, 131071, 262111, 499423, 524287],[1],1361133190819397625048572953889618156757,131,524288⟩),unpack 161 0x15041235ef75eac3b1b6e30c0d4a73ad3a4ef33acea8e77cf72af5d43fbe3cffe985bd13ff33fc47cfbf6d701dd46ed76cf82bfc2f68f9000c9c5e72f846b461f581f79f972e76d0311f773b581f3ce3450db92d9f727ef67312e6429312e5c)
private def box169 : Box := ((73,⟨[71, 6007, 15607, 37591, 131071, 262111, 391711],[1],2596159052947071019661775039917229,112,391712⟩),unpack 131 0xb7c81a720028785baebbf2fc16db60144df361dea7858d799cc56ca54a3a15c6aa17fe62a30f6fb0d3bb91c50d42515d31c5d799f3e58000a2e281eb66c2e7d5a055727cd9df8725af80060e2f57be70e84bfaf2f0b)
private def box170 : Box := ((69,⟨[6007, 37591, 131071, 499423, 524287, 783421, 1048447, 1163263],[1],5708995952886221411026793909766154085520748377,153,1163264⟩),unpack 163 0x5aa261b7f682c160019b8bf5a08bb24f05ff9ea57ecaa85adb6491a2c92e5c796805d000cbc201acf802e493e7cf9c5cf9f245fceec0b7f9f5799f2a8f9b6e9be91f867dbf3d7ed7e437ef6155972de5e416bed4db117684965cf6072731faed3a23fdeced65cb9699)
private def box171 : Box := ((70,⟨[71, 6007, 37591, 131071, 499423, 524287, 783421, 1048447],[1],348449759559894641351871732869864286985809,139,1048448⟩),unpack 148 0x33e0b5442d9f70fdd082da3a3581e77db1573a40d1b1f46cf9d8fac8be30dd7514d465013467f2d9bd8cebb7300977ee5b95a17d7ff42134c000b877d23b5d2092e4b9737b9e1ad03d4eca595da1e9c47d5f88743cc)
private def box172 : Box := ((73,⟨[71, 6007, 8191, 37591, 131071, 391711, 499423],[1],2596163759428390731427530029577861,112,499424⟩),unpack 158 0x4580084e09223d5311ea947f826436372af9eb3e864d7453aaeac13174bffd8d1ef75f746b1944bfc8443f1e2c88b3d0bfb73df827deeb0d7bebf38a1a96486e0e157c7f5acb97a8b467bf0435a17c46afaf884b9765492da3cd)
private def box173 : Box := ((74,⟨[71, 8191, 12241, 15607, 37591, 131071, 144167],[],20282481074478568878163743396113,105,144168⟩),unpack 100 0x2e7beff838104eda7529c1914d5b1cf6bf2c3afa6559edcdcbe6475686b2a3b9f3d596ad8634defba118eaedc3d7acec2c3389dd20)
private def box174 : Box := ((74,⟨[71, 6007, 12241, 15607, 37591, 131071, 262111],[1],81130177521502067472396200932899,107,262112⟩),unpack 89 0x5f402d9ff95f5310cef9f6bd81cf1df867c3232d10333834412183991a19f22ac21958ef11c985f9d1b2da39f65e6f4b2d63424cd)
private def box175 : Box := ((74,⟨[6007, 8191, 12241, 15607, 37591, 131071, 218111],[],2596163682574016028698635553512393,112,218112⟩),unpack 79 0x1f230ebee518f74f53b04563fdfd6174ca1ed446e55d6d814c8c399aca36f7eb961dca31c84f8fabf5b5)
private def box176 : Box := ((75,⟨[71, 6007, 8191, 12241, 15607, 37591, 131071],[1],2535327720235409558036088839619,102,131072⟩),unpack 162 0x23f1d047e2307f0eedeb37dd6cde346069c63be42cf86fc3bdca37622375c637db5ef675ef7bd39c6c6ffdeb46346f700cc1c75180005c5785bdfb2d88cd47314b40007fe3e769cffbb55b24f57f6c5158f78c100070a65f9408d972d2d9df67092d7ec)
private def box177 : Box := ((75,⟨[71, 6007, 8191, 15607, 37591, 97927],[1],154743723967826525991034683,88,97928⟩),unpack 130 0x27e17c0060f00cfc37da1a98e06ff3fcfc2f49dd34e09084dddf260782a08180060e17d21dacafa4a4b001c1c5b7cbd1512f8b86fd79bc7d43519d55bf54def7bc0001f01cf80060e0604bc9593e4004271fec28e1b08bf9c0d03258592ef3f27cfe2e4)
private def box178 : Box := ((75,⟨[71, 6007, 8191, 12241, 15607, 75181],[1],38685811471632337419525999,86,75182⟩),unpack 125 0xa7e13a88b755e57d7eb100000700011f837e583c00009c02ed5f4ef139b139972f512ec75defcc97f2166a3512cdf4f3a00032f1069c2d7054a1d4810f9d7d98aebfe2158bdee31b378e5a23af39f79000c1c6ce08775df1d84b0bc)
private def box179 : Box := ((73,⟨[37, 71, 6007, 8191, 48767, 97927, 131071, 499423],[],10384638812345581775943637402614371,114,499424⟩),unpack 145 0xa38324922bd2564806ac33df56fea0e4746552d24a373a9942b3d7d870b2f0760e3c147d9d9edfec28d2ec0318547baf7f1b86bddfc6b8e1bbdef73a810abd978c9548db7aa77f68ddd5449ddf5c2e1765)
private def box180 : Box := ((75,⟨[37, 71, 6007, 8191, 12241, 15607, 48767, 131071],[],40565490822365708661821534803037,106,131072⟩),unpack 108 0x9903f01daaecc91a47caeed88ff6fffb1b517d93b637316d75deb0eec3b39ce76bffbd9edfff1dd420e931924870ddee98f1eb6984ce7592d9c7d)
private def box181 : Box := ((76,⟨[37, 6007, 8191, 12241, 15607, 36067],[1],9671570638980452996397171,84,36068⟩),unpack 164 0x13f1d03999243e1fbaf722718f38f1c6ff3bb274fad7826b68cbfeafcfb4f61ae3b53ee3cbe6491a5dddc356f7a79f8693aebccf7acf13a4a5f59049001a4ca28bbad10df85e671a93a4a73fc5f3ed4cb5f795f97284b9779f96d165d)
private def box182 : Box := ((76,⟨[37, 71, 127, 6007, 8191, 15607, 24481],[1],4835721867737484912251961,83,24482⟩),unpack 118 0x68e00025f17a709e5aa4a80069e00853614aff8e449d94a3cbccb9f180ce280012385f960020389e31291a34d27d9eaa49989ce7d2fcdbb4b3e4f45cabe0b00001c479b27e0e81ce9d7bd6c6cdbfec)
private def box183 : Box := ((76,⟨[71, 6007, 8191, 12241, 15607, 37591],[1],19343163020312727895843389,85,37592⟩),unpack 99 0x51c740e629ae32081a3a6a2bd6fe4f735eeb419efea10fde3d26b3d5fd4e961d88f7c30fe3ee786acf90259e4484556c84b797996bf65c)
private def box184 : Box := ((71,⟨[37, 71, 127, 6007, 16381, 1048573, 200548351, 2045763583],[1],10889035747872091332590820153083138701977,134,2045763584⟩),unpack 84 0x27f00039f8f9967cdc92e478f300035f00020f8b648d48d0ef228f0003270bf669222e7cf9eca72000038d7ee4aa2820002138d181a800283809db40f9f091399727cf)
private def box185 : Box := ((71,⟨[37, 127, 6007, 16381, 1048573, 283689871, 802193407],[1],85070591840105150093430250559054475183,127,802193408⟩),unpack 119 0x44f0ae84eaf1efefc8432cee40010bc7521539037c0050700011f8926a22ffcc925d400060e06d9e0019f800059c4924bbd4aa3724812e7cb66a25f9d44925ea2000a1e2c91d9648f2300023f1b93b18b6b473992dee8d1a4b00141c4)
private def box186 : Box := ((72,⟨[37, 71, 127, 6007, 16381, 249727, 1048573, 200548351],[1],1329227997216164030335028084410373913,121,200548352⟩),unpack 150 0xa1c42c8009b7940033f0cfb86a23127c84b1391832edd5eea21ce41791d7a4d79397a00024700013381f43e648cf822da9000c1c4d44d44924b901e6400101c4f6547947bdebe0002038a0013b8c1b915cf73cc3ccb3eab429c5cb9539163facfcd4594df9e9ccf8b4927cf)
private def box187 : Box := ((72,⟨[37, 127, 6007, 16381, 24481, 1048573, 283689871],[1],2596148435856708779254858627797489,112,283689872⟩),unpack 145 0x5fc00006be20bbb1d4c971e9bf25c000d3c45f89ea0971398f3284725b24791844d001080128148279516d000003888b00101c49f31a233090ac3451d9d1baf75f4d47f56f4d95c7783ffc1b2fecc54723e119b2192bccba077c92d81c)
private def box188 : Box := ((72,⟨[71, 127, 6007, 16381, 24481, 249727, 310377607],[1],1298074218321793061519672348580321,111,310377608⟩),unpack 42 0x133813fa65780064e2fbf51181cbba80047e0000070f75193fe7f2bc80083e2d86fd964)
private def box189 : Box := ((72,⟨[37, 71, 127, 6007, 16381, 24481, 1048573, 383580671],[],83076750023676023022654949642420973,117,383580672⟩),unpack 37 0x1724eed8e725c834d76fd08de8a6c4d8ce42ad)
private def box190 : Box := ((71,⟨[37, 127, 6007, 24481, 249727, 1163263, 16777183, 33548287],[1],87112286861829531031982334091604531700903,137,33548288⟩),unpack 138 0x16f08b04001c3532c210d41bd9274a6cdd0da714ca847a2d161d00095c22015d6fdb754d56fe41aeca4684c1bf6493c0035704859863ec767b643f9b775d1c77de20b5eb7e059f3e4f9f5163063340023f0c85b24f927cf)
private def box191 : Box := ((71,⟨[37, 127, 16381, 24481, 249727, 1163263, 16777183, 49209343],[1],348449150752858935643213411408841502510861,139,49209344⟩),unpack 97 0x2af8b59bc0052f12e0c59d6e4586579607517cfafb20b00009c5b6db44fbc8aa3e3c32feddda0b00145c75299aa8bbb6aff16f323ccf972e7c0972e6d36d972e00080e116abc9bfcfd)
private def box192 : Box := ((72,⟨[37, 127, 6007, 16381, 249727, 524287, 1163263, 12534271],[1],680564747662752087702558020621050628811,130,12534272⟩),unpack 138 0xcde12938ada0012781c16db649e0021385bf2ff61993e7804f00147c00066e19d780007e161a40b3b63ec5b7e69b17c0002706f80083e000507122fd925d000001c4b972f9f972c922a280065e12902cf00149c41ee32f9278d19d480087e01c1ddd316437d7ed927cf5be0030b8924f9f3d39)
private def box193 : Box := ((72,⟨[37, 127, 6007, 16381, 24481, 249727, 1163263, 16777183],[1],42535297587135508523427816590294873589,126,16777184⟩),unpack 125 0x1bf8bda2ce8242c8e7390688b23926754c19e164cea83720988276000032f0cf8f80b79938ecffa24ecd5fb19fbf32c0060f16d8bf2788d05800e4e2b833f6c92400101c22e4e7e7afafceaaf2157de46de7f674c5)
private def box194 : Box := ((73,⟨[37, 71, 127, 6007, 16381, 24481, 249727, 1048573],[1],162259277813004364352174715884103,108,1048574⟩),unpack 172 0x4af17a36517e54031e3152a576f43b531dfb478643f3b2391f1f9b0bf562e5774263b67b423348f76c5b58a663ef08920e0d8ffc3217a001ff8cfa67d373259ad3ccf5d5c3366773d244658ac68d656ca19ce000193867c37e316c3d17ebc800c0e27cf89c8a000e2780065e0df9f3e7cf37c500070280038)
private def box195 : Box := ((75,⟨[37, 71, 127, 6007, 16381, 24481, 249727],[1],154742948572015839004222611,88,249728⟩),unpack 167 0x1238a9cc000cdc74133065523a66e58d6ebd376aa1a6787b5586b93f56f000d5c574f85762ee4c98b78f095452b951ccc55d858a51779be002938d65b52f860001838960020384c3162c8fefe07bde57de65afa2ca2bcb01330cfefd99ed02124d96ad14760a342dc7d5b37ba59e5e9c1384)
private def box196 : Box := ((72,⟨[37, 1951, 6007, 16381, 36067, 97927, 524287, 4194271],[1],42535296120439882998203831195767354887,126,4194272⟩),unpack 153 0x1b380dbff5edc9b7b8e418b455dd9d660002770a8bd7ec42cc9eaf521f32e5b0024c6e705af17d8f9fca0009f84f2aa2cb64f9f3e7c9f3d9f9f3e7cf9e280038de900044f03eef36fdceb24eb098dec01ef1220edffc0066559fb673993e4817d09727cf)
private def box197 : Box := ((74,⟨[37, 1951, 6007, 16381, 36067, 97927, 131071],[1],2535306655856223275016165584601,102,131072⟩),unpack 169 0xea59fe86a516a845c8ecb3ff2d482eafc93e7da9ef37c0040710004270002038607c5d76fcf3997d924bd45e7e716d00be73f3c5c8bf25680972ecb977d0685fb999ce40041f0f7b45d64795f96f20000389600383800141c3debed17f3f2e5cb797567cf4f4daff1b1600b6d1386af77ee72f754822bbeff7e850afc37c759f621f8ee4)
private def box198 : Box := ((74,⟨[37, 6007, 12241, 16381, 36067, 131071, 249727],[1],40565158291865060507609964367791,106,249728⟩),unpack 186 0x582f7364ef63478c4ecc9fb5cd0ec51d91156ad34b75caef568be8bf99ceddb79afcd6aa0f900145c0d7937d7c0041f0e86343216cbabfcffcb43cd9cfc9f2eafce6e45b56151d6cb5d44b975fffebc86a2a2f5f9fe7326ede16377e19616185f0496c4591afbf1c9b9199678be4e33512e3cc)
private def box199 : Box := ((72,⟨[71, 1951, 6007, 16381, 75181, 524287, 783421],[1],324519228339842246151680738350239,109,783422⟩),unpack 170 0x5ed86e35459fc8280bfcf9dca8b7996b38716b7f6aa0a07064b000c1c6432f80b02faffcfca8be167d9735117d7dd24c04ae6954a63df4c2a2490cf7a65cf2cb5f9e1ad21a643e99efeda00afe73724b96becfb3e339cbc4ecaff3f5e58cf1d82af163075abf25cf)
private def box200 : Box := ((74,⟨[71, 1951, 6007, 16381, 75181, 391711],[1],309486638590456479973510827,89,391712⟩),unpack 152 0x151355d4a73cf7e0dc74a6fdf4e0a0019782269d84b0e1bab22b7b3b74cffb86dbeecae3ddef348c51261569eedabd48dc66aa7d70740fff5795ab7c336d0e3bc70124caf18bd83399c86a4518753adbf8125c)
private def box201 : Box := ((74,⟨[71, 6007, 12241, 16381, 75181, 249727],[1],1237944757526423218925789349,91,249728⟩),unpack 104 0x1d4fcc00001c3cdc77aede0029b8dfd6b3832ea31d708a00000bc02fe192d6965beb2e5bcc8d2869e8aa29eec356f2fcffc59985c6bf242cbf365d96f73d59e04)
private def box202 : Box := ((74,⟨[71, 1951, 6007, 12241, 16381, 75181, 131071],[1],1267650836389810034105166789627,101,131072⟩),unpack 97 0x39c9123dbf6674c2dfc9f7f1d8b7c17f235e65cb8bfcfea24b000c1c3c65e6e1bd05b448001938a8b37ef685fb2ebcbcd8b730a8a2c68965fcc93fe64f5f9f17f6c0f3a8960c739000c1c4)
private def box203 : Box := ((71,⟨[1951, 6007, 16381, 37591, 97927, 524287, 1163263, 4194271],[1],1393796951770862486581132468468822420822449,141,4194272⟩),unpack 140 0x17c81b3f7560727c6eecb1a47fe1fc6e9f70669dad95516a80dad498798bf79ff9664b9ff351640d501539b1e84689f3c50007164b8cfa2c11699f9bd95f5faccaf9505800085e3f80009f805da6fc7a020cfd05d0b24af33d9b1f213ef365cbb25f3e6fc)
private def box204 : Box := ((72,⟨[71, 1951, 6007, 16381, 37591, 97927, 131071, 1048573],[1],5316914188488783706738766485493666907,123,1048574⟩),unpack 88 0x5a2f5f76c6e85b3e3f84c028a14873f235726dc25d8fad2bddfdf983db675e8687d179ac9fde7b3a98b8723224771f04427c)
private def box205 : Box := ((72,⟨[1951, 6007, 16381, 37591, 97927, 131071, 524287, 1163263],[1],43556165127517682328746905904429404661649,136,1163264⟩),unpack 73 0xf9bf2f3f2b7d7e4545625abef29cc542d2b4479251dc62000a5e2eca82f219f2a9bf59f0a07684bc5b32e6965979972ece8)
private def box206 : Box := ((74,⟨[71, 1951, 12241, 16381, 37591, 131071, 144167],[],5070635618878260789239136317819,103,144168⟩),unpack 170 0x37864fe2860086d53dff57e093acfae43209619db85be4367b22ec2e676370d4387d4876c8795ed194840852bc34a05d44847d992969d6aab9efd93bfab2cf868cdf6a349de9b70fb1935850bd861321f7f46b2c5fb3d5b3ec30)
private def box207 : Box := ((75,⟨[71, 1951, 6007, 16381, 37591, 97927],[1],38686048105645720334550729,86,97928⟩),unpack 182 0x2a3a9d9e374e8290394ba6375f650034a8004e09a0363507b31d1be3a3b6ee0dfe1949fd43a373a4d7a3577ff7674bb10724917c63f571df87f1db5933d8dd37e03e7b7595f9e2487dc2e3eb16020ff85338356fefdd8c47d07da5b3dc476f5d13ba586af87cc92e7cf)
private def box208 : Box := ((75,⟨[71, 1951, 6007, 12241, 16381, 75181],[1],9671482146239900772140037,84,75182⟩),unpack 108 0xa38e8b9dcd73dffbe36d7a67234cc0783d1899aeb9a71f149deafcab77da7b275a1c8eabd724ad57324f36a61ae9cd83e74e0398a5d24b3dff327cf)
private def box209 : Box := ((76,⟨[37, 1951, 6007, 12241, 16381, 36067],[1],2417899979417199270362673,82,36068⟩),unpack 136 0x5be001978e874e926375df445d73579f980000389f363ccf9d4e99cc6ad3bd3c4a3d3f01da9e1d7dac63b5522e7ad2d529de3ff8921b190163b37986ae385d08c9e55253c318f93039e2f5f2e5cf9f6c)
private def box210 : Box := ((76,⟨[71, 1951, 6007, 12241, 16381, 37591],[1],4835805394438809139616607,83,37592⟩),unpack 96 0x1d4f40e551148cc15c223f21ffe068e2d0f9e9202dddfb6ccd0e583235f8e00f9d93cc80af1c768ddb685f179f67d8bf7ed17efdaf36479964f)
private def box211 : Box := ((77,⟨[37, 71, 127, 1951, 6007, 8191, 24481],[1],604503963859539505593873,80,24482⟩),unpack 194 0x1c5a72f2be8bcbf5b9cd0e0e75838560e03f6dd47fe031a1db06cda613e628375eee50dd9fefceeece9a14ff07edbbfebd207e21cb05eec67f1bc7a98d1938734e9b7fbb3da48c706d7fddb3b3b2874d97f476093eed9d63f5799dfd592ae8dae738ed1dd768d4a1638a047eebb13ecf)
private def box212 : Box := ((77,⟨[37, 71, 127, 6007, 8191, 12241, 15607],[1],2417959698663230783500521,82,15608⟩),unpack 160 0xa78e81cc52868620017810837d37293feb5cbdf0d274d1b3bfd44a10a367bb37d828cef4beb860bf0000ffc24b2ceb2bb1f95c8eea7ea76259f280027f87578ed8fa1bad2df5a0c287668eae7d9f688b80020f89825b3e4f869bef364f45c37e7cf)
private def box213 : Box := ((77,⟨[37, 71, 127, 1951, 6007, 12241, 16381],[1],604491754634565830838723,80,16382⟩),unpack 157 0x91c00049e17f75d4cceb8f5eba961c973d256bdd732b3f63fa5de6647e8d1ac009bb9169b2d3a2b5a63dd3c11a01637f0fd33a8972e7cfa0bb249e398a673dd7bb16dd577b2f3c3b99fd4ded640d1b95dbd75bd6c96beff99ff30df4e67cf00183c4)
private def box214 : Box := ((78,⟨[37, 71, 127, 1951, 6007, 8191, 12241],[1],302264328320110415749953,79,12242⟩),unpack 143 0xa823a0954cc81cd3e4ceadb996bb0d917fdcea04ef23247d9be95e8e532632fc373431f2ac313b29380bcea5b73b3511d3150554c946f0eb299429efd396291dfcef104b2c868007fe121ca96d4004ff0002ff8)
private def box215 : Box := ((78,⟨[71, 1951, 6007, 6121, 8191, 9397],[1],302256855850621408421079,79,9398⟩),unpack 136 0x4e08182dd61c6897f32cbd43be97c96fa069410874a3ceba67545ff93b0d0bfb7043e30d4afd917d9f67e1bef750012e479983a3e41696f7df24003f28b31f300d3dbb59539eed4ca4b3cd4ed71fa42db2e7cf9e39)
private def box216 : Box := ((79,⟨[37, 71, 127, 1951, 6007, 6121, 6143],[],37784589928420698917363,76,6144⟩),unpack 170 0x83e87202b77ac3a504002f107733228f811268441a9b790648a7cf53112ebfd9a720e69f236eb49b7744829fbb7ed760cd081d8d19e8203b5d363c26850998a631b9bff9f6a332369f3dca66b4c6637df926a1fbcbf7a5d3eff91cd067ffb84f)
private def box217 : Box := ((79,⟨[71, 127, 1951, 6007, 6121, 7103],[],1180794410080347327479,71,7104⟩),unpack 122 0x1a67d15ec8adee9d28d1c6ed86a14372cb32447bc1a7f34395219961436b9e9afffcabde90f70cb41c39a157347ea5b8faf4f7631ddf4a93a4e9e72bd34)
private def box218 : Box := ((79,⟨[71, 1951, 6007, 6121, 9397],[1],36901093376952924969,66,9398⟩),unpack 106 0x25afaf80007e2c00001c21c8f016cfcb900001f0b592efacfbd00009c54e64b0192ddff965c5f05ce3c119cfe927f3f1a3e7f4469bc74e8c9ad857caa5b3df6cfd471717d3bacbfd65c)
private def box219 : Box := ((81,⟨[37, 71, 127, 1951, 3061, 6007],[1],9227762381337882843,64,6008⟩),unpack 146 0xb54740e551148007fe2794c879d8ee5a7fa3d8ac70f329874eb5114f301049618c8c51861bb5a071e2c2493a1ef76f7871f3b3ab05b4acd91ecafb8341bf2e5afc9f0004ff0be924f5db2e56412ec05f343d58597466be4b2b2d39)
private def box220 : Box := ((81,⟨[37, 71, 127, 751, 1951, 3061, 6143],[],2362315874575635055919,72,6144⟩),unpack 3 0x9ef)
private def box221 : Box := ((81,⟨[37, 127, 751, 1531, 1951, 3407],[],9229604662612043431,64,3408⟩),unpack 11 0x4921fc74ed)
private def box222 : Box := ((81,⟨[37, 71, 127, 751, 1531, 2927],[],288559094975422511,59,2928⟩),unpack 41 0x7c925b0e75b9fef7749b6a9ef0eec410efead95)
private def box223 : Box := ((81,⟨[37, 61, 71, 127, 751, 3061],[1],36070426161061689,56,3062⟩),unpack 148 0x11718a5b7e60816af0ec91b86a38aff69c7b3ae732124b6a41360d26c1d653fe771b1cd0c4e9ee8f7f613ba5b5ffff1c453ebb6aee40f39cc7517af9c62da7a39deecd59c5f57d1e65cbb2e5d)
private def box224 : Box := ((81,⟨[37, 71, 127, 383, 751, 1951],[1],144349123835072697,58,1952⟩),unpack 2 0x25cf)
private def box225 : Box := ((81,⟨[37, 47, 61, 71, 383, 761],[],564162635969519,50,762⟩),unpack 11 0x1d3ace8447d)
private def box226 : Box := ((81,⟨[47, 61, 71, 127, 383, 887],[],2257071306578483,52,888⟩),unpack 77 0x3a4b57b690d0eb9fa04ef9e6534ce0c9d80003c455e3234ef309e6bfca47f361f3722d867356776dac)
private def box227 : Box := ((81,⟨[37, 47, 61, 71, 383, 1523],[],1129066615744517,51,1524⟩),unpack 1 0x4f)
private def box228 : Box := ((74,⟨[6007, 8191, 15583, 28351, 36067],[1],604475089778667879378897,80,36068⟩),unpack 112 0x3a95400003e3e400327138a02e4ad4c96d12496b45d44b93457ff17e3925ea1a94f25cb9766f3d854927bfd710bc67ebbd38ff31ee92516cf1cd62addc4624c346be5afc9f27cf)
private def box229 : Box := ((75,⟨[71, 127, 6007, 8191, 15583, 28351],[1],151122962390391445597347,78,28352⟩),unpack 131 0x16ff42ac9b06f951fb6bd68f986fffccf38e144daad5df32599da9f4ca02c7cd0c2b7d9c41275121d30adedba7ecf4636fe4f785e845062da3caa97e52fdc908d5baa733e7cf)
private def box230 : Box := ((72,⟨[71, 127, 751, 8191, 15583, 24571, 28351, 131071, 524287],[],10633838069517490439139929151656244019,124,524288⟩),unpack 106 0x3398d965800270b6146e84cdee437f05b5e0755ef36fcdea7be4f9337bf2a202a91b7bd6bfd617303fbe4c638971b38c0babffcfa8ddfbde50b69b5649d8)
private def box231 : Box := ((73,⟨[71, 127, 751, 8191, 15583, 24571, 28351, 131071],[],20282475189195021885226849324237,105,131072⟩),unpack 154 0x11d13837bd5334877ba9906d924c7ae29f1871fc19deddf38bcbeedfa3f076828c000b8a9c33cc3f5d3d83edee7296ebb587b4c943b3a3099f3ce72a9a7bd28617a5a79f67a51b197bf5ec70619b03cff04830fe0b08d)
private def box232 : Box := ((78,⟨[71, 127, 443, 487, 6007],[1],9009626079336009,54,6008⟩),unpack 184 0x344686354674d257f584428187c80068e1283e69437cfbdacc5ad8bc0541ec8772a79b7c3c382ae4a6e3d7ce2ffe4ab9081e9dc8fa77bd00009c299d879f949e84b92e7d092e7ab2e4fe837fe7a90000bc445d7d3e424bd7e4f9fa37db41c768dd727d93068dcb5a980f9b3e5c9f2e4f)
private def box233 : Box := ((78,⟨[71, 127, 443, 487, 751, 6143],[],2306472775485610597,62,6144⟩),unpack 151 0x7d246d2b80fa18b840ba7a4498605b54b4ae739a2667b2499348ed85ed36c36721f38ddf6cf4776adb6a96e796dfecaec2092594e3bacc892de3ab9daee96758275eff4f6dc9d24e3b555)
private def box234 : Box := ((80,⟨[47, 71, 127, 443, 487],[1],70493162265489,47,488⟩),unpack 194 0x7cf5358b9c71ced62e4d1d6f07fbc1ba74b2c61d19db4325318026706d1f2ce09f678879f2beba4f82baf0f9bce278a25a4e73c86c000b80fde2d886ab6d5a835e720000f1b6860affa4c6ba4af9edd3aae68e86a6d7e0abd23910fe34447be10498e81cbce48413a4e9c64f)
private def box235 : Box := ((81,⟨[47, 61, 71, 127, 443],[1],8829739010667,44,444⟩),unpack 6 0x1f3d117ecf)
private def box236 : Box := ((81,⟨[37, 47, 71, 127, 487],[1, 1],17663072260653,45,488⟩),unpack 57 0x7160000f8a13d7da9adf6ab09eea3a510bcb13bab4837d21483c1f37a2c38f23762d8c20a000e1e58)
private def box237 : Box := ((81,⟨[37, 61, 71, 127, 563],[1],8833979795937,44,564⟩),unpack 2 0x25cf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts0 : ((good box0 [] ∧ good box1 []) ∧ (good box2 [] ∧ (good box3 [box2,box1] ∧ good box4 []))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts1 : ((good box5 [] ∧ good box6 []) ∧ (good box7 [] ∧ (good box8 [box7] ∧ good box9 []))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts2 : ((good box10 [] ∧ (good box11 [box9] ∧ good box12 [])) ∧ (good box13 [box11,box12,box10] ∧ (good box14 [] ∧ good box15 [box13,box14]))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts3 : ((good box16 [box15] ∧ good box17 [box6,box8]) ∧ (good box18 [box17,box16] ∧ (good box19 [] ∧ good box20 []))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts4 : ((good box21 [box5,box4] ∧ (good box22 [] ∧ good box23 [])) ∧ (good box24 [] ∧ (good box25 [box20,box19,box21,box18] ∧ good box26 [box22]))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts5 : ((good box27 [] ∧ good box28 []) ∧ (good box29 [box28] ∧ (good box30 [] ∧ good box31 []))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts6 : ((good box32 [box30,box31] ∧ good box33 []) ∧ (good box34 [box33] ∧ (good box35 [] ∧ good box36 []))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts7 : ((good box37 [box36,box35,box32,box34] ∧ (good box38 [box37] ∧ good box39 [box25,box24,box27,box26,box23])) ∧ (good box40 [box29] ∧ (good box41 [] ∧ good box42 []))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts8 : ((good box43 [] ∧ good box44 []) ∧ (good box45 [box44] ∧ (good box46 [] ∧ good box47 []))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts9 : ((good box48 [box47] ∧ (good box49 [] ∧ good box50 [box48])) ∧ (good box51 [box49,box50] ∧ (good box52 [] ∧ good box53 [box51]))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts10 : ((good box54 [box39,box40,box38,box41] ∧ good box55 [box52,box54,box42,box46,box43,box45,box53]) ∧ (good box56 [box3] ∧ (good box57 [box56,box55] ∧ good box58 []))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts11 : ((good box59 [] ∧ good box60 [box58,box59]) ∧ (good box61 [] ∧ (good box62 [box61,box60] ∧ good box63 [box62]))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts12 : ((good box64 [] ∧ (good box65 [] ∧ good box66 [])) ∧ (good box67 [box66] ∧ (good box68 [box65,box67] ∧ good box69 [box64,box68]))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts13 : ((good box70 [] ∧ good box71 []) ∧ (good box72 [box71] ∧ (good box73 [box70] ∧ good box74 []))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts14 : ((good box75 [] ∧ (good box76 [] ∧ good box77 [])) ∧ (good box78 [] ∧ (good box79 [box76,box77] ∧ good box80 [box79,box78]))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts15 : ((good box81 [box75,box80] ∧ good box82 []) ∧ (good box83 [box74] ∧ (good box84 [box82,box81] ∧ good box85 [box73,box72,box83,box84]))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts16 : ((good box86 [] ∧ good box87 []) ∧ (good box88 [box87] ∧ (good box89 [] ∧ good box90 [box89]))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts17 : ((good box91 [] ∧ (good box92 [box91,box90] ∧ good box93 [box86,box88,box92])) ∧ (good box94 [] ∧ (good box95 [] ∧ good box96 []))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts18 : ((good box97 [box94,box95,box96] ∧ good box98 []) ∧ (good box99 [] ∧ (good box100 [box98,box97,box99] ∧ good box101 []))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts19 : ((good box102 [] ∧ (good box103 [box102] ∧ good box104 [])) ∧ (good box105 [box101] ∧ (good box106 [] ∧ good box107 []))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts20 : ((good box108 [] ∧ good box109 []) ∧ (good box110 [] ∧ (good box111 [] ∧ good box112 [box110,box111]))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts21 : ((good box113 [] ∧ (good box114 [box112,box113] ∧ good box115 [box108,box109,box114])) ∧ (good box116 [box107,box106,box105,box103,box104,box115] ∧ (good box117 [] ∧ good box118 [box117]))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts22 : ((good box119 [] ∧ good box120 [box118,box119]) ∧ (good box121 [] ∧ (good box122 [] ∧ good box123 []))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts23 : ((good box124 [] ∧ good box125 [box124]) ∧ (good box126 [box125] ∧ (good box127 [] ∧ good box128 []))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts24 : ((good box129 [box127] ∧ (good box130 [] ∧ good box131 [box130])) ∧ (good box132 [box128,box129] ∧ (good box133 [box131] ∧ good box134 []))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts25 : ((good box135 [] ∧ good box136 []) ∧ (good box137 [] ∧ (good box138 [box137] ∧ good box139 []))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts26 : ((good box140 [box139] ∧ (good box141 [box140] ∧ good box142 [box138])) ∧ (good box143 [box141] ∧ (good box144 [] ∧ good box145 []))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts27 : ((good box146 [] ∧ good box147 []) ∧ (good box148 [] ∧ (good box149 [box148,box145,box146,box147] ∧ good box150 []))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts28 : ((good box151 [] ∧ good box152 []) ∧ (good box153 [box152] ∧ (good box154 [] ∧ good box155 [box154,box153]))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts29 : ((good box156 [box155] ∧ (good box157 [] ∧ good box158 [])) ∧ (good box159 [box158,box156,box157] ∧ (good box160 [] ∧ good box161 [box150,box149,box151]))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts30 : ((good box162 [] ∧ good box163 [box144]) ∧ (good box164 [box162,box160,box161,box159] ∧ (good box165 [] ∧ good box166 []))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts31 : ((good box167 [] ∧ (good box168 [] ∧ good box169 [box167])) ∧ (good box170 [] ∧ (good box171 [box170] ∧ good box172 [box171]))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts32 : ((good box173 [] ∧ good box174 [box169,box168]) ∧ (good box175 [] ∧ (good box176 [box173,box175,box174,box172] ∧ good box177 []))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts33 : ((good box178 [box166,box165] ∧ good box179 []) ∧ (good box180 [] ∧ (good box181 [box163,box164] ∧ good box182 [box142,box143]))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts34 : ((good box183 [box178,box177,box176] ∧ (good box184 [] ∧ good box185 [])) ∧ (good box186 [box184] ∧ (good box187 [box185] ∧ good box188 []))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts35 : ((good box189 [] ∧ good box190 []) ∧ (good box191 [] ∧ (good box192 [] ∧ good box193 [box190,box191]))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts36 : ((good box194 [box186,box187,box188,box189] ∧ (good box195 [box194,box192,box193] ∧ good box196 [])) ∧ (good box197 [box196] ∧ (good box198 [] ∧ good box199 []))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts37 : ((good box200 [box199] ∧ good box201 []) ∧ (good box202 [] ∧ (good box203 [] ∧ good box204 []))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts38 : ((good box205 [box203] ∧ good box206 []) ∧ (good box207 [box204,box205] ∧ (good box208 [box202,box201,box200] ∧ good box209 [box197,box198]))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts39 : ((good box210 [box208,box207,box206] ∧ (good box211 [] ∧ good box212 [box182,box181,box183,box179,box180])) ∧ (good box213 [box195,box209,box210] ∧ (good box214 [box136,box134,box135,box212,box213,box211] ∧ good box215 [box132,box133]))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts40 : ((good box216 [box123,box121,box122] ∧ good box217 [box126]) ∧ (good box218 [] ∧ (good box219 [box216,box217,box215,box214,box218] ∧ good box220 []))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts41 : ((good box221 [] ∧ (good box222 [] ∧ good box223 [])) ∧ (good box224 [] ∧ (good box225 [] ∧ good box226 []))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts42 : ((good box227 [] ∧ good box228 []) ∧ (good box229 [box228] ∧ (good box230 [] ∧ good box231 [box230]))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts43 : ((good box232 [box229] ∧ (good box233 [box231] ∧ good box234 [box232,box233])) ∧ (good box235 [box234] ∧ (good box236 [] ∧ good box237 []))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def ticket0 : Certificate := issue box0 [] facts0.1.1
private def ticket1 : Certificate := issue box1 [] facts0.1.2
private def ticket2 : Certificate := issue box2 [] facts0.2.1
private def ticket3 : Certificate := issue box3 [ticket2,ticket1] facts0.2.2.1
private def ticket4 : Certificate := issue box4 [] facts0.2.2.2
private def ticket5 : Certificate := issue box5 [] facts1.1.1
private def ticket6 : Certificate := issue box6 [] facts1.1.2
private def ticket7 : Certificate := issue box7 [] facts1.2.1
private def ticket8 : Certificate := issue box8 [ticket7] facts1.2.2.1
private def ticket9 : Certificate := issue box9 [] facts1.2.2.2
private def ticket10 : Certificate := issue box10 [] facts2.1.1
private def ticket11 : Certificate := issue box11 [ticket9] facts2.1.2.1
private def ticket12 : Certificate := issue box12 [] facts2.1.2.2
private def ticket13 : Certificate := issue box13 [ticket11,ticket12,ticket10] facts2.2.1
private def ticket14 : Certificate := issue box14 [] facts2.2.2.1
private def ticket15 : Certificate := issue box15 [ticket13,ticket14] facts2.2.2.2
private def ticket16 : Certificate := issue box16 [ticket15] facts3.1.1
private def ticket17 : Certificate := issue box17 [ticket6,ticket8] facts3.1.2
private def ticket18 : Certificate := issue box18 [ticket17,ticket16] facts3.2.1
private def ticket19 : Certificate := issue box19 [] facts3.2.2.1
private def ticket20 : Certificate := issue box20 [] facts3.2.2.2
private def ticket21 : Certificate := issue box21 [ticket5,ticket4] facts4.1.1
private def ticket22 : Certificate := issue box22 [] facts4.1.2.1
private def ticket23 : Certificate := issue box23 [] facts4.1.2.2
private def ticket24 : Certificate := issue box24 [] facts4.2.1
private def ticket25 : Certificate := issue box25 [ticket20,ticket19,ticket21,ticket18] facts4.2.2.1
private def ticket26 : Certificate := issue box26 [ticket22] facts4.2.2.2
private def ticket27 : Certificate := issue box27 [] facts5.1.1
private def ticket28 : Certificate := issue box28 [] facts5.1.2
private def ticket29 : Certificate := issue box29 [ticket28] facts5.2.1
private def ticket30 : Certificate := issue box30 [] facts5.2.2.1
private def ticket31 : Certificate := issue box31 [] facts5.2.2.2
private def ticket32 : Certificate := issue box32 [ticket30,ticket31] facts6.1.1
private def ticket33 : Certificate := issue box33 [] facts6.1.2
private def ticket34 : Certificate := issue box34 [ticket33] facts6.2.1
private def ticket35 : Certificate := issue box35 [] facts6.2.2.1
private def ticket36 : Certificate := issue box36 [] facts6.2.2.2
private def ticket37 : Certificate := issue box37 [ticket36,ticket35,ticket32,ticket34] facts7.1.1
private def ticket38 : Certificate := issue box38 [ticket37] facts7.1.2.1
private def ticket39 : Certificate := issue box39 [ticket25,ticket24,ticket27,ticket26,ticket23] facts7.1.2.2
private def ticket40 : Certificate := issue box40 [ticket29] facts7.2.1
private def ticket41 : Certificate := issue box41 [] facts7.2.2.1
private def ticket42 : Certificate := issue box42 [] facts7.2.2.2
private def ticket43 : Certificate := issue box43 [] facts8.1.1
private def ticket44 : Certificate := issue box44 [] facts8.1.2
private def ticket45 : Certificate := issue box45 [ticket44] facts8.2.1
private def ticket46 : Certificate := issue box46 [] facts8.2.2.1
private def ticket47 : Certificate := issue box47 [] facts8.2.2.2
private def ticket48 : Certificate := issue box48 [ticket47] facts9.1.1
private def ticket49 : Certificate := issue box49 [] facts9.1.2.1
private def ticket50 : Certificate := issue box50 [ticket48] facts9.1.2.2
private def ticket51 : Certificate := issue box51 [ticket49,ticket50] facts9.2.1
private def ticket52 : Certificate := issue box52 [] facts9.2.2.1
private def ticket53 : Certificate := issue box53 [ticket51] facts9.2.2.2
private def ticket54 : Certificate := issue box54 [ticket39,ticket40,ticket38,ticket41] facts10.1.1
private def ticket55 : Certificate := issue box55 [ticket52,ticket54,ticket42,ticket46,ticket43,ticket45,ticket53] facts10.1.2
private def ticket56 : Certificate := issue box56 [ticket3] facts10.2.1
private def ticket57 : Certificate := issue box57 [ticket56,ticket55] facts10.2.2.1
private def ticket58 : Certificate := issue box58 [] facts10.2.2.2
private def ticket59 : Certificate := issue box59 [] facts11.1.1
private def ticket60 : Certificate := issue box60 [ticket58,ticket59] facts11.1.2
private def ticket61 : Certificate := issue box61 [] facts11.2.1
private def ticket62 : Certificate := issue box62 [ticket61,ticket60] facts11.2.2.1
private def ticket63 : Certificate := issue box63 [ticket62] facts11.2.2.2
private def ticket64 : Certificate := issue box64 [] facts12.1.1
private def ticket65 : Certificate := issue box65 [] facts12.1.2.1
private def ticket66 : Certificate := issue box66 [] facts12.1.2.2
private def ticket67 : Certificate := issue box67 [ticket66] facts12.2.1
private def ticket68 : Certificate := issue box68 [ticket65,ticket67] facts12.2.2.1
private def ticket69 : Certificate := issue box69 [ticket64,ticket68] facts12.2.2.2
private def ticket70 : Certificate := issue box70 [] facts13.1.1
private def ticket71 : Certificate := issue box71 [] facts13.1.2
private def ticket72 : Certificate := issue box72 [ticket71] facts13.2.1
private def ticket73 : Certificate := issue box73 [ticket70] facts13.2.2.1
private def ticket74 : Certificate := issue box74 [] facts13.2.2.2
private def ticket75 : Certificate := issue box75 [] facts14.1.1
private def ticket76 : Certificate := issue box76 [] facts14.1.2.1
private def ticket77 : Certificate := issue box77 [] facts14.1.2.2
private def ticket78 : Certificate := issue box78 [] facts14.2.1
private def ticket79 : Certificate := issue box79 [ticket76,ticket77] facts14.2.2.1
private def ticket80 : Certificate := issue box80 [ticket79,ticket78] facts14.2.2.2
private def ticket81 : Certificate := issue box81 [ticket75,ticket80] facts15.1.1
private def ticket82 : Certificate := issue box82 [] facts15.1.2
private def ticket83 : Certificate := issue box83 [ticket74] facts15.2.1
private def ticket84 : Certificate := issue box84 [ticket82,ticket81] facts15.2.2.1
private def ticket85 : Certificate := issue box85 [ticket73,ticket72,ticket83,ticket84] facts15.2.2.2
private def ticket86 : Certificate := issue box86 [] facts16.1.1
private def ticket87 : Certificate := issue box87 [] facts16.1.2
private def ticket88 : Certificate := issue box88 [ticket87] facts16.2.1
private def ticket89 : Certificate := issue box89 [] facts16.2.2.1
private def ticket90 : Certificate := issue box90 [ticket89] facts16.2.2.2
private def ticket91 : Certificate := issue box91 [] facts17.1.1
private def ticket92 : Certificate := issue box92 [ticket91,ticket90] facts17.1.2.1
private def ticket93 : Certificate := issue box93 [ticket86,ticket88,ticket92] facts17.1.2.2
private def ticket94 : Certificate := issue box94 [] facts17.2.1
private def ticket95 : Certificate := issue box95 [] facts17.2.2.1
private def ticket96 : Certificate := issue box96 [] facts17.2.2.2
private def ticket97 : Certificate := issue box97 [ticket94,ticket95,ticket96] facts18.1.1
private def ticket98 : Certificate := issue box98 [] facts18.1.2
private def ticket99 : Certificate := issue box99 [] facts18.2.1
private def ticket100 : Certificate := issue box100 [ticket98,ticket97,ticket99] facts18.2.2.1
private def ticket101 : Certificate := issue box101 [] facts18.2.2.2
private def ticket102 : Certificate := issue box102 [] facts19.1.1
private def ticket103 : Certificate := issue box103 [ticket102] facts19.1.2.1
private def ticket104 : Certificate := issue box104 [] facts19.1.2.2
private def ticket105 : Certificate := issue box105 [ticket101] facts19.2.1
private def ticket106 : Certificate := issue box106 [] facts19.2.2.1
private def ticket107 : Certificate := issue box107 [] facts19.2.2.2
private def ticket108 : Certificate := issue box108 [] facts20.1.1
private def ticket109 : Certificate := issue box109 [] facts20.1.2
private def ticket110 : Certificate := issue box110 [] facts20.2.1
private def ticket111 : Certificate := issue box111 [] facts20.2.2.1
private def ticket112 : Certificate := issue box112 [ticket110,ticket111] facts20.2.2.2
private def ticket113 : Certificate := issue box113 [] facts21.1.1
private def ticket114 : Certificate := issue box114 [ticket112,ticket113] facts21.1.2.1
private def ticket115 : Certificate := issue box115 [ticket108,ticket109,ticket114] facts21.1.2.2
private def ticket116 : Certificate := issue box116 [ticket107,ticket106,ticket105,ticket103,ticket104,ticket115] facts21.2.1
private def ticket117 : Certificate := issue box117 [] facts21.2.2.1
private def ticket118 : Certificate := issue box118 [ticket117] facts21.2.2.2
private def ticket119 : Certificate := issue box119 [] facts22.1.1
private def ticket120 : Certificate := issue box120 [ticket118,ticket119] facts22.1.2
private def ticket121 : Certificate := issue box121 [] facts22.2.1
private def ticket122 : Certificate := issue box122 [] facts22.2.2.1
private def ticket123 : Certificate := issue box123 [] facts22.2.2.2
private def ticket124 : Certificate := issue box124 [] facts23.1.1
private def ticket125 : Certificate := issue box125 [ticket124] facts23.1.2
private def ticket126 : Certificate := issue box126 [ticket125] facts23.2.1
private def ticket127 : Certificate := issue box127 [] facts23.2.2.1
private def ticket128 : Certificate := issue box128 [] facts23.2.2.2
private def ticket129 : Certificate := issue box129 [ticket127] facts24.1.1
private def ticket130 : Certificate := issue box130 [] facts24.1.2.1
private def ticket131 : Certificate := issue box131 [ticket130] facts24.1.2.2
private def ticket132 : Certificate := issue box132 [ticket128,ticket129] facts24.2.1
private def ticket133 : Certificate := issue box133 [ticket131] facts24.2.2.1
private def ticket134 : Certificate := issue box134 [] facts24.2.2.2
private def ticket135 : Certificate := issue box135 [] facts25.1.1
private def ticket136 : Certificate := issue box136 [] facts25.1.2
private def ticket137 : Certificate := issue box137 [] facts25.2.1
private def ticket138 : Certificate := issue box138 [ticket137] facts25.2.2.1
private def ticket139 : Certificate := issue box139 [] facts25.2.2.2
private def ticket140 : Certificate := issue box140 [ticket139] facts26.1.1
private def ticket141 : Certificate := issue box141 [ticket140] facts26.1.2.1
private def ticket142 : Certificate := issue box142 [ticket138] facts26.1.2.2
private def ticket143 : Certificate := issue box143 [ticket141] facts26.2.1
private def ticket144 : Certificate := issue box144 [] facts26.2.2.1
private def ticket145 : Certificate := issue box145 [] facts26.2.2.2
private def ticket146 : Certificate := issue box146 [] facts27.1.1
private def ticket147 : Certificate := issue box147 [] facts27.1.2
private def ticket148 : Certificate := issue box148 [] facts27.2.1
private def ticket149 : Certificate := issue box149 [ticket148,ticket145,ticket146,ticket147] facts27.2.2.1
private def ticket150 : Certificate := issue box150 [] facts27.2.2.2
private def ticket151 : Certificate := issue box151 [] facts28.1.1
private def ticket152 : Certificate := issue box152 [] facts28.1.2
private def ticket153 : Certificate := issue box153 [ticket152] facts28.2.1
private def ticket154 : Certificate := issue box154 [] facts28.2.2.1
private def ticket155 : Certificate := issue box155 [ticket154,ticket153] facts28.2.2.2
private def ticket156 : Certificate := issue box156 [ticket155] facts29.1.1
private def ticket157 : Certificate := issue box157 [] facts29.1.2.1
private def ticket158 : Certificate := issue box158 [] facts29.1.2.2
private def ticket159 : Certificate := issue box159 [ticket158,ticket156,ticket157] facts29.2.1
private def ticket160 : Certificate := issue box160 [] facts29.2.2.1
private def ticket161 : Certificate := issue box161 [ticket150,ticket149,ticket151] facts29.2.2.2
private def ticket162 : Certificate := issue box162 [] facts30.1.1
private def ticket163 : Certificate := issue box163 [ticket144] facts30.1.2
private def ticket164 : Certificate := issue box164 [ticket162,ticket160,ticket161,ticket159] facts30.2.1
private def ticket165 : Certificate := issue box165 [] facts30.2.2.1
private def ticket166 : Certificate := issue box166 [] facts30.2.2.2
private def ticket167 : Certificate := issue box167 [] facts31.1.1
private def ticket168 : Certificate := issue box168 [] facts31.1.2.1
private def ticket169 : Certificate := issue box169 [ticket167] facts31.1.2.2
private def ticket170 : Certificate := issue box170 [] facts31.2.1
private def ticket171 : Certificate := issue box171 [ticket170] facts31.2.2.1
private def ticket172 : Certificate := issue box172 [ticket171] facts31.2.2.2
private def ticket173 : Certificate := issue box173 [] facts32.1.1
private def ticket174 : Certificate := issue box174 [ticket169,ticket168] facts32.1.2
private def ticket175 : Certificate := issue box175 [] facts32.2.1
private def ticket176 : Certificate := issue box176 [ticket173,ticket175,ticket174,ticket172] facts32.2.2.1
private def ticket177 : Certificate := issue box177 [] facts32.2.2.2
private def ticket178 : Certificate := issue box178 [ticket166,ticket165] facts33.1.1
private def ticket179 : Certificate := issue box179 [] facts33.1.2
private def ticket180 : Certificate := issue box180 [] facts33.2.1
private def ticket181 : Certificate := issue box181 [ticket163,ticket164] facts33.2.2.1
private def ticket182 : Certificate := issue box182 [ticket142,ticket143] facts33.2.2.2
private def ticket183 : Certificate := issue box183 [ticket178,ticket177,ticket176] facts34.1.1
private def ticket184 : Certificate := issue box184 [] facts34.1.2.1
private def ticket185 : Certificate := issue box185 [] facts34.1.2.2
private def ticket186 : Certificate := issue box186 [ticket184] facts34.2.1
private def ticket187 : Certificate := issue box187 [ticket185] facts34.2.2.1
private def ticket188 : Certificate := issue box188 [] facts34.2.2.2
private def ticket189 : Certificate := issue box189 [] facts35.1.1
private def ticket190 : Certificate := issue box190 [] facts35.1.2
private def ticket191 : Certificate := issue box191 [] facts35.2.1
private def ticket192 : Certificate := issue box192 [] facts35.2.2.1
private def ticket193 : Certificate := issue box193 [ticket190,ticket191] facts35.2.2.2
private def ticket194 : Certificate := issue box194 [ticket186,ticket187,ticket188,ticket189] facts36.1.1
private def ticket195 : Certificate := issue box195 [ticket194,ticket192,ticket193] facts36.1.2.1
private def ticket196 : Certificate := issue box196 [] facts36.1.2.2
private def ticket197 : Certificate := issue box197 [ticket196] facts36.2.1
private def ticket198 : Certificate := issue box198 [] facts36.2.2.1
private def ticket199 : Certificate := issue box199 [] facts36.2.2.2
private def ticket200 : Certificate := issue box200 [ticket199] facts37.1.1
private def ticket201 : Certificate := issue box201 [] facts37.1.2
private def ticket202 : Certificate := issue box202 [] facts37.2.1
private def ticket203 : Certificate := issue box203 [] facts37.2.2.1
private def ticket204 : Certificate := issue box204 [] facts37.2.2.2
private def ticket205 : Certificate := issue box205 [ticket203] facts38.1.1
private def ticket206 : Certificate := issue box206 [] facts38.1.2
private def ticket207 : Certificate := issue box207 [ticket204,ticket205] facts38.2.1
private def ticket208 : Certificate := issue box208 [ticket202,ticket201,ticket200] facts38.2.2.1
private def ticket209 : Certificate := issue box209 [ticket197,ticket198] facts38.2.2.2
private def ticket210 : Certificate := issue box210 [ticket208,ticket207,ticket206] facts39.1.1
private def ticket211 : Certificate := issue box211 [] facts39.1.2.1
private def ticket212 : Certificate := issue box212 [ticket182,ticket181,ticket183,ticket179,ticket180] facts39.1.2.2
private def ticket213 : Certificate := issue box213 [ticket195,ticket209,ticket210] facts39.2.1
private def ticket214 : Certificate := issue box214 [ticket136,ticket134,ticket135,ticket212,ticket213,ticket211] facts39.2.2.1
private def ticket215 : Certificate := issue box215 [ticket132,ticket133] facts39.2.2.2
private def ticket216 : Certificate := issue box216 [ticket123,ticket121,ticket122] facts40.1.1
private def ticket217 : Certificate := issue box217 [ticket126] facts40.1.2
private def ticket218 : Certificate := issue box218 [] facts40.2.1
private def ticket219 : Certificate := issue box219 [ticket216,ticket217,ticket215,ticket214,ticket218] facts40.2.2.1
private def ticket220 : Certificate := issue box220 [] facts40.2.2.2
private def ticket221 : Certificate := issue box221 [] facts41.1.1
private def ticket222 : Certificate := issue box222 [] facts41.1.2.1
private def ticket223 : Certificate := issue box223 [] facts41.1.2.2
private def ticket224 : Certificate := issue box224 [] facts41.2.1
private def ticket225 : Certificate := issue box225 [] facts41.2.2.1
private def ticket226 : Certificate := issue box226 [] facts41.2.2.2
private def ticket227 : Certificate := issue box227 [] facts42.1.1
private def ticket228 : Certificate := issue box228 [] facts42.1.2
private def ticket229 : Certificate := issue box229 [ticket228] facts42.2.1
private def ticket230 : Certificate := issue box230 [] facts42.2.2.1
private def ticket231 : Certificate := issue box231 [ticket230] facts42.2.2.2
private def ticket232 : Certificate := issue box232 [ticket229] facts43.1.1
private def ticket233 : Certificate := issue box233 [ticket231] facts43.1.2.1
private def ticket234 : Certificate := issue box234 [ticket232,ticket233] facts43.1.2.2
private def ticket235 : Certificate := issue box235 [ticket234] facts43.2.1
private def ticket236 : Certificate := issue box236 [] facts43.2.2.1
private def ticket237 : Certificate := issue box237 [] facts43.2.2.2

theorem checked0 : Excludes ((⟨[37, 47, 71, 127, 487],[2],17663072260653,45,488⟩ : Node)) := ticket0.property
theorem checked1 : Excludes ((⟨[37, 47, 61, 71, 127, 191],[1],140857258664523,48,192⟩ : Node)) := ticket57.property
theorem checked2 : Excludes ((⟨[37, 61, 71, 127, 281],[1],4409144445219,43,282⟩ : Node)) := ticket63.property
theorem checked3 : Excludes ((⟨[47, 61, 71, 127, 383, 443],[],1127263347028487,51,444⟩ : Node)) := ticket69.property
theorem checked4 : Excludes ((⟨[37, 61, 71, 127, 383, 563],[],1127804753947957,51,564⟩ : Node)) := ticket85.property
theorem checked5 : Excludes ((⟨[37, 61, 71, 383, 751, 761],[],9014598715172527,54,762⟩ : Node)) := ticket93.property
theorem checked6 : Excludes ((⟨[61, 71, 127, 383, 751, 887],[],36065118111498739,56,888⟩ : Node)) := ticket100.property
theorem checked7 : Excludes ((⟨[37, 61, 71, 383, 751, 1523],[],18041043157960261,55,1524⟩ : Node)) := ticket116.property
theorem checked8 : Excludes ((⟨[37, 127, 751, 1951, 3061, 3407],[],18453180844059741961,65,3408⟩ : Node)) := ticket120.property
theorem checked9 : Excludes ((⟨[37, 71, 127, 1951, 3061, 6007],[1],9227762381337882843,64,6008⟩ : Node)) := ticket219.property
theorem checked10 : Excludes ((⟨[37, 71, 127, 751, 1951, 3061, 6143],[],2362315874575635055919,72,6144⟩ : Node)) := ticket220.property
theorem checked11 : Excludes ((⟨[37, 127, 751, 1531, 1951, 3407],[],9229604662612043431,64,3408⟩ : Node)) := ticket221.property
theorem checked12 : Excludes ((⟨[37, 71, 127, 751, 1531, 2927],[],288559094975422511,59,2928⟩ : Node)) := ticket222.property
theorem checked13 : Excludes ((⟨[37, 61, 71, 127, 751, 3061],[1],36070426161061689,56,3062⟩ : Node)) := ticket223.property
theorem checked14 : Excludes ((⟨[37, 71, 127, 383, 751, 1951],[1],144349123835072697,58,1952⟩ : Node)) := ticket224.property
theorem checked15 : Excludes ((⟨[37, 47, 61, 71, 383, 761],[],564162635969519,50,762⟩ : Node)) := ticket225.property
theorem checked16 : Excludes ((⟨[47, 61, 71, 127, 383, 887],[],2257071306578483,52,888⟩ : Node)) := ticket226.property
theorem checked17 : Excludes ((⟨[37, 47, 61, 71, 383, 1523],[],1129066615744517,51,1524⟩ : Node)) := ticket227.property
theorem checked18 : Excludes ((⟨[47, 61, 71, 127, 443],[1],8829739010667,44,444⟩ : Node)) := ticket235.property
theorem checked19 : Excludes ((⟨[37, 47, 71, 127, 487],[1, 1],17663072260653,45,488⟩ : Node)) := ticket236.property
theorem checked20 : Excludes ((⟨[37, 61, 71, 127, 563],[1],8833979795937,44,564⟩ : Node)) := ticket237.property
end PP77Classify283

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1.H1 := 
  PP77Classify283.classify ⟨PP77Classify283.checked0,PP77Classify283.checked1,PP77Classify283.checked2,PP77Classify283.checked3,PP77Classify283.checked4,PP77Classify283.checked5,PP77Classify283.checked6,PP77Classify283.checked7,PP77Classify283.checked8,PP77Classify283.checked9,PP77Classify283.checked10,PP77Classify283.checked11,PP77Classify283.checked12,PP77Classify283.checked13,PP77Classify283.checked14,PP77Classify283.checked15,PP77Classify283.checked16,PP77Classify283.checked17,PP77Classify283.checked18,PP77Classify283.checked19,PP77Classify283.checked20⟩
