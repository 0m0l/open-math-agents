import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H1_R1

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
def trialBases : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]
def fermatBases : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37]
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
def aWeight (p : Nat) : Frac := ⟨p+1,p⟩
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

theorem absent_root {a : ℕ} {T : Finset ℕ} (bal : balance a T)
    (cost : ∑ p ∈ T, (p+1).factorization 3 = 5) (h23 : 23 ∈ T) (h31 : 31 ∈ T) :
    let S := (T.erase 23).erase 31
    (2^a+1)*2^29*(∏ p ∈ S, (p+1)) = 2^(a+1)*282007899*(∏ p ∈ S, p) ∧
    ∑ p ∈ S, (p+1).factorization 3 = 4 := by
  classical
  dsimp only
  have still31 : 31 ∈ T.erase 23 := mem_erase.mpr ⟨by decide,h31⟩
  unfold balance at bal
  rw [← mul_prod_erase T (fun p : ℕ => p+1) h23, ← mul_prod_erase T (fun p : ℕ => p) h23,
    ← mul_prod_erase (T.erase 23) (fun p : ℕ => p+1) still31,
    ← mul_prod_erase (T.erase 23) (fun p : ℕ => p) still31] at bal
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    calc
      3*((2^a+1)*2^29*(∏ p ∈ (T.erase 23).erase 31, (p+1))) =
          (2^a+1)*2^21*((23+1)*((31+1)*(∏ p ∈ (T.erase 23).erase 31, (p+1)))) := by ring
      _ = 2^(a+1)*(3^5*257*19)*(23*(31*(∏ p ∈ (T.erase 23).erase 31, p))) := bal
      _ = 3*(2^(a+1)*282007899*(∏ p ∈ (T.erase 23).erase 31, p)) := by ring
  · rw [← add_sum_erase T (fun p : ℕ => (p+1).factorization 3) h23,
      ← add_sum_erase (T.erase 23) (fun p : ℕ => (p+1).factorization 3) still31] at cost
    simp only [show (23+1 : ℕ).factorization 3 = 1 by decide +kernel,
      show (31+1 : ℕ).factorization 3 = 0 by decide +kernel, zero_add] at cost
    omega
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

/-- The entries count parts of size one through five, in that order. -/
def presentPatterns : List Pattern :=
  [⟨0,0,0,0,1⟩, ⟨1,0,0,1,0⟩, ⟨0,1,1,0,0⟩, ⟨2,0,1,0,0⟩,
   ⟨1,2,0,0,0⟩, ⟨3,1,0,0,0⟩, ⟨5,0,0,0,0⟩]

def absentPatterns : List Pattern :=
  [⟨0,0,0,1,0⟩, ⟨1,0,1,0,0⟩, ⟨0,2,0,0,0⟩, ⟨2,1,0,0,0⟩, ⟨4,0,0,0,0⟩]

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

private theorem four {p : Pattern} (hv : value p = 4) : p ∈ absentPatterns := by
  rcases p with ⟨u,v,w,x,y⟩
  change u+2*v+3*w+4*x+5*y = 4 at hv
  simp only [absentPatterns,List.mem_cons,List.not_mem_nil,or_false,Pattern.mk.injEq]
  by_cases hx : 0 < x
  · left; omega
  by_cases hw : 0 < w
  · right; left; omega
  by_cases hv2 : v = 2
  · right; right; left; omega
  by_cases hv1 : v = 1
  · right; right; right; left; omega
  · right; right; right; right; omega

theorem bounded_cost {S : Finset ℕ} (h : ∑ p∈S,cost p ≤ 5) :
    ∀ p ∈ S, cost p ≤ 5 := by
  intro p hp
  exact (Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hp).trans h

/-- Every actual normalized solution starts in one of the seven 37-present jobs. -/
theorem present {a : ℕ} {T : Finset ℕ} (bal : ElevenPartitionStart.balance a T)
    (budget : ∑ p ∈ T,cost p = 5) (h : 37 ∈ T) :
    let S := T.erase 37
    (2^a+1)*2^22*(∏ p∈S,(p+1)) = 2^(a+1)*2310687*(∏ p∈S,p) ∧
    partition S ∈ presentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.present_root bal budget h
  exact ⟨eq,five ((partition_value _ (bounded_cost sum.le)).trans sum)⟩

/-- Every actual normalized solution in the 37-absent case starts in one of the five jobs. -/
theorem absent {a : ℕ} {T : Finset ℕ} (bal : ElevenPartitionStart.balance a T)
    (budget : ∑ p ∈ T,cost p = 5) (h23 : 23 ∈ T) (h31 : 31 ∈ T) :
    let S := (T.erase 23).erase 31
    (2^a+1)*2^29*(∏ p∈S,(p+1)) = 2^(a+1)*282007899*(∏ p∈S,p) ∧
    partition S ∈ absentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.absent_root bal budget h23 h31
  exact ⟨eq,four ((partition_value _ (bounded_cost (sum.le.trans (by decide)))).trans sum)⟩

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

/-- Erasing a chosen supplier removes each simple factor it consumed from
the open set. Unique supply prevents any remaining successor from using it. -/
theorem remaining_children {O S : Finset ℕ} {p : ℕ} (hp : p∈S)
    (children : ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∈O∪S)
    (unique : ∀ q∈S, ∀ r∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∣r+1 → q=r) :
    ∀ q∈S.erase p, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 →
      c∈insert p (O \ used p) ∪ S.erase p := by
  intro q hq c prime c2 c3 dv
  obtain ⟨ne,hs⟩ := mem_erase.mp hq
  rcases mem_union.mp (children q hs c prime c2 c3 dv) with old|future
  · refine mem_union_left _ (mem_insert_of_mem (mem_sdiff.mpr ⟨old,?_⟩))
    intro hu
    exact ne (unique q hs p hp c prime c2 c3 dv (used_iff.mp hu).2.2.2)
  · by_cases e : c=p
    · exact mem_union_left _ (mem_insert.mpr (Or.inl e))
    · exact mem_union_right _ (mem_erase.mpr ⟨e,future⟩)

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

theorem listed_once : presentPatterns.Nodup ∧ absentPatterns.Nodup := by decide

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

abbrev InitialPrime (T : Finset ℕ) :=
  ∀ p∈T,p.Prime ∧ p≠2 ∧ p∉({3,5,7,11,17,19,43,67,83,257,331,661}:Finset ℕ)

private theorem initial_prime {T : Finset ℕ} (h : InitialPrime T) {p : ℕ} (hp : p∈T) :
    p.Prime ∧ 5 ≤ p := by
  obtain ⟨pr,n2,excluded⟩ := h p hp
  have n3 : p≠3 := fun he => excluded (by rw [he]; decide)
  have n4 : p≠4 := fun he => (by have hh : (4:ℕ).Prime := he ▸ pr; norm_num at hh)
  exact ⟨pr,by have := pr.two_le; omega⟩

theorem present_state {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀ p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h37 : 37∈T) :
    State a 22 5 {37} (T.erase 37) ∧ partition (T.erase 37) ∈ presentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.present_root bal budget h37
  refine ⟨⟨?_,fun p hp => initial_prime h (mem_of_mem_erase hp),?_,
    fun p hp => no257 p (mem_of_mem_erase hp),sum,?_⟩,(present bal budget h37).2⟩
  · intro p hp
    have := mem_singleton.mp hp
    subst p; decide
  · simp
  · simpa only [show denominator 5 {37}=2310687 by decide] using eq

theorem absent_state {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀ p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h23 : 23∈T) (h31 : 31∈T) :
    let S := (T.erase 23).erase 31
    State a 29 4 {19,23,31} S ∧ partition S ∈ absentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.absent_root bal budget h23 h31
  let S := (T.erase 23).erase 31
  have inc : S⊆T := fun _ hp => mem_of_mem_erase (mem_of_mem_erase hp)
  refine ⟨⟨?_,fun _ hp => initial_prime h (inc hp),?_,fun p hp => no257 p (inc hp),sum,?_⟩,
    (absent bal budget h23 h31).2⟩
  · intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> decide
  · apply Finset.disjoint_left.mpr
    intro p ho hf
    simp only [mem_insert,mem_singleton] at ho
    rcases ho with rfl|rfl|rfl
    · exact (h 19 (inc hf)).2.2 (by decide)
    · exact (mem_erase.mp (mem_of_mem_erase hf)).1 rfl
    · exact (mem_erase.mp hf).1 rfl
  · simpa only [show denominator 4 {19,23,31}=282007899 by decide] using eq

/-- An empty actual remainder necessarily triggers the recorded exact-terminal
condition. The census requires the count of such terminal hits to be zero. -/
theorem terminal {a z b : ℕ} {O : Finset ℕ} (ha : 0<a) (state : State a z b O ∅) :
    b=0 ∧ z=a+1 ∧ denominator b O=2^a+1 ∧ 2*denominator b O-2^z=2 := by
  have bzero : b=0 := by simpa using state.total.symm
  have nodvd : ¬2 ∣ denominator b O := by
    intro h
    rcases Nat.prime_two.dvd_mul.mp h with v|v
    · rcases Nat.prime_two.dvd_mul.mp v with w|w
      · exact (by decide : ¬2∣257) w
      · exact (by decide : ¬2∣3) (Nat.prime_two.dvd_of_dvd_pow w)
    · obtain ⟨p,hp,dv⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp v
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (state.old p hp).1).mp dv
      have := (state.old p hp).2
      omega
  have E : (2^a+1)*2^z=2^(a+1)*denominator b O := by simpa using state.balance
  have nodvd1 : ¬2∣2^a+1 := by
    have even : 2∣(2:ℕ)^a := dvd_pow_self _ (by omega)
    omega
  have hd : denominator b O≠0 := fun he => nodvd (by simp [he])
  have val := congrArg (fun n : ℕ => n.factorization 2) E
  simp [Nat.factorization_mul (show 2^a+1≠0 by omega) (show (2:ℕ)^z≠0 by positivity),
    Nat.factorization_mul (show (2:ℕ)^(a+1)≠0 by positivity) hd,
    Nat.factorization_eq_zero_of_not_dvd nodvd1,Nat.factorization_eq_zero_of_not_dvd nodvd,
    Nat.factorization_pow,Nat.prime_two.factorization] at val
  have zeq : z=a+1 := val
  rw [zeq,mul_comm (2^a+1)] at E
  have deq : denominator b O = 2^a+1 := (Nat.eq_of_mul_eq_mul_left (by positivity) E).symm
  refine ⟨bzero,zeq,deq,?_⟩
  rw [zeq,deq,pow_succ]
  omega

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
finite path argument follows PR #42675 and the Graham path inequality path_bound.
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

private theorem rootCap_one {floor : ℕ} (hf : 2 ≤ floor) (b : ℕ) (es : List ℕ)
    (he : ∀ p ∈ es, 2 ≤ p) : 1 ≤ rootCap floor b es := by
  induction b generalizing es with
  | zero => simp [rootCap]
  | succ b ih =>
    cases es with
    | nil => exact one_le_pow₀ (bw_ge hf)
    | cons y ys =>
      exact one_le_mul_of_one_le_of_one_le (bw_ge (he y (by simp)))
        (ih ys (fun p hp => he p (by simp [hp])))

theorem rootCap_sound {floor : ℕ} (hf : 2 ≤ floor) (b : ℕ) (es : List ℕ) (R : Finset ℕ)
    (he : ∀ p ∈ es, 2 ≤ p ∧ p ≤ floor) (horder : es.Pairwise (· ≤ ·))
    (hcard : R.card ≤ b) (hcover : ∀ p ∈ R, p ∈ es ∨ floor ≤ p) :
    ∏ p ∈ R, BW p ≤ rootCap floor b es := by
  classical
  induction b generalizing es R with
  | zero =>
    have hr : R = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [hr,rootCap]
  | succ b ih =>
    cases es with
    | nil =>
      apply prod_le_pow_of_card (bw_ge hf) _ hcard
      intro q hq
      have hh : floor ≤ q := by simpa using hcover q hq
      exact ⟨(bw_pos (hf.trans hh)).le, B_anti hf hh⟩
    | cons y ys =>
      have hy := he y (by simp)
      have hys : ∀ t ∈ ys, 2 ≤ t ∧ t ≤ floor := fun t ht => he t (by simp [ht])
      obtain ⟨hord,htail⟩ := List.pairwise_cons.mp horder
      by_cases hnon : R.Nonempty
      · obtain ⟨q,hq,hpick⟩ : ∃ q ∈ R, y ∈ R → q = y := by
          by_cases h : y ∈ R
          · exact ⟨y,h,fun _ => rfl⟩
          · obtain ⟨q,hq⟩ := hnon
            exact ⟨q,hq,fun hyR => (h hyR).elim⟩
        have hyq : y ≤ q := by
          rcases hcover q hq with h | hfar
          · rcases List.mem_cons.mp h with eq | ht
            · exact le_of_eq eq.symm
            · exact hord _ ht
          · exact hy.2.trans hfar
        have hnext := ih ys (R.erase q) hys htail (by
          rw [Finset.card_erase_of_mem hq]; omega) (by
          intro p hp
          obtain ⟨hne,hpr⟩ := Finset.mem_erase.mp hp
          rcases hcover p hpr with hi | hfar
          · rcases List.mem_cons.mp hi with hy' | ht
            · subst p
              exact (hne (hpick hpr).symm).elim
            · exact Or.inl ht
          · exact Or.inr hfar)
        rw [← Finset.mul_prod_erase R BW hq]
        apply mul_le_mul (B_anti hy.1 hyq) hnext _ (bw_pos hy.1).le
        apply Finset.prod_nonneg
        intro p hp
        rcases hcover p (Finset.mem_of_mem_erase hp) with hh | hh
        · exact (bw_pos (he p hh).1).le
        · exact (bw_pos (hf.trans hh)).le
      · have hr : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnon
        rw [hr, Finset.prod_empty]
        exact rootCap_one hf _ _ fun p hp => (he p hp).1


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
  deriving DecidableEq

structure Ratio where
  numerator : ℕ
  denominator : ℕ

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

def excludesComposite (p : ℕ) : Bool :=
  Core243Event.trialReject p || Core243Event.fermatReject 128 p 2 || Core243Event.fermatReject 128 p 3

theorem excludesComposite_sound {p : ℕ} (h : excludesComposite p = true) : ¬p.Prime := by
  simp only [excludesComposite,Bool.or_eq_true] at h
  rcases h with (ha|hb)|hc
  · exact Core243Event.trialReject_sound ha
  · exact Core243Event.fermatReject_sound hb
  · exact Core243Event.fermatReject_sound hc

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


theorem baseline_complete {present : Bool} {s : Node} {lo hi p : ℕ}
    (hp : p ∈ choicesReference present s lo hi) :
    ∃ u ∈ products (hi+1) s.openPrimes, ∃ j ∈ List.range (s.parts.sum+1),
      p ∈ scan (lo-1) hi (fun q => !(excluded present).contains q && validShape s.parts q && !excludesComposite q) 128 (2*(3^j*u)) := by
  rw [← baseline_eq_reference] at hp
  unfold baseline at hp
  rw [List.mem_insertionSort, List.mem_flatMap] at hp
  obtain ⟨u, hu, hju⟩ := hp
  rw [List.mem_flatMap] at hju
  obtain ⟨j, hj, hscan⟩ := hju
  exact ⟨u, hu, j, hj, hscan⟩

namespace RowCache

def witnessReject (p w : Nat) : Bool :=
  if w == 1 then fermatReject 128 p 2
  else if w == 2 then fermatReject 128 p 3
  else divisorReject p w

theorem witnessReject_sound {p w : Nat} (h : witnessReject p w = true) : ¬ p.Prime := by
  unfold witnessReject at h
  split at h
  · exact fermatReject_sound h
  · split at h
    · exact fermatReject_sound h
    · exact divisorReject_sound h

def checkWs (z : Nat) : List Nat → Bool
  | [] => true
  | w :: ws => (w == 0 || witnessReject (z - 1) w) && checkWs (2 * z) ws

def keepWs (z : Nat) : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let tail := keepWs (2 * z) ws
    if w == 0 then (z - 1) :: tail else tail

private theorem scan_bounds {lo hi : Nat} {acc : Nat → Bool} {k z p : Nat}
    (h : p ∈ scan lo hi acc k z) : lo < p ∧ p ≤ hi := by
  induction k generalizing z with
  | zero => simp [scan] at h
  | succ k ih =>
    rw [scan] at h
    split at h
    · dsimp only at h
      split at h
      · rename_i ok
        rcases List.mem_cons.mp h with rfl | tl
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
          omega
        · exact ih tl
      · exact ih h
    · simp at h

private theorem scan_mono {lo hi : Nat} {f g : Nat → Bool} {k z p : Nat}
    (hfg : ∀ q, f q = true → g q = true) (h : p ∈ scan lo hi f k z) : p ∈ scan lo hi g k z := by
  induction k generalizing z with
  | zero => simp [scan] at h
  | succ k ih =>
    rw [scan] at h ⊢
    by_cases hle : z ≤ hi + 1
    · simp only [hle, if_true] at h ⊢
      by_cases hf : (decide (lo < z - 1) && f (z - 1)) = true
      · have hfc : lo < z - 1 ∧ f (z - 1) = true := by
          simpa only [Bool.and_eq_true, decide_eq_true_eq] using hf
        have hg : (decide (lo < z - 1) && g (z - 1)) = true := by simp [hfc.1, hfg _ hfc.2]
        rw [if_pos hf, List.mem_cons] at h
        rw [if_pos hg]
        rcases h with rfl | tl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih tl)
      · have hff : (decide (lo < z - 1) && f (z - 1)) = false := Bool.eq_false_iff.mpr hf
        rw [if_neg (by simp [hff])] at h
        split
        · exact List.mem_cons_of_mem _ (ih h)
        · exact ih h
    · simp only [hle, if_false, List.not_mem_nil] at h

private theorem scan_accept {lo hi : Nat} {f : Nat → Bool} {k z p : Nat}
    (h : p ∈ scan lo hi f k z) : z ≤ hi+1 ∧ f p = true := by
  induction k generalizing z with
  | zero => simp [scan] at h
  | succ k ih =>
    rw [scan] at h
    split at h
    · rename_i hle
      dsimp only at h
      split at h
      · rename_i ok
        rcases List.mem_cons.mp h with rfl | tl
        · simp only [Bool.and_eq_true] at ok
          exact ⟨hle, ok.2⟩
        · exact ⟨hle, (ih tl).2⟩
      · exact ⟨hle, (ih h).2⟩
    · simp at h

private theorem keepWs_complete {lo hi p : Nat} {ok : Nat → Bool} (hp : p.Prime)
    {k z : Nat} {ws : List Nat} (hz : 2 ≤ z) (hk : ws.length ≤ k)
    (hh : hi + 2 ≤ z * 2^ws.length) (hc : checkWs z ws = true)
    (hscan : p ∈ scan lo hi (fun q => ok q && !excludesComposite q) k z) :
    p ∈ (keepWs z ws).filter (fun q => lo < q && q ≤ hi && ok q) := by
  induction ws generalizing k z with
  | nil =>
    simp only [List.length_nil, pow_zero, mul_one] at hh
    cases k with
    | zero => simp [scan] at hscan
    | succ k' =>
      rw [scan] at hscan
      simp only [show ¬ z ≤ hi + 1 by omega, if_false, List.not_mem_nil] at hscan
  | cons w ws ih =>
    cases k with
    | zero => simp at hk
    | succ k' =>
      simp only [List.length_cons] at hk hh
      have hlen : ws.length ≤ k' := by omega
      have hh' : hi + 2 ≤ (2 * z) * 2^ws.length := by
        have hpow : z * 2^(ws.length + 1) = (2 * z) * 2^ws.length := by rw [pow_succ']; ring
        omega
      simp only [checkWs, Bool.and_eq_true] at hc
      rw [scan] at hscan
      split at hscan
      · rename_i hle
        dsimp only at hscan
        by_cases hw : (w == 0) = true
        · simp only [keepWs, hw, if_true]
          by_cases hok : (lo < z - 1 && (ok (z - 1) && !excludesComposite (z - 1))) = true
          · simp only [hok, if_true, List.mem_cons] at hscan
            rcases hscan with rfl | tl
            · have hok' : (lo < z - 1 && (ok (z - 1) && !excludesComposite (z - 1))) = true := hok
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hok'
              have hhi : z - 1 ≤ hi := by omega
              rw [List.filter_cons, if_pos (by simp [hok'.1, hhi, hok'.2.1])]
              exact List.mem_cons_self
            · have ih' := ih (by omega) hlen hh' hc.2 tl
              rw [List.filter_cons]
              split
              · exact List.mem_cons_of_mem _ ih'
              · exact ih'
          · have hokf : (lo < z - 1 && (ok (z - 1) && !excludesComposite (z - 1))) = false :=
              Bool.eq_false_iff.mpr hok
            simp only [hokf, Bool.false_eq_true, if_false] at hscan
            have ih' := ih (by omega) hlen hh' hc.2 hscan
            rw [List.filter_cons]
            split
            · exact List.mem_cons_of_mem _ ih'
            · exact ih'
        · have hw0 : (w == 0) = false := Bool.eq_false_iff.mpr hw
          have hw' : witnessReject (z - 1) w = true := by
            simpa [hw0] using hc.1
          have npr : ¬ (z - 1).Prime := witnessReject_sound hw'
          have neq : p ≠ z - 1 := fun e => npr (e ▸ hp)
          have tl : p ∈ scan lo hi (fun q => ok q && !excludesComposite q) k' (2 * z) := by
            split at hscan
            · exact (List.mem_cons.mp hscan).resolve_left neq
            · exact hscan
          simpa only [keepWs, hw0, Bool.false_eq_true, if_false] using ih (by omega) hlen hh' hc.2 tl
      · simp at hscan

inductive Cache where
  | nil
  | node (d hi : Nat) (keep ws : List Nat) (left right : Cache)

def lookup (d : Nat) : Cache → Option (Nat × List Nat)
  | .nil => none
  | .node v hi ps _ left right =>
    if d < v then lookup d left else if v < d then lookup d right else some (hi, ps)

def validateW : Cache → Bool
  | .nil => true
  | .node d hi ps ws l r =>
    ((0 < d && ws.length ≤ 128 && hi == 2^(ws.length + 1) * d - 2 && ps == keepWs (2 * d) ws && checkWs (2 * d) ws)
      && validateW l) && validateW r

private theorem checked_wrow {d hi : Nat} {ps ws : List Nat} {l r : Cache}
    (h1 : (0 < d && ws.length ≤ 128 && hi == 2^(ws.length + 1) * d - 2 && ps == keepWs (2 * d) ws && checkWs (2 * d) ws) = true)
    (hl : validateW l = true) (hr : validateW r = true) :
    validateW (.node d hi ps ws l r) = true := by
  simp only [validateW, h1, hl, hr, Bool.true_and]

def ValidEntry (d H : Nat) (ps : List Nat) : Prop :=
  ∀ p lo hi (ok : Nat → Bool), p.Prime → hi ≤ H →
    p ∈ scan lo hi (fun q => ok q && !excludesComposite q) 128 (2 * d) →
    p ∈ ps.filter (fun q => lo < q && q ≤ hi && ok q)

def ValidCache : Cache → Prop
  | .nil => True
  | .node d H ps _ l r => ValidEntry d H ps ∧ ValidCache l ∧ ValidCache r

theorem validateW_sound (wt : Cache) (h : validateW wt = true) : ValidCache wt := by
  induction wt with
  | nil => trivial
  | node d H ps ws l r ihl ihr =>
    simp only [validateW, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨hd, hlen⟩, rfl⟩, rfl⟩, hc⟩, hl⟩, hr⟩
    refine ⟨?_, ihl hl, ihr hr⟩
    intro p lo hi ok hp hhi hscan
    have hpow2 : 2 ≤ 2^(ws.length + 1) := by
      have : 1 ≤ 2^ws.length := Nat.one_le_pow _ _ (by decide)
      rw [pow_succ']
      omega
    have hmul : 2 ≤ 2^(ws.length + 1) * d := by
      calc 2 ≤ 2^(ws.length + 1) * 1 := by omega
        _ ≤ 2^(ws.length + 1) * d := Nat.mul_le_mul_left _ hd
    have hpow : 2^(ws.length + 1) * d = (2 * d) * 2^ws.length := by rw [pow_succ']; ring
    have hhh : hi + 2 ≤ (2 * d) * 2^ws.length := by omega
    exact keepWs_complete hp (by omega) hlen hhh hc hscan

theorem lookup_valid {d : Nat} {t : Cache} (ht : ValidCache t) {H : Nat} {ps : List Nat}
    (h : lookup d t = some (H, ps)) : ValidEntry d H ps := by
  induction t with
  | nil => simp [lookup] at h
  | node v hi qs _ l r ihl ihr =>
    obtain ⟨hv, hl, hr⟩ := ht
    unfold lookup at h
    split at h
    · exact ihl hl h
    · split at h
      · exact ihr hr h
      · have eq : v = d := by omega
        cases h
        exact eq ▸ hv

private def wTree0 : Cache := (.node 53 466192930177022 [211,3391,13567,233096465088511] [3,0,3,7,3,0,3,0,3,7,3,13,3,11,3,7,3,163,3,29,3,7,3,11,3,47,3,7,3,11953,3,37,3,7,3,13,3,647,3,7,3,0] (.node 27 927712935934 [53,107,431,863,6911,27647,442367,7247757311] [0,0,5,0,0,11,5,0,23,0,5,13,29,0,5,11,43,191,5,23,163,71,5,13,1699,11,5,0,7247,37,5,179,19,311] (.node 3 6442450942 [5,11,23,47,191,383,6143,786431] [0,0,0,0,5,0,0,13,5,37,0,11,5,23,197,421,5,0,71,13,5,11,19,7669,5,1223,47,51349,5,431] (.node 1 295147905179352825854 [1,3,7,31,127,8191,131071,524287,2147483647,2305843009213693951] [0,0,0,3,0,3,0,3,7,3,23,3,0,3,7,3,0,3,0,3,7,3,47,3,31,3,7,3,233,3,0,3,7,3,31,3,223,3,7,3,13367,3,431,3,7,3,2351,3,127,3,7,3,6361,3,23,3,7,3,179951,3,0,3,7,3,31,3,193707721] .nil .nil) (.node 9 37748734 [17,71,1151,73727,294911,18874367] [0,5,0,11,7,5,0,7,17,5,7,191,0,5,0,13,7,5,79,7,0] .nil .nil)) (.node 37 10170482556926 [73] [0,3,5,3,7,3,5,3,19,3,5,3,47,3,5,3,7,3,5,3,61,3,5,3,29,3,5,3,7,3,5,3,1439,3,5,3,73] (.node 31 8521215115262 [61,991,3967,63487,253951,260046847,266287972351,1065151889407,4260607557631] [0,3,13,3,0,3,0,3,59,3,0,3,0,3,13,3,1567,3,23,3,19,3,0,3,79,3,13,3,227,3,263,3,0,3,0,3,0] .nil .nil) (.node 47 25838523252734 [751,770047] [3,11,3,0,3,31,3,53,3,17,3,11,3,0,3,31,3,17,3,3659,3,11,3,1171,3,17,3,19,3,190759,3,11,3,17,3,31,3,787] .nil .nil))) (.node 127 8522825726 [4261412863] [11,3,5,3,17,3,5,3,7,3,5,3,17,3,5,3,113,3,5,3,7,3,5,3,0] (.node 73 328762772798046206 [9343,149503,38273023] [5,3,11,3,5,3,0,3,5,3,0,3,5,3,41,3,5,3,0,3,5,3,11,3,5,3,277,3,5,3,23,3,5,3,41,3,5,3,59,3,5,3,11,3,5,3,14629,3,5,3,222643] (.node 61 67070209294334 [487,1951,31231,499711,7995391,31981567,2046820351,33535104647167] [11,3,0,3,0,3,37,3,0,3,11,3,0,3,991,3,0,3,0,3,11,3,29,3,0,3,103,3,353,3,11,3,47,3,1187,3,3885499,3,0] .nil .nil) (.node 111 931135486 [443,887,7103,14207,232783871,465567743] [13,0,0,5,53,0,0,5,17,11,59,5,13,19,61,5,17,877,197,5,0,0] .nil .nil)) (.node 211 3539992574 [421,1728511,1769996287] [0,3,7,3,43,3,113,3,7,3,193,3,0,3,7,3,19,3,11,3,7,3,0] (.node 141 147849214 [281,563,18047,144383,288767,1155071] [0,0,7,5,13,7,0,5,7,0,0,5,0,11,7,5,13,7,641] .nil .nil) .nil)))
private def wTree1 : Cache := (.node 751 845550830038810622 [6007,6152191,1574961151,1612760219647,412866616229887] [19,3,0,3,7,3,97,3,29,3,7,3,0,3,89,3,7,3,19,3,0,3,7,3,59,3,79559,3,7,3,0,3,16061,3,7,3,19,3,0,3,7,3,1303,3,349,3,7,3,347] (.node 431 925565452286 [1723,27583] [3,0,3,5,3,0,3,5,3,7,3,5,3,43,3,5,3,541,3,5,3,7,3,5,3,103,3,5,3,229] (.node 383 210556476719102 [1531,98047,1568767,25100287,105278238359551] [3,0,3,11,3,127,3,0,3,173,3,0,3,11,3,0,3,131,3,127,3,29,3,11,3,29959,3,77617,3,59,3,571,3,11,3,83,3,0] (.node 381 99876862 [761,1523,48767,195071,780287,49938431] [0,0,11,5,73,37,0,5,0,13,0,5,11,73,23,5,0] .nil .nil) (.node 421 28930899705854 [53887,862207,3448831,55181311,220725247] [29,3,7,3,19,3,0,3,7,3,0,3,0,3,7,3,0,3,0,3,7,3,19,3,38921,3,7,3,29,3,346169,3,7,3,74201] .nil .nil)) (.node 563 302258323454 [2251,9007,9224191,36896767,147587071,590348287] [3,0,3,0,3,137,3,101,3,13,3,43,3,0,3,0,3,0,3,0,3,13,3,1019,3,43,3,367] (.node 487 8366596292606 [15583,261456134143] [7,3,5,3,0,3,5,3,23,3,5,3,7,3,5,3,47,3,5,3,19,3,5,3,7,3,5,3,0,3,5,3,23911] .nil .nil) .nil)) (.node 1457 12515534700542 [5827,23311,1491967] [3,0,3,0,3,7,3,23,3,0,3,7,3,3079,3,11,3,7,3,71,3,28619,3,7,3,11,3,479,3,7,3,104527] (.node 991 259784702 [7927,2029567] [7,3,0,3,19,3,7,3,67,3,0,3,7,3,37,3,227] (.node 863 463319597054 [13807,14478737407] [3,7,3,0,3,11,3,7,3,17,3,23,3,7,3,11,3,17,3,7,3,103993,3,0,3,7,3,79] .nil .nil) (.node 1097 2355789561854 [17551,70207,1123327,17973247,71892991] [3,41,3,0,3,0,3,73,3,0,3,2087,3,0,3,0,3,23,3,29,3,41,3,613,3,73,3,246731,3,61] .nil .nil)) (.node 1523 13082470383614 [6091,24952831,25551699967] [3,0,3,7,3,11,3,31,3,7,3,107,3,0,3,7,3,31,3,67,3,7,3,0,3,11,3,7,3,71,3,449] (.node 1461 5984254 [5843,46751,93503] [23,0,13,5,0,0,43,5,73,59,113] .nil .nil) .nil)))
private def wTree2 : Cache := .node 283 19447611916286 [579583] [5,3,31,3,5,3,11,3,5,3,0,3,5,3,167,3,5,3,14401,3,5,3,31,3,5,3,11,3,5,3,149,3,5,3,59] wTree0 wTree1
private def wTree3 : Cache := (.node 2547 163006 [40751] [11,61,5,0,149] (.node 1951 2094870298622 [15607,249727,3995647,255721471,4091543551,16366174207,261858787327,1047435149311] [47,3,0,3,149,3,0,3,967,3,0,3,19,3,3109,3,0,3,7417,3,0,3,0,3,29,3,0,3,0] (.node 1723 1806696446 [220543] [5,3,7,3,5,3,0,3,5,3,277,3,5,3,7,3,5,3,233] (.node 1643 14113262534654 [6571,6729727,26918911,110259863551] [3,0,3,97,3,71,3,11,3,19,3,0,3,0,3,863,3,11,3,587,3,103,3,337,3,0,3,11,3,137359,3,5939] .nil .nil) (.node 1739 239006340087806 [27823,445183,113967103,119503170043903] [3,5,3,0,3,5,3,0,3,5,3,2543,3,5,3,0,3,5,3,11,3,5,3,9781,3,5,3,1361,3,5,3,1223,3,5,3,0] .nil .nil)) (.node 2253 2362441726 [9011,288383,9228287,590610431] [5,0,67,11,5,19,0,83,5,13,1697,0,5,11,571,37,5,0,349] (.node 1971 252286 [7883,15767,126143] [7,0,0,5,59,0] .nil .nil) (.node 2491 10698763534334 [19927,5101567,81625087,334336360447,5349381767167] [17,3,0,3,79,3,61,3,13,3,0,3,59,3,0,3,17,3,101,3,13,3,5749,3,17,3,0,3,263,3,0] .nil .nil))) (.node 3429 230116294654 [6857,27431,877823,7022591,57529073663] [0,5,0,83,179,5,11,0,43,5,0,103,4271,5,283,29,11,5,1399,61,23,5,43,0,67] (.node 3061 52587579572222 [6121,26293789786111] [0,3,47,3,7,3,13,3,661,3,7,3,83,3,887,3,7,3,13,3,23,3,7,3,43,3,157,3,7,3,13,3,0] (.node 2867 6012534782 [11467,183487,46972927,751566847,3006267391] [3,0,3,7,3,0,3,19,3,7,3,29,3,0,3,7,3,0,3,0] .nil .nil) (.node 3391 233027745611774 [6781,27127,1736191,111116287,1777860607,113783078911,455132315647,7282117050367,29128468201471] [0,3,0,3,13,3,37,3,0,3,47,3,17,3,0,3,13,3,0,3,17,3,647,3,0,3,0,3,13,3,0,3,0,3,211] .nil .nil)) (.node 3869 2077153558526 [990463,4056940543] [3,5,3,103,3,5,3,0,3,5,3,157,3,5,3,101,3,5,3,0,3,5,3,179,3,5,3,664847] (.node 3431 460501024766 [13723] [3,0,3,5,3,7,3,5,3,281,3,5,3,1867,3,5,3,7,3,5,3,9677,3,5,3,307] .nil .nil) .nil)))
private def wTree4 : Cache := (.node 6143 13191992049662 [24571,1572607,25161727,100646911] [3,0,3,7,3,11,3,0,3,7,3,0,3,0,3,7,3,839,3,29,3,7,3,797,3,11,3,7,3,1457891] (.node 5969 820373113274366 [1602291236863,410186556637183] [3,5,3,43,3,5,3,37,3,5,3,23,3,5,3,8819,3,5,3,29,3,5,3,432713,3,5,3,0,3,5,3,43,3,5,3,0] (.node 4453 74708942846 [569983] [5,3,7,3,5,3,0,3,5,3,127,3,5,3,7,3,5,3,67,3,5,3,859] (.node 3967 16638803966 [7933,126943,2031103,519962623] [0,3,5,3,0,3,5,3,0,3,5,3,11,3,5,3,0,3,5,3,353] .nil .nil) (.node 4699 1291651284729854 [9397,37591,153976831] [0,3,0,3,7,3,13,3,11,3,7,3,211,3,0,3,7,3,11,3,26489,3,7,3,521,3,5153,3,7,3,13,3,223,3,7,3,241] .nil .nil)) (.node 6121 25673334782 [12241,783487,12535807,3209166847] [0,3,23,3,13,3,0,3,379,3,0,3,233,3,16979,3,13,3,0,3,21227] (.node 6007 6449967136766 [49209343,3224983568383] [41,3,5,3,19,3,5,3,7,3,5,3,0,3,5,3,53,3,5,3,7,3,5,3,37,3,5,3,0] .nil .nil) .nil)) (.node 7873 8255438846 [62983,16123903] [5,3,0,3,5,3,11,3,5,3,0,3,5,3,17,3,5,3,283] (.node 6857 877694 [27427,438847] [3,0,3,7,3,0] (.node 6781 1863947086987262 [216991,55549951] [71,3,17,3,0,3,109,3,13,3,17,3,0,3,163,3,659,3,17,3,13,3,10181,3,461,3,17,3,742607,3,211,3,13,3,17,3,61] .nil .nil) (.node 7747 519892369406 [15493,63463423] [0,3,5,3,157,3,5,3,41,3,5,3,0,3,5,3,2137,3,5,3,10369,3,5,3,727] .nil .nil)) (.node 8191 36024398972452862 [16381,262111,1048447,1125762467889151,18012199486226431] [0,3,7,3,0,3,0,3,7,3,1531,3,11,3,7,3,19,3,33601,3,7,3,11,3,23,3,7,3,503,3,587,3,7,3,19,3,0,3,7,3,0] (.node 7933 519897086 [63463,1015423] [5,3,0,3,5,3,0,3,5,3,7,3,5,3,67] .nil .nil) .nil)))
private def wTree5 : Cache := .node 3937 16512974846 [7873,32251903] [0,3,5,3,11,3,5,3,23,3,5,3,0,3,5,3,13,3,5,3,16553] wTree3 wTree4
private def wTree6 : Cache := .node 1531 26302379720702 [3061,48991,195967,3135487,3210739711,51371835391] [0,3,37,3,0,3,0,3,11,3,0,3,563,3,23,3,67,3,11,3,0,3,547,3,0,3,2099,3,11,3,2056381,3,331] wTree2 wTree5
private def wTree7 : Cache := (.node 13807 3795239261175806 [28955377663,118601226911743] [53,3,5,3,61,3,5,3,11,3,5,3,19,3,5,3,1229,3,5,3,0,3,5,3,62969,3,5,3,11,3,5,3,0,3,5,3,197] (.node 10341 5421662206 [20681,82727,661823,5294591] [0,7,0,5,7,0,13,5,0,11,7,5,1237,7,977,5,7,191] (.node 9397 630621995006 [18793,4811263] [0,3,5,3,13,3,5,3,0,3,5,3,31,3,5,3,13,3,5,3,283,3,5,3,4733] (.node 9343 10272737138311166 [306151423] [5,3,41,3,5,3,331,3,5,3,19,3,5,3,0,3,5,3,1129,3,5,3,41,3,5,3,983,3,5,3,479,3,5,3,239,3,5,3,1650317] .nil .nil) (.node 9917 5324148834302 [39667,634687,2538751,649920511,2599682047,41594912767,2662074417151] [3,0,3,101,3,0,3,0,3,709,3,3221,3,29,3,0,3,0,3,23,3,0,3,62201,3,449,3,0] .nil .nil)) (.node 13567 910465957886 [455232978943] [43,3,5,3,191,3,5,3,7,3,5,3,331,3,5,3,463,3,5,3,7,3,5,3,0] (.node 12241 841195114725374 [24481,97927,391711,1566847,100278271,1604452351,6417809407] [0,3,0,3,0,3,0,3,13,3,1307,3,0,3,47,3,0,3,0,3,13,3,29,3,53,3,37,3,445447,3,18899,3,13,3,1301] .nil .nil) (.node 13723 943037379248126 [471518689624063] [5,3,311,3,5,3,139,3,5,3,11,3,5,3,223,3,5,3,179,3,5,3,191,3,5,3,313,3,5,3,11,3,5,3,0] .nil .nil))) (.node 15607 16757888647166 [499423] [7,3,5,3,0,3,5,3,59,3,5,3,7,3,5,3,89,3,5,3,16661,3,5,3,7,3,5,3,5119] (.node 15493 16245587966 [1983103] [5,3,41,3,5,3,0,3,5,3,7,3,5,3,19,3,5,3,79] (.node 14207 30509300187134 [56827,909247,3636991,14897119231,15254650093567] [3,0,3,7,3,0,3,0,3,7,3,383,3,10223,3,7,3,23,3,0,3,7,3,44089,3,3929,3,7,3,0] .nil .nil) (.node 15583 16339959806 [1994623] [5,3,7,3,5,3,0,3,5,3,139,3,5,3,7,3,5,3,89] .nil .nil)) (.node 18021 295256062 [144167,576671,1153343] [23,11,0,5,0,0,311,5,193,19,71,5,4993] (.node 16381 4502774993649662 [33548287] [181,3,7,3,19,3,233,3,7,3,0,3,1381,3,7,3,7247,3,11,3,7,3,19,3,18719,3,7,3,11,3,559201,3,7,3,5416303,3,8338021] .nil .nil) .nil)))
private def wTree8 : Cache := (.node 23363 3135728779262 [1495231,6124470271,1567864389631] [3,113,3,7,3,0,3,179,3,7,3,89,3,1873,3,7,3,0,3,163,3,7,3,19853,3,0] (.node 20513 43018878974 [82051,21005311,1344339967] [3,0,3,11,3,13,3,83,3,0,3,3209,3,11,3,0,3,13,3,1607] (.node 19927 326483966 [10202623,163241983] [11,3,5,3,13,3,5,3,0,3,5,3,0] (.node 18793 315294220286 [150343] [5,3,0,3,5,3,97,3,5,3,257,3,5,3,16699,3,5,3,53,3,5,3,71] .nil .nil) (.node 20257 5310251006 [10371583,165945343,2655125503] [11,3,5,3,19,3,5,3,0,3,5,3,0,3,5,3,0] .nil .nil)) (.node 23311 1564374728702 [745951] [23,3,7,3,0,3,59,3,7,3,13,3,12107,3,7,3,14897,3,11,3,7,3,13,3,1787] (.node 23281 390590365694 [186247,2979967,762871807,195295182847] [101,3,0,3,13,3,0,3,1579,3,157,3,17,3,0,3,13,3,47,3,17,3,0] .nil .nil) .nil)) (.node 27583 30327829228945406 [220663,3530623,15163914614472703] [5,3,0,3,5,3,0,3,5,3,11,3,5,3,197,3,5,3,37,3,5,3,1277,3,5,3,463,3,5,3,11,3,5,3,23,3,5,3,0] (.node 24571 26382910357502 [49141,786271,206116487167] [0,3,7,3,0,3,11,3,7,3,2213,3,47,3,7,3,11,3,8039,3,7,3,0,3,29,3,7,3,3491] (.node 24481 6571568398334 [12534271,200548351,802193407] [11,3,151,3,7,3,37,3,0,3,7,3,0,3,0,3,7,3,22147,3,11,3,7,3,233,3,59] .nil .nil) (.node 27127 1820462153726 [] [227,3,5,3,7,3,5,3,31,3,5,3,179,3,5,3,7,3,5,3,29,3,5,3,103] .nil .nil)) (.node 31231 130992308222 [] [7,3,13,3,97,3,7,3,11,3,19,3,7,3,13,3,149,3,7,3,1571] (.node 30733 125882366 [245863,3933823,62941183] [5,3,0,3,5,3,0,3,5,3,0] .nil .nil) .nil)))
private def wTree9 : Cache := .node 18541 5096511272648702 [2373247,9492991,151887871,607551487,2430205951,155533180927,2488530894847,9954123579391,2548255636324351] [11,3,23,3,29,3,0,3,0,3,11,3,0,3,0,3,0,3,3011,3,11,3,0,3,23,3,0,3,0,3,11,3,29,3,229,3,0] wTree7 wTree8
private def wTree10 : Cache := (.node 53887 57860725669886 [107773] [0,3,5,3,19,3,5,3,7,3,5,3,107,3,5,3,1021,3,5,3,7,3,5,3,43,3,5,3,61927] (.node 45811 196756746797054 [91621,5863807,93820927,96072630271] [0,3,11,3,23,3,0,3,2381,3,0,3,11,3,53,3,19,3,36683,3,0,3,11,3,337,3,23,3,43283,3,71] (.node 35687 4677566462 [570991] [3,11,3,0,3,7,3,839,3,47,3,7,3,17,3,509] (.node 35551 596446806014 [284407,72808447,74555850751] [97,3,0,3,11,3,23,3,29,3,0,3,67,3,11,3,19,3,74297,3,0,3,109] .nil .nil) (.node 35941 37686870014 [71881,4600447,294428671,1177714687,4710858751] [0,3,19,3,29,3,0,3,4003,3,293,3,0,3,0,3,0,3,241] .nil .nil)) (.node 49141 211058987892734 [1572511,6290047,25764036607,412224585727,1648898342911] [29,3,7,3,0,3,0,3,7,3,67,3,37,3,7,3,191,3,0,3,7,3,0,3,0,3,7,3,29,3,113] (.node 48991 210414742798334 [25083391,102741573631] [13,3,349,3,29,3,11,3,0,3,23,3,13,3,53,3,11,3,104891,3,0,3,193,3,13,3,11,3,4651,3,23929] .nil .nil) .nil)) (.node 63487 4063166 [] [7,3,5,3,1051] (.node 54823 14034686 [] [5,3,17,3,5,3,349] (.node 54737 1836668944382 [218947,896811007,14348976127] [3,0,3,7,3,43,3,19,3,7,3,157,3,0,3,7,3,0,3,11,3,7,3,13577] .nil .nil) (.node 62999 33822330585086 [16127743,16911165292543] [3,5,3,397,3,5,3,0,3,5,3,13,3,5,3,1223,3,5,3,199,3,5,3,13,3,5,3,0] .nil .nil)) (.node 71957 2414476263422 [4605247,18420991,1207238131711] [3,17,3,7,3,0,3,0,3,7,3,89,3,59,3,7,3,17,3,2719,3,7,3,0] (.node 71581 18764529662 [2290591,9162367,146597887] [239,3,41,3,0,3,0,3,31,3,0,3,109,3,19,3,313] .nil .nil) .nil)))
private def wTree11 : Cache := (.node 94891 6368027213822 [3036511,194336767,49750212607] [173,3,73,3,0,3,23,3,3709,3,0,3,907,3,661,3,4567,3,0,3,37,3,29,3,131] (.node 80719 84640006142 [645751,10332031] [23,3,0,3,7,3,0,3,3691,3,7,3,20921,3,8081,3,7,3,151] (.node 75181 5045311504382 [2405791,9623167,39416496127] [53,3,7,3,0,3,0,3,7,3,13,3,11,3,7,3,223,3,0,3,7,3,11,3,61] (.node 74167 4977263116286 [607576063,155539472383] [19,3,5,3,7,3,5,3,41,3,5,3,0,3,5,3,7,3,5,3,0,3,5,3,937] .nil .nil) (.node 77221 323888349182 [617767,2471071,39537151,2530377727,161944174591] [7,3,0,3,0,3,7,3,0,3,283,3,7,3,0,3,499,3,7,3,0] .nil .nil)) (.node 91697 48075636734 [366787] [3,0,3,7,3,37,3,43,3,7,3,17,3,29,3,7,3,39581] (.node 91621 24594324914174 [732967,3074290614271] [23,3,0,3,17,3,47,3,11,3,31,3,17,3,25153,3,83,3,11,3,17,3,19,3,0,3,339223] .nil .nil) .nil)) (.node 125779 8440885805054 [1006231,16099711] [107,3,0,3,223,3,0,3,19,3,47,3,541,3,41,3,163,3,121559,3,23339,3,18979,3,83] (.node 97927 410735607806 [50138623,205367803903] [7,3,5,3,13,3,5,3,0,3,5,3,7,3,5,3,13,3,5,3,0] (.node 95377 6400642121726 [190753] [0,3,5,3,7,3,5,3,281,3,5,3,11,3,5,3,7,3,5,3,1865389,3,5,3,433] .nil .nil) (.node 98047 1684434633883646 [] [157,3,5,3,17,3,5,3,53,3,5,3,17,3,5,3,97973,3,5,3,17,3,5,3,102562939,3,5,3,17,3,5,3,73] .nil .nil)) (.node 131071 36028522141057022 [4194271,67108351,68718952447,1099503239167] [11,3,13,3,0,3,71,3,0,3,11,3,8941,3,13,3,61,3,0,3,11,3,0,3,311,3,13,3,37,3,11,3,367,3,1571,3,163] (.node 126943 34076002091006 [16248703,259979263,4159668223] [5,3,211,3,5,3,0,3,5,3,0,3,5,3,0,3,5,3,822587,3,5,3,163,3,5,3,251] .nil .nil) .nil)))
private def wTree12 : Cache := .node 72187 302774222846 [36959743] [59,3,5,3,13,3,5,3,0,3,5,3,401,3,5,3,13,3,5,3,44279] wTree10 wTree11
private def wTree13 : Cache := .node 31463 1030979582 [503407,515489791] [3,11,3,0,3,71,3,13,3,17,3,11,3,0] wTree9 wTree12
private def wTree14 : Cache := .node 9271 39818641801214 [18541,74167,303792127,19909320900607] [0,3,0,3,241,3,523,3,19,3,13,3,41,3,0,3,571,3,31,3,23,3,13,3,47,3,19,3,31,3,0] wTree6 wTree13
private def wTree15 : Cache := (.node 220663 231381925886 [] [5,3,97,3,5,3,821,3,5,3,7,3,5,3,127,3,5,3,61] (.node 194911 12773687294 [24948607] [457,3,113,3,313,3,0,3,11,3,13,3,1777,3,7741] (.node 150343 9852878846 [1202743] [5,3,0,3,5,3,7,3,5,3,11,3,5,3,199] (.node 149503 40131905978366 [1254122061823] [5,3,23,3,5,3,7,3,5,3,839,3,5,3,71,3,5,3,7,3,5,3,0,3,5,3,61] .nil .nil) (.node 159377 1336951177214 [] [3,13,3,11,3,7,3,1889,3,373,3,7,3,11,3,139,3,7,3,19,3,251] .nil .nil)) (.node 218821 229450448894 [437641] [0,3,7,3,113,3,269,3,7,3,3769,3,97,3,7,3,7283,3,727] (.node 216991 14562019508222 [433981,6943711,444397567,1820252438527] [0,3,137,3,0,3,1913,3,13,3,0,3,151,3,641,3,23,3,787,3,13,3,0,3,1283] .nil .nil) (.node 218947 235092551139326 [7006303,1793613823,28697821183,7346642223103] [19,3,5,3,0,3,5,3,7,3,5,3,0,3,5,3,0,3,5,3,7,3,5,3,0,3,5,3,271] .nil .nil))) (.node 249727 1047430955006 [127860223,2045763583] [19,3,5,3,7,3,5,3,0,3,5,3,0,3,5,3,7,3,5,3,59] (.node 222259 14565965822 [444517,1778071] [0,3,0,3,7,3,59,3,41,3,7,3,313,3,769] (.node 220853 474278206111742 [883411,14134591,226153471,3705298485247,237139103055871] [3,0,3,13,3,0,3,2251,3,0,3,1187,3,19,3,13,3,439,3,97,3,4397,3,0,3,1459,3,13,3,0] .nil .nil) (.node 223453 3748919246846 [28601983] [5,3,631,3,5,3,0,3,5,3,199,3,5,3,11,3,5,3,23,3,5,3,21193] .nil .nil)) (.node 253951 68169452486654 [507901,8126431,32505727,33285865471,8521181560831,34084726243327] [0,3,587,3,0,3,0,3,577,3,37,3,29,3,3089,3,0,3,23,3,7019,3,79,3,0,3,0] (.node 250897 4110696446 [8028703,128459263,2055348223] [337,3,5,3,0,3,5,3,0,3,5,3,0] .nil .nil) .nil)))
private def wTree16 : Cache := (.node 324413 170085842942 [1297651,5190607,5315182591] [3,0,3,0,3,103,3,43,3,11,3,19,3,0,3,773,3,73] (.node 303067 310340606 [155170303] [11,3,5,3,7,3,5,3,0] (.node 287687 9205982 [] [3,13,3,89] (.node 287633 2412840484862 [1150531,73634047,301605060607] [3,0,3,41,3,11,3,0,3,239,3,443,3,18671,3,11,3,1423,3,0,3,2243] .nil .nil) (.node 288721 4843934580734 [9239071] [97,3,839,3,0,3,479,3,29,3,13417,3,1193,3,181,3,59,3,263,3,23,3,239] .nil .nil)) (.node 316357 21230358888446 [632713,10123423,2591596543] [0,3,5,3,0,3,5,3,31,3,5,3,0,3,5,3,11,3,5,3,563,3,5,3,22853] (.node 316171 5180145662 [2529367] [367,3,0,3,7,3,83,3,31,3,7,3,1699] .nil .nil) .nil)) (.node 384977 12917684568062 [98554111,1576865791,25229852671,6458842284031] [3,167,3,1607,3,43,3,0,3,311,3,0,3,23,3,0,3,67,3,43,3,83,3,0] (.node 366787 96151011326 [11737183] [53,3,5,3,0,3,5,3,7,3,5,3,23,3,5,3,419] (.node 366427 6003539966 [11725663] [11,3,5,3,0,3,5,3,17,3,5,3,509] .nil .nil) (.node 379471 99476045822 [758941,777156607,3108626431] [0,3,7,3,19,3,61,3,7,3,0,3,0,3,7,3,37967] .nil .nil)) (.node 411661 431657844734 [3293287] [41,3,0,3,1759,3,11,3,607,3,28949,3,109,3,43,3,11,3,71] (.node 391711 1682385934483454 [783421,802224127,51342344191,52574560452607] [0,3,577,3,113,3,53,3,13,3,0,3,71789,3,37,3,0,3,73351,3,13,3,1462627,3,29,3,0,3,3623,3,61] .nil .nil) .nil)))
private def wTree17 : Cache := .node 262111 18012130766749694 [524221,549686607871,562879086460927] [0,3,13,3,137,3,761,3,41,3,5197,3,71,3,13,3,131,3,28627,3,0,3,61,3,23,3,13,3,41,3,0,3,175811,3,227] wTree15 wTree16
private def wTree18 : Cache := (.node 499651 2095688187902 [4093140991,65490255871] [181,3,53,3,29,3,5821,3,491,3,2797,3,0,3,19,3,0,3,1201,3,59] (.node 441659 226129406 [113064703] [3,5,3,11,3,5,3,0] (.node 435737 3655226884094 [1742947,6971791,1827613442047] [3,0,3,0,3,7,3,13,3,23,3,7,3,101,3,11,3,7,3,13,3,0] (.node 433981 29123971907582 [3471847,222198271,3555172351,14220689407] [283,3,0,3,7,3,3547,3,0,3,7,3,0,3,0,3,7,3,256049,3,1492807,3,7,3,677539] .nil .nil) (.node 439121 230225870846 [1756483,115112935423] [3,0,3,5,3,2111,3,5,3,7,3,5,3,10103,3,5,3,0] .nil .nil)) (.node 491363 16100982782 [1965451,7861807,2012622847,8050491391] [3,0,3,0,3,3229,3,11,3,37,3,0,3,0] (.node 445183 29175513086 [] [5,3,379,3,5,3,7,3,5,3,7703,3,5,3,4457] .nil .nil) (.node 499423 2145005451870206 [63926143] [5,3,7,3,5,3,0,3,5,3,13,3,5,3,7,3,5,3,41,3,5,3,13,3,5,3,7,3,5,3,8264819] .nil .nil))) (.node 507901 532572798974 [266286399487] [17,3,19,3,7,3,83,3,17,3,7,3,67,3,18671,3,7,3,0] (.node 503809 515900414 [16121887] [13,3,857,3,0,3,167,3,6079] (.node 499711 8584969609805822 [63963007,67070075076607,1073121201225727,4292484804902911] [53,3,317,3,7,3,0,3,9013,3,7,3,76831,3,23,3,7,3,54493,3,29,3,7,3,43,3,0,3,7,3,0,3,0] .nil .nil) (.node 507811 532478427134 [16249951,266239213567] [683,3,11,3,0,3,4027,3,71,3,29,3,11,3,13,3,53,3,0] .nil .nil)) (.node 524287 144114913197948926 [1048573,16777183,281474439839743] [0,3,5,3,0,3,5,3,7,3,5,3,59,3,5,3,20897,3,5,3,7,3,5,3,67,3,5,3,0,3,5,3,7,3,5,3,605221] (.node 524221 144096771256090622 [274842779647,70359751589887] [17,3,41,3,1447,3,29,3,17,3,43,3,37,3,73,3,17,3,0,3,1423,3,41,3,17,3,0,3,5779,3,2617067,3,17,3,29,3,48371] .nil .nil) .nil)))
private def wTree19 : Cache := (.node 648773 85035974654 [10380367] [3,1279,3,0,3,389,3,11,3,137,3,23,3,163,3,59] (.node 637649 83577929726 [] [3,5,3,1973,3,5,3,163,3,5,3,9473,3,5,3,2311] (.node 597943 160509101867006 [] [5,3,59,3,5,3,17,3,5,3,29,3,5,3,17,3,5,3,113,3,5,3,17,3,5,3,163] (.node 579583 2373971966 [4636663,1186985983] [5,3,0,3,5,3,7,3,5,3,0] .nil .nil) (.node 617737 2470946 [1235473] [0] .nil .nil)) (.node 648113 5309341694 [2654670847] [3,127,3,7,3,53,3,11,3,7,3,0] (.node 645751 41328062 [1291501,20664031] [0,3,7,3,0] .nil .nil) .nil)) (.node 758941 3108622334 [1517881,97144447] [0,3,7,3,59,3,0,3,7,3,829] (.node 740029 775976648702 [23680927] [859,3,821,3,0,3,17,3,23,3,41,3,499,3,17,3,79,3,139] (.node 648931 2658021374 [5191447,332252671,1329010687] [211,3,0,3,1597,3,11,3,0,3,0] .nil .nil) (.node 745951 782186315774 [381926911,1527707647] [73,3,463,3,13,3,11,3,0,3,0,3,17,3,6709,3,11,3,73] .nil .nil)) (.node 769907 413340673245182 [3079627,197096191,3153539071,12614156287,50456625151,807306002431] [3,0,3,43,3,37,3,0,3,2521,3,0,3,0,3,0,3,43,3,0,3,11071,3,4751,3,397,3,1487] (.node 762889 199986774014 [24412447,97649791,6249586687] [11,3,7,3,0,3,0,3,7,3,11,3,0,3,7,3,109] .nil .nil) .nil)))
private def wTree20 : Cache := .node 577459 9688154374142 [4730544127,4844077187071] [223,3,7,3,311,3,3637,3,7,3,347,3,0,3,7,3,47,3,523,3,7,3,0] wTree18 wTree19
private def wTree21 : Cache := .node 430657 1806306377726 [] [659,3,5,3,19,3,5,3,3373,3,5,3,11,3,5,3,109,3,5,3,823] wTree17 wTree20
private def wTree22 : Cache := (.node 868193 1820732686334 [3472771,910366343167] [3,0,3,7,3,61,3,47,3,7,3,13,3,97,3,7,3,359,3,0] (.node 786271 52765753606142 [1610283007,103058112511,26382876803071] [89,3,13,3,2531,3,23,3,11,3,0,3,19,3,13,3,0,3,11,3,137,3,89,3,0] (.node 783421 3285905833982 [6267367,410738229247] [29,3,0,3,7,3,1777,3,2269,3,7,3,19,3,4909,3,7,3,0,3,199] (.node 777367 796023806 [1554733,398011903] [0,3,5,3,17,3,5,3,0] .nil .nil) (.node 783487 52578922528766 [] [373,3,5,3,17,3,5,3,97,3,5,3,17,3,5,3,43,3,5,3,17,3,5,3,1231] .nil .nil)) (.node 861187 14109687806 [1722373,27557983,7054843903] [0,3,5,3,0,3,5,3,21647,3,5,3,0] (.node 842227 56520897200126 [26951263,110392377343,28260448600063] [157,3,5,3,0,3,5,3,7,3,5,3,41,3,5,3,0,3,5,3,7,3,5,3,0] .nil .nil) (.node 862207 226022391806 [1724413,113011195903] [0,3,5,3,89,3,5,3,13,3,5,3,23,3,5,3,0] .nil .nil))) (.node 990391 1038500233214 [507080191,8113283071,32453132287,519250116607] [11,3,41,3,1153,3,181,3,0,3,11,3,0,3,0,3,71,3,0] (.node 905833 14493326 [7246663] [5,3,0] (.node 871427 1827514875902 [223085311,228439359487] [3,1619,3,7,3,19,3,0,3,7,3,131,3,23,3,7,3,0,3,461051] .nil .nil) (.node 982673 128800915454 [64400457727] [3,359,3,197,3,11927,3,13,3,4243,3,293,3,3593,3,0] .nil .nil)) (.node 1006729 1030890494 [2013457,128861311,515445247] [0,3,31,3,71,3,0,3,0] (.node 999241 261945032702 [31975711,511611391] [37,3,17,3,0,3,29,3,0,3,17,3,23,3,47,3,22303] .nil .nil) .nil)))
private def wTree23 : Cache := (.node 1202743 322858865655806 [9621943,161429432827903] [5,3,0,3,5,3,829,3,5,3,631,3,5,3,653,3,5,3,71,3,5,3,163,3,5,3,0] (.node 1149781 75352047614 [36792991,37676023807] [11,3,241,3,0,3,19,3,37,3,11,3,107,3,0] (.node 1048573 17592135712766 [2147477503,8796067856383] [5,3,7,3,5,3,13,3,5,3,0,3,5,3,7,3,5,3,13,3,5,3,0] (.node 1048447 1125761394147326 [2096893,8588877823,137422045183] [0,3,5,3,29,3,5,3,7,3,5,3,0,3,5,3,0,3,5,3,7,3,5,3,149,3,5,3,308813] .nil .nil) (.node 1130989 74120495102 [9047911,36191647] [31,3,0,3,0,3,4133,3,11,3,13,3,197,3,59] .nil .nil)) (.node 1195813 320998607945726 [153064063,10031206498303] [5,3,541,3,5,3,0,3,5,3,347,3,5,3,433,3,5,3,19,3,5,3,0,3,5,3,7121] (.node 1186561 79628760776702 [9720307711,155524923391,9953595097087,39814380388351] [41,3,71,3,257,3,313,3,11,3,883,3,0,3,61,3,0,3,11,3,41,3,0,3,0] .nil .nil) .nil)) (.node 1454671 97621318303742 [186197887,190666637311,12202664787967] [67,3,7,3,83,3,0,3,7,3,17,3,463,3,7,3,0,3,17,3,7,3,0,3,131] (.node 1274969 167112736766 [20399503,326392063] [3,5,3,0,3,5,3,0,3,5,3,11,3,5,3,109] (.node 1235483 632567294 [4941931,79070911] [3,0,3,7,3,0,3,3449] .nil .nil) (.node 1297493 42516250622 [20759887] [3,43,3,0,3,7,3,109,3,129509,3,7,3,193] .nil .nil)) (.node 1465201 96023412734 [2930401,11721607] [0,3,0,3,269,3,109,3,887,3,107,3,127,3,1019] (.node 1456309 5825234 [2912617] [0] .nil .nil) .nil)))
private def wTree24 : Cache := .node 1040257 1116967448608766 [136348565503] [71,3,5,3,887,3,5,3,7,3,5,3,29,3,5,3,0,3,5,3,7,3,5,3,1949,3,5,3,2903] wTree22 wTree23
private def wTree25 : Cache := (.node 1699981 111409954814 [3399961,54399391,55704977407] [0,3,17,3,0,3,11,3,41,3,17,3,19,3,0] (.node 1572511 105529426837502 [50320351,201281407] [11,3,13,3,0,3,0,3,1493,3,11,3,109,3,13,3,5347,3,71,3,11,3,251,3,59] (.node 1566847 105149322231806 [] [79,3,5,3,7,3,5,3,71,3,5,3,11,3,5,3,7,3,5,3,17,3,5,3,59] (.node 1554607 407530897406 [3109213] [0,3,5,3,11,3,5,3,311,3,5,3,17,3,5,3,149] .nil .nil) (.node 1568767 411242856446 [50200543,205621428223] [7,3,5,3,0,3,5,3,11,3,5,3,7,3,5,3,0] .nil .nil)) (.node 1572861 6291442 [3145721] [0] (.node 1572607 25765593086 [12882796543] [761,3,5,3,4099,3,5,3,7,3,5,3,0] .nil .nil) .nil)) (.node 1742821 7309921091582 [3485641,892324351] [0,3,17,3,31,3,61,3,0,3,13,3,137,3,19,3,101,3,17,3,64033] (.node 1728511 453118787582 [55312351,226559393791] [37,3,7,3,0,3,17,3,7,3,1699,3,509,3,7,3,0] (.node 1723009 451676471294 [] [691,3,7,3,17,3,43,3,7,3,13,3,17,3,7,3,103123] .nil .nil) (.node 1736191 116513805697022 [222232447] [11,3,17,3,7,3,0,3,163,3,7,3,41,3,23,3,7,3,17,3,11,3,7,3,681979] .nil .nil)) (.node 1756483 7194554366 [] [5,3,7,3,5,3,67,3,5,3,467] (.node 1753489 7531177908895742 [897786367,3591145471,229833310207,3677332963327,235349309652991] [199,3,947,3,37,3,4621,3,0,3,0,3,421,3,163,3,0,3,191,3,0,3,104149,3,25301,3,0,3,3847,3,18947] .nil .nil) .nil)))
private def wTree26 : Cache := (.node 2405791 10090618814462 [4811581,1231764991,19708239871] [0,3,37,3,13,3,17,3,0,3,419,3,0,3,17,3,13,3,101627,3,151] (.node 2300681 18405446 [] [3,1427] (.node 2080387 2233798532005886 [66572383,17042530303] [113,3,5,3,0,3,5,3,7,3,5,3,0,3,5,3,31,3,5,3,7,3,5,3,4007,3,5,3,113] (.node 2031103 133110366206 [16248823] [5,3,0,3,5,3,7,3,5,3,79,3,5,3,317] .nil .nil) (.node 2096893 8588873726 [] [5,3,7,3,5,3,13,3,5,3,21407] .nil .nil)) (.node 2373247 159265910161406 [4746493] [0,3,5,3,7,3,5,3,59,3,5,3,241,3,5,3,7,3,5,3,1877,3,5,3,1279] (.node 2302577 1207213490174 [9431355391,37725421567] [3,19,3,7,3,2027,3,35753,3,7,3,0,3,0,3,7,3,131] .nil .nil) .nil)) (.node 3135487 210418970656766 [100335583] [23,3,5,3,0,3,5,3,461,3,5,3,107,3,5,3,251,3,5,3,19,3,5,3,8513] (.node 3079627 50456608766 [] [17,3,5,3,127,3,5,3,17,3,5,3,3571] (.node 2530729 663415422974 [20245831,5182932991,331707711487] [29,3,0,3,809,3,13,3,2663,3,0,3,78809,3,797,3,0] .nil .nil) (.node 3120517 818024808446 [6241033] [0,3,5,3,103,3,5,3,7,3,5,3,6091,3,5,3,127703] .nil .nil)) (.node 3471847 56882741246 [111099103] [167,3,5,3,0,3,5,3,7,3,5,3,67] (.node 3399961 222819844094 [6799921,6963120127] [0,3,41,3,163,3,13,3,47,3,0,3,1321,3,349529] .nil .nil) .nil)))
private def wTree27 : Cache := .node 1994623 8169975806 [255311743,4084987903] [5,3,7,3,5,3,0,3,5,3,0] wTree25 wTree26
private def wTree28 : Cache := .node 1467857 769579810814 [24049369087,384789905407] [3,29,3,67,3,2039,3,331,3,61,3,13,3,0,3,41,3,0] wTree24 wTree27
private def wTree29 : Cache := .node 770047 826831670345726 [100931600383,1614905606143] [271,3,5,3,29,3,5,3,367,3,5,3,577,3,5,3,0,3,5,3,0,3,5,3,19,3,5,3,7052429] wTree21 wTree28
private def wTree30 : Cache := .node 143867 308952029986814 [36829951,589279231,154476014993407] [3,17,3,11,3,37,3,0,3,17,3,0,3,11,3,13,3,17,3,3319,3,498013,3,11,3,17,3,13,3,0] wTree14 wTree29
private def wTree31 : Cache := (.node 4063201 4260575051774 [8126401] [0,3,29,3,7,3,173,3,67,3,7,3,19,3,11,3,7,3,97] (.node 3533507 463143829502 [14473244671,57892978687] [3,293,3,37,3,1487,3,13,3,3347,3,0,3,0,3,103] (.node 3503041 14348455934 [112097311] [29,3,23,3,0,3,6959,3,449,3,89] (.node 3485641 14619837988862 [1784648191,7138592767,456869937151] [29,3,211,3,31,3,19,3,0,3,0,3,431,3,31,3,0,3,73,3,59] .nil .nil) (.node 3530321 1850904936446 [225940543,925452468223] [3,11,3,5,3,0,3,5,3,7,3,5,3,388373,3,5,3,0] .nil .nil)) (.node 3995647 16758958194686 [] [2647,3,5,3,23,3,5,3,659,3,5,3,11,3,5,3,643,3,5,3,9137] (.node 3933751 64450576382 [2014080511,8056322047] [19,3,433,3,37,3,11,3,0,3,0,3,2357] .nil .nil) (.node 4026833 527805054974 [16107331,263902527487] [3,0,3,41,3,19,3,37,3,47,3,269,3,179,3,0] .nil .nil))) (.node 4746493 20386032205692926 [607551103] [5,3,173,3,5,3,0,3,5,3,149,3,5,3,19,3,5,3,401,3,5,3,269,3,5,3,48611,3,5,3,83] (.node 4634551 4745780222 [148305631,2372890111] [241,3,97,3,0,3,40819,3,0] (.node 4194271 1125891048472574 [33554167,137437872127] [7,3,0,3,229,3,7,3,31,3,43,3,7,3,0,3,19,3,7,3,20333,3,31013,3,7,3,3229] .nil .nil) (.node 4636663 1186985726 [593492863] [5,3,13,3,5,3,0] .nil .nil)) (.node 4849627 1271300620286 [635650310143] [19,3,5,3,157,3,5,3,11,3,5,3,107,3,5,3,0] (.node 4811581 315331772414 [9623161,153970591] [0,3,61,3,0,3,29,3,13,3,173,3,59,3,2887] .nil .nil) .nil)))
private def wTree32 : Cache := (.node 6946763 58273671675902 [7113485311] [3,409,3,1103,3,4273,3,31,3,0,3,41,3,83,3,367,3,31,3,23,3,157] (.node 6273923 52629480669182 [100382767,25697988607,26314740334591] [3,23,3,0,3,29,3,157,3,19,3,0,3,173,3,47,3,83,3,4649,3,0] (.node 6160337 807447691262 [1577046271] [3,17,3,487,3,7,3,0,3,17,3,7,3,109,3,816691] (.node 6152191 412866549121022 [49217527,196870111,12599687167,806379978751,51608318640127] [19,3,0,3,0,3,13,3,1123,3,0,3,337,3,23,3,0,3,13,3,1187,3,0,3,881] .nil .nil) (.node 6267367 1642952654846 [200555743] [449,3,5,3,0,3,5,3,7,3,5,3,11,3,5,3,1987] .nil .nil)) (.node 6943711 465984557154302 [13887421,14220720127,910126088191,3640504352767,58248069644287] [0,3,421,3,47,3,41,3,13,3,0,3,857,3,101,3,0,3,0,3,13,3,0,3,3217] (.node 6290047 402563006 [12580093] [0,3,5,3,971] .nil .nil) .nil)) (.node 7068833 15180203277942782 [7238484991] [3,7,3,23,3,211,3,7,3,0,3,29,3,7,3,79861,3,1777,3,7,3,14779,3,1987,3,7,3,798223,3,89] (.node 6971791 114225823742 [223097311] [229,3,7,3,0,3,29,3,7,3,35977,3,191] (.node 6962521 28518486014 [222800671,891202687,14259243007] [13,3,967,3,0,3,0,3,331,3,0] .nil .nil) (.node 7026641 3683983556606 [] [3,43,3,5,3,173,3,5,3,89,3,5,3,23,3,5,3,870173] .nil .nil)) (.node 7995391 33535100452862 [15990781,255852511,16374560767,4191887556607,16767550226431] [0,3,619,3,0,3,11,3,101,3,0,3,53,3,17,3,11,3,0,3,0] (.node 7995331 2095928049662 [255850591] [223,3,7,3,0,3,13,3,7,3,10267,3,74381,3,7,3,1103] .nil .nil) .nil)))
private def wTree33 : Cache := .node 6151441 1574768894 [49211527] [541,3,0,3,7,3,571] wTree31 wTree32
private def wTree34 : Cache := (.node 10198577 334186971134 [41773371391] [3,89,3,7,3,13,3,11,3,7,3,0,3,367] (.node 9492991 622132658174 [311066329087] [7,3,439,3,47,3,7,3,11,3,31,3,7,3,0] (.node 9047911 9265060862 [18095821,1158132607,4632530431] [0,3,271,3,163,3,0,3,0] (.node 8126431 136338888196094 [16252861,65011447,260045791,266286891007,1065147564031,4260590256127] [0,3,0,3,0,3,2063,3,151,3,337,3,47,3,0,3,0,3,0,3,23,3,1076443] .nil .nil) (.node 9119683 153002891542526 [72957463,1167319423,18677110783] [5,3,0,3,5,3,0,3,5,3,0,3,5,3,4679,3,5,3,103,3,5,3,107] .nil .nil)) (.node 9623161 10090615668734 [76985287,1231764607,78832934911] [1571,3,0,3,7,3,0,3,113,3,7,3,0,3,829,3,7,3,313] (.node 9568183 627060441086 [] [5,3,4987,3,5,3,359,3,5,3,7,3,5,3,12457] .nil .nil) (.node 9698107 40676808982526 [19396213,310339423] [0,3,5,3,0,3,5,3,2683,3,5,3,19,3,5,3,41,3,5,3,67] .nil .nil))) (.node 12302131 12899719315454 [] [11,3,2731,3,7,3,997,3,167,3,7,3,23,3,353,3,7,3,1319] (.node 11737169 393834039083006 [187794703,12307313721343] [3,5,3,0,3,5,3,11,3,5,3,1051,3,5,3,3049,3,5,3,0,3,5,3,1429] (.node 10379851 680253915134 [83038807] [37,3,0,3,17,3,419,3,19,3,421,3,17,3,54403] .nil .nil) (.node 12051157 771274046 [24102313,385637023] [0,3,5,3,0] .nil .nil)) (.node 12451969 816052240382 [99615751,102006530047] [47,3,0,3,857,3,19,3,11,3,101,3,0,3,72101] (.node 12319217 25835270569982 [3153719551] [3,607,3,11,3,7,3,0,3,409,3,7,3,11,3,2029,3,7,3,317] .nil .nil) .nil)))
private def wTree35 : Cache := (.node 16121887 67620095131646 [32243773,8254406143,132070498303,33810047565823] [0,3,5,3,1291,3,5,3,0,3,5,3,0,3,5,3,139,3,5,3,0] (.node 15990781 1073123147382782 [] [467,3,43,3,7,3,47,3,71,3,7,3,48121,3,223,3,7,3,23,3,281,3,7,3,151] (.node 13887421 58248065449982 [] [139,3,4159,3,7,3,17,3,103,3,7,3,2129,3,17,3,7,3,113,3,1063241] (.node 13459403 441037717502 [53837611,861401791,3445607167,55129714687] [3,0,3,13,3,0,3,0,3,11,3,0,3,277] .nil .nil) (.node 15983131 4189881892862 [130933809151,2094940946431] [37,3,3833,3,11,3,1249,3,13,3,97,3,0,3,11,3,0] .nil .nil)) (.node 16121761 4226222915582 [8254341631] [181,3,11,3,347,3,13,3,0,3,17,3,11,3,97,3,107] (.node 16107331 1055610044414 [32214661,128858647,8246953471,527805022207] [0,3,0,3,7,3,13,3,0,3,7,3,31051,3,0] .nil .nil) .nil)) (.node 16252897 16642966526 [32505793] [0,3,5,3,13,3,5,3,131] (.node 16248703 1064874999806 [2079833983] [5,3,2239,3,5,3,0,3,5,3,7,3,5,3,3697] (.node 16127743 16911164243966 [129021943,8455582121983] [5,3,0,3,5,3,4003,3,5,3,7,3,5,3,857,3,5,3,0] .nil .nil) (.node 16252861 68169439903742 [] [37,3,23,3,7,3,105319,3,50047,3,7,3,59,3,29,3,7,3,239,3,101] .nil .nil)) (.node 16777183 1152919236864114686 [] [5,3,19,3,5,3,17,3,5,3,33773,3,5,3,17,3,5,3,47,3,5,3,17,3,5,3,43,3,5,3,17,3,5,3,103] (.node 16646017 17045521406 [33292033,8522760703] [0,3,5,3,13,3,5,3,0] .nil .nil) .nil)))
private def wTree36 : Cache := .node 12534271 210290171969534 [102680748031,1642891968511] [89,3,7,3,1009,3,1693,3,7,3,503,3,0,3,7,3,0,3,11,3,7,3,89] wTree34 wTree35
private def wTree37 : Cache := .node 8062849 528406872062 [64502791,4128178687] [7,3,0,3,773,3,7,3,0,3,13,3,7,3,281] wTree33 wTree36
private def wTree38 : Cache := (.node 24887809 1631047450622 [199102471,815523725311] [3947,3,0,3,7,3,179,3,5333,3,7,3,19,3,0] (.node 19398619 317826973694 [158913486847] [73,3,67,3,7,3,13,3,19,3,7,3,0] (.node 19134103 4898330366 [2449165183] [5,3,31,3,5,3,0] (.node 18986881 79636750925822 [151895047] [7,3,0,3,31,3,7,3,14813,3,3499,3,7,3,23,3,37,3,7,3,9067] .nil .nil) (.node 19396177 1241355326 [620677663] [151,3,5,3,0] .nil .nil)) (.node 20760683 42517878782 [83042731] [3,0,3,11,3,23,3,809063,3,113] (.node 20397107 668372402174 [326353711,334186201087] [3,1249,3,0,3,11,3,13,3,103,3,26189,3,0] .nil .nil) (.node 24638387 51670442573822 [] [3,167,3,7,3,103,3,11,3,7,3,2477,3,773,3,7,3,11,3,109] .nil .nil))) (.node 25161727 412249735166 [] [197,3,5,3,5059,3,5,3,229,3,5,3,223211] (.node 25083391 420829468819454 [802668511] [7,3,15649,3,0,3,7,3,13,3,613,3,7,3,967,3,2113,3,7,3,13,3,1031] (.node 25072651 25674394622 [50145301,200581207] [0,3,0,3,7,3,13,3,2659] .nil .nil) (.node 25100287 25702693886 [50200573] [0,3,5,3,7,3,5,3,569] .nil .nil)) (.node 28378531 7439261630462 [227028247,58119231487,3719630815231] [4447,3,0,3,47,3,67,3,23,3,0,3,233,3,61,3,0] (.node 27775681 455076757502 [55551361,56884594687] [0,3,1171,3,11,3,30707,3,19,3,0,3,269] .nil .nil) .nil)))
private def wTree39 : Cache := (.node 33548287 140711714357246 [] [397,3,5,3,1483,3,5,3,23,3,5,3,677,3,5,3,401,3,5,3,269] (.node 32214661 2111220023294 [16493906431,263902502911] [11,3,29,3,13,3,293,3,0,3,11,3,0,3,113] (.node 31975711 8382240784382 [4092891007] [97,3,71,3,19,3,0,3,127,3,29,3,73,3,8669,3,197] (.node 31959331 130905419774 [63918661,1022698591,65452709887] [0,3,23,3,0,3,11,3,29,3,0] .nil .nil) (.node 31981507 523985010686 [1023408223] [31,3,5,3,0,3,5,3,47,3,5,3,5171] .nil .nil)) (.node 33288097 2233926374391806 [] [61,3,5,3,13,3,5,3,251,3,5,3,11,3,5,3,13,3,5,3,29,3,5,3,83] (.node 32501857 532510425086 [65003713] [0,3,5,3,13,3,5,3,2609,3,5,3,769] .nil .nil) .nil)) (.node 38273023 642114773843966 [20066086682623,321057386921983] [5,3,19,3,5,3,11,3,5,3,101,3,5,3,59,3,5,3,0,3,5,3,0] (.node 36829951 2413687668734 [1178558431,1206843834367] [7,3,73,3,0,3,7,3,383,3,13,3,7,3,0] (.node 33554167 36028512477380606 [1073733343] [17,3,5,3,0,3,5,3,17,3,5,3,79,3,5,3,17,3,5,3,73523,3,5,3,17,3,5,3,71] .nil .nil) (.node 38272951 160528391471102 [1224734431,4898937727,1254128058367,80264195735551] [97,3,43,3,0,3,0,3,11,3,13,3,29,3,0,3,43,3,11,3,0] .nil .nil)) (.node 38797201 162727255343102 [310377607,4966041727] [29,3,0,3,7,3,0,3,19,3,7,3,245899,3,971,3,7,3,73,3,109] (.node 38792539 162707701497854 [77585077,19861779967,1271153917951] [0,3,23,3,7,3,13,3,0,3,7,3,15131,3,0,3,7,3,13,3,59] .nil .nil) .nil)))
private def wTree40 : Cache := .node 28491739 478012059418622 [56983477,3646942591,58351081471,933617303551] [0,3,1667,3,16937,3,0,3,11633,3,0,3,23,3,0,3,523,3,163021,3,701,3,113] wTree38 wTree39
private def wTree41 : Cache := (.node 50320351 13191178092542 [1610251231,25764019711,103056078847] [7,3,31,3,0,3,7,3,0,3,0,3,7,3,59,3,197] (.node 49277009 6458836123646 [] [3,5,3,103,3,5,3,53,3,5,3,455557,3,5,3,51241] (.node 49209343 51599736045566 [] [5,3,7,3,5,3,607,3,5,3,137,3,5,3,7,3,5,3,103] (.node 46185631 738970094 [92371261] [0,3,73] .nil .nil) (.node 49217527 196870106 [98435053] [0] .nil .nil)) (.node 50200193 105277435150334 [200800771,12851249407] [3,0,3,31,3,7,3,0,3,13,3,7,3,31,3,5987,3,7,3,48751] (.node 49282931 413415189250046 [12919224664063] [3,83,3,5,3,11,3,5,3,19,3,5,3,23,3,5,3,0,3,5,3,3105481] .nil .nil) .nil)) (.node 63926143 67031419322366 [8182546303] [5,3,7,3,5,3,0,3,5,3,11,3,5,3,7,3,5,3,338777] (.node 56213431 230250213374 [112426861,115125106687] [0,3,7,3,11,3,53,3,7,3,0] (.node 55768367 1827417849854 [223073467,14276701951,913708924927] [3,0,3,7,3,359,3,0,3,7,3,607,3,0] .nil .nil) (.node 63831577 65363534846 [2042610463] [349,3,5,3,0,3,5,3,211] .nil .nil)) (.node 63963007 268280296112126 [127926013,2046816223,134140148056063] [0,3,5,3,0,3,5,3,67931,3,5,3,29,3,5,3,1907377,3,5,3,0] (.node 63962953 16374515966 [511703623] [5,3,0,3,5,3,79] .nil .nil) .nil)))
private def wTree42 : Cache := (.node 81625087 1337345425406 [163250173] [0,3,5,3,13,3,5,3,443,3,5,3,163] (.node 67108351 4398012891134 [536866807,2199006445567] [31,3,0,3,7,3,761,3,11,3,7,3,18583,3,0] (.node 66576067 1090782281726 [2130434143] [19,3,5,3,0,3,5,3,31,3,5,3,181] (.node 65011447 66571721726 [2080366303,33285860863] [7,3,5,3,0,3,5,3,0] .nil .nil) (.node 66584449 1117101683113982 [558550841556991] [109,3,7,3,61,3,11,3,7,3,23,3,19,3,7,3,11,3,181,3,7,3,0] .nil .nil)) (.node 76545829 5136903628128254 [612366631,2508253724671,40132059594751] [23,3,0,3,29,3,11,3,71,3,127,3,18041,3,0,3,11,3,0,3,7673,3,23,3,127] (.node 75938761 318510249017342 [38880645631] [89,3,157,3,353,3,11,3,0,3,13,3,23,3,50957,3,11,3,59,3,2712947] .nil .nil) .nil)) (.node 98435053 6451039633406 [] [5,3,103,3,5,3,281,3,5,3,13,3,5,3,373] (.node 97795969 410186023960574 [195591937,12517884031,3204578312191] [0,3,11,3,13,3,0,3,79,3,821,3,11,3,0,3,13,3,757,3,61] (.node 82938649 1358866825214 [10616147071,169858353151,679433412607] [773,3,41,3,1879,3,0,3,11,3,0,3,0] .nil .nil) (.node 98434321 103215866576894 [12599593087] [5351,3,11,3,13,3,0,3,881,3,19,3,11,3,9613,3,13,3,23911] .nil .nil)) (.node 99502849 6677523161153534 [3184091167,815127339007,3260509356031,3338761580576767] [11,3,4789,3,0,3,7873,3,43,3,11,3,0,3,0,3,11527,3,307,3,11,3,43,3,0] (.node 98554111 6458842218494 [197108221,3153731551,50459704831] [0,3,11,3,0,3,13,3,0,3,1033,3,11,3,587] .nil .nil) .nil)))
private def wTree43 : Cache := .node 64503427 1056824147966 [129006853,528412073983] [0,3,5,3,7,3,5,3,139,3,5,3,0] wTree41 wTree42
private def wTree44 : Cache := .node 42258257 88621988184062 [676132111,2704528447,10818113791,2769437130751,44310994092031] [3,67,3,0,3,0,3,0,3,3469,3,23,3,79,3,0,3,8209,3,0] wTree40 wTree43
private def wTree45 : Cache := .node 18478651 19376269950974 [147829207,9461069311] [31,3,0,3,7,3,41,3,0,3,7,3,17,3,96323,3,7,3,1019209] wTree37 wTree44
private def wTree46 : Cache := (.node 128858647 8246953406 [257717293,4123476703] [0,3,5,3,0] (.node 111099103 1863933648437246 [14220685183] [5,3,1291,3,5,3,0,3,5,3,109,3,5,3,31,3,5,3,59,3,5,3,439] (.node 100646911 1648998989822 [12882804607] [17,3,7,3,79,3,0,3,7,3,167,3,292661] (.node 100335583 410974547966 [205487273983] [5,3,11,3,5,3,17,3,5,3,0] .nil .nil) (.node 111079561 444318242 [222159121] [0] .nil .nil)) (.node 127860223 134071161192446 [16366108543,67035580596223] [5,3,7,3,5,3,0,3,5,3,853,3,5,3,7,3,5,3,0] (.node 111116287 113783077886 [222232573,56891538943] [0,3,5,3,7,3,5,3,0] .nil .nil) (.node 127926013 32749059326 [16374529663] [5,3,97,3,5,3,0] .nil .nil))) (.node 151887871 2488530878462 [303775741] [0,3,13,3,7,3,3911,3,5333,3,7,3,109] (.node 133152769 2233932766511102 [4260888607,272696870911,1116966383255551] [41,3,7,3,0,3,331,3,7,3,0,3,61,3,7,3,193,3,11,3,7,3,0] (.node 130022401 33285734654 [4160716831,16642867327] [17,3,107,3,0,3,0] .nil .nil) (.node 133168771 139637577220094 [272729643007] [131,3,7,3,11,3,17,3,7,3,0,3,19,3,7,3,62591,3,811] .nil .nil)) (.node 153073189 2507951128574 [4898342047] [14447,3,19,3,0,3,83,3,541,3,23,3,203039] (.node 153064063 10031206432766 [1224512503,19592200063,313475201023,5015603216383] [5,3,0,3,5,3,0,3,5,3,0,3,5,3,0] .nil .nil) .nil)))
private def wTree47 : Cache := (.node 197130737 6614609909776382 [] [3,37,3,941,3,311,3,1051,3,11,3,53,3,67,3,73,3,661,3,11,3,41,3,79] (.node 184743217 738972866 [369486433] [0] (.node 163222057 652888226 [326444113] [0] (.node 163176809 5221657886 [2610828943] [3,5,3,0] .nil .nil) (.node 163241983 41789947646 [] [5,3,10501,3,5,3,4049] .nil .nil)) (.node 196870111 52846918019055614 [100797496831,6451039797247] [7,3,7607,3,89,3,7,3,0,3,23,3,7,3,0,3,331,3,7,3,53,3,4493,3,7,3,61] (.node 195591937 782367746 [391183873] [0] .nil .nil) .nil)) (.node 222232447 3641056411646 [7111438303] [1013,3,5,3,0,3,5,3,13,3,5,3,181] (.node 200555743 51342270206 [1604445943] [5,3,0,3,5,3,348731] (.node 198989569 13040980393982 [25470664831,101882659327] [73,3,109,3,7,3,0,3,0,3,7,3,41,3,10457] .nil .nil) (.node 201281407 3297794572286 [6441005023] [23,3,5,3,0,3,5,3,8929,3,5,3,1000187] .nil .nil)) (.node 225967697 7404509495294 [14461932607,57847730431,3702254747647] [3,131,3,7,3,0,3,0,3,7,3,41,3,0] (.node 222232573 14564233904126 [28445769343,455132309503] [5,3,15391,3,5,3,0,3,5,3,0,3,5,3,333397] .nil .nil) .nil)))
private def wTree48 : Cache := .node 153970591 10090616651774 [1231764727] [23,3,0,3,18517,3,31,3,13,3,29,3,929,3,79] wTree46 wTree47
private def wTree49 : Cache := (.node 401208331 1643349323774 [12838666591,821674661887] [53,3,11,3,0,3,193789,3,19,3,0] (.node 266305411 69810365661182 [532610821,34905182830591] [0,3,7,3,2267,3,186469,3,7,3,37,3,31,3,7,3,0] (.node 259979263 17038000979966 [33277345663] [5,3,4021,3,5,3,0,3,5,3,55381,3,5,3,797] (.node 255852511 67070200643582 [511705021] [0,3,13,3,14303,3,2953,3,11,3,22643,3,1427,3,13,3,41351] .nil .nil) (.node 260045791 4362844405497854 [8321465311,133143444991,532573779967,34084721917951,2181422202748927] [347,3,13,3,0,3,1259,3,0,3,0,3,271,3,13,3,0,3,67,3,37,3,0] .nil .nil)) (.node 306181783 4898908526 [] [5,3,6199] (.node 303775741 1274127805579262 [2430205927,38883294847,622132717567,39816493924351] [389,3,0,3,14071,3,0,3,37,3,0,3,107,3,1299899,3,0,3,97,3,569] .nil .nil) .nil)) (.node 532672417 34091034686 [] [7,3,5,3,131] (.node 452459681 57914839166 [] [3,7,3,5,3,929] (.node 449704601 3597636806 [1798818403] [3,0] .nil .nil) (.node 511705021 33535100256254 [1023410041,261992970751] [0,3,3833,3,7,3,2143,3,0,3,7,3,1153,3,1571] .nil .nil)) (.node 607551103 2488529317886 [77766541183] [5,3,36979,3,5,3,0,3,5,3,2081] (.node 536866807 36028521537077246 [70368206127103] [29,3,5,3,59,3,5,3,7,3,5,3,2297,3,5,3,0,3,5,3,7,3,5,3,173] .nil .nil) .nil)))
private def wTree50 : Cache := (.node 802668511 841658936590334 [25685392351] [29,3,7,3,0,3,73,3,7,3,37,3,11,3,7,3,19,3,2243] (.node 802224127 51342344126 [] [17,3,5,3,5059] (.node 787478323 51608179376126 [6299826583] [5,3,0,3,5,3,1607,3,5,3,7,3,5,3,149] (.node 620755771 162727400833022 [19864184671,79456738687,81363700416511] [67,3,677,3,0,3,0,3,47,3,61,3,263,3,168533,3,0] .nil .nil) (.node 788527601 25838472429566 [3154110403] [3,0,3,5,3,7,3,5,3,13,3,5,3,211] .nil .nil)) (.node 802521571 3287128354814 [6420172567] [13,3,0,3,6997,3,1319,3,59,3,59621] (.node 802321771 210323838337022 [410788746751] [709,3,19,3,1381,3,28229,3,0,3,172243,3,23,3,1218277,3,89] .nil .nil) .nil)) (.node 1023408223 16374531566 [8187265783] [5,3,0] (.node 896811007 57395904446 [1793622013,28697952223] [0,3,5,3,0] (.node 896646797 7173174374 [3586587187] [3,0] .nil .nil) (.node 898064521 57476129342 [28738064671] [7,3,509,3,0] .nil .nil)) (.node 1032056737 4128226946 [2064113473] [0] (.node 1023410041 4191887527934 [32749121311,130996485247,523985940991] [41,3,31,3,0,3,0,3,0,3,137] .nil .nil) .nil)))
private def wTree51 : Cache := .node 607576063 155539472126 [4860608503] [5,3,0,3,5,3,191] wTree49 wTree50
private def wTree52 : Cache := .node 255295627 16338920126 [510591253] [0,3,5,3,3371] wTree48 wTree51
private def wTree53 : Cache := (.node 1577045849 50465467166 [] [3,5,3,709] (.node 1241286619 317769374462 [2482573237] [0,3,71,3,3637,3,88867] (.node 1224734359 80264190951422 [] [107,3,389,3,7,3,359,3,11,3,7,3,71,3,193] (.node 1224579073 19593265166 [9796632583] [5,3,0] .nil .nil) (.node 1224734431 1254128057342 [] [7,3,1553,3,13,3,7,3,421] .nil .nil)) (.node 1574961151 412866615967742 [201595027327] [43,3,7,3,19,3,0,3,7,3,17209,3,227,3,7,3,67] (.node 1574766643 403140260606 [12598133143] [5,3,0,3,5,3,307] .nil .nil) (.node 1576865791 1614710569982 [50459705311] [7,3,167,3,0,3,7,3,482717] .nil .nil))) (.node 1777860607 1820529261566 [] [11,3,5,3,138629,3,5,3,241] (.node 1604452351 107672974617739262 [210298778550271] [89,3,11,3,263,3,121421,3,13,3,330427,3,11,3,673,3,0,3,59,3,13,3,11,3,300569] (.node 1577046271 103353304416254 [3154092541,50465480671,201861922687] [0,3,139,3,0,3,0,3,13,3,227,3,2315329,3,120503] .nil .nil) (.node 1777857217 29128412643326 [3555714433] [0,3,5,3,1303,3,5,3,149,3,5,3,61] .nil .nil)) (.node 1809697297 7238789186 [] [313] (.node 1778240257 7112961026 [3556480513] [0] .nil .nil) .nil)))
private def wTree54 : Cache := (.node 2147074051 35177661251582 [4294148101] [0,3,13,3,139,3,23,3,19427,3,419,3,181] (.node 2046820351 33535104630782 [16767552315391] [241,3,10289,3,7,3,17,3,23,3,7,3,0] (.node 2030829187 8123316746 [4061658373] [0] (.node 2014080511 32998695092222 [16112644087] [7103,3,0,3,7,3,719,3,31,3,7,3,541] .nil .nil) (.node 2045763583 32732217326 [] [5,3,3109] .nil .nil)) (.node 2130702241 9151296442608910334 [4468406466117631,4575648221304455167] [3931,3,13,3,43,3,11,3,353,3,42643,3,521,3,13,3,11,3,43,3,0,3,4493,3,6911,3,11,3,40519,3,0] (.node 2064187921 135278619590654 [1056864215551] [19,3,17,3,307,3,449,3,0,3,17,3,31,3,5003] .nil .nil) .nil)) (.node 2430205951 39816494301182 [4860411901] [0,3,41,3,7699,3,11,3,47,3,5717,3,67] (.node 2147483647 8589934586 [] [9241] (.node 2147477503 576459102767546366 [70368542818303] [5,3,29,3,5,3,1511,3,5,3,11,3,5,3,0,3,5,3,1381,3,5,3,13,3,5,3,1889] .nil .nil) (.node 2430031081 2488351826942 [4860062161] [0,3,29581,3,7,3,3853,3,169199] .nil .nil)) (.node 2449454191 160527429861374 [4898908381,20065928732671] [0,3,19,3,7,3,11,3,383,3,7,3,0,3,569] (.node 2449024951 9796099802 [4898049901] [0] .nil .nil) .nil)))
private def wTree55 : Cache := .node 1832320951 1876296653822 [3664641901] [0,3,61,3,11,3,13,3,107] wTree53 wTree54
private def wTree56 : Cache := (.node 4260632449 17451550511102 [] [3079,3,11,3,210437,3,109537,3,13,3,103] (.node 3210739711 210419037700094 [25685917687,102743670751] [7,3,0,3,0,3,7,3,617,3,137,3,7,3,79] (.node 3209166847 3286186851326 [6418333693,102693339103] [0,3,5,3,0,3,5,3,277] (.node 3154110403 807452263166 [403726131583] [5,3,8089,3,5,3,0] .nil .nil) (.node 3209681953 51354911246 [25677455623] [5,3,0] .nil .nil)) (.node 4093609411 268278786359294 [8187218821] [0,3,97,3,112997,3,157483,3,13,3,569729,3,149,3,4259263] (.node 3591145471 14709331849214 [28729163767,1838666481151,7354665924607] [7,3,0,3,6521,3,7,3,0,3,0] .nil .nil) .nil)) (.node 5309340833 173976480415742 [21237363331] [3,0,3,37,3,11,3,31,3,13,3,47,3,71] (.node 4294434817 288194642090917886 [] [1447,3,5,3,7817,3,5,3,7,3,5,3,23,3,5,3,19,3,5,3,7,3,5,3,71] (.node 4261379209 71494079447302142 [8522758417,8727304620031] [0,3,74887,3,11,3,4093,3,179,3,0,3,116741,3,11,3,13799,3,29,3,4211,3,797] .nil .nil) (.node 4860673921 318549126086654 [2488665047551,9954660190207] [157,3,373,3,89,3,71,3,0,3,0,3,163,3,1327] .nil .nil)) (.node 6307454977 25229819906 [12614909953] [0] (.node 6250625929 1600160237822 [12501251857,800080118911] [0,3,17093,3,7,3,0] .nil .nil) .nil)))
private def wTree57 : Cache := (.node 79456894939 81363860417534 [635655159511] [198571,3,0,3,7,3,13,3,599] (.node 10817605009 177235640467454 [346163360287,1384653441151,88617820233727] [43,3,7,3,0,3,0,3,7,3,245279,3,0] (.node 8522760577 8727306830846 [] [61,3,5,3,7,3,5,3,8479057] (.node 8321465311 545355550621694 [16642930621,66571722487,272677775310847] [0,3,0,3,17,3,33629,3,67,3,61,3,17,3,0] .nil .nil) (.node 8588345347 34353381386 [] [263] .nil .nil)) (.node 68718952447 4398012956606 [] [31,3,5,3,26627] (.node 50392596481 51602018796542 [100785192961] [0,3,11,3,408803,3,13,3,551549] .nil .nil) .nil)) (.node 137422045183 9006091153113086 [1099376361463] [5,3,0,3,5,3,23,3,5,3,62903,3,5,3,31147] (.node 117133656961 1874138511374 [234267313921] [0,3,1033] (.node 100930830337 6459573141566 [201861660673,3229786570783] [0,3,5,3,0] .nil .nil) (.node 137421389857 549685559426 [274842779713] [0] .nil .nil)) (.node 313532612461 1284229580640254 [627065224921] [0,3,233,3,1663,3,23,3,11,3,2459] (.node 156766306231 10273836645154814 [313532612461] [0,3,11,3,241,3,199,3,463,3,13,3,11,3,9631] .nil .nil) .nil)))
private def wTree58 : Cache := .node 7185758869 470925893238782 [14371517737,57486070951,58865736654847] [0,3,0,3,7,3,29,3,37,3,7,3,0,3,174487] wTree56 wTree57
private def wTree59 : Cache := .node 3154092541 3307305740271614 [25232740327,1614895380991] [11,3,0,3,11927,3,2221,3,0,3,11,3,560137,3,14771,3,337,3,15391] wTree55 wTree58
private def wTree60 : Cache := .node 1073602561 1125753879003134 [2147205121] [0,3,13,3,53,3,619,3,19,3,3833,3,13553,3,13,3,59,3,16894441] wTree52 wTree59
private def wTree61 : Cache := .node 100278271 105149388292094 [51342474751,52574694146047] [331,3,191,3,7,3,74713,3,0,3,7,3,67,3,349,3,7,3,0] wTree45 wTree60
private def wTree62 : Cache := .node 3472771 910366081022 [6945541,111128671,28448940031] [0,3,7,3,0,3,5231,3,7,3,23,3,0,3,7,3,5261] wTree30 wTree61
private def wTreeRoot : Cache := wTree62
set_option maxHeartbeats 24000000 in
private theorem validW0 : validateW wTree0 = true := by decide +kernel
set_option maxHeartbeats 24000000 in
private theorem validW1 : validateW wTree1 = true := by decide +kernel
private theorem validW2 : validateW wTree2 = true :=
  checked_wrow (by decide +kernel) validW0 validW1
set_option maxHeartbeats 24000000 in
private theorem validW3 : validateW wTree3 = true := by decide +kernel
set_option maxHeartbeats 24000000 in
private theorem validW4 : validateW wTree4 = true := by decide +kernel
private theorem validW5 : validateW wTree5 = true :=
  checked_wrow (by decide +kernel) validW3 validW4
private theorem validW6 : validateW wTree6 = true :=
  checked_wrow (by decide +kernel) validW2 validW5
set_option maxHeartbeats 24000000 in
private theorem validW7 : validateW wTree7 = true := by decide +kernel
set_option maxHeartbeats 24000000 in
private theorem validW8 : validateW wTree8 = true := by decide +kernel
private theorem validW9 : validateW wTree9 = true :=
  checked_wrow (by decide +kernel) validW7 validW8
set_option maxHeartbeats 24000000 in
private theorem validW10 : validateW wTree10 = true := by decide +kernel
set_option maxHeartbeats 24000000 in
private theorem validW11 : validateW wTree11 = true := by decide +kernel
private theorem validW12 : validateW wTree12 = true :=
  checked_wrow (by decide +kernel) validW10 validW11
private theorem validW13 : validateW wTree13 = true :=
  checked_wrow (by decide +kernel) validW9 validW12
private theorem validW14 : validateW wTree14 = true :=
  checked_wrow (by decide +kernel) validW6 validW13
set_option maxHeartbeats 24000000 in
private theorem validW15 : validateW wTree15 = true := by decide +kernel
set_option maxHeartbeats 24000000 in
private theorem validW16 : validateW wTree16 = true := by decide +kernel
private theorem validW17 : validateW wTree17 = true :=
  checked_wrow (by decide +kernel) validW15 validW16
set_option maxHeartbeats 24000000 in
private theorem validW18 : validateW wTree18 = true := by decide +kernel
set_option maxHeartbeats 24000000 in
private theorem validW19 : validateW wTree19 = true := by decide +kernel
private theorem validW20 : validateW wTree20 = true :=
  checked_wrow (by decide +kernel) validW18 validW19
private theorem validW21 : validateW wTree21 = true :=
  checked_wrow (by decide +kernel) validW17 validW20
set_option maxHeartbeats 24000000 in
private theorem validW22 : validateW wTree22 = true := by decide +kernel
set_option maxHeartbeats 24000000 in
private theorem validW23 : validateW wTree23 = true := by decide +kernel
private theorem validW24 : validateW wTree24 = true :=
  checked_wrow (by decide +kernel) validW22 validW23
set_option maxHeartbeats 24000000 in
private theorem validW25 : validateW wTree25 = true := by decide +kernel
set_option maxHeartbeats 24000000 in
private theorem validW26 : validateW wTree26 = true := by decide +kernel
private theorem validW27 : validateW wTree27 = true :=
  checked_wrow (by decide +kernel) validW25 validW26
private theorem validW28 : validateW wTree28 = true :=
  checked_wrow (by decide +kernel) validW24 validW27
private theorem validW29 : validateW wTree29 = true :=
  checked_wrow (by decide +kernel) validW21 validW28
private theorem validW30 : validateW wTree30 = true :=
  checked_wrow (by decide +kernel) validW14 validW29
set_option maxHeartbeats 24000000 in
private theorem validW31 : validateW wTree31 = true := by decide +kernel
set_option maxHeartbeats 24000000 in
private theorem validW32 : validateW wTree32 = true := by decide +kernel
private theorem validW33 : validateW wTree33 = true :=
  checked_wrow (by decide +kernel) validW31 validW32
set_option maxHeartbeats 24000000 in
private theorem validW34 : validateW wTree34 = true := by decide +kernel
set_option maxHeartbeats 24000000 in
private theorem validW35 : validateW wTree35 = true := by decide +kernel
private theorem validW36 : validateW wTree36 = true :=
  checked_wrow (by decide +kernel) validW34 validW35
private theorem validW37 : validateW wTree37 = true :=
  checked_wrow (by decide +kernel) validW33 validW36
set_option maxHeartbeats 24000000 in
private theorem validW38 : validateW wTree38 = true := by decide +kernel
set_option maxHeartbeats 24000000 in
private theorem validW39 : validateW wTree39 = true := by decide +kernel
private theorem validW40 : validateW wTree40 = true :=
  checked_wrow (by decide +kernel) validW38 validW39
set_option maxHeartbeats 24000000 in
private theorem validW41 : validateW wTree41 = true := by decide +kernel
set_option maxHeartbeats 24000000 in
private theorem validW42 : validateW wTree42 = true := by decide +kernel
private theorem validW43 : validateW wTree43 = true :=
  checked_wrow (by decide +kernel) validW41 validW42
private theorem validW44 : validateW wTree44 = true :=
  checked_wrow (by decide +kernel) validW40 validW43
private theorem validW45 : validateW wTree45 = true :=
  checked_wrow (by decide +kernel) validW37 validW44
set_option maxHeartbeats 24000000 in
private theorem validW46 : validateW wTree46 = true := by decide +kernel
set_option maxHeartbeats 24000000 in
private theorem validW47 : validateW wTree47 = true := by decide +kernel
private theorem validW48 : validateW wTree48 = true :=
  checked_wrow (by decide +kernel) validW46 validW47
set_option maxHeartbeats 24000000 in
private theorem validW49 : validateW wTree49 = true := by decide +kernel
set_option maxHeartbeats 24000000 in
private theorem validW50 : validateW wTree50 = true := by decide +kernel
private theorem validW51 : validateW wTree51 = true :=
  checked_wrow (by decide +kernel) validW49 validW50
private theorem validW52 : validateW wTree52 = true :=
  checked_wrow (by decide +kernel) validW48 validW51
set_option maxHeartbeats 24000000 in
private theorem validW53 : validateW wTree53 = true := by decide +kernel
set_option maxHeartbeats 24000000 in
private theorem validW54 : validateW wTree54 = true := by decide +kernel
private theorem validW55 : validateW wTree55 = true :=
  checked_wrow (by decide +kernel) validW53 validW54
set_option maxHeartbeats 24000000 in
private theorem validW56 : validateW wTree56 = true := by decide +kernel
set_option maxHeartbeats 24000000 in
private theorem validW57 : validateW wTree57 = true := by decide +kernel
private theorem validW58 : validateW wTree58 = true :=
  checked_wrow (by decide +kernel) validW56 validW57
private theorem validW59 : validateW wTree59 = true :=
  checked_wrow (by decide +kernel) validW55 validW58
private theorem validW60 : validateW wTree60 = true :=
  checked_wrow (by decide +kernel) validW52 validW59
private theorem validW61 : validateW wTree61 = true :=
  checked_wrow (by decide +kernel) validW45 validW60
private theorem validW62 : validateW wTree62 = true :=
  checked_wrow (by decide +kernel) validW30 validW61
private theorem validRoot : validateW wTreeRoot = true := validW62


def table : Cache := wTreeRoot

theorem table_valid : ValidCache table := validateW_sound wTreeRoot validRoot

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

namespace Fast
open Core243Event

def rowShape (parts : List Nat) (d : Nat) : Bool :=
  match parts with
  | [] => d%3!=0
  | _::_ => validShape parts (2*d-1)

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

def row (present : Bool) (s : Node) (lo hi d : Nat) : List Nat :=
  if hi+1<2*d then [] else
  if !rowShape s.parts d then [] else
  let fixedOK := fun p=> !(excluded present).contains p
  match lookup d table with
  | some (H,ps) =>
    if hi≤H then ps.filter (fun p=>lo-1<p && p≤hi && fixedOK p)
    else scan (lo-1) hi (fun p=> fixedOK p && !excludesComposite p) 128 (2*d)
  | none => scan (lo-1) hi (fun p=> fixedOK p && !excludesComposite p) 128 (2*d)

def walk (emitRow : Nat → List Nat) (H : Nat) : List Nat → Nat → List Nat
  | [],d => emitRow d
  | c::cs,d =>
    let left := walk emitRow H cs d
    let z := c*d
    if z≤H then left ++ walk emitRow H cs z else left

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
  if s.openPrimes.contains 0 then baseline present s lo hi else
  (walk (emit present s lo hi) ((hi+1)/2) s.openPrimes 1).insertionSort (·≤·)

theorem choices_pairwise (present : Bool) (s : Node) (lo hi : Nat) :
    (choices present s lo hi).Pairwise (·≤·) := by
  unfold choices
  split
  · exact List.pairwise_insertionSort _ _
  · exact List.pairwise_insertionSort _ _

private theorem row_range {present : Bool} {s : Node} {lo hi d p : Nat}
    (h : p ∈ row present s lo hi d) : lo-1 < p ∧ p ≤ hi := by
  unfold row at h
  split at h
  · simp at h
  split at h
  · simp at h
  cases hk : lookup d table with
  | none =>
    simp only [hk] at h
    exact scan_bounds h
  | some ent =>
    simp only [hk] at h
    split at h
    · have hb := (List.mem_filter.mp h).2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      exact hb.1
    · exact scan_bounds h

private theorem emit_mem_row {present : Bool} {s : Node} {lo hi u p : Nat}
    (h : p ∈ emit present s lo hi u) : ∃ j, p ∈ row present s lo hi (3^j*u) := by
  unfold emit at h
  cases hp : s.parts with
  | nil =>
    simp only [hp] at h
    exact ⟨0, by simpa only [pow_zero, one_mul] using h⟩
  | cons a as =>
    simp only [hp, List.mem_flatMap] at h
    obtain ⟨j, _, hj⟩ := h
    exact ⟨j, hj⟩

private theorem walk_mem_emit {emitRow : Nat → List Nat} {H : Nat} {cs : List Nat} {d p : Nat}
    (h : p ∈ walk emitRow H cs d) : ∃ u, p ∈ emitRow (d*u) := by
  induction cs generalizing d with
  | nil =>
    simp only [walk] at h
    exact ⟨1, by simpa only [mul_one] using h⟩
  | cons c cs ih =>
    simp only [walk] at h
    split at h
    · rcases List.mem_append.mp h with l | r
      · exact ih l
      · obtain ⟨u, hu⟩ := ih r
        exact ⟨c*u, by simpa only [Nat.mul_left_comm, Nat.mul_assoc] using hu⟩
    · exact ih h

theorem choices_range {present : Bool} {s : Node} {lo hi p : Nat}
    (h : p ∈ choices present s lo hi) : lo-1 < p ∧ p ≤ hi := by
  unfold choices at h
  split at h
  · unfold baseline at h
    rw [List.mem_insertionSort, List.mem_flatMap] at h
    obtain ⟨u, _, hju⟩ := h
    rw [List.mem_flatMap] at hju
    obtain ⟨j, _, hscan⟩ := hju
    exact scan_bounds hscan
  · rw [List.mem_insertionSort] at h
    obtain ⟨u, hu⟩ := walk_mem_emit h
    obtain ⟨j, hj⟩ := emit_mem_row hu
    exact row_range hj

theorem choices_complete {present : Bool} {s : Node} {lo hi p : Nat} (hp : p.Prime)
    (href : p ∈ choicesReference present s lo hi) : p ∈ choices present s lo hi := by
  unfold choices
  by_cases h0 : s.openPrimes.contains 0 = true
  · rw [if_pos h0, baseline_eq_reference]
    exact href
  · rw [if_neg h0, List.mem_insertionSort]
    obtain ⟨u, hu, j, hj, hscan⟩ := baseline_complete href
    have positive : ∀ r ∈ s.openPrimes, 0 < r := by
      intro r hr
      by_contra! no
      have eq : r = 0 := by omega
      exact h0 (List.contains_iff_mem.mpr (eq ▸ hr))
    rw [walk_eq _ _ (hi+1) (by omega) (by omega) (emit_dead _ _ _ _) _ positive 1 (by decide)]
    simp only [one_mul, List.mem_flatMap]
    refine ⟨u, hu, ?_⟩
    let d := 3^j * u
    have upos : 0 < u := products_pos positive hu
    have dpos : 0 < d := Nat.mul_pos (pow_pos (by decide) _) upos
    obtain ⟨hle, hacc⟩ := scan_accept hscan
    have hshape_p : validShape s.parts p = true := by
      simp only [Bool.and_eq_true] at hacc
      exact hacc.1.2
    have hshape_row : rowShape s.parts d = true := by
      rw [shape_at d (by omega) s.parts, ← row_shape s.parts hscan]
      exact hshape_p
    have hscan_row : p ∈ scan (lo-1) hi (fun q => !(excluded present).contains q && !excludesComposite q) 128 (2*d) := by
      apply scan_mono (fun q hq => ?_) hscan
      simp only [Bool.and_eq_true] at hq ⊢
      exact ⟨hq.1.1, hq.2⟩
    have hrow : p ∈ row present s lo hi d := by
      unfold row
      rw [if_neg (by omega), hshape_row]
      simp only [Bool.not_true, Bool.false_eq_true, if_false]
      cases hk : lookup d table with
      | none =>
        dsimp only
        exact hscan_row
      | some ent =>
        obtain ⟨H, ps⟩ := ent
        dsimp only
        by_cases hfit : hi ≤ H
        · rw [if_pos hfit]
          exact lookup_valid table_valid hk p (lo-1) hi (fun q => !(excluded present).contains q) hp hfit hscan_row
        · rw [if_neg hfit]
          exact hscan_row
    unfold emit
    cases hp_parts : s.parts with
    | nil =>
      simp only [hp_parts] at hj ⊢
      have hj0 : j = 0 := by simpa [hp_parts] using hj
      simpa only [d, hj0, pow_zero, one_mul] using hrow
    | cons a as =>
      simp only [hp_parts, List.mem_flatMap] at hj ⊢
      exact ⟨j, hj, hrow⟩

end Fast

end RowCache

def choices (present : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  RowCache.Fast.choices present s lo hi

theorem choices_pairwise (present : Bool) (s : Node) (lo hi : Nat) :
    (choices present s lo hi).Pairwise (·≤·) :=
  RowCache.Fast.choices_pairwise present s lo hi

theorem choices_range {present : Bool} {s : Node} {lo hi p : Nat}
    (h : p ∈ choices present s lo hi) : lo-1 < p ∧ p ≤ hi :=
  RowCache.Fast.choices_range h

theorem choices_complete {present : Bool} {s : Node} {lo hi p : Nat} (hp : p.Prime)
    (href : p ∈ choicesReference present s lo hi) : p ∈ choices present s lo hi :=
  RowCache.Fast.choices_complete hp href

end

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
bound from PR #43647, using the Graham path inequality from PR #42675.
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

def fixedPresent : Finset ℕ := {5,7,11,17,19,37,43,67,83,257,331,661}
def fixedAbsent : Finset ℕ := insert 23 (insert 31 fixedPresent)

theorem present_exclusions {T : Finset ℕ} (h : InitialPrime T) :
    Disjoint fixedPresent (T.erase 37) := by
  apply Finset.disjoint_left.mpr
  intro p fixed hs
  have hx := (h p (mem_of_mem_erase hs)).2.2
  have n37 := (mem_erase.mp hs).1
  simp only [fixedPresent,mem_insert,mem_singleton,not_or] at fixed hx
  tauto

theorem absent_exclusions {T : Finset ℕ} (h : InitialPrime T) (no37 : 37∉T) :
    Disjoint fixedAbsent ((T.erase 23).erase 31) := by
  apply Finset.disjoint_left.mpr
  intro p fixed hs
  have ht := mem_of_mem_erase (mem_of_mem_erase hs)
  have hx := (h p ht).2.2
  have n31 := (mem_erase.mp hs).1
  have n23 := (mem_erase.mp (mem_of_mem_erase hs)).1
  have n37 : p≠37 := fun e => no37 (e ▸ ht)
  simp only [fixedAbsent,fixedPresent,mem_insert,mem_singleton,not_or] at fixed hx
  tauto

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

def supplier (es : List Entry) (r m C : ℕ) :=
  let default := max (2*r-1) (C+1)
  let found := ((es.find? (fun e => decide (r∈e.spent))).map Entry.p).getD default
  min (2*r*m-1) (min default found)

def smoothList (es : List Entry) (j : ℕ) :=
  (es.filter fun e => decide (e.spent=∅ ∧ e.j=j)).map Entry.p

def smoothFloor (C j : ℕ) := max (C+1) (2*3^j-1)

def remainingWeight (es : List Entry) (O : Finset ℕ) (n : ℕ → ℕ) (m C : ℕ) : ℚ :=
  (∏r∈O, BW (supplier es r m C)) *
    ((∏j∈Icc 1 5, rootCap (smoothFloor C j) (n j) (smoothList es j)) *
      (Core243Large.mtDynamic (m-1)).val)

private theorem first_match {es : List Entry} {pred : Entry → Bool} (ord : ordered es)
    {e : Entry} (mem : e∈es) (yes : pred e = true) :
    ∃ f, es.find? pred = some f ∧ f.p≤e.p := by
  induction es with
  | nil => simp at mem
  | cons a es ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ord
    by_cases hit : pred a = true
    · refine ⟨a,by simp [List.find?,hit],?_⟩
      rcases List.mem_cons.mp mem with rfl|h
      · exact le_rfl
      · exact head _ h
    · have af : pred a = false := Bool.eq_false_iff.mpr hit
      have m : e∈es := (List.mem_cons.mp mem).resolve_left (fun he => hit (he ▸ yes))
      obtain ⟨f,hf,bound⟩ := ih tail m
      exact ⟨f,by simpa [List.find?,af] using hf,bound⟩

theorem supplier_two {O S : Finset ℕ} {es : List Entry} {C r m : ℕ}
    (cat : Catalog O S es C) (hr : 5 ≤ r) (hm : 2 ≤ m) : 2 ≤ supplier es r m C := by
  have mul : 2*r*2≤2*r*m := Nat.mul_le_mul_left _ hm
  have d : 2 ≤ max (2*r-1) (C+1) := (show 2≤2*r-1 by omega).trans (le_max_left _ _)
  unfold supplier
  apply le_min (by omega)
  apply le_min d
  cases he : es.find? (fun e => decide (r∈e.spent)) with
  | none => exact d
  | some e => exact (cat.bounds _ (List.mem_of_find?_eq_some he)).1

private theorem supplier_le {a z b : ℕ} {O S : Finset ℕ} {es : List Entry} {C m : ℕ}
    (st : State a z b O S) (cat : Catalog O S es C) (low : ∀ q∈S,m≤q)
    {r p : ℕ} (hr : r∈O) (hp : p∈S) (dv : r∣p+1) : supplier es r m C ≤ p := by
  obtain ⟨rpr,r5⟩ := st.old _ hr
  obtain ⟨ppr,p5⟩ := st.future _ hp
  have step := two_mul_le rpr (by omega) ppr (by omega) dv
  unfold supplier
  by_cases hi : p≤C
  · by_cases old : used p⊆O
    · have yes : (decide (r∈(entry p).spent)) = true :=
        decide_eq_true (used_iff.mpr ⟨rpr,by omega,by omega,dv⟩)
      obtain ⟨f,hf,le⟩ := first_match (pred:=fun e => decide (r∈e.spent)) cat.order
        (cat.cover _ hp hi old) yes
      rw [hf]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans le)
    · obtain ⟨c,hc,hn⟩ := Finset.not_subset.mp old
      obtain ⟨pr,c2,c3,dc⟩ := used_iff.mp hc
      have cS := (mem_union.mp ((graph st).1 _ hp _ pr c2 c3 dc)).resolve_left hn
      have rc : r≠c := fun e => hn (e ▸ hr)
      have tr := (Nat.coprime_primes Nat.prime_two rpr).mpr (by omega)
      have tc := (Nat.coprime_primes Nat.prime_two pr).mpr (by omega)
      have rc' := (Nat.coprime_primes rpr pr).mpr rc
      have odd := Nat.odd_iff.mp (ppr.odd_of_ne_two (by omega))
      have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
      have both : 2*r*c ∣ p+1 := (Nat.coprime_mul_iff_left.mpr ⟨tc,rc'⟩).mul_dvd_of_dvd_of_dvd
        (tr.mul_dvd_of_dvd_of_dvd even dv) dc
      have size := (Nat.mul_le_mul_left (2*r) (low _ cS)).trans (Nat.le_of_dvd (by omega) both)
      exact (min_le_left _ _).trans (by omega)
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (max_le (by omega) (by omega)))

private theorem smooth_empty {p k j : ℕ} (h : p+1=2^k*3^j) : used p=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
  rw [h] at dv
  rcases pr.dvd_mul.mp dv with d|d
  · exact c2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow d))
  · exact c3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow d))

private theorem smooth_bound {a z b : ℕ} {O S R : Finset ℕ} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S es C) (C1 : 1≤C)
    (small : ∀p∈S,cost p≤5) (sub : R⊆S)
    (smooth : ∀p∈R, 3∣p+1 ∧ ∃ k j : ℕ, p+1=2^k*3^j) :
    (∏p∈R,BW p) ≤ ∏j∈Icc 1 5, rootCap (smoothFloor C j) (count S j) (smoothList es j) := by
  classical
  have maps (p : ℕ) (hp : p∈R) : cost p∈Icc 1 5 :=
    mem_Icc.mpr ⟨Nat.prime_three.factorization_pos_of_dvd (by omega) (smooth _ hp).1,small _ (sub hp)⟩
  rw [← Finset.prod_fiberwise_of_maps_to maps BW]
  apply Finset.prod_le_prod
  · intro j hj
    apply Finset.prod_nonneg
    intro p hp
    obtain ⟨_,p5⟩ := st.future _ (sub (mem_filter.mp hp).1)
    unfold BW
    apply div_nonneg (by positivity)
    exact sub_nonneg.mpr (by exact_mod_cast (show 1≤p by omega))
  · intro j hj
    apply rootCap_sound (floor:=smoothFloor C j) ((by omega : 2≤C+1).trans (le_max_left _ _))
    · intro p hp
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
      have hh := cat.bounds _ (List.mem_filter.mp he).1
      exact ⟨hh.1,hh.2.trans ((Nat.le_succ C).trans (le_max_left _ _))⟩
    · exact List.pairwise_map.mpr (cat.order.filter _)
    · apply Finset.card_le_card
      intro p hp
      obtain ⟨hr,eq⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨sub hr,eq⟩
    · intro p hp
      obtain ⟨hr,hj'⟩ := mem_filter.mp hp
      obtain ⟨_,k,t,shape⟩ := smooth _ hr
      have empty := smooth_empty shape
      by_cases hi : p≤C
      · left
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
        exact max_le (by omega) (by omega)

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

/-- The exact three factors in the C++ per-node comparison, with the real multiplicities,
including missing recipients and suppliers beyond the horizon. -/
theorem remainingWeight_sound {a z b : ℕ} {O S : Finset ℕ} {e : Entry} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S (e::es) C) (small : ∀q∈S,cost q≤5)
    (within : ∃p∈S,p≤C) :
    (∏p∈S, AW p) ≤ remainingWeight (e::es) O (count S) e.p C := by
  classical
  have low := first_lower st cat within
  have bounds := cat.bounds e (by simp)
  have g := graph st
  apply weight_by_roots O S _ _ _ st.old st.future st.disjoint g.1 g.2.1
  · intro r hr
    exact supplier_two cat (st.old _ hr).2 bounds.1
  · intro r hr p hp hv
    exact supplier_le st cat low hr hp hv
  · intro R sub h
    exact smooth_bound st cat (by omega) small sub h
  · intro R sub h
    apply Core243Large.mersenne_dynamic (e.p-1) R (fun p hp => (st.future _ (sub hp)).1) h
    intro p hp
    have := low p (sub hp)
    omega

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
def frac (v : Ratio) : Core243Large.Frac := ⟨v.numerator,v.denominator⟩

private theorem inc_val (v : Ratio) {p : ℕ} (hp : 1≤p) :
    val (includePath v p)=val v * BW p := by
  simp [val,includePath,BW,Nat.cast_sub hp,div_mul_div_comm]

private theorem fold_factor {α : Type} (xs : List α) (step : Ratio → α → Ratio) (f : α → ℚ)
    (h : ∀v,∀x∈xs,val (step v x)=val v*f x) (v : Ratio) :
    val (xs.foldl step v)=val v*(xs.map f).prod := by
  induction xs generalizing v with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih (fun v y hy => h v y (by simp [hy])),h v x (by simp)]
    simp [mul_assoc]

private theorem tail_frac (first : ℕ) (hfirst : 1≤first) :
    frac (mersenneTail first)=Core243Large.mtDynamic (first-1) := by
  let start : Ratio := ⟨2^60,2^60-1⟩
  have same (l : List ℕ) (v : Ratio) :
      frac ((l.filter (fun p => decide (first≤p))).foldl includePath v) =
      l.foldl (fun acc p => acc.mul (if first-1<p then Core243Large.bWeight p else ⟨1,1⟩))
        (frac v) := by
    induction l generalizing v with
    | nil => rfl
    | cons p l ih =>
      by_cases yes : first≤p
      · have pos : first-1<p := by omega
        simp only [List.filter_cons,decide_eq_true yes,ite_true,List.foldl_cons,if_pos pos]
        exact ih (includePath v p)
      · have neg : ¬first-1<p := by omega
        simpa [List.filter_cons,yes,neg,Core243Large.Frac.mul,frac] using ih v
  by_cases big : first>2305843009213693951
  · have test : ¬first-1<2^61-1 := by norm_num; omega
    rw [mersenneTail,if_pos big,Core243Large.mtDynamic,if_neg test]
    simp [frac,Core243Large.dyadicCeiling,
      show first-1+1=first by omega]
  · have test : first-1<2^61-1 := by norm_num; omega
    rw [mersenneTail,if_neg big,Core243Large.mtDynamic,if_pos test]
    exact same mersennes start

private theorem smooth_tags (xs : List ℕ) (s : Node) (j : ℕ) :
    ElevenRemainingWeight.smoothList (xs.map (tag s)) j = smoothList xs s.openPrimes j := by
  simp only [ElevenRemainingWeight.smoothList,List.filter_map,List.map_map]
  change (List.map id _)=_
  rw [List.map_id]
  apply List.filter_congr
  intro p hp
  simp only [Function.comp_apply,tag,List.toFinset_eq_empty_iff,List.filter_eq_nil_iff,beq_iff_eq]
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_false, and_comm]

private theorem slot_tags (xs : List ℕ) (s : Node) {r first hi : ℕ}
    (hr : r∈s.openPrimes) (bounded : ∀p∈xs,p≤hi) :
    ElevenRemainingWeight.supplier (xs.map (tag s)) r first hi = slotFloor xs first hi r := by
  unfold ElevenRemainingWeight.supplier slotFloor
  rw [List.find?_map]
  have same : (fun e : E => decide (r∈e.spent)) ∘ tag s =
      (fun p => (p+1)%r==0) := by
    funext p
    apply Bool.eq_iff_iff.mpr
    simp [tag,hr]
  rw [same]
  cases h : xs.find? (fun p => (p+1)%r==0) with
  | none => simp [min_comm]
  | some p =>
    have b := bounded _ (List.mem_of_find?_eq_some h)
    have le : p ≤ max (2*r-1) (hi+1) := b.trans ((Nat.le_succ _).trans (le_max_right _ _))
    simp [tag,min_eq_right le,min_comm]

private theorem cap_take (f n : ℕ) (l : List ℕ) :
    ((l.take n).map BW).prod * BW f^(n-(l.take n).length)=rootCap f n l := by
  induction n generalizing l with
  | zero => simp [rootCap]
  | succ n ih =>
    cases l with
    | nil => simp [rootCap]
    | cons x l => simpa [rootCap,mul_assoc] using congrArg (BW x * ·) (ih l)

private theorem smooth_value (xs : List ℕ) (s : Node) (hi j : ℕ) (v : Ratio)
    (bounded : ∀p∈xs,2≤p) (C1 : 1≤hi) :
    val (smoothCap xs s hi v j) = val v *
      rootCap (ElevenRemainingWeight.smoothFloor hi j) (s.parts.count j) (smoothList xs s.openPrimes j) := by
  let n := s.parts.count j
  let l := smoothList xs s.openPrimes j
  let f := ElevenRemainingWeight.smoothFloor hi j
  have fl : 1≤f := (show 1≤hi+1 by omega).trans (le_max_left _ _)
  by_cases zero : n=0
  · simp [smoothCap,show s.parts.count j=0 from zero,rootCap]
  · have nn : (s.parts.count j==0)=false := by simpa [n] using zero
    simp only [smoothCap,nn,Bool.false_eq_true,if_false]
    change val ((List.replicate (n-(l.take n).length) f).foldl includePath
      ((l.take n).foldl includePath v)) = val v * rootCap f n l
    rw [fold_factor _ includePath BW (by
      intro a p hp
      have eq := (List.mem_replicate.mp hp).2
      exact inc_val a (eq ▸ fl))]
    rw [fold_factor _ includePath BW (by
      intro a p hp
      have mem := List.mem_of_mem_take hp
      exact inc_val a ((by decide : 1≤2).trans (bounded _ (List.mem_filter.mp mem).1)))]
    rw [List.map_replicate,List.prod_replicate,mul_assoc,cap_take]

private theorem cap_value {a z b : ℕ} {O S : Finset ℕ} {s : Node} {h : ℕ} {t : List ℕ} {C : ℕ}
    (st : State a z b O S) (cat : Cata O S ((h::t).map (tag s)) C)
    (nd : s.openPrimes.Nodup) (rep : s.openPrimes.toFinset=O)
    (parts : ∀j∈Icc 1 5,s.parts.count j=count S j) :
    val (cap (h::t) s h C)=ElevenRemainingWeight.remainingWeight
      ((h::t).map (tag s)) O (count S) h C := by
  let xs := h::t
  let rs := xs.map (tag s)
  have bounds (p : ℕ) (hp : p∈xs) : 2≤p ∧ p≤C :=
    cat.bounds _ (List.mem_map_of_mem (f:=tag s) hp)
  have hh := bounds h (by simp [xs])
  have floors (r : ℕ) (hr : r∈s.openPrimes) :
      2 ≤ ElevenRemainingWeight.supplier rs r h C := by
    have ho : r∈O := rep ▸ List.mem_toFinset.mpr hr
    exact ElevenRemainingWeight.supplier_two cat (st.old _ ho).2 hh.1
  let slot := fun r => ElevenRemainingWeight.supplier rs r h C
  let smooth := fun j => rootCap (ElevenRemainingWeight.smoothFloor C j) (count S j)
      (ElevenRemainingWeight.smoothList rs j)
  have jset : ([1,2,3,4,5]:List ℕ).toFinset = Icc 1 5 := by decide
  have proveJ (j : ℕ) (hj : j∈([1,2,3,4,5]:List ℕ)) (v : Ratio) :
      val (smoothCap xs s C v j) = val v * smooth j := by
    have jmem : j∈Icc 1 5 := jset ▸ List.mem_toFinset.mpr hj
    rw [smooth_value xs s C j v (fun p hp => (bounds _ hp).1) (by omega)]
    simp only [smooth,rs,smooth_tags,parts j jmem]
  have jint := List.prod_toFinset smooth (l:=[1,2,3,4,5]) (by decide)
  rw [jset] at jint
  have sint := List.prod_toFinset (fun r => BW (slot r)) nd
  rw [rep] at sint
  unfold cap
  rw [fold_factor _ (smoothCap xs s C) smooth (fun v j hj => proveJ _ hj v),←jint]
  rw [fold_factor _ _ (fun r => BW (slot r)) (by
    intro v r hr
    rw [←slot_tags xs s hr (fun p hp => (bounds _ hp).2)]
    exact inc_val _ ((by decide : 1≤2).trans (floors _ hr))),←sint]
  have mt := congrArg Core243Large.Frac.val (tail_frac h ((by decide : 1≤2).trans hh.1))
  change val (mersenneTail h)=_ at mt
  rw [mt]
  unfold ElevenRemainingWeight.remainingWeight
  change _ = (∏r∈O,BW (slot r))*((∏j∈Icc 1 5,smooth j)*_)
  ring

theorem cap_sound {a z b : ℕ} {O S : Finset ℕ} {s : Node} {h : ℕ} {t : List ℕ} {C : ℕ}
    (st : State a z b O S) (cat : Cata O S ((h::t).map (tag s)) C)
    (nd : s.openPrimes.Nodup) (rep : s.openPrimes.toFinset=O)
    (parts : ∀j∈Icc 1 5,s.parts.count j=count S j)
    (small : ∀p∈S,cost p≤5) (within : ∃p∈S,p≤C) :
    (∏p∈S,AW p) ≤ val (cap (h::t) s h C) := by
  rw [cap_value st cat nd rep parts]
  exact ElevenRemainingWeight.remainingWeight_sound st cat small within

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
    exact choices_pairwise present s lo hi
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    have range := choices_range hp
    change 2≤p ∧ p≤hi
    omega
  · intro p hp hhi old
    have short : p+1<2^128 := by omega
    rw [←true_tag st short old]
    exact List.mem_map_of_mem (survives p hp (old_shape st nd hp old (lower _ hp) hhi limit) short)

theorem choices_cap_cross {present : Bool} {a z lo hi : ℕ} {s : Node} {S : Finset ℕ}
    {h : ℕ} {t : List ℕ} (st : State a z s.parts.sum s.openPrimes.toFinset S)
    (nd : s.openPrimes.Nodup) (lo2 : 2≤lo) (lower : ∀p∈S,lo≤p)
    (limit : hi+1<2^128) (within : ∃p∈S,p≤hi) (small : ∀p∈S,cost p≤5)
    (parts : ∀j∈Icc 1 5,s.parts.count j=count S j)
    (survives : ∀p∈S,p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes →
      p+1<2^128 → p∈choices present s lo hi) (head : choices present s lo hi=h::t) :
    let v := cap (h::t) s h hi
    (v.denominator:ℚ)*(∏p∈S,AW p) ≤ v.numerator := by
  let v := cap (h::t) s h hi
  have cat := choices_catalog st nd lo2 lower limit survives
  rw [head] at cat
  have bound := cap_sound st cat nd rfl parts small within
  change (∏p∈S,AW p) ≤ (v.numerator:ℚ)/v.denominator at bound
  change (v.denominator:ℚ)*(∏p∈S,AW p) ≤ v.numerator
  by_cases zero : v.denominator=0
  · simp [zero]
  · have pos : (0:ℚ)<v.denominator := by exact_mod_cast Nat.pos_of_ne_zero zero
    simpa only [mul_comm] using (le_div_iff₀ pos).mp bound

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
  exact choices_complete (r.state.future p hp).1 (by
    simpa only [choicesReference,List.mem_insertionSort,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] using
      (show p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes ∧
        ((excluded present).contains p=false ∧ validShape s.parts p=true) ∧ excludesComposite p=false from
        ⟨raw,⟨ef,shape_ok r hp limit⟩,composite⟩))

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

/-- The only analytic pruning input to the recursive soundness theorem.
The cap ratio is cross-multiplied to allow a zero denominator. -/
def CapSound : Prop :=
  ∀ {present : Bool} {a : ℕ} {s : Node} {S : Finset ℕ} {first : ℕ} {rest : List ℕ},
    Realizes present a s S → 262≤a →
    2^s.twos<2*s.denominator → 2^s.twos<threshold*(2*s.denominator-2^s.twos) →
    ceiling s+1<2^128 → floor s≤ceiling s →
    choices present s (floor s) (ceiling s)=first::rest →
    let v := cap (first::rest) s first (ceiling s)
    (v.denominator:ℚ)*(∏p∈S,ElevenForest.AW p) ≤ v.numerator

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

theorem no_cap_prune {present a s S first rest} (caps : CapSound) (r : Realizes present a s S)
    (ha : 262≤a) (upper : 2^s.twos<2*s.denominator)
    (gap : 2^s.twos<threshold*(2*s.denominator-2^s.twos))
    (limit : ceiling s+1<2^128) (interval : floor s≤ceiling s)
    (ps : choices present s (floor s) (ceiling s)=first::rest) :
    let v := cap (first::rest) s first (ceiling s)
    ¬2^s.twos*v.numerator*(threshold+1)<s.denominator*v.denominator*(2*threshold) := by
  let v := cap (first::rest) s first (ceiling s)
  let W : ℚ := ∏p∈S,ElevenForest.AW p
  let N : ℚ := ((2^s.twos:ℕ):ℚ)
  have capQ : (v.denominator:ℚ)*W≤v.numerator := caps r ha upper gap limit interval ps
  have low := (div_le_iff₀ (by positivity : 0<(threshold:ℚ)+1)).mp (weight_bounds r ha).1
  have lowQ : 2*(s.denominator:ℚ)*threshold≤ N*W*((threshold:ℚ)+1) := low
  have N0 : 0≤N*((threshold:ℚ)+1) := by dsimp [N]; positivity
  have rat : (s.denominator:ℚ)*v.denominator*(2*threshold) ≤ N*v.numerator*((threshold:ℚ)+1) := calc
    _ = (v.denominator:ℚ)*(2*s.denominator*threshold) := by ring
    _ ≤ (v.denominator:ℚ)*(N*W*((threshold:ℚ)+1)) :=
      mul_le_mul_of_nonneg_left lowQ (Nat.cast_nonneg _)
    _ = (N*((threshold:ℚ)+1))*((v.denominator:ℚ)*W) := by ring
    _ ≤ (N*((threshold:ℚ)+1))*v.numerator := mul_le_mul_of_nonneg_left capQ N0
    _ = _ := by ring
  apply not_lt_of_ge
  dsimp only [N] at rat
  exact_mod_cast rat

theorem choice_bounds {present s lo hi p} (h : p∈choices present s lo hi) :
    lo≤p ∧ p≤hi := by
  have limits := choices_range h
  omega

/-- A successful finite traversal rules out every genuine integral state.
The remaining-weight estimate is its only mathematical parameter. -/
theorem run_sound (caps : CapSound) {present : Bool} {a : ℕ} (ha : 262≤a) (fuel : ℕ)
    (s : Node) (S : Finset ℕ) (yes : run present fuel s=true) : ¬Realizes present a s S := by
  induction fuel generalizing s S with
  | zero => simp [run] at yes
  | succ fuel ih =>
    intro r
    have upper := below_two r ha
    have d : ¬2*s.denominator≤2^s.twos := by omega
    simp only [run,d,if_false] at yes
    by_cases noGap : threshold*(2*s.denominator-2^s.twos)≤2^s.twos
    · simp [noGap] at yes
    rw [if_neg noGap] at yes
    by_cases tooLarge : 2^128≤ceiling s+1
    · rw [if_pos tooLarge] at yes
      contradiction
    rw [if_neg tooLarge] at yes
    have gap := Nat.lt_of_not_ge noGap
    have limit := Nat.lt_of_not_ge tooLarge
    obtain ⟨p,pc,hp,least,short⟩ := next_live r ha upper gap limit
    obtain ⟨le,hi⟩ := choice_bounds pc
    have interval := le.trans hi
    rw [if_neg (not_lt_of_ge interval)] at yes
    cases ps : choices present s (floor s) (ceiling s) with
    | nil => simp [ps] at pc
    | cons first rest =>
      have np := no_cap_prune caps r ha upper gap limit interval ps
      rw [ps] at yes
      simp only [np,if_false] at yes
      have all : (first::rest).all (fun q => run present fuel (after s q))=true := yes
      have child := (List.all_eq_true.mp all) p (ps ▸ pc)
      exact ih (after s p) (S.erase p) child (after_realizes r hp least short)

end OMA.ElevenReplaySound

/- The numerical pruning premise of the recursive exponent-eleven replay. -/
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

theorem actual_cap_sound : CapSound := by
  intro present a s S first rest r ha _ gap limit _ head
  have Hle : threshold≤2^a := by
    unfold threshold
    exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha
  obtain ⟨p,hp,least,lower,upper⟩ :=
    least_in_window r.state (by unfold threshold; exact pow_pos (by decide) _ : 0<threshold) Hle r.small
      (r.den ▸ cap_gap gap)
  have lowerAll (q : ℕ) (hq : q∈S) : floor s≤q := by
    unfold floor
    rw [r.den]
    exact max_le (r.lower _ hq) ((Nat.succ_le_of_lt lower).trans (least _ hq))
  have within : ∃p∈S,p≤ceiling s := ⟨p,hp,by simpa only [interval_ceiling r] using upper⟩
  apply choices_cap_cross r.state r.nodup (r.first_two.trans (le_max_left _ _)) lowerAll limit within
    (bounded_cost (r.state.total.le.trans r.small)) (fun j hj => r.counts j (mem_Icc.mp hj).1)
    (fun q hq raw short => choice_mem r hq raw short) head


theorem closed_of_replay {present : Bool} {a : ℕ} (ha : 262≤a) (fuel : ℕ)
    (s : Node) (S : Finset ℕ) (yes : run present fuel s=true) : ¬Realizes present a s S :=
  run_sound actual_cap_sound ha fuel s S yes

end OMA.ElevenReplayCap

/- Put the normalized exponent-eleven balance into the exact replay start node. -/
namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-- The part list uses the descending order of the published census job names. -/
def encode (v : Pattern) : List ℕ :=
  List.replicate v.fives 5 ++ List.replicate v.fours 4 ++ List.replicate v.threes 3 ++
  List.replicate v.twos 2 ++ List.replicate v.ones 1

def jobs (present : Bool) := (if present then presentPatterns else absentPatterns).map encode

theorem job_names :
    jobs true = [[5],[4,1],[3,2],[3,1,1],[2,2,1],[2,1,1,1],[1,1,1,1,1]] ∧
    jobs false = [[4],[3,1],[2,2],[2,1,1],[1,1,1,1]] := by decide

private theorem encode_sum (p : Pattern) : (encode p).sum=value p := by
  simp [encode,value,List.sum_replicate]
  omega

private theorem encode_positive (p : Pattern) : 0∉encode p := by simp [encode]

private theorem encode_counts {S : Finset ℕ} (small : ∑p∈S,cost p ≤ 5) (j : ℕ) (hj : 0<j) :
    (encode (partition S)).count j = count S j := by
  by_cases bound : j≤5
  · interval_cases j <;> simp_all [encode,partition,List.count_replicate]
  · have ne (k : ℕ) (hk : k≤5) : k≠j := by omega
    have zero : count S j=0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hp
      exact ne (cost p) (bounded_cost small p mem) eq
    simp [encode,List.count_replicate,ne 1 (by decide),ne 2 (by decide),ne 3 (by decide),
      ne 4 (by decide),ne 5 (by decide),zero]

private theorem initialNode {present : Bool} {a z b : ℕ} {opens : List ℕ} {D : ℕ} {S : Finset ℕ}
    (r : State a z b opens.toFinset S) (den : denominator b opens.toFinset = D)
    (nd : opens.Nodup) (small : b≤5) (exc : Disjoint (excluded present).toFinset S) :
    Realizes present a ⟨opens,encode (partition S),D,z,4⟩ S := by
  have costSmall := r.total.le.trans small
  have sum : (encode (partition S)).sum=b :=
    (encode_sum _).trans ((partition_value _ (bounded_cost costSmall)).trans r.total)
  refine ⟨?_,?_,nd,encode_positive _,encode_counts costSmall,?_,?_,exc,(show (2:ℕ)≤4 by decide)⟩
  · simpa only [sum] using r
  · simpa only [sum] using den.symm
  · simpa only [sum] using small
  · intro p hp
    exact (by decide : 4≤5).trans (r.future p hp).2

theorem present_start {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h37 : 37∈T) :
    let parts := encode (partition (T.erase 37))
    parts∈jobs true ∧ Realizes true a (start true parts) (T.erase 37) := by
  obtain ⟨s,mem⟩ := present_state h bal no257 budget h37
  refine ⟨List.mem_map_of_mem (f:=encode) mem,?_⟩
  have setEq : ([37]:List ℕ).toFinset=({37}:Finset ℕ) := by decide
  apply initialNode (opens:=[37]) (b:=5)
  · simpa only [setEq] using s
  · decide
  · decide
  · decide
  · simpa only [show (excluded true).toFinset=fixedPresent by decide] using present_exclusions h

theorem absent_start {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (no37 : 37∉T) (h23 : 23∈T) (h31 : 31∈T) :
    let S := (T.erase 23).erase 31
    let parts := encode (partition S)
    parts∈jobs false ∧ Realizes false a (start false parts) S := by
  obtain ⟨s,mem⟩ := absent_state h bal no257 budget h23 h31
  refine ⟨List.mem_map_of_mem (f:=encode) mem,?_⟩
  have setEq : ([19,23,31]:List ℕ).toFinset=({19,23,31}:Finset ℕ) := by decide
  apply initialNode (opens:=[19,23,31]) (b:=4)
  · simpa only [setEq] using s
  · decide
  · decide
  · decide
  · simpa only [show (excluded false).toFinset=fixedAbsent by decide] using absent_exclusions h no37

end OMA.ElevenReplaySound

namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-- A checked root replay excludes precisely its input partition under the
original normalized balance. Both branches use the proved analytic cap. -/
theorem present_job_excluded {a : ℕ} {T : Finset ℕ} (ha : 262≤a) (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h37 : 37∈T) {parts : List ℕ} {fuel : ℕ}
    (data : encode (partition (T.erase 37))=parts) (yes : run true fuel (start true parts)=true) :
    False := by
  obtain ⟨_,r⟩ := present_start h bal no257 budget h37
  rw [data] at r
  exact ElevenReplayCap.closed_of_replay ha fuel _ _ yes r

theorem absent_job_excluded {a : ℕ} {T : Finset ℕ} (ha : 262≤a) (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (no37 : 37∉T) (h23 : 23∈T) (h31 : 31∈T)
    {parts : List ℕ} {fuel : ℕ} (data : encode (partition ((T.erase 23).erase 31))=parts)
    (yes : run false fuel (start false parts)=true) : False := by
  obtain ⟨_,r⟩ := absent_start h bal no257 budget no37 h23 h31
  rw [data] at r
  exact ElevenReplayCap.closed_of_replay ha fuel _ _ yes r

/-- All twelve successful root jobs imply the desired exponent-eleven
exclusion. The computation premise requires a Lean proof for each job. -/
theorem normalized_exclusion
    (complete : ∀ present : Bool, ∀ parts ∈ jobs present, ∃fuel,run present fuel (start present parts)=true)
    {a : ℕ} {T : Finset ℕ} (ha : 262≤a) (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (without37 : 37∉T → 23∈T ∧ 31∈T) : False := by
  by_cases h37 : 37∈T
  · obtain ⟨mem,r⟩ := present_start h bal no257 budget h37
    obtain ⟨f,y⟩ := complete true _ mem
    exact ElevenReplayCap.closed_of_replay ha f _ _ y r
  · obtain ⟨h23,h31⟩ := without37 h37
    obtain ⟨mem,r⟩ := absent_start h bal no257 budget h37 h23 h31
    obtain ⟨f,y⟩ := complete false _ mem
    exact ElevenReplayCap.closed_of_replay ha f _ _ y r

end OMA.ElevenReplaySound

namespace OMA.ElevenCensusReplay


def children (present : Bool) (s : Node) : Option (List Node) :=
  let N := 2^s.twos
  let D := s.denominator
  if 2*D≤N then some [] else
  if threshold*(2*D-N)≤N then none else
  let hi := ceiling s
  let lo := floor s
  if hi+1 ≥ 2^128 then none else
  if hi<lo then some [] else
  let ps := choices present s lo hi
  match ps with
  | [] => some []
  | first::_ =>
    let v := cap ps s first hi
    if N*v.numerator*(threshold+1) < D*v.denominator*(2*threshold) then some [] else
    some (ps.map (after s))

theorem one_layer (present : Bool) (k : ℕ) (s : Node) :
    run present (k+1) s = ((children present s).map (fun xs => xs.all (run present k))).getD false := by
  by_cases o : 2*s.denominator ≤ 2^s.twos
  · simp only [run,children,if_pos o]; rfl
  by_cases g : threshold*(2*s.denominator-2^s.twos) ≤ 2^s.twos
  · simp only [run,children,if_neg o,if_pos g]; rfl
  by_cases b : 2^128 ≤ ceiling s+1
  · simp only [run,children,if_neg o,if_neg g,if_pos b]; rfl
  by_cases u : ceiling s < floor s
  · simp only [run,children,if_neg o,if_neg g,if_neg b,if_pos u]; rfl
  cases h : choices present s (floor s) (ceiling s) with
  | nil => simp only [run,children,if_neg o,if_neg g,if_neg b,if_neg u,h]; rfl
  | cons p tail =>
    simp only [run,children,if_neg o,if_neg g,if_neg b,if_neg u,h]
    split <;> simp_all [List.all_map,Function.comp_def]

theorem link {present : Bool} {k : ℕ} {s : Node} {xs : List Node}
    (layer : children present s = some xs) (rest : xs.all (run present k) = true) :
    run present (k+1) s = true := by
  rw [one_layer,layer]
  exact rest

def cutRun (present : Bool) (refs : List (ℕ × Node)) : ℕ → Node → Bool
  | 0, s => refs.contains (0,s)
  | k+1, s => if refs.contains (k+1,s) then true else
      match children present s with
      | none => false
      | some xs => xs.all (cutRun present refs k)

theorem cut_sound {present : Bool} {refs : List (ℕ × Node)}
    (known : ∀ z∈refs,run present z.1 z.2 = true) :
    ∀ k s, cutRun present refs k s = true → run present k s = true := by
  intro k
  induction k with
  | zero =>
    intro s h
    exact known (0,s) (by simpa [cutRun] using h)
  | succ k ih =>
    intro s h
    by_cases seen : (k+1,s)∈refs
    · exact known (k+1,s) seen
    · have skip : refs.contains (k+1,s) = false := by simpa using seen
      cases next : children present s with
      | none => simp only [cutRun,skip,Bool.false_eq_true,if_false,next] at h
      | some xs =>
        apply link next
        have all : xs.all (cutRun present refs k) = true := by
          simpa only [cutRun,skip,Bool.false_eq_true,if_false,next] using h
        exact List.all_eq_true.mpr (fun q hq => ih q (List.all_eq_true.mp all q hq))

end OMA.ElevenCensusReplay


/- Reuse the proven remaining-weight cap on progressively shorter candidate
lists. A larger supplier horizon sharpens this cap while the next prime still
obeys the original smaller horizon. -/
/- Independent kernel-checked checkpoints for the extended-horizon pair search. -/
/- Each minimal future prime is charged to one ordinary open child. When every
ordinary prime is at least 23 and the ternary budget is spent, only the five
dyadic multipliers below 23 can lead to another future prime. The exact
integer effective floor applies the Graham path bound used in PR #42675 to this restricted
set of multipliers. The full forest decomposition uses the earlier path
inequality and ordinary-prime uniqueness from the accepted reductions. -/
namespace OMA.ElevenRapid
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def factors : List Nat := [1,2,4,8,16]
def parentReject (p : Nat) := (excluded true).contains p || excludesComposite p
def multFloor (p : Nat) : Nat :=
  ((factors.filter (fun k=> !parentReject (2*k*p-1))).foldr min 23)
def shifted (p t : Nat) := 1 + 2*(t*p-1)/(t+1)
def enabled (s : Node) : Bool := s.parts.isEmpty && 23  ≤  s.first && s.openPrimes.all (fun p=>23  ≤  p)
def effect (s : Node) (p : Nat) : Nat := if enabled s then shifted p (multFloor p) else p

private theorem factors_ok : ∀ k : Fin 23, k.val=0 ∨ k.val∈factors ∨
    ∃c : Fin 23, 3  ≤  c.val ∧ c.val.Prime ∧ c.val ∣ k.val := by decide

private theorem default_lo (xs : List Nat) (pos : ∀x∈xs,1 ≤ x) : 1 ≤ xs.foldr min 23 := by
  induction xs with
  | nil => decide
  | cons x xs ih => exact le_min (pos _ (by simp)) (ih (fun y h=>pos _ (by simp [h])))
private theorem default_hi (xs : List Nat) : xs.foldr min 23  ≤  23 := by
  induction xs with
  | nil => decide
  | cons x xs ih => exact (min_le_right _ _).trans ih
private theorem item_hi (xs : List Nat) {k} (hk : k∈xs) : xs.foldr min 23  ≤  k := by
  induction xs with
  | nil => simp at hk
  | cons x xs ih =>
    rcases List.mem_cons.mp hk with rfl|h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)
theorem multi_pos (p : Nat) : 1 ≤ multFloor p := by
  apply default_lo
  intro x hx
  have h := (List.mem_filter.mp hx).1
  simp [factors] at h
  omega
private theorem mult_max (p : Nat) : multFloor p ≤ 23 := default_hi _
private theorem first_le {p k : Nat} (mem : k∈factors) (h : parentReject (2*k*p-1)=false) :
    multFloor p  ≤  k := item_hi _ (List.mem_filter.mpr ⟨mem, by simp [h]⟩)

private theorem parent_possible {a s S p} (r : Realizes true a s S) (hp : p∈S) :
    parentReject p=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rcases Bool.or_eq_true_iff.mp h with fixed|bad
  · exact Finset.disjoint_left.mp r.fixed (List.mem_toFinset.mpr (List.contains_iff_mem.mp fixed)) hp
  · exact excludesComposite_sound bad (r.state.future _ hp).1

theorem edge_mult {a s S r p} (st : Realizes true a s S) (en : enabled s=true)
    (hr : r∈S) (hp : p∈S) (dv : r∣p+1) : 2*multFloor r*r  ≤  p+1 := by
  simp only [enabled,Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq,List.all_eq_true] at en
  obtain ⟨⟨zero,lower⟩,old⟩ := en
  obtain ⟨rpr,r5⟩ := st.state.future _ hr
  obtain ⟨ppr,p5⟩ := st.state.future _ hp
  have odd := Nat.odd_iff.mp (ppr.odd_of_ne_two (by omega))
  have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have co := (Nat.coprime_primes Nat.prime_two rpr).mpr (by omega)
  obtain ⟨k,form⟩ := co.mul_dvd_of_dvd_of_dvd even dv
  have kpos : 0  <  k := by by_contra! no; simp [Nat.eq_zero_of_le_zero no] at form
  have mult : multFloor r  ≤  k := by
    by_cases kbig : 23  ≤  k
    · exact (mult_max r).trans kbig
    rcases factors_ok ⟨k,by omega⟩ with zer|good|⟨c,lc,prime,dc⟩
    · exact False.elim (kpos.ne' zer)
    · apply first_le good
      have e : 2*k*r-1=p := by rw [mul_right_comm,←form]; omega
      rw [e]
      exact parent_possible st hp
    · have dp : c.val∣p+1 := form ▸ dvd_trans dc (dvd_mul_left k (2*r))
      have small := c.isLt
      by_cases c3 : c.val=3
      · rw [c3] at dp
        have costpos := Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) dp
        have limit := (Finset.single_le_sum (f:=cost) (fun _ _=>Nat.zero_le _) hp).trans st.state.total.le
        simp [zero,cost] at limit
        omega
      · have live := (graph st.state).1 p hp _ prime (by omega) c3 dp
        rcases Finset.mem_union.mp live with ho|hs
        · have h := old c.val (List.mem_toFinset.mp ho); omega
        · have h := st.lower _ hs; omega
  rw [form,mul_right_comm 2 r k]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 mult)

theorem shifted_ge {p t : Nat} (hp : 2 ≤ p) (ht : 1 ≤ t) : p  ≤  shifted p t := by
  have h : (p-1)*(t+1)  ≤  2*(t*p-1) := by
    have zp : 0  <  t*p := Nat.mul_pos (by omega) (by omega)
    have e1 : p-1+1=p := by omega
    have e2 : t*p-1+1=t*p := by omega
    have h := Nat.mul_le_mul_left (p+1) ht
    nlinarith only [e1,e2,h]
  have hl := (Nat.le_div_iff_mul_le (by omega : 0 < t+1)).2 h
  unfold shifted
  omega

theorem effect_ge (s : Node) {p : Nat} (hp : 2 ≤ p) : p  ≤  effect s p := by
  unfold effect
  split
  · exact shifted_ge hp (multi_pos _)
  · exact le_rfl

theorem shifted_cap {p t : Nat} (hp : 2 ≤ p) (ht : 1 ≤ t) :
    AW p * BW (2*t*p-1)  ≤  BW (shifted p t) := by
  let E := shifted p t
  have e2 : 2 ≤ E := hp.trans (shifted_ge hp ht)
  have tp : 2 ≤ t*p := (Nat.mul_le_mul_right p ht) |> fun h=> by simpa using hp.trans (by simpa using h)
  have hn : (E-1)*(t+1)  ≤  2*(t*p-1) := by
    simpa only [E,shifted,Nat.add_sub_cancel_left] using Nat.div_mul_le_self (2*(t*p-1)) (t+1)
  have hq : ((E:ℚ)-1)*(t+1)  ≤  2*((t:ℚ)*p-1) := by
    have h : (((E-1)*(t+1):ℕ):ℚ)  ≤  ((2*(t*p-1):ℕ):ℚ) := by exact_mod_cast hn
    push_cast [Nat.cast_sub (show 1  ≤  E by omega),Nat.cast_sub (show 1  ≤  t*p by omega)] at h
    exact h
  have pp : (0:ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have tq : (1:ℚ) < (t:ℚ)*p := by exact_mod_cast (show 1 < t*p by omega)
  have eq : (1:ℚ) < E := by exact_mod_cast (show 1 < E by omega)
  have height : 1 ≤ 2*t*p := by nlinarith
  change AW p * BW (2*t*p-1)  ≤  BW E
  unfold AW BW
  push_cast [Nat.cast_sub height]
  have rewrite : (1+1/(p:ℚ))*(((2*(t:ℚ)*p-1)+1)/((2*t*p-1)-1)) =
      1+((t:ℚ)+1)/((t:ℚ)*p-1) := by
    have nz : 2*(t:ℚ)*p-1-1≠0 := by linarith
    have h1 : 1+1/(p:ℚ)=((p:ℚ)+1)/p := by field_simp [ne_of_gt pp]
    have h2 : 1+((t:ℚ)+1)/((t:ℚ)*p-1) =
        (((t:ℚ)*p-1)+(t+1))/((t:ℚ)*p-1) := by
      conv_rhs => rw [add_div,div_self (sub_ne_zero.mpr (ne_of_gt tq))]
    rw [h1,h2,div_mul_div_comm]
    apply (div_eq_div_iff (mul_ne_zero (ne_of_gt pp) nz) (sub_ne_zero.mpr (ne_of_gt tq))).mpr
    ring
  rw [rewrite]
  have rhs : ((E:ℚ)+1)/((E:ℚ)-1)=1+2/((E:ℚ)-1) := by field_simp [sub_ne_zero.mpr (ne_of_gt eq)]; ring
  rw [rhs,add_le_add_iff_left]
  exact (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)

end OMA.ElevenRapid

namespace ElevenMinimalRoots
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def roots (T : Finset ℕ) := T.filter (fun p => ∀ c ∈ T, ¬ c ∣ p+1)
def sockets (O : Finset ℕ) (p : ℕ) := O.filter (fun c => c ∣ p+1)
def W (p : ℕ) : ℚ := 1+1/(p:ℚ)
def B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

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

namespace OMA.ElevenRapid
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

private theorem apos (p : Nat) : 0 < AW p := by unfold AW; positivity
private theorem bpos {n : Nat} (h : 2 ≤ n) : 0 < BW n :=
  (apos n).trans_le (one_add_le_B h)
private theorem bone {n : Nat} (hn : 2 ≤ n) : 1  ≤  BW n :=
  (le_add_of_nonneg_right (by positivity : 0  ≤  1/(n:ℚ))).trans (one_add_le_B hn)

theorem path_effect {a s S} (r : Realizes true a s S) :
    (∏p∈S,AW p)  ≤  ∏p∈ElevenMinimalRoots.roots S,BW (effect s p) := by
  apply ElevenMinimalRoots.path_roots S (fun p=>BW (effect s p)) r.state.future
  · intro x hx p hp q hq vp vq
    obtain ⟨pr,ge⟩ := r.state.future _ hx
    exact (graph r.state).2.1 p hp q hq x pr (by omega) (by omega) vp vq
  · intro p hp
    have p5 := (r.state.future _ hp).2
    by_cases en : enabled s=true
    · have mp := multi_pos p
      have step := shifted_cap (p:=p) (by omega) mp
      have h : 2  ≤  2*multFloor p*p-1 := by rw [Nat.mul_assoc]; have h:=Nat.mul_le_mul_right p mp; omega
      change AW p  ≤  _
      rw [effect,if_pos en]
      exact (le_mul_of_one_le_right (apos _).le (bone h)).trans step
    · simpa [effect,en,ElevenMinimalRoots.W,AW,BW] using (one_add_le_B (p:=p) (by omega))
  · intro x hx p hp dvd
    obtain ⟨xp,x5⟩ := r.state.future _ hx
    obtain ⟨pp,p5⟩ := r.state.future _ hp
    have ordinary := two_mul_le xp (by omega) pp (by omega) dvd
    have height := effect_ge s (p:=p) (by omega)
    have small := B_anti (a:=p) (by omega : 2 ≤ p) height
    change AW x * BW (effect s p)  ≤  BW (effect s x)
    apply (mul_le_mul_of_nonneg_left small (apos _).le).trans
    by_cases en : enabled s=true
    · have m := edge_mult r en hx hp dvd
      have t := multi_pos x
      have h : 2  ≤  2*multFloor x*x-1 := by rw [Nat.mul_assoc]; have h:=Nat.mul_le_mul_right x t; omega
      have hB := B_anti h (show 2*multFloor x*x-1 ≤ p by omega)
      rw [effect,if_pos en]
      exact (mul_le_mul_of_nonneg_left hB (apos _).le).trans (shifted_cap (by omega) t)
    · rw [effect,if_neg en]
      apply B_step (by omega) ordinary

theorem root_old {a s S} (st : Realizes true a s S) {p} (hp : p∈ElevenMinimalRoots.roots S) :
    used p ⊆ s.openPrimes.toFinset := by
  obtain ⟨mem,leaf⟩ := mem_filter.mp hp
  intro c hc
  obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
  exact (mem_union.mp ((graph st.state).1 p mem _ pr c2 c3 dv)).resolve_right fun hh => leaf _ hh dv

set_option maxHeartbeats 1000000 in
theorem owned_forest {a s S} (st : Realizes true a s S) (F : Nat→Nat) (smooth mers : ℚ)
    (hf : ∀r∈s.openPrimes.toFinset, 2 ≤ F r)
    (charge : ∀p∈ElevenMinimalRoots.roots S,(used p).Nonempty →
      ∃r∈used p,F r ≤ effect s p)
    (hsmooth : ∀R⊆S,(∀p∈R,3∣p+1 ∧ ∃k j:Nat,p+1=2^k*3^j)→(∏p∈R,BW p) ≤ smooth)
    (hmers : ∀R⊆S,(∀p∈R,∃k:Nat,p+1=2^k)→(∏p∈R,BW p) ≤ mers) :
    (∏p∈S,AW p)  ≤  (∏r∈s.openPrimes.toFinset,BW (F r))*(smooth*mers) := by
  classical
  let roots:=ElevenMinimalRoots.roots S
  let A:=roots.filter (fun p=>(used p).Nonempty)
  let E:=roots.filter (fun p=>¬(used p).Nonempty)
  let E3:=E.filter (fun p=>3∣p+1)
  let EM:=E.filter (fun p=>¬3∣p+1)
  let wt:=fun p=>BW (effect s p)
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
    exact (show 2 ≤ p by omega).trans (effect_ge s (by omega))
  have effle {p} (h : p∈S) : wt p ≤ BW p := by
    have p5:=(st.state.future _ h).2
    exact B_anti (by omega : 2 ≤ p) (effect_ge s (by omega))
  have e_bound : (∏p∈E,wt p)  ≤  smooth*mers := by
    have decomp := (Finset.prod_filter_mul_prod_filter_not E (fun p=>3∣p+1) wt).symm
    change (∏p∈E,wt p)=(∏p∈E3,wt p)*(∏p∈EM,wt p) at decomp
    rw [decomp]
    have le3 := (Finset.prod_le_prod (fun p hp=>effnonneg (e3sub hp)) (fun p hp=>effle (e3sub hp))).trans bound3
    have leM := (Finset.prod_le_prod (fun p hp=>effnonneg (emsub hp)) (fun p hp=>effle (emsub hp))).trans boundM
    exact mul_le_mul le3 leM (Finset.prod_nonneg fun p hp=>effnonneg (emsub hp))
      ((Finset.prod_nonneg fun p hp=>effnonneg (e3sub hp)).trans le3)
  have assign : ∀p∈A,∃r∈used p,F r ≤ effect s p := fun p h=>
    charge p (mem_filter.mp h).1 (mem_filter.mp h).2
  let g:=fun p=>if h:p∈A then (assign p h).choose else 0
  have info (p) (hp : p∈A) : g p∈used p ∧ F (g p) ≤ effect s p := by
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
  have first := path_effect st
  change (∏p∈S, AW p)  ≤  ∏p∈roots,wt p at first
  apply first.trans
  rw [←Finset.prod_filter_mul_prod_filter_not roots (fun p=>(used p).Nonempty) wt]
  exact mul_le_mul hA e_bound (Finset.prod_nonneg (fun p hp=>effnonneg (esub hp)))
    (Finset.prod_nonneg (fun p hp=>(bpos (hf _ hp)).le))

end OMA.ElevenRapid

namespace OMA.ElevenRapid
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
  let rs:=ps.map (fun p=>(spent s p,effect s p))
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
    P.any (fun (r,L)=>(p+1)%r==0 && L ≤ effect s p))

def upper (s : Node) (ps : List Nat) (first C : Nat) (P : Prices) : Ratio :=
  let start:=P.foldl (fun v x=>includePath v x.2) (mersenneTail first)
  [1,2,3,4,5].foldl (smoothCap ps s C) start

def cut (s : Node) (x C : Nat) (xs : List Nat) : Bool :=
  let ps:=x::xs
  let P:=prices s ps C
  let v:=upper s ps x C P
  2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold) &&
    coverage s ps C P

def keep (s : Node) (hi C : Nat) : List Nat→List Nat
  | []=>[]
  | x::xs=>if hi < x || cut s x C xs then [] else x::keep s hi C xs

def run (scale : Nat) : Nat→Node→Bool
  | 0,_=>false
  | k+1,s=>
    let N:=2^s.twos
    let hi:=ceiling s
    let C:=max hi (scale*hi)
    if 2*s.denominator ≤ N then true else
    if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ C+1 then false else
    (keep s hi C (ElevenCensusReplay.choices true s (floor s) C)).all (fun p=>run scale k (after s p))

end OMA.ElevenRapid

namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenRapid
theorem rapid_upper_value {a s S x xs C} (r : ElevenReplaySound.Realizes true a s S)
    (cat : Cata s.openPrimes.toFinset S ((x::xs).map (tag s)) C)
    (P : Prices) (F : Nat→Nat) (hP : P.map Prod.fst=s.openPrimes)
    (hF : ∀w∈P,F w.1=w.2) (pos : ∀w∈P,2 ≤ w.2) :
    val (upper s (x::xs) x C P)=(∏r∈s.openPrimes.toFinset,BW (F r))*
      ((∏ j ∈ Icc 1 5,rootCap (ElevenRemainingWeight.smoothFloor C j) (ElevenPartitionBridge.count S j)
        (ElevenRemainingWeight.smoothList ((x::xs).map (tag s)) j))*(Core243Large.mtDynamic (x-1)).val) := by
  let vs:=x::xs
  let rs:=vs.map (tag s)
  have bounds (p : Nat) (hp : p∈vs) : 2 ≤ p ∧ p ≤ C := cat.bounds _ (List.mem_map_of_mem (f:=tag s) hp)
  have hh := bounds x (by simp [vs])
  let sm:=fun j=>rootCap (ElevenRemainingWeight.smoothFloor C j) (ElevenPartitionBridge.count S j)
    (ElevenRemainingWeight.smoothList rs j)
  have jset : ([1,2,3,4,5]:List Nat).toFinset=Icc 1 5 := by decide
  have valJ (j : Nat) (hj : j∈([1,2,3,4,5]:List Nat)) (v : Ratio) :
      val (smoothCap vs s C v j)=val v*sm j := by
    have jmem : j∈Icc 1 5 := jset ▸ List.mem_toFinset.mpr hj
    rw [smooth_value vs s C j v (fun p hp=>(bounds _ hp).1) (by omega)]
    simp only [sm,rs,smooth_tags,r.counts j (mem_Icc.mp jmem).1]
  have jint:=List.prod_toFinset sm (l:=[1,2,3,4,5]) (by decide)
  rw [jset] at jint
  have ws : P.map (fun q=>BW q.2)=s.openPrimes.map (fun r=>BW (F r)) := by
    rw [←hP,List.map_map]
    apply List.map_congr_left
    intro q hq
    simp [hF q hq]
  have sint:=List.prod_toFinset (fun r=>BW (F r)) r.nodup
  have mt:=congrArg Core243Large.Frac.val (tail_frac x (by omega))
  change val (mersenneTail x)=_ at mt
  unfold upper
  rw [fold_factor _ (smoothCap vs s C) sm (fun v j hj=>valJ j hj v),←jint]
  rw [fold_factor _ _ (fun w : Nat×Nat => BW w.2) (fun v w hw=>inc_val v (by have h:=pos w hw; omega)),
    ws,←sint,mt]
  change _ = (∏r∈s.openPrimes.toFinset,BW (F r))*((∏j∈Icc 1 5,sm j)*_)
  ring
end OMA.ElevenReplayCap

namespace OMA.ElevenRapid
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

theorem coverage_bound {a s S x xs C} (r : Realizes true a s S)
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
      ∃t∈used p,F t ≤ effect s p := by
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
      have ck : (p+1)%u.1=0 ∧ u.2 ≤ effect s p := by simpa using check
      have ho : u.1∈s.openPrimes.toFinset := List.mem_toFinset.mpr (rep ▸ List.mem_map.mpr ⟨u,hu,rfl⟩)
      obtain ⟨prime,gt⟩:=r.state.old _ ho
      exact ⟨u.1,used_iff.mpr ⟨prime,by omega,by omega,Nat.dvd_of_mod_eq_zero ck.1⟩,
        (desc _ hu).trans_le ck.2⟩
    · have eq := desc _ hw
      have large:= (r.state.future _ mem).2
      have ef:=effect_ge s (p:=p) (by omega)
      exact ⟨t,ht,by rw [←wt,desc _ hw]; have h:=(pos _ hw).2; omega⟩
  have hh:=cat.bounds (tag s x) (List.mem_map.mpr ⟨x,by simp,rfl⟩)
  have lo := ElevenRemainingWeight.first_lower r.state cat within
  rw [rapid_upper_value r cat P F rep desc (fun _ h=>(pos _ h).1)]
  apply owned_forest r F _ _ lower (fun _ hp use=>ch hp use)
  · intro R sub sm
    exact ElevenRemainingWeight.smooth_bound r.state cat (by omega)
      (bounded_cost (r.state.total.le.trans r.small)) sub sm
  · intro R sub h
    apply Core243Large.mersenne_dynamic (x-1) R (fun p hp=>(r.state.future _ (sub hp)).1) h
    intro p hp
    have := lo p (sub hp)
    change x  ≤  p at this
    have hx : 2 ≤ x := hh.1
    omega

private theorem no_prune {a s S x xs scan} (r : Realizes true a s S)
    (ha : 262  ≤  a) (cat : Cata s.openPrimes.toFinset S ((x::xs).map (tag s)) scan)
    (within : ∃p∈S,p  ≤  scan) : cut s x scan xs=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have yesParts:=Bool.and_eq_true_iff.mp yes
  let P:=prices s (x::xs) scan
  let v:=upper s (x::xs) x scan P
  let W:=(∏p∈S,ElevenForest.AW p)
  have h:=coverage_bound r cat within P yesParts.2
  change W   ≤   (v.numerator:ℚ)/v.denominator at h
  have hQ : (v.denominator:ℚ)*W   ≤   v.numerator := by
    by_cases zero : v.denominator=0
    · simp [zero]
    · exact (mul_comm _ _).trans_le ((le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero zero)).mp h)
  have low := (div_le_iff₀ (by positivity : 0 < (threshold:ℚ)+1)).mp (weight_bounds r ha).1
  let N : ℚ := ((2^s.twos:ℕ):ℚ)
  change 2*(s.denominator:ℚ)*threshold   ≤   N*W*((threshold:ℚ)+1) at low
  have rat : (s.denominator:ℚ)*v.denominator*(2*threshold)   ≤   N*v.numerator*((threshold:ℚ)+1) := calc
    _ = (v.denominator:ℚ)*(2*s.denominator*threshold) := by ring
    _   ≤   (v.denominator:ℚ)*(N*W*((threshold:ℚ)+1)) :=
      mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _)
    _ = (N*((threshold:ℚ)+1))*((v.denominator:ℚ)*W) := by ring
    _   ≤   (N*((threshold:ℚ)+1))*v.numerator :=
      mul_le_mul_of_nonneg_left hQ (by dsimp [N]; positivity)
    _ = _ := by ring
  have natural : s.denominator*v.denominator*(2*threshold)  ≤  2^s.twos*v.numerator*(threshold+1) := by
    dsimp only [N] at rat
    exact_mod_cast rat
  exact (not_lt_of_ge natural) (of_decide_eq_true yesParts.1)

private theorem mem_keep {a s S hi scan p} (r : Realizes true a s S)
    (ha : 262  ≤  a) (hp : p∈S) (least : ∀q∈S,p  ≤  q) (hiP : p  ≤  hi) (wide : hi  ≤  scan)
    (xs : List ℕ) (mem : p∈xs) (cat : Cata s.openPrimes.toFinset S (xs.map (tag s)) scan) :
    p ∈ keep s hi scan xs := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    have ord := List.pairwise_cons.mp cat.order
    have xp : x  ≤  p := by
      rcases List.mem_cons.mp mem with e|rest
      · exact le_of_eq e.symm
      · exact ord.1 _ (List.mem_map_of_mem rest)
    have no := no_prune r ha cat ⟨p,hp,hiP.trans wide⟩
    rw [keep,if_neg (by simp [no,not_lt_of_ge (xp.trans hiP)])]
    by_cases eq : p=x
    · exact List.mem_cons.mpr (Or.inl eq)
    have more := (List.mem_cons.mp mem).resolve_left eq
    refine List.mem_cons.mpr (Or.inr (ih more ⟨ord.2,?_,?_⟩))
    · intro e he
      exact cat.bounds e (List.mem_cons_of_mem _ he)
    · intro q hq upper old
      have seen := cat.cover q hq upper old
      refine (List.mem_cons.mp seen).resolve_left ?_
      intro eqtag
      have qe : q=x := congrArg ElevenRemainingWeight.Entry.p eqtag
      have := least q hq
      omega

theorem run_sound {a s S} (ha : 262  ≤  a) (scale fuel : ℕ)
    (r : Realizes true a s S) : run scale fuel s ≠ true := by
  induction fuel generalizing s S with
  | zero => simp [run]
  | succ k ih =>
    intro yes
    have below := below_two r ha
    simp only [run,not_le_of_gt below,if_false] at yes
    let hi := ceiling s
    let scan := max hi (scale*hi)
    have big : hi  ≤  scan := le_max_left _ _
    change (if decide (threshold*(2*s.denominator-2^s.twos)  ≤  2^s.twos) || decide (2^128  ≤  scan+1)
      then false else (keep s hi scan (ElevenCensusReplay.choices true s (floor s) scan)).all _) = true at yes
    by_cases bad : threshold*(2*s.denominator-2^s.twos)  ≤  2^s.twos ∨ 2^128  ≤  scan+1
    · simp only [Bool.or_eq_true,decide_eq_true_eq,if_pos bad,Bool.false_eq_true] at yes
    have gap : 2^s.twos  <  threshold*(2*s.denominator-2^s.twos) := by omega
    have limit : scan+1 < 2^128 := by omega
    simp only [Bool.or_eq_true,decide_eq_true_eq,if_neg bad] at yes
    obtain ⟨p,hchoice,hp,least,short⟩ := next_live r ha below gap (show ceiling s+1 < 2^128 by change hi+1 < _; omega)
    obtain ⟨lower,upper⟩ := choice_bounds hchoice
    have up : p  ≤  scan := upper.trans big
    have within := mem_candidates r.state hp least s.openPrimes r.nodup rfl lower up limit.le
    have mem := choice_mem r hp within short
    have cat := choices_catalog (present:=true) r.state r.nodup (r.first_two.trans (le_max_left _ _))
      (fun q hq => lower.trans (least q hq)) limit (fun q hq raw sh => choice_mem r hq raw sh)
    have child := List.all_eq_true.mp yes p (mem_keep r ha hp least upper big _ mem cat)
    exact ih (after_realizes r hp least short) child

end OMA.ElevenRapid

namespace OMA.ElevenRapid.Guided
open ElevenCensusReplay
inductive Plan where
  | node (scale : Nat) (rich : Bool) (codes : List Nat) (kids : List Plan)

def decode (C : Nat) (suff : List Nat) (x : Nat) : Nat :=
  if x==0 then C+1 else
  let v:=x-1
  let p:=suff[v/6]?.getD 0
  let t:=[1,2,4,8,16,23][v%6]?.getD 1
  shifted p t
def getPrices (s : Node) (xs : List Nat) (C : Nat) (codes : List Nat) : Prices :=
  s.openPrimes.zip (codes.map (decode C xs))

def valid (s : Node) (xs : List Nat) (C : Nat) (P : Prices) (rich : Bool) : Bool :=
  P.map Prod.fst==s.openPrimes && P.all (fun (_,L)=>2 ≤ L && L ≤ C+1) &&
  xs.all (fun p=>(spent s p).isEmpty ||
    P.any (fun (r,L)=>(p+1)%r==0 && (L ≤ p || (rich && L ≤ effect s p))))

def failure (s : Node) (scan : Nat) (rich : Bool) (codes : List Nat) (x : Nat) (xs : List Nat) : Bool :=
  let ps:=x::xs
  let P:=getPrices s ps scan codes
  let v:=upper s ps x scan P
  2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold) &&
    valid s ps scan P rich

def run : Nat→Node→Plan→Bool
  | 0,_,_=>false
  | k+1,s,.node scale rich codes kids=>
    let N:=2^s.twos
    let hi:=ceiling s
    let scan:=max hi (scale*hi)
    if 2*s.denominator ≤ N then true else
    if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ scan+1 then false else
    let ps:=ElevenCensusReplay.choices true s (floor s) scan
    let n:=kids.length
    let suff:=ps.drop n
    (match suff with | []=>true | q::qs=>hi < q || failure s scan rich codes q qs) &&
      n ≤ ps.length && (kids.zip ps).all (fun (t,p)=>run k (after s p) t)
end OMA.ElevenRapid.Guided
namespace OMA.ElevenRapid.Guided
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
    · exact decide_eq_true ((of_decide_eq_true small).trans (effect_ge s (pos _ hp)))
    · exact (Bool.and_eq_true_iff.mp eff).2

private theorem no_failure {a s S x xs scan rich codes} (r : Realizes true a s S)
    (ha : 262   ≤   a) (cat : Cata s.openPrimes.toFinset S ((x::xs).map (tag s)) scan)
    (within : ∃p∈S,p   ≤   scan) : failure s scan rich codes x xs=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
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

private theorem take_covers {a s S hi C p rich codes} (r : Realizes true a s S)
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

theorem run_sound {a} (ha : 262 ≤ a) (fuel : Nat) (s : Node) (t : Plan) (S : Finset Nat)
    (real : Realizes true a s S) : run fuel s t≠true := by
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
    let ps:=ElevenCensusReplay.choices true s (floor s) C
    have eqps : ps=choices true s (floor s) C := rfl
    change (if decide (threshold*(2*s.denominator-2^s.twos)  ≤  2^s.twos) || decide (2^128  ≤  C+1)
      then false else
        (((match ps.drop kids.length with | []=>true | q::qs=>hi < q || failure s C rich codes q qs) &&
        kids.length ≤ ps.length) && (kids.zip ps).all (fun (t,p)=>run k (after s p) t)))=true at h
    split at h
    · cases h
    rename_i good
    simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at good
    have gap:=Nat.lt_of_not_ge good.1
    have limit:=Nat.lt_of_not_ge good.2
    obtain ⟨p,hchoice,hp,least,short⟩:=next_live real ha below gap (show hi+1 < 2^128 by omega)
    obtain ⟨low,top⟩:=choice_bounds hchoice
    have raw:=mem_candidates real.state hp least s.openPrimes real.nodup rfl low (top.trans wide) limit.le
    have mem:=choice_mem real hp raw short
    have cat:=choices_catalog (present:=true) real.state real.nodup (real.first_two.trans (le_max_left _ _))
      (fun q hq=>low.trans (least q hq)) limit (fun q hq rw lim=>choice_mem real hq rw lim)
    obtain ⟨pair,next⟩:=Bool.and_eq_true_iff.mp h
    have cover:=(Bool.and_eq_true_iff.mp pair).1
    have member := take_covers real ha hp least top wide kids.length ps (eqps ▸ mem) (eqps ▸ cat) cover
    obtain ⟨⟨t,q⟩,mq,e⟩:=zip_cover kids ps member
    change q=p at e
    subst q
    exact ih _ t (S.erase p) (after_realizes real hp least short) (List.all_eq_true.mp next _ mq)

end OMA.ElevenRapid.Guided

namespace OMA.ElevenGuidedChunks
open ElevenCensusReplay ElevenRapid.Guided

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

def check (refs : List Point) : Nat → Node → Tree → Bool
  | 0,s,.ref i => refMatch refs i (0,s)
  | 0,_,.step _ _ _ _ => false
  | k+1,s,.ref i => refMatch refs i (k+1,s)
  | k+1,s,.step scale rich codes kids =>
    let N:=2^s.twos
    let hi:=ceiling s
    let scan:=max hi (scale*hi)
    if 2*s.denominator ≤ N then true else
    if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ scan+1 then false else
    let ps:=choices true s (floor s) scan
    let n:=kids.length
    let suff:=ps.drop n
    (match suff with | []=>true | q::qs=>hi < q || failure s scan rich codes q qs) &&
      n ≤ ps.length && (kids.zip ps).all (fun (t,p)=>check refs k (after s p) t)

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

theorem sound (refs : List Point) (witness : Nat→Plan)
    (known : ∀i q,refs[i]?=some q → ElevenRapid.Guided.run q.1 q.2 (witness i)=true) :
    ∀k s t,check refs k s t=true → ElevenRapid.Guided.run k s (fill witness k t)=true := by
  have hit (i k s) (h : refMatch refs i (k,s)=true) :
      ElevenRapid.Guided.run k s (witness i)=true := by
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
    | step => simp [check] at h
  | succ k ih =>
    intro s t h
    cases t with
    | ref i => exact hit i (k+1) s h
    | step scale rich codes kids =>
      simp only [check] at h
      simp only [fill,ElevenRapid.Guided.run,List.length_map]
      split
      · rfl
      · rename_i alive
        simp only [alive,if_false] at h
        split
        · rename_i bad
          simp only [bad,if_true,Bool.false_eq_true] at h
        · rename_i good
          simp only [good,Bool.false_eq_true,if_false,Bool.and_eq_true] at h
          apply Bool.and_eq_true_iff.mpr
          refine ⟨Bool.and_eq_true_iff.mpr h.1,?_⟩
          apply all_zip (fill witness k) (fun t p=>check refs k (after s p) t)
            (fun t p=>ElevenRapid.Guided.run k (after s p) t) (fun t p=>ih (after s p) t)
          exact h.2

abbrev Closed (p : Point) := ∃t,ElevenRapid.Guided.run p.1 p.2 t=true

theorem join (p : Point) (refs : List {q : Point // Closed q}) (tree : Tree)
    (yes : check (refs.map Subtype.val) p.1 p.2 tree=true) : Closed p := by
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

theorem atRoot {p : Point} {fuel : Nat} {s : Node} (eq : p=(fuel,s)) (done : Closed p) :
    ∃t,ElevenRapid.Guided.run fuel s t=true := by
  subst p
  exact done

end OMA.ElevenGuidedChunks

namespace OMA.ElevenGuidedChunks
def decodeCodesW : Nat → Nat → List Nat × Nat
  | 0, b => ([], b)
  | k+1, b =>
    let (x, rest) :=
      if b % 2 == 0 then (0, b / 2)
      else
        let v := (b / 2) % 64
        if v == 63 then ((b / 128) % 8192, b / 1048576)
        else (v + 1, b / 128)
    let (xs, tail) := decodeCodesW k rest
    (x :: xs, tail)

def decodeNodesW : Nat → Nat → List Tree → List Tree
  | 0, _, stack => stack
  | k+1, b, stack =>
    let tag := b % 4
    if tag == 0 then
      decodeNodesW k (b / 4) (.step 0 false [] [] :: stack)
    else if tag == 1 then
      decodeNodesW k (b / 8192) (.ref ((b / 4) % 2048) :: stack)
    else
      let n := (b / 4) % 64
      let mode := (b / 256) % 16
      let scale := ([0, 1, 2, 4, 8, 16, 32, 64][mode % 8]?).getD 0
      let lenC := (b / 4096) % 32
      let (codes, t) := decodeCodesW lenC (b / 131072)
      decodeNodesW k t (.step scale (8 ≤ mode) codes (stack.take n) :: stack.drop n)

def unpackWide (n b : Nat) : Tree := (decodeNodesW n b []).headD (.ref 0)
end OMA.ElevenGuidedChunks

namespace OMA.ElevenFirstPairs
open Finset ElevenCensusReplay ElevenReplaySound ElevenPartitionBridge

def validWindow (s : Node) : Prop :=
  2^s.twos < 2*s.denominator ∧
  2^s.twos < threshold*(2*s.denominator - 2^s.twos) ∧ ceiling s+1 < 2^128

instance (s : Node) : Decidable (validWindow s) := by unfold validWindow; infer_instance

def accepts (fuel : ℕ) (s : Node) (keep : ℕ → Bool) : Bool :=
  decide (validWindow s) && (choices true s (floor s) (ceiling s)).all
    (fun p => keep p || run true fuel (after s p))

theorem accepts_sound {a fuel : ℕ} {s : Node} {S : Finset ℕ} {keep : ℕ → Bool}
    (r : Realizes true a s S) (ha : 262 ≤ a) (ok : accepts fuel s keep = true) :
    ∃ p∈S, (∀ q∈S, p≤q) ∧ keep p=true ∧ Realizes true a (after s p) (S.erase p) := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨upper,gap,bound⟩,all⟩ := ok
  obtain ⟨p,hp,mem,least,short⟩ := next_live r ha upper gap bound
  have next := after_realizes r mem least short
  have good := List.all_eq_true.mp all p hp
  change (keep p || run true fuel (after s p))=true at good
  simp only [Bool.or_eq_true] at good
  rcases good with yes | closed
  · exact ⟨p,mem,least,yes,next⟩
  · exact (ElevenReplayCap.closed_of_replay ha fuel _ _ closed next).elim

end OMA.ElevenFirstPairs

namespace OMA.ElevenGuidedChunks
private def p_x0 : Point := (72,⟨[37,61,127,283,1151,6007,8191],[],1180659648019410323683,71,8192⟩)
private def t_x0 : Tree := unpackWide 545 0x4a33c42e39fc380452ecb9e838325e2cd41ca4022e84f61c1702cf20c0462cf60422059a818588a30da0c01025e74059545850b464408a0e02c1744830582f22c0816044830905cbd1a3c1802e2d1c14005a28180b88d140c02c2e890600b0ba680800b4503006882020b8507a062316a4b87a02110094583002191a810612a65c5e8d1e04461abcbe14010a058b964080b1735030059a81802045c022d83171606a0a0083068c86202008305b5109ac085846b4d80c05cb60c02cb20c0166a06008300818408621d5e2d1414160928e8fa0c29088f6145ca40a3d050ba9028f60cec2ce8363a2c18053b154685001689020009c4284807a02160b87b02165ca4324503230b1108a06170288d140c0b231722c18a805914042947223f81170ed485a2c08880948d604020690a31148b35050340a3c890945c28f42419021a620e02970d414010e0025102120b8d20414525c6c02021d2e5b060165906165416c1802048c0a5c3d050080e21c0b089ac08a8588c7a020b14971e819783a2c7a060b0bc7c060588c7d060c82c7c02028c525cd80c845c166a0615160d614010209035011702a31a818083234c614040610a0905cd204120b9a41858b8358100418068130831746051ac182cb835030b232e1a80b69a99170a7d0a0e81069e838b816112240142283802145c2c2d2280858b85e45810b80abcfa0c0b03c810b008a061601120cec8c4a548c0a0b2a0bd141400438811704a30f60c1617253d0100689228181a008920602c11204161a743d0500419d804467c060059e418165c1e418008d3081001223e011516624622828021400e20400138832f00b3e0104894b88a060322c4783004382c11914041603c81058089060201020c020122042cb92b5233d0302c654973d83001223d850038810014f40c5c014fc042c170f41406990238850b2e0bcf40414b80f40402c3c83048c8b8f20c03458f40c0d010e40c00838830b23170f60408a3013d030d0143d030d02194a64061a040c40c1406906162a1935032309069a8182c0d4142c5c1a808580d40c02061020740835141c2d182e228281664a4b914142cb817a2808297011404845d885af22818545a5119140c0342c8a0a0081021401022e0b0450100108a060041020c2c8c5c8a8b020457805141431052e8c8b0a064a4591204068e8b3d050041858461ec0801111e42802140903d07118905cf8042312173d8108c482e8b020a81ec1809079060121140400239031717828f80404c4f4c86a0c28080720a2a04321e8182950c87a061d121a1e828b42c467a062d8e2c467f020501e428585c5e7b020281e8180a2e1f40888119291f4086819014103050089062e15098979e80808a30145030d230288a06020d0720a42042e1e8182a10ba51e8185b5422e947f0646120d1e8282c07a0a162e07a021601e8180407102170047d062e1607b062e0b5a1ec182c421ec180a87c060121e418024450111024694d4f604190b4a3c856b291a19168b0e16ed651d30d458505cd5785a284848172346050bd18168d020059140c041a0810203a5c2d141402038830020e2045e050ba2c28160448108dd8168b0602d185d160c05c168b06002d161402a3d830040800d4183004180204d41d2e168a0e2e2c498a85161c5d28028cf6140d0168a02021a0c20c01171ac18008c20c02c6a0601634810b8b18ad3e812f2e2c0f60402340e40c2c2e0f40c0153d850024f41400b3c81004080127a060005020c2c05cf4043a050ba2c280a5c1140c02c22c18020c00052204117605a2c18b815788d1a042c2e528c8b028a5e2f4c05180c5a5c76168a0a4a2a2c4645850680b22818c808d0410102417228182e059160c010600089102108b2f1745830120f40c0083881045d8052a2c380b80514240745973d0103546168a0e2305e2d142c6578163d0335025d183d830e85971a818221635030148cb9ac18004c20400b2e8a020581745050bc4a3bb468b0602c5d19f4085e248eed1a6c180b2f2e8d1a040b08e3a282846269b92f2741817092545850004e2040165cf8040086102058238e9a060241e408280651424005a2408531781468317178168a121601e4380b17467c020b02e7a020b01745010580f40c018c18020c0013881058b83d810b97af8b3f810004f40cbc8e0b3d032f16171ac18021c0106102008100409181d8b4503472e0bc5a28185c5918d4042c14978e8c0200b1e438a8059e8180027102160e8b9e82858111f41804341c8180207102011167a06005467a060079022e07459ec09c82f1c091fc0a3c0805079060203472060201c41829508c7d020008d41070100d3905190013905054205cf4142c84173d051911120f4145e0b0f60405170f604bc540b3d83058173d030041840858a81e41918b2a07c022eb4009ec0888009e818b850467a06465c28a47c02621e808d418311000a2818b8572119e818b8b21179e8182c541e418090b9e4182e059e8180b07a060106871023a00235160408af01328a0a00a1e418085c1e81868021c4182a10b979ec0869d82865160c04320d39053902230d3e830505c3c850b2d17233d050b29422e3e051732120f41c1603d010080e20c0903c8301208a020d02072060341c81802040483c85044483e01034283c830d0083903232e010f804bc842c5cf40c46540b3d0305c483d030160f40c2c170f2045c2ad118f6044446013d0323225e8204fc04bc74685b13d810b414a2ec51a2c197df1d1a16c5180c462206f92a341816230d450500bc0a283908178b45830d005a28186814a191040c16461722418168cbcb91c0c016228491854116242e12089020121120402020408008408305c121320406820c3800840810042805c2d140c230588b0605c16448100b8c8b4d030ee3858d1380c1185c59340c2c235e2e8a020021020c0121320403420c28021401020408020244080044083000448810020c18020c0102029462d140c640445a281804040830162e22828210b1180c010a008100408210b1160c006a1418020c000522040528c5a282929d0222d140c020d0820a01a0441010b0089062e118b1140c161708b0600b1160c008306008300409781d2e2d140c1603d030b00f204e40b80a2818b40b765d140c5c840b5e8b020c8d0535030b06864f214bc58e8d0f40c2d7c71d1b4cfe0c1705463d0502c2e3d050088b3c81150168cf40c00b3d032f2e760b3f010103234e61404034e2141205cf4041205cf20c2c170f60c1a0b0f40400138830088b3c831746028f60c165c0f40c2c8cbaf0f4045c59a99253d01094691853d0317128123628a06762ca4c85d140c5dd8a4c85a28182d78e8d1140c11888122c1817054645030d02d291a2c18a8104a8d160c0201a810652120c9745030b008a0e2e160448105970bc8c062e1608d160c0c8168d0a00870040802040102034c8420300418004689102162e0450302c089060059140c2e4608d060081020c058b84d01233d1a5e148a0247551da8b35810046a5cf404321b1dd9b4181a765c02
private def p_x1 : Point := (74,⟨[37,127,283,751,1097],[],281560396721743,49,1098⟩)
private def t_x1 : Tree := unpackWide 410 0x140d2c870b91812d07310e859a8480497350517028b404040d2983004180204024b41402cb414028810b02d81058b8b20564c8b85393d872085b1213d890440a6a0607424d60c24111a808349408720e02c715467c0a2e0b0d404042e5e6c0612034810142a6a062e0516809188808d604110088a1202e128d14245c02cf41c2e250b3d0719002620a010308500468c8e40c0146a02161a745b020d32009c8185869d0d6040106202162e16808ba38085fc24f814029830041802041702cf61c05c2cf21c0166a020059e41800b458100b85a280803183004180204058b80c010a00810040846049e82a380b9ec28040c2140b069020581e40801679061d80b450105c0b3d030d010620a00430850502e6a0600b35010121a418b8248cd40400834e2141405cf40c00b3d010120f20c5c12233d0106a8c2cf40c0e8b0f4140286a0a008100408028d40c01020162e790a0022e7a0e118b8b35850161a818170b35010160f4140b82cf604008610201640811c59e818bcec167a0a8e5e17467e0a2f460b2e7d0a0b8b5e1f40816044850008e204058ba3768c0205c2c7906178b85914044a462c6b0606810c214068118818008710a0091e8082807a02034587a0208d8859ec280b325e7d0e0059e808004c2140b859b0180b233603004080348105c14b80453170b3f0100b3b2e8906090b991e8288c485d79ec18160d20c0d06306004308300b0f204460b1a6a060b804d60c05869060b858d40c0b06902170128d141c5c0b0f40c16054f21402e24f4045c11893d030582e3d03190b06b020582e790a2a0167b060902e7a0600c2040b23173d030170b3d0300b233d030051b00a28ba984a346811182af153d032317051a8097a31102767d024622051e83802cd2042e0a233d030d002610a0b03501058446a0623161740a3a3110a3601004b86a0a16522e727a0a46bc44147b0e0b2e5e8c7b06420b171ec082c17467a062a02c7a020b2e119e818a82c1e418020c5c582f3d81178e522ce4f60c08814f41407424f60c24088f40402a3153d830b01a418004c20c2c2e5e6c060165b0a00870040802040102014c18020c010201634831776522c6a022f340ad46ba048fe8e0a8e2da85c851414462c883d0305c143d05005973c8105d1855f84fa048e3d36a54588d060b5e74469918140b85232282868011c4282c07a020b0447a0623165e36810168cb88b062a02ced14051c464428f80c0b85463d830b01a4180b0d20c0166a0a0085004080204010a0081004082c0d1e418b85a9191e8085979d45358308c88b40c028b20c5c46146b02064840c069041808968080b164184a1094052428bc69ac286408520e0c8694818170534830b05c3c8323112f16d4f40c2e148ca4f20c0b2f2e74f60cb4231644f60c4217053d83054163d0100474b4144a32226b0a46457816a35050b8546523d050b9482bb3d87150053d03048525cf80c04062020440a7a060141e418b91828d6040b1d113e010028f41c5411853e010742e14f4040e8b853d01232e1579a9a4181d1644d62402869022a014d61c1206a0209035010481a808014d414008610200230810029a818008c2040d029a428746814d40c2c746af6a3e030b5e0b9d3d070680439030b00f20c1702cfc1c0bc88b3e0100e973e070088b3d010004e2140102001514040106008100e973e050004e2140102191a0050404010600813b23291644f81c0583c890480f40c0083881049703d030b858bcfa04125c0f40c0583d010d128c0f40c022e0f60c17160f40c2c03d0302c0f204171d053e05230b110f80405888f6045e5c7414f80c2316223d8108c1644f40c425c053d03084b94853e810b0683c832f163a35dc13e0106444b40c044b60c014b20c2c069062e0b46a4d20c02c89ac28014d414010200810029a818020402c464a41c0d052c87002288300d2903004180204014b414008a20c010216088d40c0102460d5214d804194a1a620a521a8c14d4142274586a0e0522bce8d60c02911a818058d40c0ba92f03004097829176747c0a0151911e8088c0a447a0600b1e81805cd60c01060009c409182912935830b814e9a818582235030b01a4280b0da042c171a818058d60c01022ea5a8147047b06762cea917827b062ebc14e9a9e8282d1888790a05c14e9e82858111e818580790a02c1e81803473060011c41801644810b08c5cf40c05d78b3e030008e2140163d01002c8a0202c7489ec18a8029ec182407a025e170a3a7a061708c29e82908585c7a0a1502c7a060d00529cc18160b9e408c950167a060101a730a0081c42858079061785c59ec1802c7a0605c1ec18008710601a0441010b00f4040d004e40c5d185e04f8040b0b8f20c340e8b3d030082264f40c0053c831711814f604168c223c832f0b829d3d031185af6a44f60cb45c4614fa0cbd0858b8fc0c05180fa0c8c59703d010b178e9ac0808964185b55e3a5a0217118135832102c6a06151496c18243a5a0682c44874d80444284a02
private def p_x2 : Point := (77,⟨[47,61,71,73],[2],34370395893,36,74⟩)
private def t_x2 : Tree := unpackWide 399 0x24a210f002410a0b0e8180b248500228810287a041a19011e8119090d014a43160d320488243404420e020d220101620d290305844b20424124080214818080c204041a29070582c810582c830b2a0b20c090b40c090bc0434022903251a0264a80401020d0b2503004290301a2903034c8a60c010616113a35010685a32d030042e6b060642cd60c01a828110d80c00861062e02a11e8083ae45cdc043408620c2e044a0201493252061286948186802520600b34810d231d01094681406214042060a17168084a648604064040b1c8130808d29111962bc14b41c1622490a058920c0418830040802208305849020151968485824830b0b8b40c5e162d0101716690a1a0b164291828b8d41c163a5c6a020b170d214050b9a818034d204088b1a4182e148cd40c0586a0616034810b82cb40c240b60402457a32e8300a2c830b05cb40c540b2c810b825e2eecf40c1d170b3d030442c3d0300abcbbb3e03178442cf60c17004f61400f2045c16233d03250206988282c0d2140b06b020581ec08004c414040610a01030810080e204018c18020c010205c596438e82d796828b80b350305c086a0a05970d61405c59a818081440858248300408165c35830b0490600810282d0300234a20434164a06016590a00451022e8c165a022e118b350100b2c83171da3166a0200882140099290303234a41405cb414440b2c8502910b2140286a0a00d34810b02c8100a2d030b02c810b223ae46d0617028d40c5c2ca509a8080596418b8742cd404068b2c8323520d166a022202bc96047a9204a424493204a44c0b8b2c83179a23166b0205c2cd224004a20c058b20c0b0b20c0b172c8305c2cb20c058b40c0290300408059681919682cd40405c59a81802d19e8288cb4167b06188b465e7a0202f167a06054167a060342cd40c0d0118818010c20c2c8c5c6a022e11859e8086864841c94c8681298900829050142d010142c811902aa1a63160d016324c62c5c142c81232216ec6d0a170a465c02170a23360305c166a022e0a07a0e17052336010baf0b1c8cfa0c00b3d010bd30bad7bb3e81004288100434c98818010d3101059d171a8085c2835011185471a6b0246bc2834d404946ed0264a6145c142d0100428810d020a204460b2f01068c90c082f165b06016348502970690619522cb8d60c160b9ac0814b8327a0a08ca459e438058b9e408222d187b0a014b8d604028b8f60c0445af3e030502e6902622216467a060285c7c060145c7a0a00b35032f0b859b40802041603c872d76238e2cfa0c125c46bcf81c058b9a8080b0b9e8080b171e80816d578b9e819291888b767b0a0582e7b060081008173d050b2303e010004e40c040c8e40c00e20c24108fc042c5d4918f404043feda94c8d318f00128870059a42802343101230882cf60c0283d0131321a04a40cc528d0132630a323401310700a56264620e2f173a2cda043588c811883824b8350502c2e690605c2cd4040586906162e46350300218408548c58d2042a23163c81010346102014348155323648098c08646810c40c01469020c868131030643409880874165b0292f494694c2802cd20c5c6a0b3d0103429012c8bc5a33e01023166a020165a0261493234c604043242060b1196808012081002420601a52020163481067c8d298701af5298c18c802520619004c404f41a430203452020c80948084a6204c40495ea3162d07002410a00870591972c8105c2cb2042cb84a022e012501004b9282819165b0a323404520e050697408340851060b8516818043451062e1196c080a193485118b069a8282c0d21c2406a060081022166a06014350302c1a80858b8e8d80417009a8180b0d20c2c845c6a02170a19370106864a614010a0085106069d0b350300218828028d60c04061022e050d8042c221a808020c2c44326a02164a5c980c2c12c280d2205004280204040a20401061a00948081a218300418585c5a02010d8e5d0a002c4c614004c988286a168cd614008a21c004a20c0b0b804bcb82a32d8105c1469060585cd40c54059a418b82c35010059a42802cd20c2de874b8f80c2e940a8cf6045c52622cf4042c0b4042c17766a061605a06014819d88a35e5e020052948185816418b8b096046264420e0088414058b20c02c6a0200452024a1a320603484040d1080801210501a420e0648414034a40c44029a819191058d60c5c581ac09883253020210100d29010644202550d02540e7aaa348614324a420a0325202021010104080b225b021e8187f812b0100441060348404058b204161280802208502c4906010cc180840c8c884f06010820406204f42cb92c08043202
private def p_x3 : Point := (80,⟨[37,31,47],[2,2],1122223653,31,48⟩)
private def t_x3 : Tree := unpackWide 420 0x34320e1a64330a011a2087000434c9294c49b408694c480bd1a32520e0b1716c18024a520a034840c740b2d030281a42894c810c40c0102168c8af16c08012f35010c40869883808352948280114428013252064a611a53063234148098804c9480801144198804c94808055fe940ed1a64060caa8131030059a4086207c8d32010d02644202038529914c6800a1d97026c12002510605834890050f2142e029a808ba302bb35810b0446a02004510216293254d40c08849a818052336030b02c8108e98b1a6d0e32e244247b12016348500b766b0600a5cd40c0406106008300a20c1a0a40c020a20c2e2c1a808582481164297810bf9f04811091e40882422fb9ec18051680b5904845f745850293b228b122f23992e7a124a160d60c1a0a60c010a20c008d188081646bcd61423162f011702d830582c8302c1a8080ba3350500a4045c0b60417012e01004d32e8a0e178167a060251a741205c2cd60401022f0b119fc08002720600c8141813588e24ba384859185cd614058b60402901552f05973d8512858e9b4181a0c80c00861060021c808940b360111c5e2cf6040462cf404bc059a8086802d12141705af3d030b8163d070b0233d0100206a04081607a06008100bb05cf614010a00431010161a4180b0d60c010a01030810080e20400b3d03002cf21c05919a81802cd414010200810069881802cd40c010212463b2e7b0200b35010b8146b0200451020d290a1ec18583a2a45050b02222428163411214bc0283dcba3808081a23458311805a2828588c17458500b0ba24180bc59f40801071021646761745830165c3d0300b0f20c00b3c8502c173d0105c05a280832052f46033b0102e8b060059e419d91c7059ec18168c2e7a0600d310305c166b02160e8a9120c16f474557a340858069141cd4b811d1b81858113485074b829a828020411161a418681435830081881858b834830161a418068c40c02c6a020b3a11368123163517228185a31a8b9140c17290b22818163a4a45830029a818020c2c0690600850040802048c5b2a28d22c081902510a461125030582c850b22461a8285ce858d614240690600b3483010184180b16818052060174082c888cd4044614b86b0246445af16c080e8b350100a404178b326b0a00480b2d8305476a5cb60c1da9166b063a170a3507029d0d2d85010184280296808482e350300b1ac085816818081a51060165906465c165d0211521664d414941a0139090599292e3d011882834f61c1929163d8106548b0f40434641589b8088de88811f0181695a971e81819522c7a0600a1e838014b9f018016790200535830b01b40858079062e2c119f4091af05069e818097460d40c0b069062eb45a36235012305221a8185c0a34830b01a42848325cd20c068118c28020c018c3802040102008300408020c2c0b9b0080d3204c20c00911a8181a0131031711829ac0845a85a5467a0a471c291129ec285c14327a0a06abc09ec28a823167a06090b8d8040a518b3e03011a0390302c5c3d05003a0300418020400439030340e60c00838830010810216178b9e838a846167a0e020b87a020059e83817161e808ba3a3059f40806809c4180320500408020c0d008e2041206a020a51859ec286a30287b06012e07a061782c7c0247d6445919f8182e0a1ec180b2e1e808b8b14a31ec085c0a327a062e2f9b1c09f029682eec59ec39180b2e7c0232240b9e838041a1c80824462e7d020d0167a060081c41801e418160b9e818160b9ec180167a060072065e2e07e021508c59e828120d404090b8f40c00b3d0300408176abc59e828059d2e7a0a0d0147a06008d0720608c587d0605c1f40804459e8180207106161707c0202d4a32e7a06005348300218418058d60c018808154864b9e8181d0d167a065e1102327f0617028d4042c2f2e64f4144a059a828be9a2cdc0c0b0b9a4380b3a35810291a2cf4145f11193d850161a408b8ec2cd41c16172d012508c59a438c81031050581a808340830830b0d231b00834165b020d058d414010a404010620600430830b01a808b8b118d60476d64464f60c0b171a418080c2141606a0216035011705a9626b023a94053503028d149a8180a363949f0082c1935010d3d0229070b2a0b21409172d0519472ed46b060d0596818023231830321a6206165223358100b2d0312bb0a2f850082c850164902170b24830b8b124282c250102c49062e09e042c341a42801150180596808c80469481800944185918b96808b8488cd40c16ec5d79b0183217350311868b6041af408a40c046588daa640a020d32520a01621a530600252064a3d02530200469481988046948081902f4c40c0c817a62021a04f4c8c40c6468131298123162f2d0105864b404023242020144091814c4d404010d29050d18812905006902023414408080c204f404699290500408008c2040102011af484040234620c01108280840c358bd4a430262012101010410a013234840c021ff4a04695028aa02530a00a5a024a0694818020c01a408009440804345102191a3202
private def p_x4 : Point := (67,⟨[37,47,127,8191,15607,24571,131071,433981],[],10141283966787004203693263277517,104,433982⟩)
private def t_x4 : Tree := unpackWide 326 0x2e4a1645070161a3d05054e808f414049111a24382c044852f0b8588a061746052f47050042802040102059717a34583058a41a8c0600110204542d19788b02230145d1614168c2e228180b23227a020b80b4503155e168c22818020c0583c830b82c228080285d140c005a2818480448300418080710a0101c4180585d14040202040809221e418582a747b0216011214162a74228185978a9d1160c00a2281802c4481171642a4768a0239825d2859160c5c85480bb1381c162a745e4d0508c24884d0501604c853b02e76a8b4d8505e0c894d8b002240800824438353a44169a1a03b1685161402e168a020059745850080810200810238b468c0e09011204420b8b230380407102230ec2d16040903c81058a53465c8c065e42762c7e025e050b9143405e2e3a34180084081058173d0502c0f40401061020b02e8d141c0b02e8a06008102c232e8a0e0081002cf40c001388100168a060005020444bc0b768a02230ec59ec382e059e81918b8bc59f0087617167a061782c7a0602c2e7a0a00810040828232e790e02c5cd4040586a0200b1e8280587a0200b1e8094970171d14148c8c702dda381800b458500168b020005020474880b22828442a307c020502e45050140f40c2c03c812305179723009797016ed140ca4b8462c8a0a11168c1ec08440b464585014173d83002cf40c2c03d8100b8b228280167a061601e409180b1140c2e02d1a3408110a46458500508a0a2200b460117023168d0252028b9160c8c882f168a06222c11af47831700b228282c0448501608a0202e0b4503004082c044830b8b5e11a30080e91171516040a48858a4d830110a5a8a065201485140c3a0168906528c8809460100588a021912811040c2e2317a301816171120c00b765d340c04d5e35340c005974d0500028102002d1804040d18a549094711816bd341c1660868b4d8b01482d3414004a24188ad08c2518048c028ba2c383b2f0b458300b0890a00811702c468c020b01e8082c079062216231f0080442912141785c5a300918110a7a060ec4429f4080d42d141403a168b021601e80820a905a68185811114045c0e80a2c088c028ff022ff2e0b5609008851320c8c5e22148d0600830505c8c8c020416a169b0a0110a469b0a02e0a460100288a0602010204001208081360b50b55870088511aac3800a2681858170990200509a0a020342441828ec2e8c9d062e00b268182c46172681802c45010b004c83005c59341400b174d0502e02d360c5c1604f8100104881231d85c593804740142eaa06464400b54831d2e142f1aab01844584626c1918282e26c185c461626c180b01a9b02008852680858763a449f020585ec88d5a14058a4e9360c000a08080162e9c0647298e85a74181617112045e2305a2c09a80b2345030e8bc168a0a00b19450900442932140402041829701160400522818080408305008b061605c450100a113e01002c8a0616011448123006a28185c0e81458302c0f2041d17d99a2d38040162281806841830008810600589a020b17971160c08c597a2c1805d91746010020810a02c2345010b05c3d0104606bb4e03001081061912811c818140790a02a3171e8180585d140c005a24080a8c5c450117817168b021208d24ba681805e9bd169a0601da5169a0a2302cb916045e08c68b4d8305c0b22818b88cbc59ec082fee15851a7019782e75545a6c188c170b45810b054e979340c00a2e4d0500164c8300b5e45da2c1805c29e81802c79061605d79e818020710a02c1e8080b0450101a85a34d0309046174c83002c43282060161e418190d024083002c89020b153a09a0a01244790a2117029e82805a3227a0a0088c7d060171e818b80b1e4185c05914048cbc2e14fa0c2e46163d010542c3c8305bb325c3e810a80a3d0300434c8e20c16bcc970fe042c153a1340c1d8922234e830462e0b4d0300ba32f4d87118882c8a12058465d140c8c05c5a2c182c841745030090f20c1197163e0102c173c810b828bd1a2c08b858348100597234d05005978e8d360c0172f16aa0a08e0b8b560300584c8103b05c5aa82800424418000a44080bc165d540c00b224080165e9a35601005971320c00b2f7d1aa8082c54e87a06160a9d1e81804911e8182a8c147c065e092e747b0246b5a834129a0a1742a402268181654e826818b82d0a909b021742a4042681816079062e0b42a47a02
private def p_x5 : Point := (70,⟨[47,6143,6781,8191,15607,37591],[],2417939757455076172318019,82,37592⟩)
private def t_x5 : Tree := unpackWide 415 0x323409898828340894c4140b4a233d050c4657973d070320b3c892d35322e2cf41c42523458f41c8e248af463e0505c7458f40c4617771cf80400b3c874711a9163e012117858f40c1417533f830068e40c02061060481e40829194971e818010d30831708c29b0182c2e35831723059ac09780a8c5d141c2e8c522c8b062f11af9746010b805a243a385a3292e45831182c44f40c32020e404842d785c8a0a016114140321a82061501f00918163b46010485c3c8300b0f20c8d4d78b2e3e8105a3149722828a45970e9e818b8460a7c060b0b87b062e460b1ec0978b87459140c462dd88af228182e460a45830165c22819180b1140c161d91a28282302d120c08c0b4d0101a0e40c008388300b08a022305c2d120ce6fa38e2e2c8d0204888790a0244519ec18021c64010d38810900f204142e1d3d010d00a3d030080d3903218e04bc5cf80442a46858f414ec248af2322c39280819410505918768b0602cb8450308e14768c022300b450302c08a063a5a2c1f0085c3a2c450517014228084804503001081062e058bd160c165e11a30085c02d121c17290b228285d181645812946051722c181403514142c0468b025e0a0351e04b45c0b228194951d859161c5c058f60c00b22808084a1041401020b01f40844059121401622818582f2345812f051708b062302c45030b721791a2c185a231745830842e168a060842e169c02228d7da8591804153a04ecf80c0491463d030101a39850008e214191a0e60c008388300b222280888b01e818b8501e8180407206007a060d01071060b85844810100e20c4448463d0110948d0b22828eca8e814746850052e468a0a002d120c165e0ca30080e8b174503155e0168b02178911464583010baf1d2342805844850646820818010408300b04c811116022818b8501140c020208186434104140142e890605e164581118ba947768e022a058448311121188a060505c45010a8e8117a2c1812228c45030d00a22c18c810344183010081060901120c2c5c08a06165c5e4745010c54992e2cf414253a3458f41406855e468a0e179a97164585090b88c8a060165c4503005889021623522e458500b223d0100b228c8a060029140c01060b0112140b0b88a020585c268088c022e450502c0890a0a05c651a04016448a0a0b00d45010042919dc55e1745850b97a305a282816465c7a062e0587b0a0059e4082c0b9ec0816465c2641a382d19776bd1a041403c8302972f728c8b021d8b5e23458308d69705a281817422c5e9b02422e059140c2d08b9788a060a85919140c0905c8a06005a346810c80434820a72468e04b9160c45ca3470b22c185cd5a5ced1916140a8b233d051700b3d030580f40c00f2041d12173d030bc882cfa04bc54462c8a0a2312175e458502c1722c282505d181c005a2818008d0ca4818016448300168a02002d140c002d32040106008102e0b22c186403504041702c8a062e0b045830585c228088c245d79140c230917a68f023abd1c0cd2e46010324408f40c0342a33d030101a3d830d0013903052a03d030b1508cf40c0905cf20c4624173f010b18a9325c8d063b0c9102458500d0a8c8a0a05c3a2d141424bc5c8c8d02160b8e9140c016228b0200117450515005a2428e81617450500806a081806805040c2c1708a061182c458305cbc748d0602c1120c02c224d0108823168a060282e450305c05a2818b9d8b461160c2d461622c280d021021c048448a06012228d1a0405458890600911469c0202a2c268081a04102140a8b089060121126818024451a74081516099021508c2d140c0162e8a0a00832f02cb88d02002d140c021a0810672bc165e691c0c425cb422c282a2c112140a8b08a0205458268081a041020c0a8b04c8105118a4ba28180b8e8b448517005468b0a0b2304605173146825e8e0a0b17045010585c22418164a5dad3469d0208c5845850041a2081805c2d14040b823018008408300591134041602e8a062e00b450305808906064044103108baf35238182a161120c0a85a3524e011a85c745a34080342a345030111af0d6a8d06420b805140c15085c2281859085d79140cbc54168c8c0623120b91c0c0102080819171679061662a4c8b9180c0c9102228280d0a8c4505002c890a2a08c591a0c00820808b81d16458100106a08290801174703292a0168a0a0501140c0042041824b8114042c02e8a0a0059120c0b82c8c020170b4503005889060597045031082c22c1802040850020810600289902024099020a01745030b03a2e8a065e2e98745d1e040342a322818088c344583190340482060a842e1140c5c2ad1188b022e7ad52918b450100d0b3c8504a3518b3d030b2d6a645c8a0a0b2d6a645d160c2c2152348a0a0124519141c012451a2c2800b448523016448a021205c4483002cba2c188c2ca45d1604010e005914481090089020a05c7514040248a3228180846525d161401a02810a230165d14140b02281800840832f46390b828d0605811214171608a060b805a68082e2c09a021700b450302c08a0600448305c08a0e0a8b0448700028102119516b4d51e04232a2d68d53e040582242846545845030001488108ca8b04d010c8d0208106054582640a0bb05ce8b46810d000a0419a9508c2d140c2c08cba28382c2e2f4681174602c8a0672162f64bd1e0c4202e8b0a0a80b450502a52168b060058ba6818008408102a290b4d810016890605405a680802e2d140c00b228184a011941010d0052281804035040c863810bcba30083b153a05160c012451a281868460545830082e8d4a2c1801644830aaf02d1a2818b9180b45050b858230097974602d1a048c59cc14a5c8c0247166b10d5e2d16040342cf20c8c311abc5a2808b9e8b3b5e7b020a03483230a2e766a02118d02767b02
private def p_x6 : Point := (71,⟨[37,47,127,1951,6781,8191,24571],[],151128787458853995383611,78,24572⟩)
private def t_x6 : Tree := unpackWide 533 0x12c4c81e8284a3518d40c19025c6b060342c7a062272021ec1814191e818b82b55a1f408498995e358306408d7a620a06858d41493140854f61445262b1093d852ac162b4c973d850190b3c872d1a992a2cf6142a3a0528f81402e04f41c0023883017163d03172305af3d83016233d83119682cf40c172152168b020222c7a0a125c461e8085a30447a060b88c29e80802c7906165407a060481e41805c59e80812228c7a061a0147b064a04698991cc1808341c419a894654bc7a062e092f8e7b0a2e0167a0e0b01e808040c2040202041816351979ec082c0d4051ca8740a5230388c292e05161c0b0448a0602e16450317230597a2c180b119160c465a0b2282816221140c0022041800b44831d1d8945a3408465ad42c9b020b87459141424b8462281802c450300224088c2cbc8914141708c2a2c085c230a450300588a0600b11204845c0b228185a117765e46030240ba282805c2d160402e1689062e02c8d160cbc05c8b0623016450305c8ca459340401518d22c38a81d1645051082c4a8a0e7a06205042c14b80f42414680f41401068e4140163d030010e2040163d03017163e810106434e20c5c58bc8cf6043a2c173c810e8b05cf2043a2c0ba240805e2d141c52238b22808a44716450114847164d0100ec5a2828160b9140c0b85a33d830004e2040b02e4d0302e0b468b060005020403b168a060581726818230b8b46050040801a05020c005a2c091c0ec5a6808588c5ced1414010a008300340a0408001408123005a28388c02d14140b05c8a060059ec081605c9a06002d1604460168a06058172681800b450111802d34041201a8a0a05c0145010020e20c8cbc58ecf60424aa39188c0200d0241070008810e05c2eaaf4585171083e070580f41c0583c810020e204008204082c0790a058547b020585445810580f20c0b0a88a0202c7a8d160c0252e8b0600c81410300322d340474585c6a8b062e00b450705979188a28397a30625d161c00b224085c581e80800b448308cb84a2d34040b8597a283800b448905c25168c0e006814083005c5a2808021400238810b02e22c08021400120408580b89b0205c322d141402c3489060085002cf4042c03d01001069240c010a002d14042c02280817128b450300b0c9320c000a0c18001408102e128b4d01172303d870580f21c0083903002cf2040583c830008e2040082081800240810580f2140b170f40c01622c08162e114041603c8302c5c22808bc2c7a8d160c23094ba2c18231297470102c5c3d8105808a2818582e2f45050ec2cf51a2c28580790e0009c4082c2e1ec082c2e116042f0c4ba2c1823128b4503023128b4d012f16ec2e3e0123160228a061716461e8085c029120c0b8597a2c280b08d18144403e050080e4140503d8300a0890202811604020390301408b02005d160c005a2818005a6808e8161ec1844421ec180a079060142a45010100810a3a24ec5c45010b2b4cec8c8d020a04445030b046448a062e3b230a450100b812281802c44831742bc762c8c020484519140c356a30148c0676050974752460300b089066a2519517914145c122f8e8b0e0585c8d140c01622828001408100418034448123005a28382c04485002cf40400838830160f604020388302c08a0223005a68082c07a022917124645832f05210ba2c38a8b046ed180446150b8e8c0a058112142e2c08a025f1dd817458311bb5e05a2818168cb82702802040401a81022e16044850580f40c06839030020e20c0042040a38ba60baf46031da382d1a30184602d121411af05a2818059709a0a008100408235e05a68085c091140c8c5c12768c021ea9325459e81a98c4e8d124605178348c0a2848174614450121170a45a282849508c45050540b468c020485c4503054168c8a065a8c0b2f7d1e042d08b9da922c182a165e751c0c2105c2a2c1801645030b2a0468a020b80445070160890e52542c8c45830b02e8c8b06317a035081c00ca240800140810002810606528029202150584505001689060044832f230b08c06232e5a1180c1716089020902e4503025785d1a38085a10b9791604145c08a0a16d45cbc7516141d05c2a2818050b9180c008202460b2f7645180c160ba322c191978165d160c001208280214010200810020c18020c010216170e9140c8c165e448b061708c2916042c2e089062e2c4676a51604230097228191b92f47025d18040c855e348a0a0022e45050080d2043812171140cee3a105af22c185a2c2345890ba10768d120582345010040810e1108c2d160c740bc0a2c1844118b45030b1108cf604220168a06520a2e1160c22058f4042200b4d0329050b84d830880b2280800b4485016545e8b0202caa397a700800b4483016542f4d810b808b0e008708805a24084402d12042200b4c810002810a02c23450101608d3404000a04180b0469a024a1a0650614008204280084083022230b4d831d017814d83088118b4d030b110468b0200209102008300104881002e8a060b90d33b4701291223112280858a8bce916048568ec09723408068090414840681230188a1178111a0c5c2a11788b06161504505170488c8a06008b00208102008100408020c0165c8d340c00b174d05002e2d34040118b4d81004083a242e45030440b2280868021040c8c88ec0a92300858f54992a45030313a344a281812910265160c01a04ca081809901a95060c346400a08182804483170a8568768b0200d1679062ee5052a102450305ad3532548a062e2d353225140c164252358a2c180a8e81458300911468a061a005458300868208180804083052a2108a0217866b15a467b0a03254d41403409842806893483025d915e64f41c0b9d163d070b00f40c2c03c832f165c8ec4fa04242e0f4042c088f41405c14f40400a3c81395e230a5cf614425c16a4f60c02c3d050b08c3d0100d0e20c1603d0116a3170b3d030946540f41c00e4040b2a0f40c25183b3e0105c483d03230b2a0fa04320d01390708c5d4813d85210b858f414a4aa3160f8145c2c0f60c00e40422160f40c04039010aa30b0f414092e0f41402c3d0100b0f404125c0f40c008d0e404148c5d48f60c2daaf2e1d3d85170053c870080e20c04680e20c0b320ba28180d118b4603002cba28085c581ec28020400e404162e0f40c5c0b0f40c02039010a518b113d83044583d03170283d030580f20c2c03d030340e40c0103883016089021185c09e8182ad46171e8185909707a0a462a2c1e8285c24467b021712231ec1802191c818020c0102054587a060889119e818050b9e8088af11b5027c0221148d127a0621a6523449f808068130830b1ea93254f404e5352a18e5cf60c0c950b3c830b2d8264abb22818216a344af458301275da52e8a0a012757974583011a020838021c048228902121504481055e541d928c020085090a82240828a81d4501010081060a5508114046408a5168d06010646906145e041d1a8d061a0014103052a02281858a918450317092308a060085004081020080d244090af0206bd46810c52990d39030b18ad233d0129c37468b8e6b020640978e7b02
private def p_x7 : Point := (71,⟨[47,1951,6143,6781,8191,9397],[],75559428274896112025489,77,9398⟩)
private def t_x7 : Tree := unpackWide 477 0x6a98b766b0a128127a0e034167916313a025c7a125f1ad45a31fc28168c4a7d062f17163601002cf21442058f40c09232e3d83005a33d01175aa6171cf60454757858f41c5d7d482d8a2c282e2c2d45891d178b0f404179704a281802c790a0081c41809045010540b2280801e4180214010200810160aa2c188c02518042f2e0b22838535e76651414000a0428580b9f0080168cba68180084081002cf60c00e60c34067028e2f2e174d160c2d185c3d051a9705a33d85475a44233e030160f4040b17973d830240f40417058f40c0b03d030039030020e2048c5e5c2cf60402970f414004388302e2c3d83023163d0308c2c5cf4140b8b463d830028f4040b9185a2818014448100b173d0321760b173d810488a32f3d0507614b8f8140143c81231d91163d830588c5cf40c8c0b0f41416170f4041606902014ba31ec1829165c7b064202c7a0216627578bed468503214b88a0e0581744870908d78ba2c280b8b114040165c8a0205e222d140c05d185a2819180b2e45030b805a281816231160c4a640d208182e2452751c0c002a24080b76745d160c0bc885a2c180b82d140c5c0588b068a2c762e46010002810e12235e17458300b2e228082f110b45010b1d9d0ba2c0846ec6a91646030160890a150584503002c89063b2f05a34583179182e8c0602e0b44830462e0b4d010b421708a02171c948a376458517c6b5168c8f0eef1f58b4625478323a3765c58f804471d0b768b0605c0b4505231d8b08b0a02e2c450310af05c8b0a0aa31a9180c008d081060125c26808016448302a8c164d010588cb8f60402c328a0600833b215e163d81002c890a211d859160c09119722c180168d14045d694c2e3a2c085e3214b9160c17013a22c28a82c1121401622419d80b46bd1a0412118ba282805c2d140c0406882060021c41802c450100b85a2419180b1140c0203883003d030c83404e20c230b85a28080b0448300b46448a0600d02410300c80a081803473020059e418b8c4eaf167a0202e1679121291462cd41417059a818580d40c01a620600b348102e0b3d030b00f40c00d3903002cf20c0465c5a2c08a9485a31e438522cb87b0e088587906170519358103a163d012102c3d01231a8b2f848c0e762c745e4c746030b81464f604161d1722818014790602c1e418b9d8587c02422c171140c12064f40c05834f20c5c02cf4140b824f21c01061605cd6040013905000993883005a13d030054f40c00b3c830161b0080167a0202e0945010465c3d8302e2c3d0300b2e22c18020408a30b3d050058f41c34010e20400238810900f20402970f40c0165cf40c5402cf20c1246173d8300b0f40402c3c852f0d0b4622c382c221140c01464ba28088c05a8b91614b45c0b22828842cecbc747030004e20c2d180f40c1703d830040e40c0102210b0b91414150b0fc0c010215016bd140c0905d1a281800b44830b011a28082e059140c2c2e528c8b06016227a060009c809ca301171160c5a5c162281859697237a458302a2c64f40c04834f40c00e20c2c460f60425228c2cf40c06858f414034e8b3e030100e2141203c810b2a03d012103458f8042cf54bb2e8c8e060948a30b4505002172283800b448705c1622c085e230a5d1804022168a06002d140c2c022418058450300806a0428121111404090744534045402c890a019023504141182cba2818582e1180c016748d025e05c05140c465e0b2e8a06058b8450508416a48e0600410214024448a02012112680884161160c01020428090448101204c810a80b4a8a060058d450317005a2418597230458100681204180445a5450311c222d2a3c08461a16450502e022282805844850a81622c085a105c468100b089061605c751404842e022281805844830b210b92a2c08008d214016690a0911461e4388c5c2d79e83808859e8280b07a0601a1c41824b88c7a0211828b9ec180b07a06000904041716a48cf4142e02cf2140b460fe041603d030080e20cbd08b83d831195160f20c0b1108a0a00050204bc1644468e022f04459ec182eec167e061601e80968b85919e81854059e828016790a0071060011c4180164481170163d03008193903068023885016223d050040800471060b460b9f4082a05912040923173d030008e20c0163c8500b2e3d030058fa0402e2c8a020b85919e82816742e7a0a17016790a0083005cf40c465e173f010580f40c0203883005cf41400b3c8505c483d030161a818020417121d22c1800a7a0a0201c4080204323401388302a05a2408bc22167b0202c2e7906150167a060059e42800871060681d0180107106016112045c0b0f40c020d4a39030a9183e05024b83d010043438830122e22808bc8c2971e818465c2c7a0605c5879061546161e818125c1e8180587a022e02cd2042c05cf20c5c02cf20c164a4518f40c17990a5cf40c118d0b3d03017023d030058f20c5c840b3d8101a8c2cf40c2c0b8890a0b42d638baf45830b0aa976468a0a0228c2d141c00b2283868011020400120408480448108e14ba3928f0a01a0240870b805a2818b8581140c160224197a102c46010b80b328a0a0021020c2c0b88c021a1900504141602241816171140c420588b060080d40850120890600149a0202408a64082c044830b765c8c230088c052e95140c172f05328d0201d165d160c541785a30080297464503002cba2818a802d120c12460ba2c1805845010093abcba28182f11462d180cec230a5dea3818bc173a2d160c548c0b2300918b5b0699776460123035785a2808d464bcb9ec1805c59e4283abc5c59e819d845185916141d9d17168a060bc885a345030170a228180044103178e02c8d020162e45032105e2c8a060462cbbb460502e165e8b0602c1ec1801cc18020c01025e8e1623460302e165e8a0a210b07c0a0081c43809079020241e40809044810540f60c0083883009089022d0b08d180c2102e8c06002d120c0540b4d010b0eaf172281808a30b45030052e22818016450309008906005914042e08bdda33d8300b9a818004c20c2c3abc5cf40444c4126a0a0525768cd60c08cb9a82802cd21405c59a4182a462c7a0a2309171e8181607906017167b020adf462c7f022eb423167a0218af465cde045c29d979ac182c16819685bb465c02
private def p_x8 : Point := (72,⟨[37,47,127,1951,6143,6781,8191],[],37783734539080220326463,76,8192⟩)
private def t_x8 : Tree := unpackWide 584 0x3d4a034f4240016264684a7212460b22767c0e0b232e0337f7a8d1602e2cd40c01a408532381458b005c7468a0600810171754f61c02885004280204010200830040802cde0c02a810059b4080c1fc0091fd78b46871181634f40c2302c6a300802e25141c00b3d85004080167a06190167a021182c69e8185a8c163516043234188082af08cda041182cf61402c3d070482c810081841812079022105cd604140b4040ecbc5a2c18282e350100b2e6a0a008100b1a408298b8e35161c02e2cf60c140b6040bc168a0a0059121400b3d0106818808080c40402f028a060009d00805af1a7a060009cc180167a060a05b020162e7a0a0168cb9ec2802cd40c2f0c9a8180b0790a016350100b226a0600130830009840823b1167c06c200529d028bcec5cd60401061605a020b85a33503017166a0a001308100b1a8180520242bc165b028e8c085c7a0e1208979e848058cd34505230166e0208eca051614035328b0e1ac4194a720200c20c008690600b34830059a81802cd60400e2048c2f0b3d81008173d055d02e4973d05168166b06020308323120b80411d88b3d0300c8b3d03004184085817358121120b6042c6918bcfa1400b3c811701129ac08ecbc90591415560a3311722c4817059142cb4d4b82c8b1209110790600a1e818008710209110448b0bd31617a28180b0d4042f4c2c2f4d070160f4042f0aa2d3614042fe162f8d2703805e2c990a0a460baf45831a8b8168d360cbc16bf4c5d3c0c4602c5d340c1700b4d0301604d0300419197160450114c178beeaa02231707b0208c5e5d140c44ec8cbcf6045c16535fad3c2c058228080b825161c0165cf804bc0b765cf804005a280805e5e3a68180092e9a1206b5e165d56140762c8d360400b234c8100168a02002d140401d914d032f005a2c08068720a0161e4080587a0600b11404064946a08280167a060005020408f5af2e8f0205c2845830160ca2808028ba34583002cba2818abb2f2a8b45030034e40c0102471222234681024446a02153a2f094607175f460091fc5a78180b129d450700b2f1a8b0600b172642800b26418580b912042c05d1a2c08058d60c2c231b0080587b020142e4503002c8a062abc05a3458102488468b021654745ea69b0e230285d7a68182e02d1a6819082c0ba681855780b470302e05a2c18b802d140c05c592a2808bc4888469c022312221e808058790e09488b1f0285c161e4085a305c458109488b0f80c2c1708a0a0051e41805879020161141401060005040c01d2e8d0a008300408002710600151204014228182e029e4085894888d160c460d0a228087aa4b8591414252246128b0e467605782e9f0a425cbc05a6828242e23450301185a2819781185458311817768b060582e7a06017167a02090b8469a0e00169a06006b102920a2301546010680e40c2e03d83171603d030b0b97a33d810058f60402c174d83170238e15360c06839030020e20c02c224082c0448302c5ce97a281805911120c00a2e8a06002d140c040946a08181a072060081c4180b04481032145c8a02034288d14042c4a448c4d071786428bbb4d030bc2eaa2d36045e0d0a234d030bc460b4d833bdf1ae48b4d850b465e2e8e4d8f1dc2a35e0247fa69e060ec2cbd1a6c28582e23a69c0a0230b769a0e01a0471020bc8c169b0a0009c408119dc5a7408005a681802c5d120402c3d0300b0f40405c58f404010bf91d1bbbe2d56142385c5af76aa0e160b810bf88efab0380bf585c7550901185a2818170591404bc118b1340c2e4605a340808dda98b5707002c8902005914040052f2a8280204002d340c002d320402f4716aa0a00169902008100b462281805972f450100b76174e0300b461340c230b8b228080b859140405c168a02a65f23165d1d540c16022408162e8efd34605011171dda280801479020581e8181622bd19f008162e5e2682808859140402c8c4d030110b1340c2c03c83002cf20c0163c81059703d0105c162281816745c45030050f2047605c5a34d090bc0b765d3824005a24182317167a0202c17469b06008101629975eab060004910602e2c7a0600b2e7a06008104647168d060005020400b2e8b0a0d45e2d16040d45e2d360c059711a2c180587a02118171cba682817821d8b55830089d8ba6ab0a02e2c26c288c76162e9e0200b112042c022408236a165d1a042f0174cbaa818230169a0602e52169c060465c29160494c83408e40c0203885090b918f60c8c162e3d810b1546523e011ea92e0b22818592911189a0e2f190a172681800b264280442d140402c625d340c002d34140089021646045180c16230fc045e1a14234d050908c88f60c00438830039070040801cc1858079060b0116045c03d8101702d34140217fd676ef7c5a6c18768c2d79e81859182e7d0e0059e8080b3a368500438020401020081004280204010205c167d0600b9ec280d0cc0c010600b1e4080167906002d14040123f8b9dc5a7418000a4828168c1145830052e3d0147010bfeb2f80a74080d0a1e4185404e87b062a1207a0600812f496a5c17dd3c040053d525c647d06016347a062e313a02bd160c1619222281858192245030068522c180d00502142417235a8b0216118b916040ba50b228197a4b516642a9d0623eef548b1ad69e021735790519161416d518a4f80c14971d3e0300b113c830b074228a060110545030028ba281800a7a06008302e2c3d03118583e0305c0fa0c0583c8300b08a0220a3352e458302e522c89065e412e6a2efa70082c747545c7a06468e5c2c7a0617762cbc7b062d168c35830845c6b0601634831708458f4044634086b060b8107a060a174a1e818b816bc7a06722e088c7b060171e81832011c41858b5a8b914040090d19189c838025c5e7a0a42148b1e458058791202c8cd4040b82cf4140b05cf41c0226a0201635051a85c6f0202e5c06008100a2140290100a40c040a20c021298c0808c59e818028d2042cbc173d0505c591cf61c18918b3d090175e04f414024b20c05c49a808178b2e7a0e05c58d40c002388100b2e6b060059ec1802040bd185a28180b8b1e818058d20c010202e2cd6040166a02035d8b360107a2d7973d87002173d8700610600b358100610600c40c01060059e408081481858168182817418020c010200b350300128830059a80802cd20405992e0105bb2e466c02165e0b9e8182c5c3501068168cf4142f230b3d031191168e6a0a0597168280596408b824940405119a8180b1735030b02c8101068610a0b2216c08597230d40412111a81919747161ec182cbd18b9e838162e35850059ac0802cd4040b465d4cf80c05973b3d8500b193d8500b9ac080310100418034c40c2c462e010465c2cf40c0b8b473d830165c6c0600810488c89a81978682c7a0a5a2c8cb87a061505a335030242e6b0602434850d018c18020c02038810d018808597034850059ac08162e350500b326a0201664d40c01269060049e8085955e75d9ad1c14a627b91460277f4683036985c75e8b0a72232e0b45050a82d1af3d810a82e4b13d010b00f21400b3d03016153d8100b2e8cf41402e2cf6140025cf40c00262020081005973e030008d390300118418004c40c018c18020c01020485cd20c5a25dc72e6e024705919140c451c0922c19866af059160c0b82c890a0161e41858a8e8bd140c048888a0600546458300597224097c54d2e0b26c08021a3103002bcb8f6040d238e6b06008b8d40c016bcf40c44f4093d0302cd625e8cfc0400d
private def p_x9 : Point := (72,⟨[47,1951,3391,6143,8191,9397],[],37785285544930351847579,76,9398⟩)
private def t_x9 : Tree := unpackWide 567 0x6204b86b0e0c858d41c1a0620a0165cd22417161a81817025b0602cb964180414418160d2045c8c2c3d030581a6a0202e2cd6040b859a818058d40c01026b3b465cdc0c05c59a41802cb9e42802c790a017167a0600b2e7a020baf23167c025f17462da9f40888c835052312bb2e6b122202c79160501e808b8501140c841406a281824065140c34038830024f20c2c465ce4f41416175e6a060168cd40c2f230a6d020b232e727f02110167a0600830900d3d81088163d03014323e81173a058f60414171a458058d4241a0098408008c2042cb8646c0619034c404040610600834c20c120690a00130832976049b40858a85c0200b1e8582c079020b01e40859701ec181607a0200b327c020234071060b2e0c9ec08141735050059a828020c0b06a0216bc113781170166b0616034810285c6a062e058d60c2c06906016358300630600830004e2048c285c6b021702cd21c1723166a0a058b8d61404038810059a80858171e8280167a060081c40802c7a060081c4085c462cd40c2c0b8f41400b3d030040802c7a0600812317178b3e810b8c859a41978b8cbb167d0205a523350700d462cf41c3a0b8b3e073b050b9d3d810282e74f40c0505cf4048c1417528a060141745011483518b3e830b1d05c8b0a231102d16140b46a42e8a02002d12042c2211a282876142e75160c173a0b768b0646028b9e8282c5c1ec085c059e818b8581e8182c0790600b1e8180b0790a054587a0205458450105c143a8a060581144832105af08a3408ba900519160c16740ba2818b8740b450305888228180284503001081023a0d0b34870888c59ac38058d41400261022e02cd20c17029b008058d41400261022e02cd20c16089b40802c7a0e0b02e79020059e418020c2c5c1ac08b8059e41816089e81800a7b060059e408743578b35830b11118f614460a173d850b00f41c06804e2042c2e233d010020e20c05970f60400b3d030b00f2048c0a2e3d830b816a4f60c5c02cf21405c14f804165e4644f80c0b171b008b9d00af1ec182c88467a0646050b9e8188c142e7e022e0b76bcda042578c86b06311a0294c414840d166a0e15118b3607000984285c0535030059ac085a3044d40402089ac18014d20c00a6a0600b34811701074fa0c16044f40c0053d05002cf204001388153425e3459bc1858a9187b0a230d0b1e8380b0b9ec0816171ec0908baf0b1f0085af19176a7b0a0009c42817029e818010710a02c2e7a020161745010b11844f4040163c83108b5e113d030004e20c00d1689022e845e047b060b2a231e818b824467a060b190b9f4180167a021d97015e7b0202c35050d064620a7605af35050b88c2cf41c3a05973d850008e20c17004f4140585cf60c00f20c04038812f0b05cf80c162e0f40c00b3c810010e20c248c1aecf60c0b808f40c5c8c0b3d0500b0f614010e0081c408020401020d01cc18020c008204080b171e8188c0b1ec181a073060041c41800840810e8b0b9a8180a0790617160790642b4582e7c06092a07a060241e4085b505d7a3450505a92397468c06119102d14140e85a522408170a46450300b0ba241848aa3046030125c22808520b465d140c1d05c5a281811059140c0143d030041848541e808e9702cd21c0a17466a0e2e0167a06722e0b1e81884059e818120e9ec18031010059a818580d20402cb9a818580d20c010602c59062e059680844591968197a30a17358506810610600b35030481a4085c0b350302c5cc9b418004c40c0026106460b0da045ce8b2f8eecf80c164446bcf60c2f0aecba33e03005973d830b05d28f40c00139030041858171e80805af35054d0bc24f61415a85d7a33d870142e6a0a00d31010059b409788a9a316d5181c0165d1a302805c59e41800272060103083024683c8117046bc5a284a88b02ea518144200a8a060a88e129b022102a7b0600830830b8483d810581d3d030501a4082c171e818160b9ec180167b06007206008117460bc5a30082cd48c4514042e0a463d0302c173c83090173e03003881074165cf60c5c14463d05010953d0306818c082c079064205c59e818240b9f42801c4080167b020171679062e6a118b4601291d849a818440b3483171d178b3d810908c6a06470bbb35832d0126b0a3ac45e5c59ec2800871120282e7a06046167c020059e8280bc59ec0a982f167b06021a0c40c2c221a418b8b1d2f378107416bcf6041d0b0f20c111d8b3d830118b3d830024f20c0a4128b02113b462d49ec188428b8d60c0166a0612150d2042a059a418b90b5bb167e023ac42c3503093ac41a8180a64b8d41514022a6b0e82b4322e7b120aa4a88c7a12028350123051a14a2c38016bd14145c0b45a2848e80b2e7a0e0b05d19e838118b1f0081d8b2e7b0a05e167b0205e167a020585cd6045c281a8182cb81e408740b2d45010024f41400138850d00264020190141010b01a4182c07a02170167c02165c471d46030597128fc048c530b3f0121165208a28085c021d450302c08a2418842c1145030a802a2c1812035160c2c03c81074485cf61406810e41c0285cf60400438850040858111fc0808071060901e41801679061601e4182c8c1ec180107106016114045c020f4141603c85150b03e81170b1d0f8041603c8317422c2f3f011729124704fc0c8c1468a4f41c8458113d05048443c831721029a8182c0d20c5d08b06c021254231e8280547a022e1225350305950c9a8182c0d21476232a6f0a178b893681017126a061d02c69f41808089e818b8029ec185970467c061746059f0085458350300b9a828004c214140690205c167a020013083002cf20416044f21c0b3a113d05002cf20404414f60c00b3c81210b044f40c2a11853f050068e4040168cf4045c2c1d3d010b80474f40c0b044f20c5d685874f60421068b3d05044483d0300428485c1e808588c887b02163a5411414163a5423018597889911814010a120b845010b08c888b0205c1445030a85af3a2280918bd6a4a9351e041502cf21c048690a230a34350302c1a418495035030241ac097a3051a1e828020484b8b290f40c24a80f4140903d810240f40c04039011495118b3d03074485c8a0a171d02116140b0224180144483004185804501150b0224182405d1414005a34080014103002a8b060025140c09401490300b8b134140005320401613404051a0ea2c28a87405450100108a281800544830b420228d022e6a845e2d1a040d0098418b94a1009e8094b9191735070ead0d166a0a02950d41c008698819085834830059a818240d20c1a64298300428830161a408b8023a7a06420b079060059e818040c9c818340c40c01060041c408048d40c5c46046e021622841e8282c45087b062e0247a0a170247c062e11811f8097973b091f40978b11421ec08440b3487014a8b2145e14a8b60c010276bc14a8d80c46091ac18160d4140b06a02008108a1059a8180a548c7a0a0122e7a0a0021c818020c2c03d811723010f40c162e0f40c2c170f40c02c3d030040809171e81918342d49e81908b0227a061500a7c022e3ab4ec59ec0a39d5a1a5d02250c8d31030b2d119ac08a614c978e7b02
private def p_x10 : Point := (74,⟨[37,47,127,1951,3391,6143],[],2306757815862206123,62,6144⟩)
private def t_x10 : Tree := unpackWide 390 0xd09189a439e8d12253585000402148280510a0a8c6c7765c06822e05daf3603290b119a818440b34872d22d48c59a828547458d21c5c02cf214ec5c7458f41434062022302971e82816069f8082e0b1e818b82c1e8182c0790608c2e7a06232a2c1f0180204845af8e2e3e830161a418058d20d1cbbb0b1b008122235050059a41816bc8a335030170a6a0601634830c81a62061702cd60c00a3c8105c0a6b0602c44d204ec54e8b1ac0a3a10aa45c7e0a2312221e83808859e40858b94919ec180b859e81858461e8082e051ec180b111e80854742c7b064605171ec185ca42c7a062abc0b1f00822a518b350309429d2e3d85178c888b3e0508c094973d831500b3c830485c8cf60c0163d01172376060af3d832d162e233d031082d7973d050242e8cf41c00b3d81002cf40c8c02cfa0400b3d030041868321c818041a1c4181617112042a118b3d03005973d05002cf8048c05973e810644458f40cbc1a1518f60c162e3a3d0500b0f40c0163c810b05ce8f60c00a3d03004185af05c7b022ef4eb52f167c02230d16c19c97015e5c062d162335030059a4390a92a762cd41405325c6a0a0163505008d321840808d320c20c15168c6a0a5e05a335833b2e2f166b06010510a008102c1a408058d20ceca8bc59b0182cb85a0203458d40c85daf1a2c6f0276248a5231f828020710e0b8167a020b8507a020141e4182e059e8191978b239f018058da042e058f4140b03c850b8908cf40c1502cf41454582f3d010b8903d0302c1a41808683085004082c5c1e8088c48887a06059507a0a4201a7a022e04919f418b8059e8182c04501215a5e9858fc047a74aaf166a061285325c7a0e0b01e438058790202c447a0600830004810202c887a0a007202008500a463d0302e163c8300b0f20401038830160d22808020720e0201c438245c1e40859523179ec180167a060021c4085952307a020b813a1f018585c747a06016447a021601e418b8b23521e8088c342c7a065ae51c71a2c7d0216f4e952f1e81862444919e8184a14c8b9ec1908354859ec18aa10087b06092a079060241e818b8241e808681441844caf16818146a38e5b0645012eecd60cd40b5e6a061d2d17350704416690a420aa4a8d414eca87448f81c1646223d010643408e614004388305c72e253e030b11973b3d030064060083004080807106092f2e1e808ba314811ec282cb8e87a0a125c466a7b0602e0a7b02230b5e447a0a0b91851f0085c46147a0601a027202422cb81e8185a1178ebc7e060485c7a0a0161e829d8232e7b0200d3081023163d010a87449a819784889935030b80a6a0615161d350305a10b9a828580d20c8c059a8185c0d80c0b0690602c1e80802cd40c02061062e2d1835010b3d22a508f40c8e6214e953e8304a2224f60c5c010f41c2317163d03230b6a2f3e830b8a48cfa0c0b03c830163a2e8b020b01e428ba1162f1f018120790a0059e80801679022e8458bc7b022e2c07906465c58527b023d22a5096c180a2a590621055254d40c2a1d126a06462f0a34d61484585d49a818244635031702c6a060b034830b81ac28160d404010610602c1e8085c8c04d60c842c5c6a062e85782cd60c090690a01634830101841919782cdc0c023418428165c350102cb83d01024b86c021102cd20c5dc9d2d0b3d010b1a8e98c4f8140053d025c4a7c0602c327b06428e069f0182407a0a12868c40c6401188194a102c7b0212118d60ce4175e6c066205a335033532540b3d050e814a173d870b9d02c8a0e03ba22d160c0163d830e97058890616528c2e458105910468b0a0049e41804af3245810016890a8e05e15160c2e11a53d81008c2a282801c81803409c40801a65040c340c8e6048c2c883d030b8143d8302c0f40c01a04e40c0163d030b00f40c008388102e043d0709173a0f40c4216443d830050f40c0106231207b060b2e231e808002710e121707b060161e81858b85e7a02522e74167a0205ce859e4180b221e8180147a06008300b0f40c460b6a3f810160f20c5d682c8cf40411460b3d030d02979d3d8300818818080c20c12069065e245518d6051ce814a0ba2c388c5c084507210b521722818543a16470302408a020581121c84161722c18120448102ce85c8a0a1102846030041802048c220b228182c045030b00890216175246458139232e04bc8c02115e642cd51a1405822890e151d0b1140c8c24443d83058a83d05003c830422c3d850043808071020041c4180b859140400820408e8541f01800871060882444811711890f40c162e463d03230b458f80c020388502c0f20c0102008104042a3a2c3d012d721646228b020046435041c06810e6142403c830040828441e818440a1e80968048c45160c156846228b062942170546850b00ba28282c461140c010a0045c7a020045c4501059186a8a0a00850020e404008208081702d160c0583a8f02111208d16142c170f80c2c5e5c3f810140ba280828045120c5c29a978ea2c08228c0b45030d230a14a2818045c1e81868021c4182a12d2e1ec088995e245b02
private def p_x11 : Point := (76,⟨[37,47,53,61,1523],[],2200585835857,42,1524⟩)
private def t_x11 : Tree := unpackWide 464 0x24bd18b41c242e2d0717014b20c2e8c0a6a0262bd8458d82402c6912160bc9467a0600b3483019126a0600810161a4082e165a0a02c5a02058b968180204170b1a818162e350300128811286a31ac59a8088cb9e869342d5519e82803429ec48118b350300a20409404e6142c0b404140b9ac0802cd20c2c06906008105f034cf60c040a204110b1a8180a16418020c2c0b604020610a02051062a2c17008588918da04520b8b3d090b77345d551a2c380127a0a1647111ec08002710a0013081001689020ba9059e81811059ec2802040285cfa0c01020591191e418050d5a7b06001467a065e0167a06165c1d3501170506a020285c7a060013083090b86a060b858d40c0b0690208bb230a7b0e014b8d41423522c6a0200812f855e2f1cf814002610601031030041859d05b02020694418a88c596818245c5a060165a0200434c4045205c5a28491970a07a02230a0b9140cec5c288cfa048e44ec8c2a2c488216aabd14140190a8b0e2489405061c2c2e1a80800471060023101050b88cf60400b3c830b00f20c004610a01635810058f605ac2f81a68b0a0203081002cf20c145c1a808110b467a0211850b9e8282ea42c7a0612460b9f0180b07b0200430830901a4181a2c34811d852f17a68b0a0581e418a990167a06091a07b06004310102c1a4196970b23358105c283d010e88e2c8a060282e7a064a8c1436810b01a4282c88358300418418481735030059a818582535010b11069060b22313681002cf20c5c740b3d010d01104382c2487004080204040a204011241858b85a062e8c2c5b0600251060585a022e8c045a0200468c424004a41c004a614010602082042c06a062e2c164080094c18580d40c5c582c810b01a418b8b05b02004b8d61402cb9a42805c59e838681030811185c2cf6040ec58f40c02c6a022e0b16c08b80b467a062e2c0d40c1606a060b82cd20400971a818b80b467a062e2c0d40c1606a06008308123004b8f804190d2a0303404a40c3402188191970096c08640468c40cbc6404b8f80416628c6c0a0025c7a1616745c5a024d1e8b2e7b0e028348301034a40c8409d972f813b051797228689aec5b0af45050bc5d7c2a2c781702d120c0113d830014f20c002a28080167a0a0163481002193883292e76466e0600834c20c1d165e5cf60400b468a1a5e0b8e8c7d062e4616f47d0205c5979e808171635032305979ac185c23358302c2e690602c2e7a0203408710202c2f45051db5918b3f8502c2e3d0300b2e69020582e450500b173c8100098408582ebcd40c2e2c8cb60405970f4051ddd302c8b1eaa02e7b0e0231679061708c59ec182e0b35030040924059e8284a16427b0a01636030011a610202cb96c084a0bd68518140165cfc0c02e2cf404058b9b00924059e8189202d140417162f3d0302c233d83005cf60c00b3c83008c5a28082d1970d60c8c2c1ac28040c21c0b0690a008100408160d20c01020581e4085c0d60c010610602c1e4082d19707a0602c35830064060083004082c0790217161dd34587002cf2140b0b8f4040b05c8a0600810160f40c2f3b173d830020e20c0046881022e168cecd60c2e2c2d010581a428041443816164081616408160d204058b40c170b60c008a20c02cb9a40919d970b36013b02c8cf40c14b81a8181616418582e5a060165d06008500408020474bcb858f8041d222c3d0302214bcf60c02c5cf4140bd18b3e83002cf42c01020081002cf4040102002d14042c171ac088c145c7a0a0583483094a8c5c6a0a00d214010a0081004080b0d21402c6906008100b0f40419059a41858173505004280204010202c348700418020402c6906008100b0f404010698419082c5cd4042e0a0f40c045c1a8180b0d20c2ac459d1ac19d894a22368100a1a40805079021abc148c7a02163a2e35830581a418230b34870165e6c020462cda04bc46166d027a940231830741a2cf214028690a00b34810594a32e6a0604458d20c008620600830069881802cd40c00b3c8300b1ac08bc88047a0601434810009a81859491869e818110b34850b82a31a8181617348300690223115e2cda045f28922d1a2818b8b6a5e8c7a060b1d171e8181675d97a67d024616260106810a40c0d161ac08059681806948185c26010162c89008410e2e2f25810d042023216765c0612869481a088c2cd40c3a02cf41c1116946b0a02e14d21c02c6a0a016590200130850040805c59e8080094408580d404002620a0013081230026d0229467a2c7a0601a0529c83801679062e23059ec08008b9ec185918b87a0612035050040800471028e008b9ec185c02358111850b8f4140b171a4180308506804610200c6040b069062a02cd40c122a1a818048d2042e2c8cb414f42c2d05009192c280694828059641858e85cd40c028b20402cb2148549d8b2d83171d0b1ac085a53a17350303428b20c02cb21454462cb8045c3a2cb4040490605c940c0592418bad05970089518b268102e166a0e192e168181a165a0e05c5964082f165e0216034850582d030b05cb40c02cb4045c58466a023b0b47358505c0919a8280b465a0600d31030059a418bd152059f00b285c0a3f27d020b9196c180b16408f42c350306468a40c068b2d0300118818034c40c2c741ac080b16418f45c2cd41432342901188586a06068c948180114c18031031922179b41808d03083170517a33d8305a911973d011746165e6a020b8940c0b12418b82c5b02
private def p_x12 : Point := (68,⟨[37,47,211,1951,8191,131071,391711],[],77371628231430947224301713,87,391712⟩)
private def t_x12 : Tree := unpackWide 214 0x1668d8e843e090049a43978742c7d06222c3a4a7b025a3a1634850481a8380094408008c20424069025284442cde042c525c6a060222cd40c3a11166d02168276544509022163c8703a165cf40c028c973e0500408004c40c02a6b020b82a35e7e0602c74b9e808050b9ec1806809c408292312450709170468a0e022167a0602f167b0202ce85d1604240b91a281802c5d140c032168a06008108c4459da30388829168d140c022945a2c2800a7a061601e40918068b45050686404e40c5c2c46e4f60c1617973e850068e41c01654f40401654f404001388300168902023167d0600b1e41801655180464684a0482061716079062e462c5e7c02059485d14040b82a33e8103a16768c06221485a3450145a6d4bc488b0a1546141142c441d165e8a060508b1234503014223d8102c0ba242822975e2d160c8c0a8f40c2e049a4182e049e8094844588d140c0a0d1d228285811114142c452eec8b0a0421645070210b8e8d0a00117460300418580d40401a8e2d360c3400b4d050080d20c0804035060c0106008100a8b768b060048ba7418c8009021400b3d01058173d030080e20c002388101085c74d812302aecf60c2e048f20c170257a2c08015d91614016bc8b0a05316bd1a0c053b22d361c0012040800b4481001689021601e4182c05d1604016bc8b061601e4182c05d140400234e40c04034e20c2cb8233d01170583c87002973c850004e21402c3c83008a1168a0200c40400b3d030b00f204240ba33d850068b3d8300b1a80803459e828b8059e4185cbc167b060341c828008c20c0163c810020e20c02c224080204161d173d03148445a33d03074152973d030220a6b02049707a062a05919e81888059f01803081024b822818a816234503291202e8a060505ef9160c00b3d0300408542811424443a16948a022e12a4467a0a00a1e4180167906463b059f0084817467a062982cb9f419185944b9ec2978153585118126a0a0585cd40c2c0a9ac08160b9e818580a9ec08024d20c23024f4042e460b3d850041802040583d8500650a008100418020400b3c85004180204000a08081207a061203479063a5f51167e066a118b358500b1a8085a90b8da0409022818080408335120357a3008bd3417624458303a2c22838e80a1745830081a3281020141141c2c1d173d010010e20c0bc2cf40423856a468f0246088b8e7d020e812e35030442c690621111635030a82919ac18121735030902e6a021a815e547b061491891e4185b9292ea67d060a8287a0a1d126a5d79f028014b9f4280167a0600b9e818020c010200c20401a2cf61c5c1c8b3d03005973e010061022e00519e8080907a062a3a125e7c02
private def p_x13 : Point := (70,⟨[37,47,211,1951,8191,12241],[],18447021498285240193,65,12242⟩)
private def t_x13 : Tree := unpackWide 523 0x6d50277fea246c1219a6b458d62c0486b02535e24ecd804048b2145c5af1d9ac0859705a0600851061d17165b0600810092c852302c6a06220b0d20c0a069b018004c4045c5e24b4042c76543d070585dd9b0182eec5af3601023123d0508c2c3d051102d8a33d0500c8b3e0701a188083b01467d021601e418b8b01e808440b350102d185cf40402c3d03110598a33d030882c6a022e3b121e81817051ec280587a0202c1e818588c5cd4043a951458f4340b150f23c52440bacfa0c040388302e0b3d09170b5e423d05004080530e0d0114408020401060081232f058f42c058a9ac288c17358502c1a6a02008510602c34810049ac18004c21401020049e4082c5d18d40c02c6a060085004080204162e1a818080c20c1603c81058b908f41402d69ac1802cd20c232e163d8102c5cb6042e462c6c0202030830b2e232d011702c6a0208824d6140086102014350107412228582c75d85d14042cb80f41400461022a162f327a0602ca5c9ec1858465cdc042e0a08a0a088546caed160c472f0a648a0a0201a710e0902e79020902e790209017448100b2f4cfa0c01a62021608bb3a7a0600abc89e4182317167b0a460b8b1ec28b8b03483058466c0606804c20c0b82cf2042e0b466b060585cd8045c059a8080a045030b08af1d3d0106808208281604483023015e8b0e46016450929160bc73f810582e3d010581522818040c20c0b03c810580f20c2e06b0600830814705d445a2c28b8b0427a060a5c0d40c0a5c0f8042cb80f40c3a2c0f40c1a039010d001398123176a154cf80411161a828b8145a02161123360300d0261020e8b151e828b814348502e146a020b034830901a4180a2e350300b1a80858441e8280287a060141e8280b1d35030b0bc89bc09780ad759f4080287a0605473aecb9e8083a1234831188829a8282e0a3503088b1d1a8180a2e350300b1a818597118d60c010600810b8286a060585906425c2d79740919a8b2a1ec09342c7421e8780a0d21416522e6a020b05cd20c0a17466a0a0165b020165cd40c1617766b0a008100b2e690e00810059a40802cb9e8083a2c1e82948142e7b060059e40918145cd40c2e059a41908b82cd6042923126b0607458d60c14111a408d4bc487a120e82cd2040505cf61408859a40811059e408b828358901902620600830058f2042c0b20c028d2c830152d010582d030902d810581a818480d2041d160f4140285cf40c020d0e2048c222c6c021a97891142c14bb7a2cf40c029732bcf41c02c69a82805964185816808008c20c020b9ac1802040166a0616034830901a808058d3503170026a060b05cd40c018818120d4041602e890e03abc59fc1802cb9e828004c2048c178b3d032102c5cf604075785a281808a30b45030058f40c2c03c83002cf60c01022a1dbd0b4503023162e8a0a016347a0600b1e4182c175e7a0600b467a060822d19f80af8462c085fcba3408ba30507b1200b1a7a060059e828080c20401022e163a35030051a6a0600b368105971d1a818480d604165c743d030100e40c01062e016f9ec083b4c58bd181c0eb105a2c08e8a5dd50b45011700b3c85058451af3e030052e6b021211971e828058d348500b1a6b06008119094098818040c20c2c5c466a0202e2d79ec19e8920469c818bc23167a06465e76167c022f1d163b4505351705aa468c061d0b291745012f1705233d03118585cf20c845c0b3d830a8588cf60c0906a0600c204290a8dd9b8086a2d7951e819787458d40c2e051a818160d40c24441a408d428d5a358504424690e2e16a41e808aa30a0d40c0b0690a0505cd6142c0b4045c059a418020c0206102111d0b350308816690a2e0a4635830582d030b918b60c021a288300b2e6c0600b3601170506a065e5dd8517808591910d40c0b851a818443a2cd40c0146a06020d0c20c02c6b0a00130830160f20417395e6c0216ed497211f029184424d4142ebd1851a828882c74d4141706a0205044d6041716746a0a00b350102c446b06008300098818340c60c01060041c4085d1850d40c4416746c060588cd80c029830041802045c3a123d0505c283d0701674bcf4040583c83028465cf81411859ac0802cb9e8282d1df17a67b0a05c2cd40402e2cf2241185973e030161a818008c20408c2cf21405c2cf80402e168c060011c408230b2e7906046165d1a040bc5c5a2808040d308102c0f20c8416bc3d810591910f40c11970a3d030883a2cf41405088fc0405088f40c00a6a06160348100042e0434830b412e7684f40c5c6a5e24f41416522e3d8501d163e05050223c810010e20474110b3d830080e21400a5cf40c5c02cf40c5c58233d010142e64f40cbc058d3d830b46762f44f60c05c2cf41c00b3c87004080167b02002d1604001388900408020400b3c8300408001410100b233d8300398300418020416292e3d03046222cf40c0b828f40c02c3c83150e858fc048f2851b7dc88e0a0b170790a05834830b074b9a41846222cd40c0b0690a02c44d6045416326c024616d4baf1ec082e0973b42450502da97953d03178e355e24f40c2f1d163d0502e0a3d05028223c810882c3d03091103c8108c4458fc0c058690602030830485c6d02464116eca9140c2e6a5e248a060594971140c0222c8a060051140c110151a3408d5edd16358500b3a69123a2d16358702854b81401020203081028a86b0e460487b0200810091a818004c20c7416526a0a002510602c5b0a01a530a00850040802040106008100a60c01060081170a232d810b0543d07058466c020091e828160b9e818e8165e7b0a03204c20c08c59b418058da1402b0300418020403466060083002cf4045c28466b020009c40908121e81824079062e178b358100234a21405952c830049a82802040206102160ba13501075c8b1a818b815687b0a0b0b8d80c0434288100b2a3d051723049ac18058d2040123d0300409787628b1ec08e92858d2140a1a2c831700509ac182c1535031742049a8182ca835030121a418140d204bc88cb9163e8311850d1ac08bc15d163585059d722d830502c85028a8b20c2c46546b06120348329170b1a818440b350500818418b82874da0422141a8180a164180414418160d4045c28846a0252392e3585089da12e830142c830b0bca9a819684624d40c1206a0a008100408741634832311a6b458fe0c2e0a8c6b02
private def p_x14 : Point := (74,⟨[37,421,751,1951],[1],17596869138267,45,1952⟩)
private def t_x14 : Tree := unpackWide 565 0x21a2191010418012105002410a1605906058c964280b16818021401020081170b252d81004620c0218810b0e952d0300241060b0920c04884a024ac40884240b124180831020ba52585118592c282c8c98040b0b20c3a162e6a0a0b3a2e35010011843802cd21408c59a81800489e4280b8b34830009840858461a7b02023167a02028358300418408058d35831700a6a060b2e0d40c0b2f466b0601a04c214016690600d02720a008100418580da0402e2cf2040b324b06622502520a1d0b2e59022902cd21411059a828221694d4042e148c6b060583481149da3166d02320421090d011989010621c01020081004080820890082881011a10818020401020081004080204940991144808c88834940234a4042c128080c4386990cc286813221870917124181624830040804144080868840c0410408020404108282c24810582c81004092868841c94c808a424160b40416152d010582a6a024a6404540200810024102020d148382c164082c164082c153481004080464521602341442854285b060b22164091950a0d40c16069020088414009043868119144482c225a020b088d404640a51a290300128810012881004080204049468a414160b204160690262f4c8d148398a57a3408c62416069020b054d20416054f204c4ca5021a630600430810040800944080bd321a3107008184082c0d2041603c81004081625010c8119010680904180596408087fcc81922a010686204068b414340a414168c4b02010510a0b05a06004308508859d1a8084416747a06050447a060051e818480790200990c404ed1808bc145e5c4b06421625830482c832f0d029ac48488928d40c120d466c0601234850059a40800469c8080414428a8585a02162e745a02173a043585150b0690a0203185058346a02010308300818408240d40c00262021a160d20c1a16746b0600a348502c1a408b80a35810b816690a32160d20c32545989b0180419310500098c18030830b01b408020d30830b46069b008bad460b3501068290302c2c8502c2d030541a818090d20cbc146488f6145c585e8cf81c0165cf22400b3c8700d02388300b1a418170b35030161a418004c20406408e20403204810617d3231a7e020168cb9e8280587a0200d16450500b8b3e810008f2040163c8300588a0200b465d14042e2c1a818021c01020081004085c0b35030059a438004c204016690608cb811e818058d20c05c59a818008c20c010200b2e7a02425daa9051f0184951d07a060b851d9ec28b8bc8c59e818b88eed79f0382c5e467a020b01e42808c49e80804625140c005a2818020c5c178b3d830581a818008c2041603c8302c76bd1a2c080b0b9e81979502cd60c010e008308100408020710202c3501002410e025f34c974280b525cd22c2e059a818081931030581a6a0600c20c010600811781519a8485816408162e5a06008105c2c6c06462e09358302e0b3d850bc285cf6040143c850161a81802041716463d8105c166a062e02cd40c2c0a9ac180d0c40401519a84858164080596c0802cd40c8c049a8282501310502cb8ba04533b026d0204a02720a05970da04531d813e81017166a062e02cd40c2c0a9ac180b0d6041a0128811702cb2042c172c830b0ba92d8301674b80c02cb4040490a765c949614462d4930080d21050546222d050b17128190858940c1212818020417052d0302c2c83192a122c83008290300428830b02d0123b51a4e0216bcb896045c024a026201148583416438012083004088c0bb170382c685a0e0083004080114408b80518d80c16171ac182e1694d40c0b0c9a8081634350706804630a0281e4282214467a0600832f23058f40c462e0b768a060525c2d141c0a6168b06002d140407458ba282802c7a020023472060083051503e010b02e3d0108850bcf404050690600130830c80862021d0b2e35050882c69020882c7a060059e4288c3b167a020012e7a022ea4021e8182c079062e16a48c7b020b99168181716c180b16418b8163681178d16c46a02191a148085a505a0e234b646970394919a81350b00b1a438010c20419162d05016446a0a00830830b02d030040828b85a061a012083232e164b02008104a163d8300218408740b2e7a06050bcb9e82802cd20c0646c020059e418002720a00230830058f20405c3e030008e20c00b22408442c74d80c3a029ac1802cd804221d166b0616059062a2c16c08442ce8d41c0a11466c0e008510208814d6140166a021205cd6041d052e6a06121d97360117050b40c160b40c240b20405089a818004c40c54029b4081a02520e0bc1025c0a11809643817822cd40c058b80405912d03004288300a20c004a204088b2d030b04a0208d48135071182c89a8182cb8350300610600130831780b3d030b1706c0223088b35030b170b4040b9d166b062e0596c082f04097018235204d41c460b226a060b0348301018818040c20c2c06a0223088b35030b02c8102e7459a818b8165a022e0b193503171623526a060b034830029a41802042e6404b20c8c2c6929a8191972f0235030b8b06906462e2ca4d6045e2c64b60c173b026a0a110b3a35051705462d830585cb40c540b2c81014226a0602e14d40c540b1a418082e35850b816690a00830850161a4080b0790200b3603004184085c1634830b82c6e0600810bb28ebf2993d050bbed48cbc13d850ec8c71674fc14176a8c2cf41c17050f40c0013903005cf60c010600810058f4140b808f404bc5c023d010d0a45bd3d03118442cf4140b034f21405c04fa0c0153e012302e04f40c2e058f20c5c8c0b3e01171785193e830585c6a062e02cd20c01060041c808170a35010441674f41c11814f424088b1a808292e2c7c020161e41808072060161e8182c0b9e809085c2c7b062e0167b0608c0a7a06160b87b0204518b360100a113d0300b853d03150163c830d1203e030080e60c0b03c830582e3d011048e68d3d030442ce8f42405c29a818a816348301232f1ac282c5c348502cb8690a02c34810160f20405af2e6b020b2e0d20c5e2dd971b008b81435030582e6a062a02cd20408a3166b02014227a060170a7a064205c29f008592a316818325c5b06068b164180d163581494af408ae14046988a62584c80b12a8102ce8b80554f264630e46d41a360306a5011881858ba9231e818b82ce87a060b0887a0605af228e39f409045cd3237013103462061ac7080472061700245010322c81010d4a4106016235294c09ea562045306021a208300a51a64a40412644a020909404121a4902
private def p_x15 : Point := (76,⟨[37,47,61,421],[1],34432288689,36,422⟩)
private def t_x15 : Tree := unpackWide 405 0x3204c4842c0d108a98808880cbdd858b4040622c0b1c81010621c04104480204020a2040434430200810040802040620c041041859105a02068c418c804840c2ce85cb60c2e142d030142c8300408192101010d1989004620c5c164b020310605c94049202420a1a0840406904080c408023216029468c45802321a320294840c059240802040418830041802040b2e4b02008100418583902323404863c0a1280808d19148885c285a02026588694c38b814590601051020285a020680944183408510202834830062060a0590605035010142c8300b2d07004080204340129030597134086811992530e002510a004520602051064a046884040d0128810b02d030902c810145cb604023494a8142c5c2d0315058b204170a2d0117050b204010a2040b1241802208300a4c0232340a521870442cb60401104083408820c00904080b1640802041a0442061a02208101171d830b0b9281859709614010200882040d19010d620529043834c81208106a50241060086944080434510202c4c8c85811050b0a40808310a0d012081011a6466040b1c830b049060048204190242120d0120850885924080a5c920c16444a02004820c2c0b20c5c58eaf2d81034592418ba36a045b060b2e16418585ce968180b225b0600a5a021af708132540a7a358d50254060ba90135810b8046a02021a31064604349404062040842988c8cc186408c8280869921090b828b4042e0a4a02020d210300241060081068090818052501016490219108101883064690808f588121030d041022e09414162e4a0a0589414040a2040b1242802042c0b40c165c2c810162d030162c85004410601459022e3a1635810b2e1c8329165c4f027a02210901903018830108080940c00904180114809e80e121031880d529030d029011e80e129010d0640c2e1d0101a4202032020348404058a312c28023106008c4285824810b074042cc518b40c9294b8b81431162d890164a060a06968080d32530622058d40c0a0b40c0d012881013008175e5e0a021030502d0100229031d094b9b018340130830440b3d030682c3c8117320b42c012e4d0a3a0d4a5f0a010510e0285a02050697008680131030581a4185a12e0d4041a0129030b1106a0616110d40c0d0a1a81802040d10c28021c01020048204004a20c17012e8100241062e5e025c02009915829283408c4141a01184384416bcd8048c14173d03058173c831500b3d03048173d830040858883501175201463d031716740f40c5c58e83d03058883d030020d390300a173e0103408a414008a414058b20c0b172c8100b1a4282c5c8cd60417059a41802cd40c0166a06230b16c08b8043503232e011ac082c68940c008a40d1d4bb022f81058d462d07002430e00482140102160590616059060b05d02002510a010510a00830902d810b01a418480d6045ce8026a02034860c010a0081004181616408025c5a0a06458d4141a0264620a008308305c286a060d160d2042dd910c8f80c46bc2868f60c165c463c85090b83d0300b0f204942cb9d0f60c05910f60c0b850f4042ce8946c0606864c80c01061060141e408322c5a061605b06014c18020c2c06a02004b8d40c0c8b1a818b94858d60416344906058d4a5a020235899211100044a250300241061646945c02320468cc480cc18020c041060210301028810681190501041063200948280520a160697018581735050b8166a02165c0d404190a60c0288301a1880834148283414818021482894085206108d0d40c3a2a1b018090d20c11090f40c00468e40c5401523e810940862021632168080220850584902008d21010d0c9140869901220300841020b46258100a51a420e1a7abc5b021a0940434f5281290300868a204344a64a404343242023202c46948180414408588c940c54128182468920c946404a61c0b2e2c8b01a04a41c010a460925810b07604010a00a5a021609404048b20c2c2a4b02160ba5350100b2c8300128810162d0300408585c5a0602c5a0602c59022f0d165a0e05c5968180b1681801208102c490a2e2c164182c5c5a0602c5a0202c920c02104180b25010b238e5d79a828175e2cd414016690a05972535810165c6a0202e2cd414008a2040b8b466b0601664d4042c2ebd19ac180b8b350505c2c6a06008102e2c6a0600810b4a462d015502324202
private def p_x16 : Point := (77,⟨[37,47,53,61,127],[1],550507684479,40,128⟩)
private def t_x16 : Tree := unpackWide 560 0xc325e8d29950daac408a45d25881192a9b02a24b40c009040802208100428810e82cb20c051c8100441020088214051280805168080220810162641a6226232209350302c2c830d0b0b20c0264298300468a20c2c2f1cba041a02288100a1a4182e0a5b022f1d39167e020b11974080b14a34841c021082802040102029468841c2e0a4c02011a2085004410205972481008d104080120810d4a0462620e004c944081a04520a004510600810040835281218100b2c8100a51a290112804a6040102002510212804c60401020c8d208f011a6588a424ca22646b0a02e2cd224122f326c0a00810059a818020c160b404120b20464a89609ac380591350700b40c0b0b20c162e1a8080308500408020c20c00838810029a429882836030c8b06a0212044d604020b40c0b0b20c2e0b2d0106890b8042ca8466a022080af35850022881191a8b1ac18c97028d60c0206988285817358300098418002720200130830059a418a80b358102c692419c858d258102971240814248106864141a04620c161c8300462040434410a02c59060b82968180b168180816408ca5023482045c944b06010820c0b2e2d030022883004180094418582e5b02236a2c9c0404202034840c349404a40c16069021a1902520601030810242d070099104085824830b05cb20c170b2d0302c8cb80505d85979ac18340851062f222ce8d40c16441ac1918b852f35030b465c1b01918542cd414016690a02c5cd20c02c5cf80405c2cf40405979ac1802cd4040b128180596818442581253d024216035294888084040420a0210101080805202460596808082040290112816244020148080c408043106031020208100241022216248308858b60525881108389409894c581a210103464a4040d1040805902068820406204041021e9902310b00228810093fcc8115008010c404011a290103204610200810c811080809164082c525b0e0088214010201459061701168185824830024102058940d04162f010022903005766b028a165c5b067a542c350b00834a214190b2d050021a438742a2cd40c11091a818051680874b8096c18222c35050585c690619034c40400861060b16a335010b6a5c5a8cf40c5cd4596a33d030742a2cf41408848f4140283d0500118408008c2040146a02088247a060143501175e8a2cbc04014a1a620219068d61425462e6a0a520d161e83844161ec0859d05c45070440b22838165c114040b02242805865140c000a081808035040c16230f80c004388300588a022a0b06518040505d8a34180b065140416441ea30182e141140c05822818160a9120c2ca617768b0a005af45850b0173c830d002610200597458500098408016790208c2e7a062317059ec181610974503002c8902163a171140c110588b0600b8b44810e804b8f40c01038830b0883d010462e6b0608c5cdc040d01766b064701175e7b06160c8d40c5c5b55e1b80864485b0617028c9414462c5cb41c160b40c01021716168180b168082c16418ec59796c080220830b04906004820c05930082465d8d61417312d830162c83172f0b1ac088e2eecda0cbc3d2e6c060165906162e233503058b9d9b40864485a0606a514c180114818641a310305c1a818020c20c2c74b83d01000588cbd02511a0d0094818b84894d20c74bbb122e01251b24c81290d00140528d1485868485a06010310500690a17010d414012532620a6a074b9ec2929d0167a0e1244bc1f4180a0d80c8c2c1b00a39922161f80979922161180c0b1708a020111679062e6a0e8b4601050b979b40802253272060a17179ec0894c8d0c40c32340989881aceb463409d9fc08034830b195ea66e02311902310b004288900228870646812889004280b16408058d20c0b0b9a81802cd40c0166a0201a531e02321a520a008300418042105010c08092040211008020402cb4145c162d03058490600831704c02162317350100b2d0500408080c2046401298719002621a310d3204c41c170b2c810165c6902160b964085977646bcd604020a2040166902014a32530200810d020a40c0102001308125002630e1a040c41401038810d02324a63020b02e7a0262aac204c804340a6040d0a4047b24c8d0262024a191a5206059916858880235050281a418058d2040a03c850585c3c83090173d8502c0f20c232216b48b0602c467a0a0b01e408eaf0247a060585c7c064602c7d060b01e80801c418170d6040583c830905e5cf60c010388300630600830040888045a12008510200810282d050b5e2e466a0216059061617164085915e0d80c2c06a0a00430810b17461a408c9786974480224040a20c160b604004a20c2d185cb404022e2d011701231ac083402530e1205b02008510200834810d004a414020a20c2c548cb8042ca81a8185a32a5e3583004184185c2c358100129030b0d06a06160d0d40c002610616231735010b02d850043802040102160350100a60c01061611af360101a29830022883170046b021a32940948383529914808323452020daa652813181004288500a20c2e0b2d87006a0e32440b348100818418582e8c79060b8167b0a00b1e408582e1e418230b3603016466c0a0085004080204010a00810040834013083231102cf404440b41c0a0b2140b0b20c2e232d0302c2c830161a808b81230d40c16171a41858b91af35810282c83170546bc6c0602c34810282c830142e6a0600b34830009842802144180214010200810b1706a020a05b0a0d0530a00851020205106090348302c1a418ec5af1735832305979a8282c1735030059a8181d8b3701058173d03002cf40c00b3c8300408641a5306020694418241734830059a818008c20c160690605970da04346404a21c1a322901034c8a4041b54ca502620205191680868085102170916809197090d404061ffb58990233030640a518829286404c404068129010157fb1f26408c80434c80908180468840c05124080220810242c81191a042883174a8c486b020264c468c62435e99aa04aa14021a290500264a41402972d810d920294a60405172d01008d0a40c052e2d010b848b2042e121a4081a9408c40c0d4a046302329408d220100441024a841a5d0200134832f7a845c04f604c4c868a40494ced02c4698c2928d023252066294681325302191a0251020bc596808321a5206120c96c0b0a4b102520e4a05e99218319090b404f44978c9ac080b7fc093fe4b10255020ca52103010408191a5102
private def p_x17 : Point := (70,⟨[47,73,127,3061,3391,8191,131071,253951],[],316914527460881867380566815149,99,253952⟩)
private def t_x17 : Tree := unpackWide 504 0x1046a302d141c7aa4582e8b120bc95f0a8518042e8ea8156a28292814c8d40c020610e1603487004082c0d80416069062e2c46358100429010b0d06b0212229472450b00251a28380d0ba6450b0010e2040166a0200b112140023883002c8a02005972680805c7c0201a174c9b0203202720600c60c140b40c020610200217f13dd1a38182fa3a605180c760baf3e030009841801679022e84021e8382ca835030061060203503010d0a20c5c2c2d030585cb40c02cb20c010217008c9ec18b8581e81816176a7a0600b527b060173a7c0600130830004e40416540f20c2d797420f60412323b3d850241a4282c0d2042d18a86b020481e439182e167a0202435010b0a88cf604420a34bcf6144654031cfa1401068e20c3a02cf41c8c58bcb8f4042e14466c02170a2f4646011723125f1cf60c00b3c890080e20401060581e408020c0b03c8100168a020021a72060059e4185c8c167a060b465cbc7a0605c58d40c0586a06034c8c60c01060011c408b414c8ed160c034228180803502141603c810b2e0468a020ba3aa055a9a0e4a02991ec18040720e1601e43802041603e010582e3d031716118f6040106202161a07b0212114a3926868009469a0e05e2e2d1a6868475e0b26c0808c2d1624010202030810004810200130830059a8080167a060081002cba282802e2d180c0102005c5a6c180167d020178b2e9a0600b2f8e060feaf0202f17168d58040be2c6a281802e7b0602031030280f60400b465d381400247fa6bc0a6c385c5e2c46812f8ee8cba3418016790608c0b4501008cba281888119ec0928009c808540257a68491816060fe042feecba74484416bc45812682f2e8c0a00b8b450501d97168d0600589a0a058461a9a06002cba682805c2c9b021605c4503000481060081002cf2041a91cb8b4f01008c5a2818023169b020b0ed19ec09a8b05e8d180c3b042f2e8c06088462d140c088462d360402c8ddd34e092f08ef8b894d8100168a0a008100044881005c5a34d0b00438020400d0281021603501002cf21401020420b460100ec5974d05002cba2c18005a6818020401d8b2ead0200597450300165d340400b8b46ab02005a34583008cba34180167a06002d14040171c6a301b0853462d160c75e85e5cfa0403b165d341c02f8e2d341c8c02cf4147459706a020b2e045050160f20c0b848f20c2e0b233e83010d038810160f20c2e46243c830b8462cf61c04340e2040b0b8fc0c0583c8300b0f4040b0b8f60c0b804f80524085fc6b762cba6c39a995e069161c3a04b83b4d870bc5a388d360c17762f0b4d05042161340c2c05c8a0e00830108b3f8123160548b06172f049140400b224180024081016461a8a0208a31609a06160d765e329b0a0008920a00589a0a0081004091805916045c2f23014d030588c5c4d832302c5d2a34285d4816651e14010200810580f40c0102163abcb87b062e0507a0a004b87d020b0687a060201c4182c07b021902341c8285979707a06168c5c1f418b85835010442c3c8323088b0f40c0283d0300418020434099062820a0b17044830b174608a0216034830b17461a8188c5970d40c0586a0600430810680b3d03004682081800840830b05c22c0896f8cc71702aff028ff5787035d978593a0c23a31622c28bc462cb916045e988c588e0617460b1ec1816171e8081aec5e2c9b0200af11972682801462e26c08b8057a31ec0801745050040e204448c0fa0400139032500b3c8505325c1ac187468b5e1ec18580790a05c587a022e23161e8180b0b9e81888059f00895180b450100762d340c6211c0a30180207106004686504045d0802228382ca81e81801e42859701e808caf11c59f81834081020c00b2242800b450100b08a0600813b2e008ca3018b8581140c165c3b5e8c020b2a044830b5e5d0822c0824323b45850240f214bc58465cf4042d18a8bcf8040902243918170b45010120f4042c2a11a2c08840a34bd1614465401be8d0a0081a40830c800a0829da305e2d18044644059340c170a17a34d811723122f22c191805d1a14005a2808020c010204080045d140c005a24185c8c0b450305af2e11a281817161e8180b07a067223161f808b40a64769b0600d11a681800990a0b0112042cb808d34040b2f245e853a0cec165d288b02068507514140b88c2a24196dd0ba48546831080d028a122e1207a062e2c0d60c74581ac18140d20c2e14233d810240f20c040640600c20c1a062020a8014503170485e8c060b01ec1809469d80988680241030d46120f40400a3313e830900d3d030004e20c2c03c8300698c18004c2046a04b8468b0a8e52160ba6c385c140ea68280b94d50a9a0669058ec92e9b068e720b25450102c1d2e8906004085004180014081002cf20c074168b0216bc47c8091fd0d14e8902f257c2a14e0105c2f12e53414420517d6f538240091a8a0e5211cb9d4683053a05cf60c3a4405a2c18b828728d180c004a240928069060c1405cf40c0a8c512e8e020a05e7b065e540d60c2cb81a80804605140c017168a060b340b9f0097848425d160c1605cf20ca405cf6143a02cf214016690202811414210a173e81084285cfa0402061060081a7202048211a9b0a002cba640800141031d03b028c060101c41802041012105822b5340c94a82c3d0105c143d03005323e0105c1422818059795450300517328a0a0009c408c8009c818ba30127a06058350300428480d40401020e9942e8a6c181051895a9a0642106f895a9b020e858448323148b1aa2c085c96a2e11a68282d8a91709b062e7694e8169c0a034283a9a0e02e8c0a9a065b7417490a9d062100d029a122e120450501a8b468a060029745011716230f60ca4585c3d830282e3c8511850b8f40c0b0224280b044830500ba281800b4503010d0204180b171140c0b8588a0205c0b450300168b02230a0b9140409022418082e1f01800871061d05af1ec082a0029a062e09474c769c060b05d79180c017468b060009020c00092404ec5400c74d030d461208a020028cc51a0c2401a8a060005040c2c022418034c9cc2802c790a00d027106008100745a281802040023883002c890205c230a990a12094f4ba7028c8008d410506800a081858b821450323162e2f3d81251a0028206162e085140c8c5af2e763d8100c988b4e0353006814d870b8bc8c25340c0b119722c18021c000a0408020400052204620052a08180918bca9f408b80063a68180918bc55160c004a24182e2309450317ee8c5e128e021611d56d229a020b2f3245e5aa74097a4b5160ba68188dea902faa7018169488d50a6c1806851e81800991c818a80b1e4185951687b02
private def p_x18 : Point := (72,⟨[31,47,73,127,3061,3391,8191],[],295153067717837284339,69,8192⟩)
private def t_x18 : Tree := unpackWide 578 0x1e80b327a1e0582e7a0a0009c40858155a7b0ea21d89427d0200810009840834588cda2402bb326a0e25011a310b00428830582d030d02903008288302c1a408086851060111168180114818581681868148182c16418165c350101190d288103404a6045c7408b604014b404008a20400469840817059e8485c6aa409f418160790201030810680139090048f20401061020081c42805459e8184364167a065e0e8b3585058466a0a010510a00830b2a232e010141a408b9d02cd21416441ac180516c1802042e740b3d010581a818680c40c02061060081c808b82c34830b01a418120d20402038830517251ac08002720a0081004182ad351936810161a690a00830b02e010b01a6a068a2c0d370112c705c0a2868d45c0b45093b1d0020ff1a9b160441579946070472e2d8a2c28be765e251c142f0b08b020340472060021c40858475e7d0617058d40401a04e41401020203081005173d0105847a25d32140c51c4974e8d005e2d342400b3c8302305a28080bc59744830532f165d340404716bd341cbc1605d342c163a08a020b5e7411604165e0ba2c1802071020b3b52042fe174f0305c15188a020b23221e8081785c5a68185e23059560c0baf16136040173d010170b22828178b467d0200b234503047462cfc0400239030bc163d830058f2140583c8302e2c230081705914040093d831700b3d010008ca082800b44850160f20c004204082c0450300d0e40c0043883005889020201c4182c0790601a1c818008710600b112040348c8a0a46178597458505e163d030170b22c280204002204082c119140c0ec5cf40c00b3c8301185a2808b8059e8182c0790605e2e7a060059e4185e230b45016b004befbb4e052f461d8b2e8b0a4602cb9e8482c231f0080167a060d0047102170167a0600810b805a2818160b9ec180204465fb8ec5a30280b859e428a80a467a060059e42888049e8180204ec118b3e8100b85a28082c119140c1d85c8a060bc16448308ebc164d01002c890a0b82c7a022e5e05a345010b173147428c02017b916990a01bae3a5be9b1e0011c8382e5e2c7c0a02e1ec38021c1a0218808340430810680838810008e21411858f4041182c8a020021c41802c4481250586c0619170da0c01060342c7a0216034810b01a418b8b118d60402e04f61c5cbc0b3d0305c1b428161736010161a418058b9f008080c20404061020011a410d2300b5a8a0e0011c438080d32010058f40400b22809485c2c7c061101ec2802069c8280507a06002102040282e8b020081c818050450105919d8aa2c1805919ec18460b9f818002710602e0b4581004182c07906016467b060009c4280167906108b1711404005a240808071061634461ec0808069c40819009cc08b8011ec0800bb2e469b1e5e8e38ec59745830b8b02243800271120581e408020710616540d40c09069060083017166a0602e2cda0400b3c8301608902002d1204162ea6bc8b0602ced19160c00b2242808c59140c08c2c5d34140680865240c0242e890200b1e4080462c9a020b8b46a6ed1a041a004e4141746166b02162e07a060b17463701190162e8a0a011a6431050162c8300b2d050042802040102015018020c010205970d40c05919a82802cd21c010200b3503002cf80400b3d0100b9b01802cd20c00b3d0106a30168a0a0097468e7c0a02cb87a062f02e7d0a118167b020009c41817015140402cb8f40c0163d8500428008710200210204010a0083004080204025c08a0602c1120c05972f22818a62cb97eb47813b0171cba2808b823167a0200b174503172f05a33d812300b2e8a06465c02d140c465ddc70b3f01002a35e8a0201a467a026200a32f45010b0a4e8aa28085c141140c841797168c06160234501118282f4d0502c0f20c24044f40c10814f40c0a82cf40c020620600c414010200830040828b978f5160c545b90bcca2c18190681410502a0b228180487a0a0d03081003883290173e8102a0b22418baf10859ec083a160d458500a0f40400832820e002c25d16140203907016173d050011840806811c4187605467d020483501170906b024374248b458100b84468b06160ba57a7b022202bd1ec0802071061611169ec091a097008ffc5a3008a468167a0e088167a020059e43918285255140c160690600b35810140f20c02844f4045c740b3d810b1d02e8a0a0b11045030b231153528d022e1d02d140c162210a2818008c40c010600d318501028850082d81009706b0200830004e20400171760b81460703408610a088b0d404088b0f40c00839030010e20c1203c81329702eaa2c2af9a816059fe9538342e0af484f604460a20af4d0702c0e974c870a8012283800b4601230905d7a302978b02e7c02165c119ec180167a0a110167a06028254583002cf2043a05cfa0c050690600810d0903d8121ba12578b4d870e425168d36240483c8300428340c204018418680c40c0106008117048468a065e5c12467b02054014583002080b59081a169b0a0b0175e9b0a008305811468a0200050414010202f05a6c086c70929a34703009703d030020e20c0583c830b822e233e0104ad05cf604bc4a10348a0a2312541ec08bc4a1069f808585c1d450108c15b57a341858174a7b060051a7b06008105170bc8a065a145cf6abb4601178882e8a30181d0b8945852302c3d012382e24fc041d030ff168107f8d4e0900a08a2828aa982a3a1460501646bcf80c01020044831102f16890e0502e790a023167a061605c7a020178b45030b017228180167a060059e80844178b4583008c5934142c11971340401021102f169b020161e408051a955e9a0e0021c418010c20c140690a0503501028173d811c81444fa045c118922828a8b5a11916048c05972241928b4211350100a0f40c1406a062a2c19350100a11a2828028d40414118f40c54580f20c2c03d030101a388103a2c228081d0b46a68185e22027c020a3a5c35830222c6b0612114a35011765161da34e05050e970f6142311163d850011a388109171d623e010222c3d03150283d03046ec04f61c00b3c8308c3459ac18010d30830b05c6a0205d78b35810161a4180b2e590601659060b0590a05894040b172e01059a9738a54e0302c44528b02291a8c35812f192e05ed4d031d2e02bc3d030e976a0578fe044a8c2f54f41c0d009883802cd41400261021601e4081a0b36030b00f41402038810b2e03d01170083d030580f40c5c2c0f6040d460b3d070c8b82cf41c0583d01068583d81230d0b1ca2c1816055120c24192f228285c168eed140c0b08cf60c0173d83002cf20c005a280884012e7b060d0027206162e07a06068132308302c5c6a06016358303418c18020c0043881035182cf60c2c1708a0a0b05d491a0c2c5c08b0602c2545011702c228182c04503000281062101695140c00b3c87002cf20400b3d0100168a022e01461140c16642e22819185a517116040165cf2141705bd3d0317058468c060160d45050040e2040620283060005020c1203d05024b86b022e128c3601230b82e4a2c085a508cd40c2c119ac1805cd60c01669062e10459f0085a50467a06165e119ec18460b9ec18464d2e7f022f7c0b4a7b02
private def p_x19 : Point := (68,⟨[31,47,53,8191,18541,131071,391711],[],154742997396835590925683167,88,391712⟩)
private def t_x19 : Tree := unpackWide 400 0x291a3b167a16a6231c462d16242e9a2f5d5328b120628c68b458b07604468b12be23168e7c060059e428165e747d021186a2d140408cb8b3d050058f4140023883002caa2808585e2e7a0a0911911e8182e05360101185a281823975a2d180c01654f4045c0b4a3d05017013d8500b0f20c08c8893d810058890600595450300c8d0281060009040c040204082c119e818163b467d020174cb9ec18034710a017167a0603b2e2d18042c3b2e8cf40c05e2cba281808d78b4503005973d030009840858465cd8042c471a3d833b122f2e3d0305460b8f40c17058f40c2c05cf21c422c5c3e0105d182cf414150b2123019d82c8845852f2e0508d027abc2e1445830040e204058a8f41401469020091e4082d19785d16040ba5013f0305e043d0701716690a0b978b360300b1a408b8b094d61416231ac2805cd8140166a0200b348100d18c18008c20c01654f404162f326c0604634dc0c05c09ac1802c79060059e818002710223058d40c0b06a0601634850480f20c00a69062e014d8040166a0600810b46172d0100d16768a0e250c81310300d0261060a4617358129858dbe3e83113b2f026c022200519e808580d348102ca58a33d850641a630a004308300b153d0102e026b060161e41802c7a060011c408016790a01635010b02e3d850170f60c00238830160f204068620a02c54d604004610600b1e8081622647a060051e41805869e40858b9eaf327b0601702790a00b1e818281735010058f40c0406988086a2c7a3514241e918d168b0e42471a027b0a7624bcb87a0a9a8cbcb8b358500d02630e0123481004280247902001308100418012790246447204da24010610646161735810581a44802cd4140106008101018418010c20400b3d850004e20c00138810100d3883002cf204058a9a808580d20cbdd82519b4085c28350502c0f21402c54f4042c0a8f20cbdd8128cfc042c5c1a818b82c84d80c2e049b0085c281e81858b81e818b82c427c06170127c020a8c2e5a7a06a62ebc5909ec18580b9e45884581a7a06008105c0b3d090d09109a808422d6869f018090d20421165a1a8c060241e40816421a7a060081059706a0a02c34850344884f404010698418024d40c2cb81a8080b079060081a71060049e81859701e8082d182e7a0605c0b4503016421a8a06008105a302e8a0209408720616034830502e6a0602e2cd40c8c0b1ac182c0d4140b06a060041c4081607b02d6be041b1d18244a3204620603408c20c148d7971ac080b1a3581110048cf404a61a02ecf8042c0d1a408010710a058c8d814010a008100408008c414010a00810b01a808020c2c03d01002cf20c2c465c3d8500b423f03004080b0d41400461020085004080204088b193d810b1e918d3d0300b813c830946804e61414171a808020c2c0b404460a5c3d8302c448cf4042dd8174a8b0a0b2e0d40c54161a4188c48a8d405148c0b2e8a06392e2a8b4503084583d0104408b414058b214241a2e0100428830282c830b02c830b02d03004280114408020402972d050ec88b2e810012881044088cf41425057864f61406804e41c1405cf20c5c02cf40c5c580f40c1603d030008e2140163c810004810200a350100418068c404b42e0b3d83068c804e4143a24346b020481e418b8e890d60402af173d0506a8c34f6140165cf40c8c02cf20c2e059b818031810d094c8139050481a6a020905c79062e120d4042c41a664fa0c8402cf40c02e2cf414240690600b350301a188188c2ea4da044605973d030c810d184188c585b06008510602c34810880b3c8710858e2ebcfa24088b1a828008c20c3401184182970358100218418040c40c034620601634811051a48d3e8b00a1a8cf614240690601735030009840858168180814418b816c08051a59021a09409c848008d20cec2f166a061702cd61c010600810b02e6a0a1502cd60c05459a4082c0b9ec0805206008300409286405e9c83859d068dc0c8c0b1a8382c0d40c2c06a06010327102465c163505010184382c0d4040203903004085970350100a814010200810b82c6a061705b06058590600810e808ecf4145e4404b80c02cb2140b0b4048c5c2cb60444740579ac08581a590209068d404120c8d3d83170906a0204458d41400861060505cd6042c0b20c0102148b311a7a0a29111635810b01a690600130830141a41805168180814418b8b05c0204cd55327b120025102420f459e839881902750a160350323125c1a808bc0d167b061605a020905cd404d4484a34f60c5ce8906a021052469f0280681308302e2d810526204f4140a5c326b0211460135810011a630601a04c20c020a20409172c8300b2c83292a0b2f810a85069062e421435812372445e2cf4041d025e5cf41408811a818050d20c5c051ac08222316790646112f167b02
private def p_x20 : Point := (69,⟨[31,47,53,8191,12241,18541,131071],[],4835731013769499627330577,83,131072⟩)
private def t_x20 : Tree := unpackWide 517 0x18af1a163d0d2522048e8cf61c0304ba30f8140b3abc3d81211702cf4142ca98af0f61412170f60c02cb4f40c05d7a13d830024f20c017128a0209068d40c8c245c6a0601320c414340a1a428058d40c2c111ac08340a8c7c0216220d214050690a0a8167a061610911e8180a851e81a9a304af1ec0802cd20c2c069060b0a970082c44467a02150b07906048350300408348cbc59e8482ea45989ec2802cd20c0686202121162327b060024a730e160b9d9ec18068c404016690a01a31010b178c9b4180ba3368300b1a40858168088c2c5c7a0e2a17563929e8380b2e1e828059534850049a4181516467b0200b2a7a0232012e1e83804681c40835880875060081040c010a02cb9da545010b08c2280864025c468100b323d0500b1a408281735832102e6c020023105088046a0608a301a67f0219068c61405069060145c7a0211008d40c1123023f0102c1a4296814c97368300d166b062eec02bcda0c168c2e6a06044358300418010710202c8a336011729058f40c163aec94f60c09111ac0802d45c7b0e2a0b129e42848461a7b06210587a0a768c161ec188c5a3973581051506a060b890d40c5c2c5e6c0215058d4041752163d050b8166b0600b348500b1a4080ba3167a0212115e327a06230587a0a2e46168e7c0a016350300098808068720a0168c7a06058a4450300257a3008058790647460b624581051706a0602c3501002346106160eaf3601004b918f40c5a025dd9b408642af0b9e81858cc10b9f0196834167d060d010710a0a858d4042c54253d010e815f5e5cfa3c0bbfde4973e0b00b1a4585e2cb919ec08010c204008a20c170b2d030012881092f2e8cb8042c0b20c16465cbc04ec162e030084106058b96808252e1ec38bc5c167d0e0a2e2336030c8ec2cf4240166a0a00810059a409182e167b0e2e02cd60c2c0a9a408b8b036810581ac1802cd204f417462cf814020610600810b32054f41416340f60c01060009c4081a009c818020b9e818020c14b80f60401232e6b02008302a8c2cf404230b17a3018010c204008a4140d02440600830092d010012e6b021a010c41422022d030141a6a062e050d6042201763d810165c6a062d191a3785054026a0600b1e42804879020081001290301a0263020ee3a5167a0a0165c7d0622118d8140a0690a0285b0601435810140f4040a172c830142e6b025e0307f165c054fe7e12172317428161682802040586c02058920c02cb20c01020b0c973507110b0b614010616152601028a86b06028348102c2c830161ac08162e1f4088d1c597808e8b0d0d41c222c1a828222c5a06014350300118408222c1e8087458d16c182202358300a5c6a06160590616059060b059021d161a1ec080bbfde497460b00b813d8b0010d38810170b2281802c790200b1e83805a335010171669020021c408580d4042406a061605a06020510276058d60c020a20c0b0690204a5e99181c04a5c5a2c48165e35810502e3d050881669020059744810058f40c06802810600b2e7d0a0083004092823167a02288322dda6c180204004620a002530600830b0546b020011e808e81b1c7c0611008d40c1172023e0100b2e3d031281a64e8140d004e414048b9a80809044830090f40c640d013881000988180d009c8081dc74a2d14141dc597768e062208c7b0a0501e4280a0d40c008388101408a020503483014173d012f02cbdf230485c46358502c1a4280b16818008c2040583d0102c2c830162e6b020b094b9e838885835050282d0504424690200851020501e81802071020585cd40c059d973e8102c252e8b022302cd604a4b8643e850e9703e83044586a060141e81802c7427e021d161a3503044023d0300a2e3d03170146b0202c590612192e5b0205c2cd4140086984090c7170b36810465e34f4140e858f414014b9a808582e37012d058b8f40c2a0b1a808220578de0c02971a818008c204118e462cf40c2c0ba53d850582d0301028830b02c8139160ba33f0100045c14a8ca65d18241d1a2c6b0a1791031cda1c02c6906120c97358104614b9a8280b2264d40c00a6a02016348108c2971a818585ce8d60c540b466b0208810d80c02971a818008c2040d0219390900a0f2240b9d163d030009939830058f20c00b3d010222c3d030c804f4e60c02c3c830020e404230a5c3d85016443d0105ce8b0f6045c46143d010ec881233d870170b3d0700a0d3c83016193d050b0b98af3d0100418585c36010320434e204848e5c2cfc042f0a8c5cf41c23525c2cf81400a50d39030012539851700b3c870582e6d020b05a060083004082970467b020a05cd40c44281b408a82d88c9e81824069ec18020c01840817059e8380b22327a022a058790a0201c418297035010481ac080b07906005348302c1a408462e167a064217164a7a061505993503004085e1518b9e818588c2e7a06420b859e8185416327a06010308302c1b0082204467b0602a30b9e82858742e7c0a0041a71020201c428b8009ec18297035010481ac0817059e818a82c327a06090348300408bc73a045e7c020e8d162f450514c88147468c0e0465e35141c08a546028b0e00264720600b1e41801e41918161ec08029723458302e0b3d810051a8cf4040a4586a3428014b9e80859785c7e025a058b9140c2a058f4041d855e2e8a0a05c2c65142400a2e8a0a00720200812d02d886a2c2824069e81800271060a4607b022100146030240ba2818480790600720202e7459e808b8462c7a020460d45053902e168c065e2405d161c2e5f05a30085a301ec1806811c4085c481f40800b10d4105005913d010b02e3d0111c2af3b2e8a06163bb2bc65180d142317168a062d0583514140905cf40c1702cf40421058f404110247468b06015785d140c2c350ca34190802d140c1202e8a06168c07b0600b1e8085948d1da345070740afaf2e8d0e0141e43802971e828088b1f4080047102014b919e818583a5c7d061201e41802045c05233d010231c8c5a2c2805762e8d1a140d4f46a2c38a8128146010192502820a170147b020d00272020011c418020c002620200b3483150166c021602e9516141606a0602030830b01a409c8b02e8d1c04118ea68c5a2818b8151d1af46030b8146b020b1d1a1e8182f22047b0600a1e418b846147b020740979745030231c8c5a2819194c8978b458114992e04b40404341842804e8d0d40c2c3a346a062e1d0237030588a31a818b80a3583058446b0612035811702a4c86a02
private def p_x21 : Point := (70,⟨[31,73,127,8191,12241,19927],[],147576478501042679009,68,19928⟩)
private def t_x21 : Tree := unpackWide 583 0xb10c98c788c58350302c1a41805964085d181170381616c180b2e5c025e165c36070b858b2042d18b86b060588cd40c0d459b808020c20c058b9b0080868840c2c12418582483016490206804c6245e2c466a021a320431050041841816c518d80c05c59ac08c810d0710a05a3762e7a0e0059e8080b4a767b0a062f409cc180167a020011c809782e2cdc0c160690a00b3481004182c8c5c020b46ec2e7a0a230167a025f1c5c2cde0c160690a02c3501004180b16c180530600830040802cd21c0b06b02460b07b061d8b2f467a020a172581170088cf40c44582d03170a0b40c160b20c24172c83118b2f2d010c4c804e42c522e0b3d090bc588cf4142e0b76bcf61439170b3d850542c6a02054167a0601234830092e8102c768cfa0400a6a0a00b348101a026106162e16c09d88af059161405a32f3d0300b173d830b05c3d03004085d1c5afaf460500b0ba2c1802cb9e828016790a00830010e204005a280801c81802040053d07002cf20403404e21402e3af3e83006202160350100d0138830b01a4080234308500a5c6b0617055e8cd614040d288102c5cb8042c45186c022e531c587b060442cd4140146b020143503004089434087212253aec587a021922bc087b0e0281e418115e8c59ec28580d20c2c171a41846163583004184180b0790202e2cd604bc342a308a0a02cb88d1424245e0ba2c280591974505315305d7a3028048c5c4589005c2d321c05eed1814d87190165c8b020a02e469a0e008508c1622808230a8b45010280f40400b2e8a065e0165d1a04017028d020544605141c6412173d01000481061602e7b02220488d140c2c880f60c0503d030580f2040a8ed7814d0700b05d3404641217228080125d7a681858119745810040f40c00261061605cd60402c22828230b2e7c06011167a060011a720600830500f6045c0b3b8a8b0202e167a062e05af1e8182c0d40c0b06a02193b059e8180246b4b91614008aa33d810059522818580aaf45030b809468a06002d140c34002810208c2dd9fc08582e467b064a7a069c81864059e41832760b45010028ba28380585d140c11858f60402c5cf40402c22408be16bc5d18142c03c830b05c3c83059d975e3f0108e14c97a2c28118d1f0080b859140c11c591a2c181d85d160c02e168c0a0081002c8d024604459e8185c051e8182e230a7d02059708d141c3b0b85a2838165cbd191614942e8eb232383815059e82804971e40858079060b0a8da041a02c8a0e0085058a83d050d04919ac080027106023167b02160427a020161745050164622c18680b1e81868101c8182c079021617a397458300418010c204016174d0502a2f014d851900b2281918105c45050580f2042e02cea2c080165e9a06001102042c17a3974e0301880a0c1802cb9ec08645a5c7d06068047206034845918040b82cf60c00e614010a008100408020c010216765cbd19f81988b82d79ec282c0b9e82988a91859ec38010710e008100b0f2042c2e0f40402465c6c0a008300408004c20c00461024634245a02168167a060059e80864762e7e0a0682cd21406859b0180087102034167c02068027206034bc2d1804768c5e168a0a118b0b9e818322d6bb368300218828058d40c0126b02016467a060092e7b023d165cec7b0200a17450702cb9188a0605c167a060161f018031830041802040b2e3b3d01016089024608859e8185c0a1e8182eed1851f40864281e4182469187a0a11af16767a0e02e167a0e00b3503002cf40c010610201ae519ec0a381ae519ec08165c467a0e00ba67b1202e167906058358300229010059a428020400b3d01005973c87005973d05002184080588d160401669060059e8080165d1404c40ba33d030d020c98818462eec59e8185a765cc9fc18008710e008100b1a808582e3601088151c73e87047165cfc0c02e328a0200b3483002cf4040093d0300b0f2140166a020165cd40c01669060013081235211166a06173a0a350302c886a06160348500620601030810b01a818068c60c01060011c40968d41519e828543b1459f42802dd9ec08120d40c0486a0202d78b9e81918222cda04e4025c3d0300b0f20c5f2ad0b3b3e0114bb2e043d8307578b08a0a23052e1141c02ddaf2e8c0a019164683172982c8d0e00a845d14140b03c830040802951ec0811859e81802c5d141401020009020403439030010e20c01622408b8051ec1801c4082cd422bd141402ebc5a2c380167a020013085004080167a025e08cb9ec283401308502c1a4082e059e80801679060b80b450102c5ddc7468d020b82c79062a0b119e818251c2e7f0602e4a7c02029704505016ecbcba3018b80a467b060079020161e418480b9e41824bc2e7f0216c548b8450317315216228182d29d762e458301a15188a060045dd9140c01622418bad02ced1604825e013d87051d2e0f61c1116bf1cfe04028224282f16768d1414bf4c0247f025d180c1785c5a2808014b9e8282f059ec080b859e818580d2042e052f3e810022885002288300a20424172c832112172d8102e0b3c87075d8b08a120b112335030059a81858173601118297473d81045785df22c280b5e2e7a020bc59da3450500d2f468a062f016450302f0b3e01002973d05002cf40405c2cf40c2c0690600d2044622163d0305c14bcfa04110b2c830142c830485cb20c84245cb60404441a80859a9185d141408859a428050d214088b1a818050d204014b9b008050d20c120b9a419085c2cd40c2a161a818120d40c0106202021107a060141e41858451a39f0082834467a0a2e520223458511163a1a829085110d4142a051a438008c20c01a408173a2cdc1444059a818b855e0d60c16461a8180b2e350500b1a40802c79060011c418004710200a34830b8166a0616230d804120b9a4180b8b34830a82c6a0611120d40c050690215050d20c088b1a8288816348317016690a0b2f2e35030161a8380b0d8140102008100b1a81800272020161ec08b8b230d40c160b20c118b2d8302e2d8300b2c830059a808050d2045c28746a060b08a335030902e690a08c297358121120b9b0082ce8174503175a3a05a28182d091761140c0b4244ecfa04742a90d2d812fb3de39900a34081a64bcd61c068118448058d2241705466b0600b348102e166a0603204c20c2c0b2041a46166b060b814d41400261064a05cd60c020a20c010610200b34812f0d23177cfa0c0b82a33d870902f3e01002cf20c05c5b13e0300b1a6c0202c8cb9e818580d20414c978d1b428021c00b3c850118b3d0302a0b2282804844810010e20c05449b008585c3581090b86902160b8d4042c340f4142578d230f4042d786918f60c0b82a33d83002cf204068118818582e1e818b85e2c7a0602e167a0a019027106160350100b0f4045d888c08f604008698838281735050059a828b8171d79ec08480d20c004a2042c170f60c24170f20c002610600c204008b9a818585d187c060023085001184085a30b8d4045c46043e8105068690646141a5e7b022f7c0a50dc0c5c59786c0622320d6140a0690a02835030d00438830232e2cf40c2c069022e0a461f008140d20c5c14caf5f3f010b0326a063a034d60c1a00988191888027b02
private def p_x22 : Point := (70,⟨[31,47,53,73,127,8191,24481],[],36894464023849653677,66,24482⟩)
private def t_x22 : Tree := unpackWide 405 0x1a2fd604f6243d05af3d8729023168a1a051d07a02be1534252e9a1a0b2e8e46c5160c0585d2a30180024083290591cf4041717a3164d0f0058ba2c18004c9c8183b472e7d0232050790a0011c828002790602e0145010bc2a64f80c05844f40c540b1ac08040c40c0686206004308300b0f4040283c870340e40c44ed186d021605d29ec1802c7a061182e7b0602c1e80802c79061605c7a0600b9e8180b859ec18008d1020c00b2e8a024611059e4382c0b9e82801c408b8059e8180167a060059e428008c20c1797163d8102f05a2808b8b03503232e2c1b4085c14bd19ec18160b9ec18b8059ec080b232e629b060442d78ca742805c05160c01060171ec08000a482800142030b0089060009c41800b448117047014e813b058b92a2818bc442c65160c17004f4040b1197314d03016465c8a022f114776aa9b125305c717458308c2cb8f40c0173d850059a42802cd40c01020059e8080167906002d140464140f20c0206206004310300098428004c20400138810046434e41417058f61464161b008882335830281a4180a0b9e808582e627b0a1185c72a7d060312e7b0e0011c408c80d3283004181a009c80801679060128b44813523059ac28024d40c0b859ac180b0d40417059ac09188816790a0b02e7a0a0079022e0167a0602d1d79f0180bcb9f01808c59e8180462d16045c581a81919716bc37011185173b3e811185170f40446145c3d01008184180a3a3503044bc59ac084402d141405170f40405230d22c2802cd20c240b9a8085e227645050914d1972283803459161400e204040a8f6045c058f60c2c118f60c0406106010d07102017167b067603459ec28040c20c0102028c153581110e859ac0804071061622461ec097b5770b47460111cc82cf81c05a3253d0301028830582d8100428058d2042c171ac085805d141c02c69020d00840810b762f0ba281805a325450504416bcf40404061060b03581004bfe2f2e7d0a00b34850059a818c8021c408b852167c02023167a062e7d05af45850581a8082c5e2e460303402388109434620e82190b1e838c8502e790a0b3a07a0a0021c428029736810050d3d8301a15d8fc04028690601488d80403045d24f614b48c2cf4f41404459a808a894d5e327c0e0165e7b06321707b060d0294c871020162e79060222cd40c8c7614b9b018058d20c05c2a33d010481a818b80a3503191606a062e645e3503058d069060045d19ec1802cb9e818b8059e8182c231ec18160d60417059a41858743503048446a021d532f167b0614858c9ec28050d2040166a0a0023081001184085a90765d141c16441a818050d20c17059a418a82c35030481a818014d604164411a28185a3913b23460306a16328b0a00a1e4080167a0a0011c40800471022e521d8b4503059d532f2e8e060145c7a0600b1e419080b1ec08191735850059a43802cd414002610602e04d4042c23925cfa0c02e04f40432059a8181a059e428170b1ec28004710600c40c5c06c0202d4a3a67e02008b9e9ec18170b34830b01a818240d2045c940b3d8101a1669064606859ec08584635811b42e2d2a2838490b7645854935d6942e8d0e311d02d142419115e2cfa1c0143c830004e404171d163e03150163c85005993d01232a058fa042c2e3abc8b0a2a0164485002cca28091950171d1a0402c448b06000502040ec705a2c2811bb0b45032102cc52a2828242f2e7a0246540b35012f0471c2d340cb4b8174deb14d850482f2e8a06005af4585003903004080167b024654581e8185c481e8181607a02311da60b46032f015346042fe229d0a725cbc2c929a0e150588d141c2405d7a3428020c0102002d14040902e8b06002d14040908cba281802e2d120c8c02d7a2c185c059f0096a116178e629c0e4654481e8382ca81ec1802041605cf20c8c02cf40c010600810b8908cf60cbc2a0b3d030580f60c00e60c0106004102042a242f194d05003405241400b82bd360c0232e8b0200589906228c02d16040908c35360c0a82c4c850b80b1340c0b02241874771c2d1a04457884168c021505e2c9a06048bd186a6c1801644830b0175e8a0276b4b91859f4085c059120c2c5c4622818842c2e4503016175e8e02164a2211a6828bc341519e808bc3415189a0608cbc5d526818a80b8ec49a0e21760376a70280174a9b0a0004ca482800b329a062fc7460115a14034088102001654832f05c5d346ed380c45183b16bd3414005974d0102970bc8d340c058465d340cec1611974e81000b32ab020004ca4818820166554040b816e5380c00b894d0308c488c72f4e8100640924141702c8a0600812f4708c693804134c114a8d0604a307d0200d167a0a07578d167c061608845051180a5c8a0216bc1146460300288906000514045c9474048b060b19111140c2c1911228180682a345830171d168a0a12017458300168a021603a450304808a2818020c2c1708c020320b4503170e808bd361416110f40c2c088f40c00a5cf40c00b3c830900f20c12465c3e81058441340c5c2c3abc4e0119417768b0a0a45c7c0600b1e418583aec5d1a0c5e02a322808016bd140cecca054fe0b5e9d022e4905bb45031717c40c7fc8ebd1c0c16c5488cf60c0e85cf60c00b3c8317075a85a30091818ff82e2d8a3408022f1c7a062e3d0b767a06465c0b8e7d02
private def p_x23 : Point := (70,⟨[31,47,53,73,127,12241,16381],[],36893718862794506327,66,16382⟩)
private def t_x23 : Tree := unpackWide 363 0x11c462cb9e89bc8b92459f0588c5e5c29e8680b0d4140586b0603452020165a062e46165b060b0ec08051735050502d0301041060108204340b2e830104106165c2581170b461a4182c2e8cd40c02c69a818004c40c0288102c2e69020b859680828164091af765d1c15163c0b5e2e3d830164694f40c0b8b1b0180860405974a3e85005325cf41c3585913d8300b352e8f0e046167b022e08c29e808008710200b35830172d0300b2c830059a808280d40c040a20c2c0b60c0290300418004c20402e38d3e830042801679020a035012f0b462e3d03118b858f60c1716763d8300b5e8cf404165d18bcf40c8416ec5cfa1402c44f4140465cf60c00b3c8300168a0200130830059ac08b416227b0e00b2e7a020029e8185c2f167a0621220d80c01060041c408120d20c0166a060203083008d039010ba35e166a0642c45975e3505048d0b40c15022d8311050b40432165c6a060685c13701052e8d786a0642165d78d414bca85a31a8285c16bcd40c0046202177216bcd41402c69063202cd2141a059ac18020c2c03d010c82e2cf6040166a0a00b35030089ac18014d20c0053d010059a81802144080b0d20c02d19a418008c20c040a2042cba317a4a2829dad165c8cd40c058b9a4182e462cd40c05971a818004c204165d1978fc04020a20c0b2e8cb8041ac401390b0059a4185c165b0200a32f1ec29182d89735810502c830b05cb40c8ca82cb60c02881004c8a4040106106004c948185816418582e5a061505968180414408086894c4044a5c586d0202eec59ec88009441816168080b8b35850165d79ac180214059280801208301649062eb42c9c040b2e5e6a0602c5a0202d7f0aa2c0a9fd164405c09a818058d40c14172d81058b919a8085c2dd8d404462e049fe07ba5460502c5e5cf40c0645af3d071945bb173f81023166c020bc68136030013262060083000984081607902232ebe0a9514540166a061906948080b173503017166b0601a04c2040b2e8c6a0622028d6040b3b0d3d87050173c870232e6c0a002510600b34810172e810137d19b4081797167c0a02e8d79f02805971e42805a33681005978e8e0201634830058f404029010059a80805968280b974080597408165e2e790e528c168e7a0e0091fd19d8b3f0700b2d030b82c6a0205c167a0a3b11c2d161405c08f60403214ba3418002720a00810049a80802cd40c01669060585a020231194a720e02068c20405c2cf4140583d03006853c8101716948b060161a7a020165cd21402cb9a818058b9e829180b350100b1b00802cb9e808445834830141a818034c404222c1a4180a0d40c034c9880811859e8280bc9167a060b05902046167a02016590619165e5b020b8167906b216bcecb9f818742c5cda042e03289120597231e818c8885968180510a02c5a0a00810040816164180b0d4040b5e1a6a0602c59020a465c358105c1669020ba3091e8082e19348105230b9a4085c0b3501178b82cfa0c0b171ac0809459745110162e6a0202c5c79060165b020bc2cd404008610602c5906118b168180b16428059681802cd20402c6a020043081004180094418059640806859ec08082a467b020a325e5d0a004c95008a816590a09092040410818020c2c884b020505b020505b0200b1e829080d8e7a0602d89736010040ba8aa2c7a0a01659022d118b358100464a21405924080b193503034586d060043083010288108c2c6a0a761723167b0e1702cd40c02d79a81805a3378106801388300b2ebcf61c01a6b060903501000a33d87002cf6040166a0204a04ce040166a0600d35030063020b8b76d67d0600434c204040d2903004185816808b9d82e3af458d05a694b9d9bc28320131070059a4180596408491af1735030162c8500128810b82cb2040b811b408322cbcd80c542316690e02c34d20c8c009ac182c5c35810485cb20404a82d81058b86a020b170d40c045d1af2f0300408683d167b0e12802720e004308300b326a06058bcd80c010600810004e21c05bd2e3d0100128810101a6202118027a0a0b17168081a6404720602172335810082e6b0600b34830161ac180b0d40404a2cf414012e2e810b193d2f3e85001290300418020c2c134082c2e5a02172305f7460302d7971b0082c5c8cd404448c2cb204010a204010a4049417166a02
private def p_x24 : Point := (71,⟨[31,47,53,73,127,8191,12241],[],18447985544542445597,65,12242⟩)
private def t_x24 : Tree := unpackWide 462 0xbbd0bd6627b1a000d53117326a160d02cd2242f0b8b3d0905bb2a8d3d0702e9459a818068b35830059a42868025306010308302c1a818020c01022202cd8040b2e946a06016350102ddaa8d3e811d8b248d3d0502c68690200864c20c01a6a0600830b1d972d810161a418165c35010b5e0ba33d0305970b40401108180120850044102004820401069881802cd2140b859a818031030041802042c5e2e6b02161a5e8cd60c161a2d810014c57991735870641669120a4a348cd82400c92e6e020682cd20c2c334cb9b0080d059e4281716ed29ec284a3234c81c002610200870011840800471021605cd40400262060643409cc0848628c69ec1846161e848004c414010a0021c408580d4040106160547a020025cd614016690a0059e8180167a022e02cda0400139031700b3e81004290306829830042883002184080b079065e2e2c767d022306859e81834021c8182e01368101a046206004b8d41402c6a0201634831702c6b020c970b35050042e6a0a02c5cd20c010a001308100128832305cb40c020a20c0b06902005e9736810025e5cf41c460b173d030042801e408004c20cbc059b008172316790a0190271060011a72060a03481017622cf80d4c0b4a34fa0400b3c830b2305cf4046264b859a8183204ecb9e8388c162e790a0168c7a0600b1a7b02465e162e7b0206a32f167a0a05c5929ec2802cd20c0586a021212869e818620294730a00b348500b1ac08034c61c010a008100408004c4140026406008300408002740200131030004e4042c0b404008b8f6140b858f4142ebc166b021211869e8188c161e81828b835030165c6a0200230830b0466a02034167906165e322e7f02166264b87a0606468b1e8180d024a73060025c79060011c81802c79061201e408892990b350502991a5e6b0a160d119e83864021c8384918b929ec1801e818004c20c001388103402388505c1694f4042c2e253e010010e20c2c064f6048402173d050aaf230b3d0505c2d8993d050161a6b028216629469f01804069c8280a0d40c04061062e2c0d80434141b808125c327a0a02c6469ec08058d4042a460b3d030240d3d0500c81388100408581a467a0600324b9f8180b859e81803409c4080d0231830d008610615008d40c1206906162a193581170c810f4141632343d05210b4a343e030a9d99023e050012e3d871181634f40c0023905035168cf60406a2d1a2c0802c7a0202e2c7a062ed40b1f008241a8c790604918d1ec180b811f41805971e81849101e808b8592991f0082d88d07a0616b4c46919e818429408b9e8182a6416790616214a2e7c020342cd20c5c951810f40c16325c3d03230b252e3d81249917ee6c0a3a058d2143ac42c6a0616193b2e7b0e1900948282e165a060586968181416408009441802044a010d3905092f23173d030160d3d85050173c81004080b859e418580b9ec096d301232e7b0a213b17167c0a01635031d02c6d020482e7a0e00810128b3d05004092819027206052e8c35810121a808557808d6048c89885df3e030b85192f011e8d0b1a818b98af0b1e8282c64b9640868b190d40c020d18818008c40c5c011ac094c9622e3581002434088cd4242e322d0900b2c811d0b815e6c0e0505cd404ec882c8cf61c8c154970f6044602cf40c542c193d030481a418020c2c741a8185844348500a5c6b0601635030051a41802041611463d01002cf40c5402cf40422161a41858888cd60c0286b020ba316c28882c5a0a050b9682802cd204010601051021605cd4141606b0601068c20401669061502cd8040b0b20c5c168c6c0222166459065e442cc8d60446c4166a0e05990b9e83874059e8480abc5cd8040a17993d03014b8bc04ec142f328b0601030830905c6a06016358302c1a8180b079020ed30b1f808742c68d60c2c440f4140283c850b8143d090040e4040b03c85004184280d0130810160f4042305cf414008610a016350100b0f20400b3c8301705a2808020c20c2e161a828170d40c00861060161e4085d78b0dc0401061062e762c37010b8283d091281064e4040b03c8500448008c2040102008100408160c9ec380ca502710200810034e80c00138830002820200830830ba3161a8280b0d60c018c18020c01020b2e0d60c0586b0600c60c0106008100418418591970d40c008620600c60c0c8d198085844467a0601578b9f0091b506af8b4603059d02e8a0a059107a06160887a0600a8c7b024616a758b91e0417321b4280b0d41c0106020510601052060083004080b0d6042c05cf40c020388101634b40c5c009b0182c0d40c2c5c1a818020c20c2e161a818010c21405869060021c40805879022e5e0b360117817a173d8505d7990f41c352e8c3f07110e8b0f61c004610a005348100118408050b9e4280287a022a23059ec18a890bcc9ec18240d2042c1111a2c285c053b458115462f05a2c18a858112141205cf40c00b3c83002cf4041208c6a2818a40b8145030740b22818a874167a02074597350502216690a1608919e808008c40c00a6902160e8b9f4185c051e81800a79060009c408522cb87a061629173b45831d874588c06470b8b7646011105990f4140a069a828b83a027d0a0b0447a0a2a46051e8085918227b06068027202422c221e8185a15e111f4180047102028e8d3701230a521a768b06170e811140c842c4422818bad0b1d11a0405869a41918d45af1a7b022e5e059e81948b9a8c767d061d292e35830442c69062e053a1e8182c111e8190858447b022f02c45cd40c5cbc166a066a5cbc2cdc0400d0b4a471c7b060c8d313183002326206002327202
private def p_x25 : Point := (71,⟨[31,47,73,127,6121,8191,13567],[],2361361002234470064223,72,13568⟩)
private def t_x25 : Tree := unpackWide 376 0x1e85c2cf42405c49a839182e2c7b02016348300098408582e350500b2c83004181625010582d010ec1664f62c0b8b466a0a05859060285a022e161640b88153f91809702d7f4709496a0b11a303815d918a9161d1c4416ecfc0c2e024f21402e8cf40c4406c024604409ec282c16418341481802144180b0d2042e028f40c442c626b060505a06232a16c18b8585a0600810445869060043103004181a0c40c17119b40805879061202e7906017167a0600b1e4182d78467d025e342304a684af85a92e464683238882dda34285e02a34505022bb028c02460b089141c5c580f40c1608cf60c1702cf414010205c0b46012f2e0b1b0085c029e818160e9ec18680c40c1606a020b809448500940a0809182c2245030b82c6b020b2ea5187a0a121107a0e04a6469c8082472bcc9f408540a1e818020c2cb8253d0101674b8f40c004390500418588c1ec08020c2c03d010b81622429085970bd1414540168a0e00b8b4501048232e8a060012e7514140025cea301800b229a06008c2a6828005a640b59d9782a37a9d02410025cea70082417a345030240ba2418b8584a45030b8583e010a82c468b06002d1414470ec5a380978298b468117235e16768b028a8c0bb175326c182e059e41859697461e818b4845971e81832542c7a06034487b060021c808648d30b5f46030522d24ba30281d0b8b4705002cf60c0053d8100340a0c2801020c00d3903002cf40c000a04180204bc004ea2c182c079060b01e81858119e818940b9e818016790600c8b450100b173e011480b3d0507405a28388c281545070a4585c8b0e0029945092317858f6142e168c6a020b035810211669062f08459e80b888c5dd9f8180b8b3503002cf414004610200830051b0081caf027a02002a34507051771c0a2c0804449e809d811894583171603d01005af3d030058fc040b3a5c6a020b85179f0088cb850450117910168a060b850d4040548173d830140f20c34140f40c2c03c83157616aa8cf40c1211973d8300c8b3d032500264e4141608cf404046818808058d20c2c742e3d8300a0f20c05970f4048f885c164d831116a4768cf8140abc8bb233e050160f20c840b2e3d8100a173d010220b3c850222c3e0115230a0f40c2a46146d0208c5c7c0a620b859ec2802cb9e82802c790202cbe49f40864059745070b80b22418b919785d545810b812f08b0602c1e4180b0b9f408342c8c460302c5c3d010102e6b062ebc059ec18016790e0581e4080167a0602c8c7a020abc5c1ec0858bc467b021a08cd40584046af1ac389464b8b368500464620a02c5cd20c010202c34830040858681e8382c345e7b0a118087b0a02c347a06008100b0f6040048cf41402c5cf2142e0b3d3d03004973c870168e5cfa0c014b9a4080e8b8b4505002973c81002cf4042c29153e010040832021a710616230b9e8082c341ec185978687d060161e42800872020081171632763d8165aa620518fa14064b8b3c870322e2cf41c29322e2cf8140d024a39070b089908a0a00a1120c000a08180325d141401020008d41850001488500168902160099060b08caaf4601004185807b020b089931468100a5c8cf40c2c1d173d831500b3e0100a5c3d030b00f40c2403c813106812520838bc0a5c8d140c17016890a2a0b0458304808a02058444503001489060081020c2cbcb8230088c0a5c45030b170e88b062a0b0450100a089062e0291916044a746858f41419220422838ec342a32f460308c05a8ba3429082c5c45051512022828010204120328a0215016450302408a06008105c8d485a2c1848111121c120224285af023450305c05a28281604503004343881044581340c0282241805c2d1604461608d06170e8468100288a0215014450323170298a3808bc342a31160c170108a0a420b17114142c022808a890114140106006814083001a052404120228185818a3458102c5c22418a82c74458306802208081a151979140c2c1a232281968022e4503002c89062e420591804253a342cfc045cc54990b22c182c94e8d4745830ec6488123818008b91414016448a024205c59140c2ca8252281854481160c058328b02128c97167a06466a943459160c2e5264048b06058e8d1140c2c0e8d2281804409160c00a5c8a062e00a47812f188c97168a021766497a31f41808645cd41402a4c8b9b0185874687a0a250d021c838460a5c7a0a0588991e828014790600810b044c8f60c01468f8042c2e0f40c540b0f40408810fa0c34320439070010e20c23050fc045c3a2c3d81150203d030480f20c2c540f60414228c3d03230aec443e0104a3408e40c0143c831708c28f4045c52642cf40c34594990f60c02ec7468f80c04408f40c1411463d031732028fa0c5c580f40c54580f4045e480bb5e6c020682cd41446022d0305c9519a818a45c8cd80c058b9a418b8e8167a060b1107a0600a1e41802879022f0d76167b02
private def p_x26 : Point := (73,⟨[47,53,73,127,3061,3967],[],72070736802553199,57,3968⟩)
private def t_x26 : Tree := unpackWide 559 0x470b8b0277f3789470597766a0e17231659062e0b3a35850110a6a0e00a350300408162e5d0200a5cd40c040a20c2c0b40c2c0b2041622466a060585c023b05af35055902d7f16178e7c120503481010bf9deeec2cbd1844058b9a4185af1e97350505c9459ac280094818020c00861062e0b0d804760d466f0a002520a004510200830b05c6c020025cd60c00b3d030b05c3d830b8166a020b0c968088d7971755d9161c178c8b228397893dc5974585000af3d070059a4280167a0a0201c808004710200831702c6a060b035030101840805c29e8280d02102042c03d01005c2a28185876745d1c040465cf61c002610a00830170a3c810004e204018c18020c010201716790600b8b4501047245afa382817059e438014d60c0166d0202e762d160c2c08c8a2c2804071020059120c8c5c5e2cf6048c17762cf60404efe0307f028ff4a24ed1c051c46049fe340eb46031182cbeb5e8c0605894b9e828c8011c8382c07a02010308302c1a4085c015140c2c5c08c02046347b0a02e047a0a01634850058f60c01022e02cd804016228a062e016458100d026206017027a0202cc4b9e82a380a6469f4288c0136810004e40c2c03c83058b86b0601a318300418020402af3234fe1402c6906016590602052060144185816c0805c09e818b80b1e8185971daf37030062060b05cd204173a2c6b0a02c8a335851701519b008014d4048c2c886a0617028d40446bcb9ddf0a8c1200b4635141c02e2c8a0a3582d797470b23fa762e2c8e16059da31ec18058b9e8080a0d20c008a20416a45c8cf8046a2e462cf40416465e5cf6040591d29380c017168b060465c2d140c0163d0300408010c2040163d030161a4080167a020abc0b9ec0817231645050472ff57a2c08282e8c7e0208cbcb8145030170b2241828171e808165dd919f418058b9f0180167a020b9d16350105ce8b1a818164435030051a418160d35011785465c3d8123bb5e1a3a8b1a0b17010ff993d8502d18b8f834008610600811d0586a0a009350302e1669020105102002520202c5a021d97191fc281719124501004080d1726a91c14010202e2c7c02be163d467d0e2f0d0b360505c8c2cf6040110408281734850282e6a060059e81808341c418058d40c01020502e7a02230b170080a0d20c0102088b0d40c02869025a465cec151424422e2cbcfa042a16463d030d090b40c340864a604422e2c6a0222b48c58d6040b8b0f2040ba3123d012176157854f40c128d4972d8300128810141a4182e16590601069441859185a0602051022f0a8c2e7a02110b16c08d75a3059f01822bf68b1f408460b35050162d05230b8b1b0080d0251021611179ec3800944185c2c5a02473b0a1ec182316c47d020009c41823059ec08ec097fc16bcf60cb28d782cfa141d16446c0a46052e1f408114614d804290a74768b162f114614d60c02c690600130810228c288a16058b8450317058e8f4041723163d03092e094f60c0163d0500098c18020c2c170f204002620a1d9d01368300b0f404001398100b192282805e14a46012102c348b060901e418120d60c01022a5e0a327a061617231e8180b17627b0600b4a7a060581e4280b0d4045c161b0081a021c818585c1e418a918587b06092e07a02044288d14140b03c83092e118f40c0b0b8f404032168a0a00a8d78d45850002890a00d167a0e0a05cd8140a06a060085502050467a0600868ca0402d7a33e0301797168d060081005af468c0205a9a31f818281735050059a8281a009c808080d30830581ac080167a060201a71060b01ec0805c09ec09080d0545830480f20c0906a065e125c3701022163d0300a5c3d0306802620600870508cb40400461020011c4083a2c88bd1a0c8422143e810b0bbbd66c0a32145e5c0e465c0b350303b126a0600b350500408059681802cd6040412428583906008100844060083004080414c18020c02cb20c01021105b02625c171c7b0a6264b82cd41c322c5e6b121702cd2142cf42a6a0605e24d604058690a5e16768cd80c160b40c340a40c160b20c02061020045102462e5e167a0a0b3d0a9e8280bc49ec083147127a060045d79e84806a9378500098808009d36030004e20c0113d010012883052e0b80414171a818280d40c040620616035051182d29b008040710216059020b0b989e829782ced19f0182c2335032302e6a061702cd40c0b03d0300418408008c204040b214058b214160b4045d1858b404020a40c01061605a02008c8c414041a28810d0086106165c0d6042cc8883c89251664446d0a0d4a0431870051971ac385894b99358300428048d20c34461b018585c35030110a3c8100098418280d604252e2da9b408058d21400861020081004b86a0a16068d40c010601234830d032630a1605cd21402c6a0200b1e808040d3103004173d0100428010c204010200834830b80a31a818041a30830b17231a8085997634358500468620e01634870320462020b068d4045d182c6b0200970d80c0102004310300418580d404bc35d811ac18640a51a310305c0a31ac18162e34830165c6b0617058d80c0b069020b32221e82816343603046046c0a05868d20402c69060b858d4045cecc850f60c008c8e61434010e2142e0b0f4042cb80f60400838830b02e3d81058d06a06160d0d40c008620600430830b01a80918b4a44767b021902164181a0251062e4a6429680834c83109232e046a6c06465c5a69a9ec0888141e42918581a448507578885a2c580d233b4585002cf2241a0b1b0080310100a40c010202f167a060232e7c0600b3483002cf404bc170b768d120b0765d181404061020073020b01e82802cd80400d39030004e40c005a3c082c0b9e828031030041802040b0bc041606a062316174080d233b4507076412e8d060059e41803a2d1404040c8e6244a0b8f80401a620200c20c018818020c0163d0100a20c2c0ba04ec2304a2c385c0591c1402e3d810d0188182c0d6042cb82f3d830069881802cd60446058f6045c0a463d87000988080167a0600790600810d1606a0600b350505c166a0200b348500468a4040d02cf404bc168c3d810320a3d0300b173c8301018818030830b01b40a2970217f1a81928c062d161d31450317211a853d03058a94a33e83230b151ac0859146251e81978b228c827c0200910d40c17050f41405834f2140145cfa1402c3d030061020161e81823163681046165cf41c02c690205ce859e808080c2040b034f20c1182973d051185c58f614170b1ac180214010200810040e20c02e6c0600b3483002cf4042c0b9a81801144180b168180214010600434c204010206831830041841858441e808040c41411059a818004d204190a60c02883006202
private def p_x27 : Point := (73,⟨[31,47,53,73,127,6121],[],1126205140384427,51,6122⟩)
private def t_x27 : Tree := unpackWide 555 0x23165e39ac590eb0bbe5e0a0c8694819a85c2cd40c3a05973d070140f21411760464f61c160caf3d0500428008c204002388100b8b3d07005973d0523088b253c830d004610202cb87b060222cd80400b2e8a0a46088b2545032f02e2cf40402cb88b06011167d022e0167b022205463501046046b020b824d20c557858c9ac1824b8350311858b9a808bc890859f8182f1c287b060161e4191975e171c7b0617168c5c02112d46167a06028a8d40c0e892d01190bbb2d87471a16bcba1c05924281624870b02c810164a022a1625810b232e2d03118b8b2d83004088c2e5a0a08c4bb35031182cb9a8185c0b350302c1a81802040b0b404230b9a828d51970b3505044586a0a010308502c2d010b2e2f2e010145c6b0a064694808020c010600813b292e2c3d850b8283d070034f40c03234e40c02e2cf20c017168a020168d89ec1802d79f008020c20c54161bc08220b1e828053b467c020141ec18008c204760af0b9b00804208501a41063a0b970080232520202c59060168cd4048c0b2d090d3b165e6c0a252e462cd61402c6a1205977a35830165cb40c01024617167a7a0a1705a3360302c2d810b82c6d0200b34830905cb40c1213408230b358300b2d0500b2d010059a80858111e8482c089e83816171e828010c2040163c830162e8cf40c02cb9ac08160d40c2c462e6a022e8e0abc7b060b0ba31ec18481735030482e81058173d0502c1a818585c35030059a4382e0b35850041840801071021702cd60c1102cfc0c01020b8167b022e17859e8182c462e7b0600810b80a31b00978b0447a0231238ebcb9e828322e167a0a148b859e8283b4c5979f8280024105230922c8b060069c81809469d4082807a020157971ec0811029141c76055e5c8e022f02a3be5d1a0402bb462e8a06120e971ec0919a8d0b1140c2e520699d2301816221140c5c163abc8b02179409dfd7bb233f8100a40c028830321a62022e2d785a0a010941c05924185d7859682805964080114428059642802040166a0202103004180204170b2c850882cb41411059a4285e14cbb36030161a4180310300408bc2990d60c170b1ac08a8546bc5a021d170b3503088586a0602859060445968082e25830504a06004510605c596c0816168281716590646a71cb8b3601016466b020b23168082f0b467a1a19ee77ac69f01802f43589c818018e2eed1604001002928166a06008b8d6140585cf22556082dda53d070685069021d05c09e838170b1e41802cb9e82802cd60c0b0b404040698c09088bb0b36010141a41868145d0225222316450b058089122e028e9ec28002720200c2040145cf41c00f20c17049a828058d20400234e20c00b3c810c801390303464630602e8cdc040106162e0d804540b59468e0a0059746030014f2041205d1a3c1800b44810b1746bdf6fa3408340b1142402251939030b172d1ac0802c7912230b2235811546160f40c0b03c850004e20c1702cf2140b82cf40c0b0224088c5c0b45810014f20c2f171c8cf8145c161a4285d785a335810baf0b233d8105c0b3c8502e0b3d0302e162240817230b45010b17460f41454160f41c12044f4041205cf2145c5a3188f414162e5e6d0600d41405d79b818004c20c23058f6040e971bc0a397168cc4d6042e5e7a14f41c6400973e090081840834059ec381a009c818580790a00810582d0300408320d0141030b02e2242802c5d14041606a0600810d010c8e61402320d38810041858171e4188c0b2e7b020d0167a0a0c801410501606a240858188d46810b0d08cf80c010a0041c40859181ec083402d140c2c343b468d06008502e05a240859182f458102c5c6b06008700098408020401020b23312e7d0646034d6141a00988282e0135030160f20c02c3d03004081a009cc083401310305c013d0100a173d8300418080d30810165c3d0300b0f40c0143d0302d7971ac08b88c2c7a0200b1e439082cb87b060059e838020400138810d00138810162e690612088d60c12069022e35462c7b027202bc5d7d1a0c42165c3c8321150b0f60c00b3d05005cf6142c2e1a8080167906002d14040173d870b0b86a020059e82817059f4080b04483002cf20c01060023081002cf20c005a28090af1a16987b06154604350339092e8d79a8196a1059735053b4254166d0a0103081118906b021502cd40c0906a0600830011842802040023901118d0a0f40c048c686b065a170235030b0b86906422a1635050a8906a0a00430830009842802cd40400b3c810245c6a06162e0da0415462c6d02331d2913b167c0202034d414010a2148c5c286a0200851061a0a8c5d0616171640859488c69e8183a17027a0a0281e828085c36050b814b2042406902014b8da04657918e163d85232e140f4142e2c1a439197161701858164084a32e0d414002610a01735830b05cb40400a6c0205834830bc5c59a8180b0d20c010217168c3583058b86b062f2e1474d80c02c810b8b06906122e0d41c23161b4080214016690e002510a00810059a808004c20c00b3d0100b173d0105c1b038160d60c05854f604008a2140102016350100418020405869061a004c20c0b859ac181723360500128850040802cd20400261060059e40808d460d414012e2d0515230b2d830162c8302d78b80c010a214058b20405971a808585ce96818b978b3a5e0600a5906008121012e1a8185a1170d40c5c84586a060b2a0d40c04889ac1805cd6142c0b20c0166a0200b3483002cf40402c69062e520b1ec091e505df925d14045c5e166b02016bf91eb02a7f127c0a29a38d35830321a610618918b9e808a62e64d8140166a0a02e5a060a034810230b3d8104a04a40c094098c08c409358306434a40cbef46af2f81016426b0616530247f2e6f0e0d118d81c745c02d7f167e0e052f0d80c004a20c5c0b2d81028233e030145cb4040a119a8180214418020c01020b82cd21c016691200810b1703c83151603d030004e20c05d18b3c85005af3d0702f17168a0200b350100b1b4082397462d1404010610212340d20c010a60c010a20c54282c8300b2c8317460b2e8105c166a062e02c7a0a0b01e4082c0d2042d88b88cf60c190b0f40c010390300218418580d404440b1a41919102c7c020d00944380214828052020343103113a5e1b0080094819280131810340262020b1796c0919d85af350705918b9a83816325b0a004510623470b358101af4a80c028830062020b85968280120850b99128182816418b8546170083528c94818e8ba516c081902520a0685964185834350303204620608c08da04250d188185b52523358105c2cb40c5e172d830104180d148082c2e5a02230b5e5c02
private def p_x28 : Point := (70,⟨[47,73,127,3391,3967,16381,48991],[],1208938663811957626722283,81,48992⟩)
private def t_x28 : Tree := unpackWide 460 0x828c2e7a0e05c167a065e8dc80b45070b8b42bcec8b064a049735050c95059a819086890d60432557859a819686894636010b8b42bd89a8085c5a10790602c35014dea04efed4b80b5fc5a3419d9104bb45a6859042c097fea86938240247f221916ed1c1c04614ba2858b84205458b1d1605cf40c2c0b8f4040122284805845030162e3c810bc161a8d360c0585c89061617119ec0858079020460945030101a39810581a82802cd20400b3c8100908a0e05e1b251a6819a80b2e951404040388300b2e3d81001289061a008710200909a0a020344083002cca28180042fe2c6a38080171299061a00440810a458648b1a0141e4280b8b1e40800469020c2c0ba323408010c21401469020021a7202321a009042c74b8283d0505918b8f80c0b858f404222c1a428b8288cd60c008b9a828020c0b0690200830b02e6b022a14bc8cd40c192e166a0a2e0b233505230166a06171d8b35010581a41802cd2040d16466b06004310300418010c2042e0a08a060a2e231e818b82c8c7a061201e8280047102008100a1a408050448502cbcba3aa4e0111230abdd8fe041a02321240c448c297bb23c0828741a7a0e050e869f0283a11027e0a0141120c000a08180804103171603e811700a3d030582e6a020e844051c0c5c0288a060b05c7a02050e869ec183a110145831700a228182c0790a1602e7a060059e808a8b0bd19f808143a0d458103a0d23028088da0c00261060029ec0806809040c022024d8103a2c6c02092f118d45050020e21c0143d010011a39010010d20808352e027b060a45919e818883a35830281a4180a089e8091c505d78b450505a11708a0e0221e8391970287a020021c4280147a020b814450111af088fe0404a92e3e0508c443e030008e20c05c148a0200d31830b01a41918b292e3581025a9714a2c281d045161c17024f40c5c02cf40c0013883002cf6048cbc282a8a0e02d185d1414742f163d8101705a2818058bd140c010202d18c4ba6828e85e0945830282e5e8a062e02d19f01808071060b118b9f4080b8945a681805865da6c180168d14042cb9183c83230b170f40c2e0b0f40c0b03d03004084a1a014103008815340407444f60c04414f40c465e0a2a8d060161e4082ca81e4091b900a5d1604002451a2c3801665120c171d995e8b123b0b8e5c7c0602e8c59140c01622808285c327a0a0161a7a0a08a300516142c0224180167a0606804710602c1e8180204008d0810600a5c790600810d00139030080e20c145c8c6a020160d45030d1900282060101020c145c8c3d0102e1ac18058d20c0163d010024a34ca081805978d469a0200b8b45030c468f40a08280b0b9e8280167906017167b061605c7a020b8164503005c5a2c18580b91404172fa10a8a0e02c2e7a0e11160790602835030059a40844581120c05460f40c0163c81174602cf40c165c463d812f85a9955e8b0a2380b5ff58b174f87002cba28280b174645010008d2041800b450300048106230b0b9140c5c2c08a0a0b01180c0406881020b01140c010202cbcb91a6c3800869020c01023a178597450302817228081182d140c000a0409882c2ebd140c02170f4048cbc2c5cf404047128d34148cbc2c5c8b02238762cba68182302d1404bc11852e8a062e8cbc0b458323165cbc3d8100a1a8c8c06008502205a24380882d141405e2d1a28080bc2d1a68080882d140c0a62ddc74d850a6462cba3408597c2e8d7a74280204005a28185f46d42d1e040440b4d0100d00a08182916234503110743d830280f20c050448a02029ff297d7a8c5df4e0902216757a2c38014b9e81800a7a0a0059e80800b45010b698517230180165d121c4402cf60c00138830024f20405e2cba2c180162e9a0201d8b2e9b02108285d160c00838830004e21400b3d0100168a0209a645bb45850110222838090790205578546450100218418048d20c0166a062e8c0d80c01060597079020012e7a060059e418b8857859ec09a40a9fc88b4a764e850b218e1b7d2a3418083410214162abd188a02165c42114041906811240c00a1320c2d18b5d91136045c0a325e8b060b0347a064616b638d1f808162e4646010554a05ea0c1806459140c2c068f404465b1c3449341c2a0462d361c00b1a8b020178b3a9a0a00b854503002e1536040768d7914d03005c2a24180465c2a6808b84819450102e24328a0a160e8b9e8282122167b0a0121e418ba10247b02054287a06230487b020844459e81a9ad2111167e0202c0d45035d1c9d9a028c0602a167a0616054d404b42caa31893414c50ad092e3d830c892a0f41494340464e4140013883000881020009c41802040d090f20c0053c850b8053d030680e60c0503c8300a11230085c029e81859701ec18b807a0a0b01e4181605d16041603c8302c08a022eb4128dd9140c168688baf22c18158a2d19160c04b9175e8b0601516450300488902170a85d979ec180f409d018b8059ec088c2ad8e1a46050162e22c380505d180c0102014174587011853d8300168a060009c4080ecb8b45051105e2cfc040a68c5df4e030059722c185c059e808020c00b3d030004ca0818b8059e8096822168d161400b3c8100808106162a17916040b15233c850008e2048c16a4a9a808ba32d8e76249a0a0b2ebd0c93b45830008ba282802ddc54585005a35e8a0e0059e82808c59e80800b4481002cba2818017169a0600049102005a35e9b0200b9ec180167906002d1404008902722cba15f551c9a062d0b2a8d89e818c5084974a7a0612950b327e0603402720a0d00872060a8047b060481e4180907a06168c07c062ebd181f01801679024a64021a7206232a011f01812079060b8907a060581ec28baf4607c0a1a02071020b17079020d01cc180207102074b859e819d8222c8d16141a322502810a0125cc514142c05cf41401038850b0173c830580ba2c081a072020a8167a060481e40914125e6b146810b17215ef6aa30085a5c2d51180c0012242802065021400b3c850004e40c000a041805119746810002820200b854485148465c2a28183a0b8b5e9b0646111d8b4601148232e1534040243c83170126a02
private def p_x29 : Point := (71,⟨[47,1531,3391,3967,8191,18541],[],37780373063023350958543,76,18542⟩)
private def t_x29 : Tree := unpackWide 465 0x3217766b0e010ac1368502c3a6a0a02ce97360506808620a058350105c043d010051a828b918358300a3579a828058d2144518b069020a8cb85a02190094818e8b8097c080d1481805968180296408020c014b204bc8c2609a81859723a93605170026a060148081616408022335050c4c8b9a828ebb0d0b1ec38bb5168452f51414094146a2849e8026295061c04b84aecfc140025cf4140013885000882021602e7b020005020c2c02e8b02058467b061601e4282c0b9e81800b4483001689061702c7a020b01745010b02e3d050e80d3e050140f4140d020e2040d0208102088027a06044014581002cf20c2c88233d07059103d85054283d850462e168a0a162e0468100b0890202c2e79020a85045830160ba24080a0b9e82800b45050020d2040858541120400b3d030100e20c05c59a41802040502e8a06002d140c040204182c232e7e0216ec172d46030012890a4a07a350614010a0081c408340810204000a0418005a64097f72e3589468108c04728b0e1a02dd9e838058d21402c6a0600810058f4040025cf41c01022e0167a0a0b4605d14140b8168a0600810020e20ced782c8cf60c5e8c093e0305c58bcfa045c5af53463e83058b86a0602d1973501001689062e5e02d16041786a33d03023173e810b0b91af3e05148ec2cf40c5d78503d8500b8b5e8a0e0025160c005a280802c8d1614005a280800945830016890200b23450300128a0600050204168cb9daf3e0105523b173e050170f60c0163c83002c8a020e8167a0205c2c4505050ec2a8b0a05e0945032116a62e22c288cb8587a022e245e467a060b5e462e7b06460b859ec1918b05c7b020005040c005a2838c9516bd1dd9ec08e51d311c5a68088e38762d140c05a32e3d050b82c3d0302c0f40401669060583483004080b1721450300b0f805145e34048b0e76b45c5a9c546872911cc8b3d87028465cf4245c8c163d85058173d03002cf204162e1a8084617167b0e0041c408010408300128b022e02c7b060b03501014173d0300168a060201020c16022c080a11974581088bc0a33d87178523173d8705c163d070165c468b0202cb87a0216170790211af170b460501608906002d140c005a2808585c1121400138850004e20401034e20402c8cba281802e2d120c00b2e8c022e460b1e828b8b2307b0a0b0b8d6041617233d01058b86a0601634810142e3c8500a1722818b88d782d160c2c170890a1702c470300408058450300409197850b9ec080a2317450323017168a065e8cec2e2d1e04222f028cf4141111813d8300a1722819180a1746810445e051a30082c769455161c34002810a0b2e1189a062e168c2f46810ba30028a020230945052f02e328b0a2302c35140c17230053a0400b3c830c972f05a2c0805c4503002cf20c1a002820205e6425160c76231a4a8c06017027a060059120c5c948c168a02171217a14505005c4a2c2a3d3016c51a1400b328a0e32165c1e8082e8c01450108c035320c059708d061601e818020400b3c850040e20c0d0b08b060041060c0106008112970168a02005b14583252305cf80c010600210204bc4717128b0a171791bd458702c8c5d8a2839891ad17167b0e190b2a1e808642c1120c005a24291802d1604046168a060170b45030010d2040834041c428020c60c01020685919f4085e2c5c651c0c0b8014c8300b2a1340c5c0248a060b02e4503010081020170b4a9a060bc2cecca6c180b80514040b11973d05016173d03094b8168a060345844811eaf16232e8b023b2e23254781118ec2e4a2c19e8b8bd19f4180b0b9e8184a161745812f8a23023d811708c08f40c5c5846bcf40c7459685cf60c22420b3d83014a8bcf60c0243d030b00f40c058224084a1a024105250c808e4048e39786813e8105a9151d628a06074488a5450302205328a063201a0506145c028f40434c80120818ba35a009ec08142e1e42817422c7a062a04991e828122e1f0082508347c064209171e8182954607b0652125c1ec184846447a021617421e819082ca8790608c0a7a0a0161e42805cd41c010602e14d40c02c6a0602030830040802cd21416069020b01e40858173483058173d011097058f40c2a2c0f40c5e24233e030004e20c005a24097a317009ec18baf4616350108af720648fe140546b4b8f4141d165528f40c08848f40c06810e40c5409193d030004e21400b3d0100168a0201654790a0481e418b8161e8192810c872060501e4285c059e8291859a971ec0816171e8180204050b91a2808050790a462c069ec18285c1e438e850b8d60c2c1d2e6b0205175e467b060525c5914040a175e468b020485c79062eb5182c7a060b425c1e8180907a0a06864720a1185171e80805171e4188cbc28b91e040d0c8e40c028b8f20c465e145c8a0205462e1e8185949742c47c062a04991e818240d1e81868011c818b895e231e808190b34850325c59a818068b1e828643404710a118bad167a0216462eb47a020021e81802c79060165479061511891ec18b8b2307a060a02e7a022e8e4a8c59f00a69e996abcb9ec1825059e428d494e97167a068e5344c9116478500a089120a4a8b23460108c1569722c280444994507002080884050d458315005a282801060c2c1d0ba2809489019468308808a061a02065040c160e9d974e010840a1a8b06420905d180c12022c080b1d2a4501232f05725c8a060b172942c51414000a0c0918050d4583058089061516046011723055a768b0208ad0276458500a2e22828b80591214150288b02422c154a45030a8092281812541160c54094622c0858151140c540488906092a045030020d20419195165e11614740b08b12008102808a02050112142e1408b02170a08c9b020101021405022418020401012404ecb891188b062f16171180c17022c285c2c1141401020418058ba3450300168a06008102c04c8300b0ba34d03005c2d360c00092204058224182e1609a020145c44830b2e1088a060585444830a812648a062f2a093246810b35253a5c8a060a46488b450303a1a148b06022b409160c00a2e89062e8e280ab51c040d014a6206248d0b5e7b02
private def p_x30 : Point := (73,⟨[47,73,127,1531,3391,3967],[],2306336877636535363,62,3968⟩)
private def t_x30 : Tree := unpackWide 534 0x535eec2c6b0e7a5dd858d414190d29090682cb2142e2c84b4140090418021c01020081004081a125a0e0085102008510a009116838011480802445e0600a35030b0346a061603581002446d0222168c980c0690818b82c940c160ba04ec3448bc042c34846a0600454d40c232e126a0616174637810c816690e008c8c4140591626a0a02c35010013262065e058d35032f46ec026c020222cd20c1518446b0202a4b884d62c32021881979181b23601044126a02088b0d40c2e14c86a02421615350504868b4042a64126a0a04910d80412341a818686409441829d08968080b16418588991681805164085b53222b47c060e810a9e828228c127a0a2e058790e0222c7a060009c82811829ec1802af1745850178b2282817059140c02c3c81232f05c5a30280b079020b1707d02002d140c0402080814a30545812f161d625cf40c46088b3d81212e0b5e3e011702a30fa0c03408e20c8c58113d050b97814f4045d18053d030040811049e4191af3b231c49f4089474b96c181a14590e122e16428b82c5a021605a061605902010d0c21c0586a060043081235e045c6a060b2e0d4143402184080b0d614010200810b46341a8086434297c0894e8b968186416590616324434830b4685426a06108115358302a8c49a818ba3048d40c165c1a8180b0d4044a2c8e39b4181ad5797018013252060028cd6045c2c8c6a0e1d0b16818228c3503148297466c062e0a07a0a4201a7a062e240e9e8282c0d40c0166c02165c0d60c340620a050ba336010083461060285d19e8082c0d20c24069a818020c2c2e1a80817168280590618910b34831782621578f60c16a6899173e032308808f4142e0a0f2140b10973d03150123c8504a1034f80c8412173d03052a118f60ca4242e3d830100e20c2d788c44f60c8c17a614fc0c1605cf20412540f40c00838830b05c3e830d00e61402038810041802040810b17108f40c84162a3d030a81264f4040143c8317232f0a3d010168cb40c25321a62060642cd20c2ca464b8f40c0e868b3d03022023d83005173c83175a028fc042f0b1ac286a2ebcd81402d19ac280596c09480b9ec181484227a0201a510603a5cd4042317766c0602c59060168cd405251858b8f4241b05d8b1ac281a64310735009742bcf60d1d4bb0595468b0a2f228c0b458705d18b08a06151182d140c3b23e1168a121041695da7839880a25460100a18a280800d169a0202c1e828081a308100218409182c2f1d162c161d0ba282805c2d140c004a24080167b060101a71020b01ec085c161180c01422c097970167a060b2e07a0600810b80b3d0302c0f6040b91bd168f0a00b1a7c0206a16951c0c000a04085c2c1121c2c230d22828058790a0162e7a021605dd9f809782e0285140c02c2241859785c85160400991a3905004288cb82da9e8182dd8bce9ec2816bc3a7c060089f0180027206001514040b179d3f810b1703d0100b0f2142cbc465cf40c0b85a93e0302e053d0705c2c64f80401034e204170b0ca281808c2d160c02e168b02165e17827b022a16ec948d1c0c120c8ba3018bc2309450108c2974922c18173a2d89e8185c8c2d79f0280882d120402c6a0a0ba305350108c2c6e021146350b45850160ba241886faf4716d5180c058c4ba28580b859e40803215161400b2281802c7902002d160408e3215361402cbcbb94e03002c890600597460100b3ba68d3a0c000a04080167b060009c4097802d160c1602241816171e4180204052e08a060161e4185c161e84804071020059e408bc582e7b022f1605d1604008d18428058d21417059a809185c9459ec08b8028d79ec08588d6bb35810352990e4140083c850a4445a33d050445e2cf6140e804f6042c05cf20c0013903170013e012f088ec5a30282c2e254503175a2c3a3f810b2e233122818001410317000a3008581d2e44832f16823a5dda2c081d2e1e8180d021c4185a08e975aed14040b858f4240010168cd41402e6a0a5205a12e7a0a1d8f64ba509460504608b32230281d170b450502c82d4ea2c580147b0e1791811f4080640a5418100098408771d222d1a2401912890e0051e818580b9f009780a327b061702c7a060b01e41802045c1185a2c1800b4481002b12a8a0e161daf1a7a020009e408588e1a8d18140b05cf20c0083881291611973d0302a305cf60c05834f6040056255341c2c0bc6a281808069c40800144830580f20c14b81a818160d20c2c069021611c351a6c2918b017458317005a2809a8b05e8d1a048c532214fc04bc0742a3048020416094aa285801a2d140c1403c81001a2d340c040204181417114042c034f20c0013983004080027106230027b022e00945030b805a28180014081058312a8a1201da5129a022e160c9ec18580b9ec0816069ec185a302e7b022e00944830bbb91c4a38082c0c4aa6838b8585e65160c2c02e8a0a0005040c005a28080583514040b08c6a2c185a3017450300b06a28091858532a9e0202c358100a48a2c1803a15140c00e854d0108c141a8a0a004327206460227b061700a79060b805450105ca3040a281a3839524516141518113c8502a3044f40c0b80a8a062e0b462545031716118890617162311c040a8c08a2808ec2d3a15140c3ba62d3a153604341901388502af11233d050151889b41817053603230586a062e2c0d4140102008102af11233f810b220e8f40422ee68b32230180b0790a2e754d4859f028058790600b114040511233e050029ac28031050b0b86a0216170d40434062062e2c0d40c02c3c81005173d832300b3d03171603c850585c3d030010e20c01021716462f46010b3a17523d81029703d0507458b8f404ec14be546f4fc0405c59a4185817467a060059e8180b079020a518b9e8180e97167906166a5e74b91a0c088148a0a014174505210442c8a02160e8ba5450108c44bc2a3408170b5e7a060162345030230ba281852170b450303a0b174d0511814bbbaa4d810228c584d83005a32e4c8300164c8702485a14d09118d62e2d36140b0bcba2c1800271060161e808160ba3458508c585cf80c17230b3f01002cba28184602d140c8c0b0f40c171dd85cfc0c0b2e8c6a0211817169a0a05c0b450300b0f41401020081171182d7a2c084602e2d541c0585c8b0205c05a68180585d16140102002d16045c4605bb4d810b00d2240842178d268180b11bb26c180168c9a0a005a3268180622cb9580c000a040800b465501475a1d8c974d83118905c8a0202e16bd14040053116bc8c7b0a0682c7a0e00464c41400519b41803459e8284518167b0a110487a0a029d0b9ec08b82a30d40c2406a0a00830170b3c830058f40c010232034c40c2e059a4182e059e80822091141c029d0ba2c080a5d488d16045c0a8c3d030900f41401060b01744812f1208cf8045ce80122c182c881140c2c2208a06014b909140c0e8b15228080ca51a720616d429467b020342c7a0600223450300c86a0818594823458101a0b22808322eecd60c0c97766e02
private def p_x31 : Point := (74,⟨[31,47,73,127,1531,3391],[],18022798892546659,55,3392⟩)
private def t_x31 : Tree := unpackWide 570 0xb0d22c001235e165a0a0b85968286810318b00834c98839d88c2cd614160b4045459786a06090b96818059681805206008300428810059a41858a859021604519e818baf01519ec180167a0a16150d20415058f20c02c6a0601654d4041a0a42464041a620a0d010c2042ce8153d831191024f414110b0f2042e140f40c0b03c830b8163d0500418020416110f40c00a3c83118b03d830b1703c850041817059f0082c5c114040d0a814040a20c2c682d8100428020404061024a1a425b0a002510e2a04968083412590206824d40c01522e6e02008510616034830b210a9a8182a0935830241ac18083430810b084b6040203d070344a64e41c19020d39070d0283d0301d0b3d81022053d010b0e8228a06462c521146010020e21c3222123c87170462cf4145dd8171cfa1417470a6e0602c1a7a02011467a060052e7a060068b45030b0089020b03501009485cf614bc1d0b3d011500b3c83002cf20c5c05a33e030bcb8b466a021601744872f03a168a06172f0523468300b0f20c01061900435020484580ba2c180462d140c5c02d1a301816069e4085971a88d140484a408a8f40c2a3a09224288c4888450705c23168a0a165c149141c1197053d0502e2cc4f414094c40a08280b82d140400a5c890a0009c4085808a345812302cb8f60405c598a2c19180b2e458102c1d5e8a060bc0a5d141417814ba3018058649a0e160469a326c0801a0504040324a0524040bd7c2974e810597a6bcecfa040583d010b814468b0a76162917450102ca42e8a020b8148d140c0582e89062abd180b450304a32e17a2c1817161e80824441140c0142e8a060005020c55daf08c5a2808bb129024245810044f40c01a04e20c2c5221228a0206864720a624a3432730a03402710e2a1d059e80864441679062f9a85a346830bc14348b0e02c2e7a0202c1120c2c170f8040b804f40c2c05cf80c00b3d03002cf4042c94751cba3408c9281069c81858044831716b4d54d1a300859a87579ec0828c81e8185807a06007a061900869c418596b5152345010084a620a008a4d80c068620a0d064c814040610a0905cd4045c48233d010041868081c4180167a02420d0da0414641a818b85168d804020620622023b36010c8b8b60c010a40c01a62060a740d8041746166a0a25058d414008d18418582e847a0206858d414068630a0a840b9e808640d32030041808c81a71020342c7b02059723358300b2d030012905150b0b20419059ac08ec2cb4d414beaa3162d833d16c57a31a82811973509112f090f4143a2cb869060885968180516818021440814b835030161a4184bb1197350308c2c6a0a00b34830581ac080b0d604a6ec8459b0180b859e82918110a7a062302215180402c6a060144080b8b35032f0585cf6142e0b0f2040b82cf404f45a5c59a82908542cd2140d0232610a468e2c5cd60c0b829a8280b0d4140288500428810b858b80c0b12408b8165c02020520601057025e16465cd40c2e059a818004c60c010600830112d010a848b40c091281802054d885a1173d850c814a34c4e40c17058f20c2c46bcbbb3d01129d950b3d830049a4280596808170935030161a818285c5a0225192e358306468b766b060340979ec1800919e8182825467a062e14d45e7d0211858a9e8392588b0b9e8281a2d1cc9f43814971e8482ad463b11414092e1a40812171e418122e35030462c6c062a0b2f35813d0163d052d8a05bb3d83049506a022501645070b9081689060ba116048ffb57a3018095eaa5d141402434f40c0013c81017bef4ca30180ec6af45050004e2045a11812e8a06162a0d4041ab458123f8ed1c1c2f0b463d83152f16473d8302e0b3d85002cf21400b3d0100168a028e0b119f018021401061020081c408be545eb467d060b82c7a0a02e2cd21402d19a818058dc040168cf40c0163f0100b2e690a0b858d40c0585cf40c0bc2cf40c0bc59b8082e0b1e80802551af3681068103881310222cf41472088b3e030b1508c89060462cb9e828a8165e7b020013101128052e8a0a0d020408500b174a8a0e8a0ec59745870a80b3d011082e2c8a0a049707c022e420b1e8182c5435030092e6a0600b35030d018c18020c010388110af0b80a2c18b802d14142e4176168c0602305a6818280b96a70085c4176169c0200b2e7a060059e4080ec597450300680a081801645030b5e170f60c23058fa042c5c0f20c5c591ad763d010c805a2819186ad161ec182c8caaf350321024b9a828240d41402c6b0602030850581a40804341c808120d4040166a0602030811501669064654059f00806469c8380222d121c162e042fe8d79160c110b0f4043579d91c5a3448ece99459f428160d2040b05cf40400138850230b3d0305c2c3c85000984085c2c350302c1ac1802042c5c233d810170b224288c4716bd14140b5e2e22c180587a060072060083000881021788dd8b45070b858a4f4143406606050348102c1d3d830014f60c000a08085c2c1e8181607a060069d41800271023b460b4d458308c583d0302e0b3e83002cf2140285cf20c0146a02002d14048e2c5c8c8a062f3a05bb450502c173c830058f20c00e40c0106008105c29188b0602c5c7a062e02c7a060b01ec180204004a242854161e41802cb9e8085ad23ee765518042e0839228d360c1d02a15340c110124d0317029188b065e2c3a2e458100e973d832500b3d05150583d83001184097991d82d160c004348106160bdf464681005cf40d15ace45cfc0407a940a08281057814583055908c8b0692f4d41745850016890a2d3502d140cbc5474584d8500b2e132042e02af2281816119744830b805a282800d460300168b025e00d460305811a281834072060081c41801040810b5af4d4174d03024c8884d0301a0a1340c008ca51240c840b171320c2d0c705d253404005a2418b9e9a8169b02020324103170a2897a2c084a64b8d60c4a1a046306118087a060a23251e81858461e81968b6a461f4080b1734830951859a8180d1931830011881800529cc0954b97849e818622c5cd40cec325cb60c46012d03034c8620602c68d214854858d1a81854e8047a0a23055a5dd9ec2816525519ec082ed508b5e7a06125d78647b0e02c5e39f40817011e8180b079060a422e1f008168c1a7a062e23059e8182c0c9ec1801c818020c000a040824888c7a06160a919e828048b9e428040720a0073060083004080b979f42805919ec08016790600b2345810b8283d05212e2c0f40c12170f41402c3d850040802140203881008081020161e818ba305e7d060101c418165c2345010b8b03d030b1703c830165c3d030010e40c0d039830020e20c004204080487906150167a06048b87a060011c41918a8b07a061709231ec1816171f018680730a0101c4280b0790600810160890600810041802040811762a42cc8f604058b20c2d797461a828f518b2e358302c8c6b0a0168cd60c00b3c830b6a0b4ba2c1822025140c00b2242918442d79160c16bc452e8c060035061400f80c010600090204000a0418002a6409082e16458102532630603234c40c02e2cf20c2da817468a060880b450300434c88206720515471d1a0405972c8305c2cb40c05a32d8300a60c0290301018418b85212f1ec091c7a616727a02
private def p_x32 : Point := (76,⟨[31,53,73,127,281],[],1100027614901,41,282⟩)
private def t_x32 : Tree := unpackWide 563 0x2cb8b22c5c1674b624040d2d0b01a29071d02c6a061111851e818142eec7a060285cd40c0102016590616044d40c020a204642e2e0315058b40c2ca81a8185c485a020048614343229870d0a0b204020d28810904906162216c182c164180094419782cb97c08282583191a10c280820850484a0246246a397808020c010a20c2c0b41c010a0081004080530a00810041802048c582d83008410605859023201210700868a424020d28870462cb20c1612808686204c41c160690a090590600831702cb21416232d030172d0500b2c8500128810059a808059641802cd4048cb82cb8045a2c2e6b062102cd60c016690201069441858ba316c085970348317168c2d0106850b40c0b8b2c850597972d8300b20c0d10c0801208106804a21c22052e0106850690a1702cd21401025a2e16350302c5c6b060145b0200859060b2e16418bad168c5a0219220a5a060d0a168185824850344102161d2503048892808a9d0226831712742d830b46222e050162d030582c8100128830162d0302c2c81175204746e020a642683004410e2a640896140210418125c98042ca990b40c2e022d030162c830ba3171cbc04011081858685a060d01144085816418b8b4a645a021664250105e026a0a04604d61494745c6b0a19110b35070932221a408340430850b05cbcf604010a121716c0858225a021694c8887b061702293685150586a06090b8d60c02c6902162e8ca4d80c24089a438160d4040102010310100b1a418ba1290b1f00859aa3a33601051286a0616118d40cb45b523ba6f02094094818086452062e145e5b02014941406908280596418140d20c05172d010041858168081725830041834648404c4a65cc9ac589434c4c43402cb20c2c0b40c0102008b96c2802cd4142e059ac0802cd4042c172d830b02d0300408321a5e7a12110167c060b9dc7167a023234041c838040710a0e82cd2040505cf40c00b3c832111e98b3d810b324417a2c282cbb5119ec18a8141e83825782e7b0209034852923059b0182e0d60c058b20c02c6a0203431030161a818090790200830bbb02cf80c1702cf41c110b1b8080b859e828020401020e85c2d14140283c81002081060081178d0a11a28188c0c7771746032d0b460aa2829c9511fa8946070481b00808c2d14145c024f604016b4ba28188c17127a02210bee8b4785170093d03251608cf40c1a062060d020c20c465c083d8105416e51a28288c242a7b028ebc1717ad180c1611b93d85171d049a80802cb9e42802cb9e81802e2d140c004204080165d140442165c6b0200830830b1922766c020d0027112110167a0e11a9978b458700a2e6c020e9785bb4607002cf20c0168cf60c01020145c7c0a0059e808020c02e6c0202e2d19f01805c29f01801a720600830040a988c167c02002308500b466b065e02cd4042c172d0100418482e5b020880b45070580f2140168cf61401025e0ec59e80858b88cde0416069061205cd60411010bf978b46810441669020a2216808ba90108d14142ea4048cf8044459d06a0646445a90d60419175e6c0a320d0b358700818408010c41404038810041802042c680f414010610a05970d40c2406c020583483094606c022e2cc81f0080597350500b2e6b062e0167a060059e408580b9e81802cd40c0102164a4635830c85c6b0a016348500b1a8185807a060b05cda045c058f60402c69062e320b1ec085894ecd60444082d07034c908380596428b8503501173a0b2e0102e4a0a2e0b24850584a06008117160b40c160b2040090418582e5a02008d2083175e028cb4040a641a8280d3231050745c6b0a2e1d1635010340461060442c7a060141e819c822167b0601030810021a4185a305c79062e46522c7a060b2e3a1e8180b111e81800472061c81579f408b82af0d6042205d8ba04334cecb9b8280214818014a318119010a40c3202ec6b0225aa1a54027a97586978080296c182f1a5c0a008100b20c740b9ac0817165a0e161d1642823165a12008101449061605a0602051060081011112818b8145a061605a0a021a144180596808020c004a2041d171a818441435050141a3c85058b83d050165e8cfa042c175e6a060168cda0c0166a061111974082e015a7b02008510616059061205902622c26810111a438360978b3689034c8a61434009880801144280516418b80135810b044c9ac080868511200830082881110146a0a08c2bb35030594dd9b818b82c8cd41416172d83004082cbc2e7c0600b358300098408140d350502c1a8180a0d80416069060285a060144080434520a004510a32008c414014b9a81802cd40c0166b06008100098418580d6042c222d010b044690616088d40c0146a06001310123021aa46b020c868c41c06858f41402038870b8093d0700228830b02d0300a404052e466a0e02c5cd20c52165c6a0a02c590205174634870145cb81401020081014b8b40c02c6a060203083000988080a2e8c7b020045102014ba336810440b3d850b01a408004c204177604a2c48058d20c2c06a0600c40c0206102014b919e838058b9e818d4174cb9ec28020c01669021111af167a0e0285cd40c00b3d030b00f2040517466c060059e82858079061605cd60401020285d2bb4703005973d032f0165cfa0402c690200a5d69f408113b0b46050b00f20401a04e204114605a3028b8161e8080b079060166a7a0600b3546010161a418170b36030b0ecb9a82a38b82cd60c5e024f80c17471664fe045cbc8cb40c2ebc8cba045ce805897a2c182c881e81858441e8180587906470b859f0185a30ecb9e838058a9e4388c0b5e790a16088d40c0146a0602a2cd2040b11973d850059a80802048e5e2c54f80c17016890a160447a060051e818016790202c5e5d160c010253178b76551c048c2ced79a8185c5e8cd40c0b232e690602d7a32e7a020b3b46350101a166a0a00b350500408c83404710602c2e7a0600b34830081841979108cde0c050b9a81846142e7e022e0087a0617230136010b08c6b020ca50d1c8280d3a167a0a0e88a5167b0a0882991ec09d84414c9160c128046a0c1848044850483a5cf60c0222cf4041203d0300408b94809d1140c163a113d031707414f40c2e1d053e810b6a52463d810765d19ac380510a014818e80d360101a18808009442864165a0632020d310506808a60c2c441a8188c14b8d4042c034f20c5c5a976193e010c8166a020bc597350302f165cf604322c2d810ba38b2e81016490616842e5a061902148180c94c19182e5b062e4616350102cb92418ba305968182cb85b060685206004520600231812305976a6b02
private def p_x33 : Point := (76,⟨[31,47,53,73,127,383],[],70468317067021,47,384⟩)
private def t_x33 : Tree := unpackWide 441 0x7b2404c42422042febc8cda1421069ac694918907b0a0b178b9142cb4142e6b020164a8d142c059791468a2602c74d80402e14f41c0102020d0c40c010d28811788c28fc04058b9b0180b859e408014d41c010200b34810014f40cbc0b466d0202e2cd20c02e2cf60402c89a81800a7a06008300418020404614ba2c38014d40c1705993d01002c8af4d070058ba2c2801069c418585c467b02008125473bbe2e9a3418048cb87b0202e05458300b85a24180b859f018058b9ec080b859e81868163503008288300128830b23172f010029a41805c29e8080b1791469c0211d789227b0211c4459e828010c2042c0b2041ac48ba2c2823d32e2d1a140165c4c830004e40c00b3c830059a408020405d7a33e05004180204029815300d168a062f05c59ec282e0b35010b170b2042c4425468b12014227b0a0190272020029e4080027112005350300b173d810190294e4040ec2cf40c2c0b4048c02cf20c2cb82c810034f2140163d0500418020400e60c01060081053222cf4140166902160590201417450300168a06047168d180411118b3d810888c2cf60c02c69060083004180204004a21402cb40c02cb40c170b1a40808885906168c445a062e05168182c1681808144180d15008090d20cbc16c43d07017462cf40c2c0ba33d030040928b1d97358111814bcf40c16069061702cd804010a20c2c2a1a808221700802144286815d97408585435013d292a1b018090d20c0e890f40c02844f21402c89a4280591350305a053e010231644f40434004e20c160b8f214462c173d830b0173d83002193901171611b53d8100294b62c02104286814920c02108280420850146130182c24810b762e4d02008820c2c684a02161a465a02169425830523222d0508990b2d8100a5cb41402cb20c170b2d8300841021d05964080590e008510600488d40c0b851a818004c20c2c06a02128a8b34831782633458f8040d108186808820c2d186a92e0100d2d03034188286434530216a465a8d8040ecc9a8180814828142501170a4a2d810165c6a0e16462e350717c542126b0a054167a16322c4a3501058323c811244990f81c2d1d2844f604e401113d810c4346b02170487a0a0081c408020c2042e12643d030043461060485cd20c01669060059e80816545a0202c5b06016590a02051020045106010820c0b124185c589c04008a40c034a21431152d031d06891ac38141a767a0600231070d008a2040102008500408580d40464285cb40c020b2040a171a828b8e82cd6042c44466f060013101125eb11a620202cb8d40c17230b3d0b128c9d8f614165c8d79a84817165b0e0085004080204034a40c01060b05902021010162d0300d2903016490601051020b2fbe5cd80c2c46bcb60c01060081230b172d01004326206004467a0231170b1e8381a3294c41c0166a020092e790a5e74188b458705c015e8b060582345030b089791a2c182c17467c02170ec0af45812f2e1408b061716741e8091b5024b9f4080aa335030011a61061605519e80802d19e838169735031d17048fa0c22d4583d830020e2140545af3d030160ea2c0858441ec0818991a720a820bcb8b45031a82316bd3414110164d050148cb2bd3604170a5e22808a40b85a6c182202d140400b3c8317023168b02e222df168d1804010c9882801193103094645cf40c5232173d8301a0b3c8317291905a2c08013d327202310b0d40c0026b0a03204c40cd40b993e83008184180a079060021c4184807a0600830004e21400b3d0100bc5a280812b10272060ad423358102c5c3d05032a66b0601a51060c834c4040bdf166d0231010c40c190b2d01235f17163e030b9d85814ff9f408771c44d61c0b2e1a478b8bc24d62c4a3234a41405c59a4185b52e8d647c060e8587a0a02970e9e8282916227a02016348300408050d20c058690612540d8045e8c5cbe040015f1d8d360300690608c2e7a020165a060f46950180510600d40416172d83010818042083170b322d0100140b2e5b0a02c5b0a020694848042085050b9300858b85a020ec596c1802045e059a828160d21c0506902088b16c083a2c1e8180a2f2e7a0600130830901b0088c11da335830282c83170552466c020165a063a059700805964280920c058b20c5ce82c6d021182cd40402c6a0e0d08cd6044a059a828034c60494042a03191a0218828440835010b3a340f40c2c74683d03044083d0304408bcfe0402dd9b808012b4162d030a82c6a0e19123b36010c810a40c029830d064a4042a0ba66e020597168185a33b1735870c810620e0682cd4140b859ac08580b9e8282c171ec182e0b1e408b8059e8182c2e1e818058d20401a4280c8b358302c2e6a029a04519ec081a15418940455061a008c4140a2e1a40859101e8185889187a06028b87a060161e418482e1e8082cb978d80c0d0a40c008a40c940118c082cb85b024617168a7c060b05d79e818165f2a7e02006eba62e8c6c0602cb8d40c5e3bb0b2f3e0508cb82cf414312e2c3d830522c8cf4140b42cf40c042168a0a0b17533af518042f0488b060011c4080e85d140c022168a06469a0885a6c082e2c1e8180b46368301d1b0180310105af462e3e0302e2c690602d18d60c018818030830034e404848e026c02
private def p_x34 : Point := (71,⟨[31,73,421,751,8191,48991],[],73789223532658850141,67,48992⟩)
private def t_x34 : Tree := unpackWide 368 0x31551694d81c0d0621a00970d60c8cb42c3d0119008d0e41c0483c87090465cf614b40b8b3e850080e20c02a6a0a2e024d4045c0ba0400238830029a82802cd21c2e5e126a0202051060b2e0d20400b3d0102e426d062e119700805c59ec18b80b1ec182c0b9e4092976a12467c06128c881f0384823227a0a0049e808c9782a7b0e0581e4285c2c3503170b0690a0b462e35030165c6d020165cd20c17059a8180b2e3503170b0b4045d18b8e0f404021a1842802164182e8c2cd60c2c0690a00b348102c2e6c0223022e1e808346404c20c0d23093d010a8b03d050b0173d010b00f60c042e0f4042ca80f41401022e120e9e8085c1152f467a020548c09e8383a125cd4045412463c83010233e0921161a973e81058173d0511c0a6b0a00b348708c166b0a1605a06002510202c1e8182e462cd20c0b171ac1802cd60c00461021a01144185c1635010460b3d010ec2e6d0600451060d008c20400a3d030312f1cfa0c01060103471020b02e790a00d20c010a0103081004080167b02125c0d40c010a2e02cd414160b20c1a0418818162e35810b80b3d8100b9b02802cd414040a204001390100418040c20494090f20c32092e6a060d02cd40c010620600430830b1506a021674171140c2e39d512e22c180a9181450703a125cf40454092322418b802d142c8405c5a2818542c3a45030248e388a2c1809231f4082c1197450714cbc7053d8701a04610a05c58d60405c58f4042f23153d87017093c87230b859a408232e127a06068c80504140043881290b9180a3408231709450101a02610a02e2cd20c17059d3e83004080b859e40801279060465c2514044716ec84fa0cbc462e6b06190681308308c2e2cf404178e0522c28172f467d0602c2e7a0205af109180c8c170f60c1a010e20c170591a28085c2c3a7a064717029ec28020c2140b0b9a4080b079023b5e2d1d09fc19185c36030680461060b82c7a021700b4585003c832302e3e850058f2142e842c3e03050a83d030020e20c2c110f40c212e143d033b46545af0fc042eb608b422381828541140c04822418088591414150508a0a171246114042e12462280834021040c5e540a2340802c79060b8bc5916040b8168b02125c07a060059e428b85e427b0e03408c20c01020b03485178b0b9a8182e043a7b0602c1e818580b9e81801679022f160b9e8082c079060588c55140405af213e0700b1a808be462a7f0a00b34850b8166b021717859ec080b849e41829970946812302e6b060d004c20c1702cf2045cbc35168c024a02444830c8125cf40c1a02cf40c01039030020e20c2c540f40400869843868013083008546c06322e093503092e06a06090350305c1a808058d2042c03c831716118f604068a80c010a0081010184080d32318500438008c214008698418680b350300818818020c20c2c541a808582a1e41868059e828040c9d02848079060029f01918059ec282cb8350302c1a41802cd40c2cb81a818020c204160224185815467b06008102c0f20c00138810080e40c01038830b1503d0100118418582a1e429285c2519ec2849701e838480b9e818c978167a0e0d004c20c0b171a418b82c5b0246045c3581008b8748b0a0161e41858089e8185c051e8097808b9d9f80854581e8180807202165407a060009c408642c2e7c060081c828010710a0a8587a02162a0e9ec080107106162a07a02165c425e7c021632111e808010c20c5c010f4042c119ac08023236073d06808e4240a828f4141d09173d81150491af3d0108804e9a8191828227a0a0b1d151ec083a122e7a023520811ec2874522c7a0a0122e7906460127a0e0072020059f018b88c3681171603d050581a8185c0d604160690600c40c1a4a3265022e0a0d4041d148b228382ca4548d140c8c0128a0e00410100168c062e0467b022e2c08d14141603d030b80f40c1605cf20c0b0690600430810080e40c0b064fa04054291a28482c119e8180350103a122e8b020442479022a0497a3450117460a0f4045e0804648a062e2c04483232e2d48d48b0203404c4140940988280c813085170842af3d830048f40c010216044d4042c148d3d830b0113d030048f20c0403901230360813d8101a29030b02d81010ff868127fb1013a8738808adf3e050191a62060a434d80c0c809881858079062e2c1d727e0216128c9ec1924c4f469cc2825009c828253102720616149a8d45830b5e08b93a8b0600a854503150092241868901180c840978234191951604501170d5040a2c0825009c818ba49aa08145812c868b1b008010c40c5cd4046c02
private def p_x35 : Point := (77,⟨[31,47,73,211],[1],17302913841,35,212⟩)
private def t_x35 : Tree := unpackWide 589 0x621a0486245c0a4a060c81210506859282804449804f404085fc8974183a165a0e0585a020232348414010d288117004b20c5c582c83232e2cb4b40405bb1a818c43408c41434012883088e849a818144518d60c002610600810b35175e3d031714858f40c163a2a3d830051a4180681308102c490a02483059d5e4a0608a32503014b92418052e5a02161a465a063d5204b96c180af4696838009503802140b1240858173501110466b0a1a140d204020a204440b60c34282d050162c810b2e231ac184823358100a64b80c940698c18440b35050059a408585c8cd41401669021217973583023166a061608cd40c01669060162e7c02015e8d36010d014b414004a21c2c462d050342c87004288b18814a2a03034099288100441062e5e245b02008d144380b168181a0251060081231b1c166b0a0b034870581a438068b34850041802cd20401a2cf40401840802cd20c11c59b4088c2cb9701802040b0b9a41817462cd20c3b165c6a060bc59737810581a41858baf2335010b322a2d810041858545a022e5a043501495eda5de9ac38002628c2d29b43802943189035086b0e01244d8040091466e061601e41868059e8185c059e42816079060009c81800545010b0173d010021842809223481009223c8300922bcfa0406990e41c22048f2145cd4470a8b0a1605e5d1804240bcba2c1802e2d1a142c0d4ba280801c40822093a7a06028227a060029e818aa300a7e020d00991c82805c59ec0858883a458311828448a0abe0522d16042e0151a2818a8582344830d005a2c285c02d14141702280800140830041802040202e8b060581120c01020418010c0c01021d0aa91f01834021c41822093a45030a405468a0a16017450500a45a28091af8762d1a0c0b2bcba30588c141e808002710e020308500468c9840802343271020049e41800a448100128902002d141c04038850046838830168cb8f60c05c58f40c02c3c8100468204180b462e45830170b22818058448100745a2c180052640801d169b020009c428040710605811204005a240800b4503005e2d34042405d1a2c080d3231050011a620a00130810b0113d031716074f804034c98c18008c20c2c0a9d3d0101a18818580d6041a0098c49e80b1129cc480d07a120e80953503022093c850b8143d8502c0f2048c2c223d0100a0f40c34010e2041d012e3d030b0e85e9a3c18bc0a22ed16141602e890e0005021400b3d011700b2302801a730a0059e408020c0101a8102062167c06008500681388100408c8290b46030b80a468a0a0581e8085805d140cbc0168a060b02345870041800d169a020072060101a7102007206008300345a240858b81ec082e051f00832023529c8386414227b060680a7a06420107a063254161e41908d12bc1ec18045c1f4182e2c1e81804072020e8095527e064605045140d1d1814228f0216c4742aa5140c2cc474554a2818320a114585034d40a8e0a02c4444852305822c09097014458305808a061601120c000a044801040872f2e8c05a2c085d180b45031d0b2e17a2818142317460500b85a2c0805c2d16042e8c02d340c742cb82f4d03028465e5d381402e462d380402e462d3604005a242802e2d140476bc118b4e010002810602223169a02001699022a0b08d1214344808c060101060c0b0224180114605000a8a0a00b814481001a052404000a08180230a9b02422405d140c005a2818020c16170f404069482a2c1908021140c64a8162241908d12bc1160c022ebc234182e2c1140c020d08202149097a67e0602a1679067611093b1d16140e85c5a281801e4088c22127c02034c8c4140d0118828050d2042c03c8317161d0f60401a818008c20c2c3a2a3d0101a1939050010e21c00868e21c0288a33e010680a3d0321010bcf40c94a8588cf20c84680b3d050080e6140b03c83058a65cfa040b03c830038810a8103d030240f20c5c120f6048c350415da2c19697010ed180cc508b1717a281908d00b45070080ca0c281604483058772e8e020581120c008102092e045072f092e1da34182c05d140c640168b0a0101e808040358a4c282e02d1404000a04185af0174501024b822c1809045011709022c0854081140c09022418b97890458103404c8e40c2c221d2281858223a450300511468c060220b450117623a022280801e8183a2f4e39fc0858641e8185bd52421ec183a2aa47b0606808710604424e9120c08849d768d0200b125318701a290500d2b030042802042c06a02161096c080d0c414940d32630a008700098408340130810b19044f80400461062e004e9f008582335810b0c86a062e2c5ad4da040d162e8100418818b805a8dc040d004e61c00839070d40569b418190d318300118428008c2042c088f40435015e3e030b148cb53e031284474f6140043885005113c8100288a241804415160c2402280800871060c81445140c010c8830a2a0b04503001689064a164982ed1a0c020204280204103001a05220c2c8eec88c93804010323524043416089062a040e91a0c02020818585c1140c2c022428b8b01e8182c5c35010b02e3d0305af472e3f8101064390317166a5a3d8101a2c6b020041c818b9a8087c02252e7a2cd40c252e7a2cf8045e0b2d050922cb60c004a41c02905001288300b1a408080c20c2c88e474f804034b40c01a620a0d054024a341931830041858883a7a0200d35010b2f312d8302e2d830162c8300b1a8080b9682805964281a165a06168c357c735830c8166a0a06a53d31870024a620e01a31851100b3c8100699c18020c2c11973e0101a426a0a220bc49f818440b1e8180a171f0285e3b167d022f1d8b1f008054da0c01269062e0127b0600b1e818004710a0083272060009c4280167902002d120400f20c01a39830008e20c00b22408068c9c81864069cc180027106163a0551404009918828013a36031903408e41422028f41402039010d010208091a9034291804c401323981004c862067a01326273020692bd31830023262060023273022e190b35012f19765cb80402c832f312e2d850342cb4242d08d0b4242e244a02162a0d224162e2d0512a316ecb6040d02288300b2d0300b2c810125c690e11858d40cbc17166b0601235030052d03004081a04308502c2e6c0600131810162e6906230597368100b1a41a385d78b36830b816690606404c60c01669062e4616c182c16418162e35010595474c6e060b8946358302c5c6a0216150d40c17121a818020c20401108180220830b049020a8116818121641858545b0205c5a0a02c5a0a02d196c1948465cd80c3a059a80805a335811705924185c165b024a0b8d4141a0b1a82804213505094153d051486908b3e87014173f010b1d0548b0e0141e4088c4452251814000a04182d1af9711c0400b2e8a0605e2d1914042c2208a0a014be5d1c04170511a28181605d120c54bc05a34180b05d1414005a241800b4503008c2d3a045c0b0fa040d0118c08d45a2a7b060049e418b9488668b4783058883d01094c4698818587284da0401064e40c12988d39030b411ca13d8117320b2d034d2e651459b40801725c0202c59062e46942cd60c008d188182502f4c60c005d9bc084a0252061a5e165a062205eaf1700978d470a5c024a0121071502928088814940494c80908180220810024102
private def p_x36 : Point := (78,⟨[37,47,53,61],[1],4334706177,33,62⟩)
private def t_x36 : Tree := unpackWide 347 0x12b1026484440011132145a06008520616bc8c5c06058590e171616c18082e8cd40c4a05973d03171782cf60c16d48d69ac180b968180094418583a5cd4040b0b40c6468bc6c060164388c682cd41c642844690a0d028d614010610a16460d35031782e6c0202834d404340418c1868103083068906a060103085170026a060b035030172d0500b2c81001288302e166d0216034d8041a051a8186808c8c40c02061061664a83501088b1d1a8380d023103010686106020b8d40c02c69064605b135011700a3d03151603c830102e3d051181694f61404064e40c1606a0603431030021841800872020009c8280310100388300620603433010058f20c8c05a53d810142d010b1703c85059d2e1ac185844348500a1a818323404c2040b851a8180b0d20c0586a0a00c40c010600810040918b525cd47a022f322e5b0a0b859643908b8b17428244459060145a06020510209088d2140146b0217028d60c0406102252e165a065e322c88d60c0d051ac08592970d40c068b2d0300228810342cb20c5c8c086a060b425c5a062e21165a060b151681804968180b2e5a0216bc465a02165c1936036b165d1c6e021a042091017493818ed116268900408425c940c009040814390602894040d1983004180c40802148285d31917428b88dd96c182c16418160d40404b0600830d11d12e0300829030044a6302016590a1a0c9481824164282464b968298df5e1a36870014040d308503458b22422162d090144a020285a06002510600810282d030041802040506a0a01034c20c0b0b404004698418582e5a020d012085044092c18b8145b0a010510200810b110b40c5c0a2d030582c83170b0b8043a3458b40c2c441a8282c4436030b23069b028020c0102160348300b2e6a02462e99176378123521a2c6c022f02472e7a020b8bcd40ca42c2d050281a438448c596c09791118b1e828522c2e790e0882d19ec28058d467b0616108b9e81809519e838004730e00810002810605c0b460100418080c20400239870040800140851700b3d8101006a0408020c01060b0350300408004c40c001390100a1ac081d0b5e7b0a023027a061602e7a0616084d40c118a9a818170935030008e204014c973e83004083a0b5e7a06047c8b467e02160b8d21417059a428a816350500408240d40c0102059d2e3503011166a0600a35030061020b858d20c422cb86a060a85a535030059a428004c404bd4c166d021d0b81350323115e2c6b021d17174180220830b088b6042e38c8ba0c160b21c05cb40c441281845789c045e2c4b0216ecb896045c249519ac08092a316818046488040090289214021a420a321a1483804465a0a00a5b0a22059640800944084a1735030059a42802cd20c2cd528a8f414321a04620601435030b0446a060013081178e8d093d830020e414040d0e2045c050f6048d35e968b3d01008410a0117258303429050882e85004288500408580d204020a20c5c141a8080114418b8e808d404620434a4041a624402004840c2412418583a06762e38f408582483010d104282468940c0288700828831181171a8082e168084a505a022e24645a021a0494841c35184b060b0920c640829070082905128d322907292302546a0a1102cd4043a2e12a4f4144614113d09014173c8105c053d050041811859e808a82c1e41858883505008188080a0d40c02061020b80a7a0a2316441f0080b0790646541635810b8053d032117014f80422161d3f830014f40c04680e20c2c441a8180a0d40c0206102008590a0585a06016590216462a3503235e2e246c060b035050101840802042cbd08b6040125188081914c280925010b108b60c0546a0611160d2042cc84a062e322503058d1241816345a0232c4048424168c4a020b092044a024206321a148080510216092045414490262340c9210300a49021a0220810484902092225011912c488b40412224902190234840c0102
private def p_x37 : Point := (70,⟨[61,73,383,751,16381,131071,218947],[],154742835831557469400203421,88,218948⟩)
private def t_x37 : Tree := unpackWide 488 0x14d4a089613d07192916765cf60c2c68e8a4f41401110f61400a3d050230a5cfa0c00f20404039030b00f20c02e2cf40c1a0c8e61401038850020e4040582e89020081c4180b044810010e40c5c5e1518f80401110f40c0043903170143d81135d80c7468a1a0448c59f038048790a0125c7a0602e8c051e0c02c3d0105e125c8a020029e828024b9e838162ebcd60c02cb9ac18058d204232f0b3d83190b849ac085e2e0b45030461654f2042c23173d01005463d8300b2f3e012f028b9d228881605d14243b168e5cf60c2fa6ec2cfc0c0093c8500b173c83002c8a0600591c0405c8c4a28084714042fe168e0a0b0baf467a060680271020121e4280247a060643405060401222809aa397059f008585c1e818346431030162e6a021700a6516243b0b2d2e8b0a0041c428058b9e808058baf45012317854f60c2e024f20c171184a28082f118b4505002cf61c040610e01634830059ac082cb834810580f20405c8cf814010a0059e40802e2d12040106005912041a064e60c01038830020810216118b9f4082f118b45073b2f0b173e05175e461ac282c5c3483005a33d010581a418168c5d79ec081a321cc28010710a0161e41802c5d120402c224080107106016112040b9c8b468b0a0174d19f418762ebcda0c010202c847a0216118b9ec091858765d140c8c585e44f40c7605973e070041a3881172306b0a0b034830160f404021a18418162e1e80806469cc28002710a00810016890200830002810217028d614230b1ac08020c02a6b0600934830024f4042e055e3d050024f40c02c3d0311058690a11058d40c0d020e204220b0f4040123d0508c2cbcf81405d18b3e83005973d8102e8c6c060163483005973e01016173d032917119ac28442c590a088596c18010c204110b1a808742c5cd20c1d0b173d011180b228a120161745057705e385a3c09a91c2cc9ec18440d40c010698418050b9e4081182514140b918f60c00438830058ba280805969160c04038850280f20c0d0208102050112041da8950a8c0e0162345850170b22418058b9e818020c01020321a730600830002810202ce45d16145c02cf2047405cf414020610a02834830020e2040503c810880b3c8304405a280801679025e2e460545830b8588cf4042e057622828be2ed6051a1402c228a0a5202cb9ec19191035830141a4182e141e80858171f418040c20c0b03d010014f2042384bb1a8b0a02e168d161c0028cf81c0013881005c5a3408481640801a05042c5c004f414160b8f40c0166b020b05c4503005973d010024f21c0093d010008e204046128a02006814185000282060004910a002d1404005a2808001429b061201e40806405040c019014901024868149012f02c64f6040588c8a282ac82e2d19ec19da9059936010b08c5cfe0c32009842802144180b0d60419004e404460517a68b0617c166518145c3b05a2c182c089f4180310300418020400b2e8a0e0174cb9fc18080c21416069060059e4082c07902046167a022e0587b021605ceb145033b016457a2818bc170a8d140c0b03c81044462d7a2c6875a62c8a546890392fac5a341800469c42802c7a02001104048c3b052e8e0e0059e8082c0e9f008058b9e8180167b065e08c59fc08002720602030830b2e0b60402a14f60c01020143a5d162c01062f02ce9f0282c0b9ec2800b448101018418020c00261020b835830161a4180587a020015140c00b3a8b0a0015140c002d320400b3f8100168a060232e151a0c031168c0e4601a7a0a0b01e42808d0310302c1a408280d40c01022300d46010034e614010a00810016890200830040af80cc74783000282061d806a740800b45050168b2e8c0a0009c41801645012302abcf60c2e024f20c170248b022e05e2d1404011168b062e00b4485002cf40c0173e030040918b0bc89e80811168cde04028b8f40c00b3d030100e20c068620602c348300408050ba94505002c8a0a00d1080c000a041800b26808580448100168a062e0462d160c00e40c0106008100a2e468b06005974583170163a8b060029e8180167a062e03601170e8b2f3d87002cf42c2c462e6a0a016350100b463d030041802041184973d0500b0f40405c5a9a3c080bc59ec28068730a008500408020401060009020403234e60c0013883000281021286409c81801193101231d85973f01058446a020b0887a060051e8180205543a2cbcba303801675142411a297168b02004a3450300b0f204005a28280b85bb460301900a0438b8059120c000a04180c809c81808859e818028d20c05c59a80800b450101182d340400464e404bc02c8a28185c5e0a7b023101675142400890a016bc69e8385c0b36011782d18f60c00234e20402e04f60c0163d030b01a8180b0d2040596bb3a8b0a0bc55185458700b089020161140c0163c813588c49e5380c2f05a3228280b0448308c2c2e8c020b8164507002cf2040162e8a0600810160ba2c0804245160c761088a38081aecbc4c9460503206a2c2806a50141051d81abc0a38180165d2a681801035020c2c0224282c2e2146810b2e230f80401abdd814e0100d00a0818034c40a4c08058c9e8081a025141c2c2317628b0a004505004280014081003405220400ba3c080167a060021c41802c45010010e20c02c84f40c0093c850048f60402e128a0200518b9f409d8cd3471645180c1a0264390302c1a4185c2c8cd40c55185979b0085a50887516140d0288b0a0048c5d1a040125191a82060bcec35181c0043887005973d010058f2040165c89020324a05041402e168a060a05c7b025308cbc0a74080c805040c046014d810340a2281802320d41030b0462e8b0600d10614010a008100024881004180204415ea6ec5a281918a458bbb45050b8742cf40446a6a45c72e8f020b230d3505215f2f4c09b818058d40464525c09a81804448cd61417051a8380b0d4042c06a06160358102c1a418580d60417051a81858153503171606e02
private def p_x38 : Point := (72,⟨[61,73,127,383,431,751,16381],[],295152136229393135921,69,16382⟩)
private def t_x38 : Tree := unpackWide 436 0x8ee45c59e878226264d41c230b2d830b02d07002410201459020045102008510a16059060b05a06058350105170b60423059a4382c16818011440918b035090582c8505844b20c00a6a020b0590605970d404160690a00130830014f404170c9b4085c742cd4140166a0602214d41c02c6a020460a7a02002310301028810059a818581134850585c6a0202e0a7a06016347a060a034830040859485cd40c11059a41802cd60c03429b018014d40c2c0b40464b8586a060b220d6042c2a1a828091681816168180596828059680800944080487a0a1186f95e7c1200d34810162c8300828810162c8500b2c810b02d0300408160b9e82805913505011166902001308300a8042c0b9d3e050128b3c81002cf60c00d3e01005233c8102e0b3d070160f4141a161a408bb123268b45833b012e97528d160d0310124832c40a0c581d8b464507002cf20c00a74f404016690201716448305c0b3d010940d39830d0086106170587a020069c80803472022e0027b021700b25141c0b0663a34080942d141404aec0a2c48002720a0081000283020069c80808c59e808b8059e818b8b03581170a62cf8040b188ba2828b8059e82a38bcec69ec28bc5c8c59ec28128099420300418580d60423162e6a065a2e0b35031085869ac1812164083402308305c163c8105a305cf60c0586a0600c60c0106008101285a2818066fa546030024f604460168a0a00a8545870b019768b0a7602e7b060059e4185e02d14041603d830034e60c0106000502040093d810005ea080858b84a45050024f214bc2e0b3c830581a818020417024fa045c160f40c02039030b80b3c81170a22d4a2c18583d1145070584294f80c17128b3d070161ac0a385c2cda042c2e1a8080c41514145cbc0b3d05002cf21416069022f0462d14042c2e5e6f062305cd814016690206804c20c0b82cf60404a168a064603639f00978b1ac89f808010c20c5c760b3d0700b3a6a06008300a40c010600810104644fa241603c870b01a808004c20c2c0690246161736010029a418581135811180b3d050040e40c5c161ac08b8059f8088c110a7a0616044e9ec18b8b03701311617293e8300b1d3d810b0123f972fbd46830b91850f404119505a28680ed2814513054daecfc14048ba040245cf40c8e0b492e8b0211d4c59ec38021c0090408020c0166a02001308103419418004c20c460b2f3d010179d3e030004e20c005a24080048fe645a348814a3167a02002aff765c5a3038004b9141c008a20400b3c830b2e069020059e4090825167c023a02c7a060505cd404010a00130810004e204001388d118166a0201051023b0bc49e8080bc49e80864009c418168ea65d180c00238812982f128a02016348700b2e810059a8180167a0200b2e7a0203102720ad62cbb027e065310518b458100c40a0c0805cd60c016690601d167b0206d0265041403102820600bc5a68185807a0203b81529b02228b129ec1858857bb3583015466b060123483004973d0108a4a2cf41c02e6b06020510201a520216169736830152d830092c830049a80831009c818c8013105170a0b6043a004f60417868b3d050460a6a0608d78b1e828024d40402cb9ac1802cd60c2e059a818020c0146a0202c8cd4140c4b9bc28581680802cd40c46128b3d810b460b60c3234298300428830161a408ba8c04efe04fa0c0b859a80806459e40874091fc1409dfde9f80800205c48890a0e94891e81918144529140c8c4a2cb88a0a160114042e32d4588c06058687a060011c818004b9f408522e1226818223a122682988052835040461234c4afa3c080487906166a9a555518042e088ca9e5340c2917092281853acb8491c041195553d870051a42819013081172992813d810091a4285c0a34850d3201288300429050022a03010288101029830b02c83092e0b60c1a0a404bd897230a6d022308929e4482f012e7a120168cd40c00861024605c59e8582c0b9e818462c358301a18c18008c20c00238810582e69062f2e2c350302c2c850162d03004080b0d4042e02cf40c17160f40c019418020c010217be8c167c061da3059e818230b36830041802042c0baf3d030059a81802cd20c034a614010a008100408020c002610202c8cb9ec380167a1200b348102e0b3d01076462cf4045305973e030161ac180318300418020401669020009c818020c010a00810040928162e7a0a0059e81802c79122e0587a0200810020e20405c2c8c02163407a060081c818232e167a02622c0d2144a23166a0a020308500610600c804040610601031830b81a8282c0d20c2e2c0f4042c06a060b01f00802173507002298100218c18020c04061020045cde0494c8b0b9ac18340b3583004280204010612035010d462c1a8192812e2335830c858b9a8181a0b350500218c28585c360100b1a418030810d01062060b034830b1706b02a68c5a3869f0282e2c8cd4040b03c8518c7165e5cf40cc435182cfa1417160f4140583d010b00f40c00e604322e2c3d850342c3e810b0d03d83003903004085a5765c467b02c2be8c547f02114b8b360105a166a02
private def p_x39 : Point := (72,⟨[61,383,431,751,8191,18541],[],295154235182301520601,69,18542⟩)
private def t_x39 : Tree := unpackWide 436 0x13d6234c41c5d8990b41c0b0b2047434126a0e0501e448069d167a0e0d004c9c8288276167a060165dd9f418020c01020b8028d16040166b025e00911f0185c02358101a3a2cf41c3b0d4694fc2401634f2042c0690e0b035050004e2042c069a818058d60416034f40c2c118d3d83002cf40c0013881171606a0200231050011a6406008301a0139010008d3a010011a390305e025cca34091c4a2cda04ec8e0a44f41400a69062246bc14dc0445189428f4140a5c1a8180b1641a3a32e2d79680814b834812f2e0b0f40c55182cd4f41403214f4040b0d1d3d050161a6b027600bd227b0601664790e058347c0600b1e408b85928d80c1606b0600c60c010600812317059a80859704a7a06058327906be84c2d469f818121d2e7a0a008308106401390302c1a3d0300630600830040844083505014b929ac282216348700698808051a590216113235030052d03004180520207434d40405069061603503010d0610646161136030009841800a7a02167434f4d60c11011ac180a2e34830b01a818480d204160b21416642c830b0c8a9ac1864043105016326906001310103404610616170d4045c2d2909a808c4c978b35051d0d0b3d3d0708808e8f61462148c88fa1432a42c3d8317002b4f61c238c893f0302f7634fc0c04061024602ca9e838b8b2307a060b0b8d40c004698418059736810640139070021a6102118027b0605c0b448300b173d0104600a2c08034c9cc38002720a128c809d01800b448300b0f40c010212864050804002620a17004d60c01038830160f2042e004f60400234e40c0011a83021605d09e8284a069cc282e059e808010c20c2e0b0f40403224f81400234e61c00b3d01010184080014103171d8bc0a3c0801a73060203083058b83d0100468388711c0a94f60cec5e166c062e8c16c080507a06165c29427b0605c0a7a0e02c227a020161145030340138830004e20c02c5cf40c00b3c830080d388100b1a8188c0a5cd8048c02443d03170143d03232e052d3e010145c6906161a0d40c041a1840a99101293146871d8bc88ca2c385da858bd1624034168a0e00d02710200b5e85140c017128b0600b8b4487178b82dda34f8302c0890600410204230b80a28180b232e7b021523059f809d8171d0a945050004e41c00b3d010002810a012814103008c5a30082807b021602e79060a035030041802042e11bd0a8b0a1601a450d005973c8501408906008100b8b3d050059a4080147b021601e4581207a020b420b9e8082d68465d141400b468c060009c40815059ec1801071060083004082c232e790600b35050040802cd20414b8466a02510bc0c745890e4be5c2a2c182c0790200b8b4487005c053414235eec5c5a34080162641808d010404046168a0a008100b813f8102a0b3d01114232e15341408e4a2d3624017168a02002d1404046345a300800b45810420b2e8c0629a317914701011970a8a0600b2e7a061602e7b020b01b1d18142d0028c0a00169902002d120c00838810085fe28d605da7c180170a9a0605c0b46810582f1a8b061c823029b06005c5a641800b450300168a0600810583b1b4d36040b0ba33d832f8e162e6d020442c7a0a0049e808050d1e818020c2c06b021a1d25ba2d181c015028b060049145032f0093d830004e40c000a04182807a0223050d1141c17052f3e830004e20c3406206008105c015a8b0a005954501170588d6a38182c8e15460517005a28085803514145c058f204161783538042c06b9328c062e00569160c160ba122418160aa3458323025168e0a00b85448908405a28087205c2a740802e15160c0013881052105cf4041605cf4142e2c0f40c0b2a089022f1605d160402110f40c17028f40c5c028f804c42ce8b88a0a0d0284501022162281800495041400f40c010600811700b2241829705e8516040b022458a802d140c00d02820a0088945011703a25da280a3859d28974601016443d011905a90ba2c18c9701445030b1a0428b062e028e214683001a8a0a01617448504602d340c05c5e2d3e0c010205c2c7a062e0b07a060b01e8080047106005912042c2e742280a2918b80516145a2e163d013d722e165e8a062542162e4505128d1208a0a00819418501784a2c080b04483001289060320d41052302e3d830b8163d010ee8d7c6a3c08320425418301a2c224188c021545030b804a281803405041c5c02cf4040162e890a0058ba681802e1518041405cf604017014d010c9502c8a060c9505d1478105e22328a0a1488c0516245411b5168c020e85c2d140400838810d0e8168a064a5c0a1d45030b328e3b228c062e025ed6851e1402c328b0a1185e051c140b88c5a281802040b8462d340c0102461707b060d00871060b82c44811716118f40c2e2c463d830582e3d8500438020401020081230163e030680ea0c010602c11204e42e8e028b0a0161e4098ad0588d140c2d2a10b88a06311a241140c01032830602c11448311802a281805865161434039850080e204010600810204006a10180014103000149811785230d3d030352804e4148416173c85232a02cfc0c1603c810a82c3d030080e40c01060072060083000281020581e418585ce87b02167435a9e9e818220264d40c1101326e020c8b8d4140680984280d0b3483001223d050170a3d0301a0a84fc0c0106165e38bd09ec08340130830b17191a80858325c7a0206808c20c2c325cf4f404aa64ed68b3d030bb324bd08f60c41624654f60c128b893c830b20b1462a8b02
private def p_x40 : Point := (73,⟨[61,73,127,383,431,751,8191],[],147585077092665843131,68,8192⟩)
private def t_x40 : Tree := unpackWide 590 0x154471c5913d8b533276b459ac48050d350302e1669026abc5c247a0e11163a94d61c002610a00b3501010686206168c223503170146a060b035030b01a408081441848d05a025e0a1135830b8e859a80814223a9514341704195e8a121205e5d141c08d045a30380b079060bc5c731468100885a2808c8068140830ba382cf80400b3d03176b148b3f030029a818bc8c2cda0c5c8c2d8123005a2c182c05d141402068e204020348102624106a346070b46110fc0c2c03d050038810100e40402110f624462c153e01058153d030b80f40c16bcb9d8f60c17462cbc8d02058348502c1a408b918b0d60417028f6142c5dd91cfe042e2c0f404325205a282802221ec28170535030b01a818080c20c16119ac0817051e8185807a062e2c07c022e023a3b47850591888f60c5c028f60c1603d830462eecfa0416462222c18b8051160c16022c1803441030008810600591a6808160790202290c9f01819009c818584446790a0b088d4045c58743d81003489121217cd825d16140462cf60cbc23165cf6140b859a8180b0d60c0d0630600830010e2042e5e168cf8045c059d2283a98b1d88af45870b9791853d811182ebc2a280800271020b0227a06008105808a2818020c00e60c0bc64fc04c504e2351a30285c143a7a0a1608c89ec2802c790602c360300d19018020c00238810b118b8f40c5c588c6c020b0227a062e2f230a7b060b23171e818058d614010610200c60c0106008100a0f22403a14f41446162f3d0305af05cf6140b2e0f21c02e168a064605979e8080b859e41805c29f809182cb8da040b2e0890a017462d120c009dfe98b8547812f0597233f810028f41404061026a5e5c14dc040b0690a0583481172316bc6b022f2f1c28e9f0282e029e818525c2c7b0602c1ec18034c60c010600810b8053d03004c868e20c5c168c6a022e05353a7a021a32011c4084a32027206466a5e1a7a024a5e08027b062a94590519f018021135070029a408004c204002610600534830ba3029a8182cb8350111cd028d3d850028f20c2c05cf40c5c059a81805cd614010600810059a4180167b0242160d5e7a0a46542c35010a8026a0a0a804da0c2c089a8285a303601000984182c0d20c020a21c0b0bc04160b20c01061020583481171206906465c4837011180a1a8a0a2f16d48e097470121172380a28198958e2c2345030689460f4140117293d0505c2c74f81c2c03c8502c1d3d05002cf2140b170f20c0086102022e19350101608a2418460517460105cbc6b0a05918d4140b171ac080b171e80816463503016463d810014f60c1a064e40400139030680e20c0b06a0a0583603005973c810160f6040b8b1d3d03175e762c74f804022e293d050160f21417161d3d8303401390302c0f20c5cbc586b022e0b0e9ec080b079062e0b0e9ec08bc288812ff9da68d0246a4bb5090217f3e8505910c9a818050d20c0d0a466c020b2225350500a1a6a0a001308309230b9a80894c404c40c24bc2e6a06008100a22690600a34832101579ac08bc2e24d21c028c9ac09d91858a9f0385822627a1600a327b021a020c204010698428020401020051e4285c2c1e8085c581e8185807a0200a1e41802069c818c8069ec18040720a00830830b01ac0858b81e8185807a060072020588929e838080c20400261060b814d60400a3c830b8163c810161a809d97970935011d91951ac283202510a1184964180b2294d41c002610602031031702bc1b8086810510200534830581a41802042c5ed4a9a808171234830bcb848f40c23162a3e030161a80800200546942e2c7a16008a8791600a347a0602e0579ec082e1235030164549a828044d204014e9a81806853783004081d121e829780a44d5140c000a0838016c5140400b3d01017d5168a061603501170e89413d832516089ac08048790a0b9d129a7b064a0b1d3581530b9d12b28c0a0052945050008ba2c3832011a71020081230ec08fa04f4128ea28186810327202628c16527c022e7604844501058d119a8391805c96c382c1a5a0a0165902160b8d41402c690a058348300098408111637010b02e690600b3503004082c1a34870049a438b828327a060011c42800273061601e4382c0d4140013881000984082c0d20c01020b01745010b02264f60411049ac18004c20c01469022e3a093601148b232a6a0a1d0b893603022126a025e3a17127d0a03a127a020281a7c06044027a022ed45e0509e8182c0a9e419185b52f2a7c021719168182e425c06058a96418581535030049a818004c2043b022e6c0a4a191ac649cc384402a589e8280a089e41834740a7a06121a07a020283a9514142e5200a2c3908581745070004e2042c044ea28181605d1404344808a020581e408c859485d140cc46858ea0a3818041129458302c08a280804605141c5408c5a243800471021601120c005a28382e3b16bd140c001388305c2c3d010bc171cba2c1802d19e8085e53171cba70180bc5a345010d005a2818c8103441030b91814f40c0b2e0f4140583d070b00f214010200810d00e6140203881004180204081003983004180204bc165c3f810020e20434016890616343a824681068043887044163c85008d03901008682081805111140c2c0891a2c18016448700b8b2240817911715180405e8c5914d810882cc4f20c2c740ba283800471021607435141400d20c38016790601a6409020c230b8b3e030c8163e011700b3d030588c5c8b060165c7a060059e80800b4483001a0524042c08d3528b060118b45890058aa240800b45050012890602c1e83802cd2040102002308300b466e0206802710602c5cd40400b3c8300168a022e01679061700b45010d008c88202163a176af51a040023883172911816a8c020642cd40c2c189ac18034c60c0106164a089f40801392e7b06064b459e818ba6b2ad167c02765cc82cd6145e2c686e0a0b8c87a0e1d0b811e82858e85c46050b8286a8c06058b8a5160446220b22c182c0448500b0ea281800b45030b00f404542c0ea300822161e41858745c7b0202c687a0a088587b0a0b8d459e808171a8b45030221d168b0a014227b060081002cf6045c740222c182c441140c2c1108a0600a1140c0171689022917461ec180b07906163a171140c088588a06014825d160c02c2e8902068c8c414058d1a428058d41401021603a7d0246058d1ec081746358302e8d49bc08bc58d8a1ec181a3294720a1a9732b47b0601654790a0745951e8180884914141603489062a0028d180c1202e8a061601747010050d22818b80b112045c2916848c0216828ddad1ec085cc85979e8281634234585209d81b22e8d0a1a9799167b0a03404720e0021a720201a0273061a00441010b044328a061604465140c00a1a8a0601901410321000a34081d174a7b0a01a02710a02216790216c41d17470101a0238830110b32890600a0d458300c80a0818a802d120c2ca808b02148c82d160c068c98a0c2800840850010d20418b92805469a062a2c6414a68191800a9a0e465c0169d06165c045010b00453e0c5c00b4e832500052414020204180b81699060160d26c180014081118016aa06162e5e11a6c08baf002a700858111d2680801040830b044a4c534040045cf60c0942cf40c0e85cf61403439830010e20c2c0888a020059e418b83a0b458102c688cf60c004b9ac180c8b3503170166c0217320b2f45033e97322f497a3c08c5df4a32e7c0a06a3b936030024a620601a32720616a4119ec084a17167a0606416bd140c820d3b128c06128047402
private def p_x41 : Point := (70,⟨[47,61,127,431,6121,8191,9343],[],18892414336174399981019,75,9344⟩)
private def t_x41 : Tree := unpackWide 588 0x5171e848320d310502e1a828ba302c7a0e0b2e0d404165c0f4146444166b0e0283583004080414808040c40c2c06906462cecbcd60c010205977637010b2e8c1a808059641859776233603016226a060c804c4042c1a1a4182c1a1e808598968c9e858bc645cd41ca4b87a2cf4245ce8014a8a0a05e39a814507023163d01017dcba9a2c4805879061502c8d140408cb8f61c008610201634850011840802c7a0200b1e41801645011702ddaf3d030160f20408c59da281802e7c0a00b350300b8b3c8100418020405bb29468a062e05a31e8082c079020101a720a06802720601a0271065e05a31ec18b8b035030040800271061201e418595118d40422128b3d090143244f62400862020041c428581735830b01a818034c40c016690216088da0401038851702919a8085844350101a026206120b8d8040506a0a0043081004184080a19227a060eaf1a0a7e0602c4679064617168e7b0a0b035010585c6a0600b3485004080167c020506489e8180abc68dc04525c7a2cfc04016690e0a4617350705cc459a828004c40403429ac1802142c888cb4042ce82d01470b988b3d870b8013d010b8023d050580f4142c88466a0216740d40c05119ac197817360102c1a40806459ec280204010a00b3483004280d01308100d0138810b01ac080b0d20c5416326c022f2e0b34835323167a5cf61446160d3d8305c013d0105e38b293f8300c8b3d850040802142c0b9ac08580d4045ced1aa8b3d81117632166a062e5e02467a0a1723014a7b0642165c1e818ba105929e8182ca8327b060241a7b020b460b9e419785a30b9e80804175e7c12025167a0a04a167a028ed662322d160c8ebc045c8a0a0b8b044871732178b3d850042e3d0314d185bb3e83017973e050059a4285c0b37010b80b3f01002cf20c023168a020b1abc8c7c0600b34850162e6b0202068c40c01a4184817358105c5eb6d768b060059e4380b0d20400861022e4647167e0263245c587c062502cb9e828020720a17a30b227a0a05c587a062e1d0b3505068046202010308102e2d1d7a3418b874167a0a23028b9e8080167902002308300b466a0600b3487170586a0200b34830058f20405c2cf4040217f32bc2cb9fc085e8c1679020b80b448b0ba3008f40c05a37a5cf81405869a8180681310300a40402cb8f40c00d39030b01b00919109459ec282e6bb0d1ec2802cd21402a31a81802cd40434051a409688c2c790a2d230b1e8185e2e167a0a00b35050042881011a0c98418161681816168082e2f167b0a00b350302c2d011782ce9b8085a10bc71f0082c0d35033917c7026c062d230b348319090b9a828004c2041a059a418080d30830581a4182c1735030059a81805cd40c1706e020aa492625d161d547699885a300a3888b3119529c0a17bb01172683807efe054feee462e3a744817c90b450108e76aa2d340c1da32e168d020b638093fef8b4d8505e2c328a060462c351a0c00264e4045c2316228182c465c7a06017167a0600b1e81801cc18020c01020307f0397f5aa602affd62d381c5eec58328a060ba32f8146050165cbcf404059712a2c1858171e81802c7b06007306008300408bbb230b11414168d7970f40c0ba3163d830165c3e03003985004280b07b0202c116040106008105af170f40c11af163d030165c3d050059a8180318300418008710200b1e81801cc18171d1fc094f5892e46042fe8b0611bb2e167a0a02cb8d40c010205d78b467a0602e2cda0405970ed341c8d2844168a0e05c1645030168ba2c281082d181408c168a0a0029f00803409c41802040460b4d0501182a3c0801a05020c001204080842d120c0210b4d01058d08cf40c00af465cf60c05c58f414010a0011c40800240810170f61401020011c41801644810b993b0abc8c0202cb8769a061a2f0a23458902e05a2828bc2c467b0a0081c4380b0d20400838810020810222460d80c021a188180a2e5a7b025f0b179d46050b9748c4a284858151e818024b9ec08165a467a060093483088126d020b917089470102c173d010ec170a8a0a0bc1685141402c174d071100a468a0200cc7169b020110b45811702c3c830028f4041781685340c5c0b08a060051140405c2cf40c2c170f40c05c59a818a41684de0c010200210214531716bc8b061d8bcbd3460502e0b5e8f060161ec082f05a3450302f2316ed36042c170ca2808041a1c818080d1c41859717a31ec085d50ba3118040bc8c5a24088c16983518040101a810611c35d8145053917808ba2828b48c922d141494e876168a0a19222f0146030016890e160447a060051e8085e02d140c022428a0211c05a680a399222f01460311810b8f60c8c5c163d0301462e0f80c170b0f40c0b03e0500428040710201010204010a00810040988a85bd3a7a0e0b6a5494d60432d4485cf4142912173d8301a013903005cf40c00b3c8304605a280802069e418c81a02720646bc22027b02351223227a060e83429e818c8340472062e028d404f5085c098a30185416254503251505b13e03024173d830004e20c04064e40400222418588d786c94581208b8168a061487a8c5a6838358994a012482816654971140c2c19525cf80c1a028f41c00a3d050080e20c0221689060051140c001204085807a020081c828021c004388500b0f20c000a040802c44810038830b2e14a33d810b2e03d010100e20c2cb80f6045c640a3e81210b4a5c1340c2d0894bc7aa8a063d2a322ddc9458302434bd1a28180046994103002c6a2418baf01665160405064453424191705932151c322cbd3230085894ba311604191705a241805c2d141c0162e8a0601623458317425e0fc1401020101c41816548c45012f0162e8a0602c194605174203f07059503d010042858191ec3802c7a0200810040802cc9161c00b22808020401020101c418165411404000a08287a005060c1c80b4f010f424814981170165e8b0600b1e828680730a00850040e20401020408020c010204080b8b1e818040c2142e0b1a8085c161e8084a141a458301a7404f604256264340a08190894b809140c2a19163c8123e13b7cc42d3a045e6816bfa36d55169d02068310700228870582c8100828810b82c6a060b0348105c946c060a035030d00238810501a418b850647b021785a3358311016690a1102cd40c2c5e173d050680438830040d39030004e20c00b3c83472f17462cfa045579182cf4140d0b763d8104a3625d79ac08b850f519e8182c079062a168c4a7b020c8a818e7b0a04a167a0a0011c818020c2c0c9a8082e320a7a060c802710a02c95d9f418024da04042e846b02034251bb450323820d093e01174a32034cf61c230d0b3d0902c173d850040802c7a0a0023081002cf2042f16173d0702c0f60c01022e0b471c46830582e8cfc04118b3d3f0108c045cf61c0b8168a120b01120c000a0418230b1140c0b82cf41402c8cf60c00b3c830048890202c1e81803103006602125c065140c0b2f06a30085c16114140b05cf404160224080b045030004e2040b80a53f03150583d030118d3d0105c0b3c830b422e0f40c150b1a818120d40c0126a0a0081002cf2042cecb8468a0a0b2f2e1140c5c2f16228180b82d1414016328b020161140c01025e2d1cb88d1804161a463d05650b0d23768e06160647a0a0b52191ec1858741f418010710a0041c4085822114045c580f6048c2c346b020b321a5e450323e22d2868fa044a322b1cf60c0680a5390300d095e8a020c828d60c7a4a32630200b1e818c80d1c8185c765e7f02
private def p_x42 : Point := (70,⟨[47,61,73,127,431,8191,12241],[],295201453409352061589,69,12242⟩)
private def t_x42 : Tree := unpackWide 525 0x17b4897a31ec485d882cd4240b322d850b808b40c2e2c1a8285c5834810581a409daf231a5b1202068c204462e04b8140b0b6048c5c2c6d0a01030810040805964382e2c5a06008111970b2d030b02e6a0211970b350305c586b0602c350105230d2d030b0b8690a5a2d1970dc0c2d0af2e1b428020415462c6d0602c358123165e5c6f0205908d41c08c59b018021434162d0300b2042c5e2e6a0e05835070162d010161a8080b11350500b2c810011841801679023217163581046166a0602c358500228810021840802cd4242e0b326b020161e438445d30c9ec180a0d350302502620600b34830a8166906152f462cda04528c0b3d031e9d2eec2cfa04528c0b628a0a05470351624232f5f168b0205e027a0a0a51859e41808072061601e4182c2e1e818a8b1187b025a11859e41868901e82801071020101c418b809187c021892809c82811859e418c80a2e7a060d0167a062e0207a060b05d19e81808c59ec3824079020081c4180907c02108167e025a11859e41929502d19e818016790a08d7859f40808071060b17461f4083b178145032d1181689066254165e4503005c5a28281785914581231d82c8a2c1805919f028016790e0081002cf404005a280801a7406008300408bc88bbe19458308c2a38d3d8302e7604f40ce40b5e5cf20c9508165cfa0c2a02cf60c010205c35050505c6a0a0505cd80c2cc85c3c810b02e64f40c55781664f40c0165cf60c2c0690200230830b02ebcf40475d8bc59ac080d09360500698c1808144080b87a0a00b34850b8506a025e8c88167b060b0b87a062a05879060059e42823059f808080710602c1e81834073060083002081020a01e418b855208d18042521166d06020d193103058348cf4046405286206172532360300434620602c347a02176214350502c8c6a0a1d85af3583411185cf6140a8c113d070745972f3d831702a31a8182c173503170166a0600c40c010202c348315118b1ac080b0d20c240690600810059a418ba0d323167c02160d2f350700b9a839a9785919ec1955e8c809c82882bc58b9e818050d4140206102008302c1ac18020c40c00238812147170b3d03048b86a0a02c358100b1a818020c0586b0603431830041802043b17166b0646765c587c0a0b05c7902172f168cda040166906160b979e8182dae397767e02cb7cec0919f02805c59e4383abd4c59f4281d162e7c020162e790200b46790e461116bc458705817224280b1c8d4581091182e8b06002102042e05233d8302c3a5cf4042e050f60c0b088f4040e970b3d83022163c813929460b3d0310888b5e3d83054146b0602435030901a8085a6c7232eed160c76528c5c5a2c181116114140145c8b06011164481005172281800240830900ba281800141030b0089024d2f462e7b06228246167a061635172f45050110b228282e9abc051614840b85a282802041202e8b0a0481ec180204005a281808040830580f20c1603d030100e2140013883002cf20c0243c8300408040408102d0518ba28187411167a0a088147a060b8507a02110147a0a0081c81859181ec0804072061601e8182e119f018160790602d485d1804015786a2c1802e2d1204e45216468a060901a450900b8b5e8906520288a345090880b3d030b00f214160b9ac08582e527a060b8e2e527d020501121406234ea0c001390300940a0c08580b9140c8c585cf48f021100b4505003c830008e2045c1408a060b01e418b8588c7c021100a7a062e0a119e8182c0d20c5c58466a061716233701024465cf40c840b8b3d010310139051500b3c830481ac0812809c418004c20c2ce8226a025a1180d34503715a2301a68e020ec0a3358305e8cb9a81888462cd40c5c2846ecf60c1605cf40c5402cf40c120b8f404190d18818191634830b86458f4044617163d076d170bbe6d0a00294c40d34c402bcfa045c320639ac282c2ebcd4141285a33d0500d1a82822023483170163c850160f41401022e0587e02422c5ef4b9e818545e8c59ec180b8b1e82802c7b022e0587b0203408c20c1d17023d030442d18f40c5c0a0f40c2e5e15da33f011a8c9e973d8300d0b3c83171a8c85a2c08b8585a020b06a3767a0616034d40c314a02630606434c40c4452646b02114b8b0217f3e032302c34f41c1608cf814d4bc05a2818a48e68169a0a2f0469c76a9a0a02dacbd5469b1200a251a9d1200050c040009949050b011974e030020c0808299747010001490500204080801a92060b01180c01060081000282060201020c1603c830580f40c2c03d030680e40c0683b0123044168a0a0101c8082c035140c5c0028c060b01745030041802040ea98b8b4f0700588a0a00b8ab5160c01684f80c0243e8117016e4f80405e168b060059140c2c03c85004082c05d16040231a0536140059340c2c0328a060035040c000a0418005a6409780b8126c1809704aed160c0b0224181605d140c2c02e8a063100b4503002a8c06008300409783b1c5b147030582e3c8302c173e01210ee5f0854d8904811974d8900168a0a002d1404005a281801745830041802040128d4d89002e2d340c006a0c08b808c5a681801a4183002c890601a042441802cb9180c14461723408000a441801a4103002c8906002c9a0201781468123005a2828021c010601010204006a08085807b020201021c010601010204160468b020101c8182c8c1f808025169a068e0191a9b060b0099060581140c005a2418005a6809d95016f5140c460168a0a0005061400e2040089060059e41800b450117000a2c282c079020100d41030058f20c00b228085405a5450301185a282802e051604bc0b80a2c188c059f408546b17551a70191802d12142e0bcca2c0a3970bc65160c5e2c173e810288ef8a9361c1d05973d0100894a2428234705458300b0ba30185807a025a00545031083b228d0202f1dd8926819c822bc749c064a5423167b06010b87b020059e428230b2e7a0a0348cd60402c6a02162305d140c02c2241802c4483002c8906002d140c0089060069cc18230b9f8085c02350305c02ecf80446058d2280a9918b8b0247f3f0111bd0a5c6b0612858d40c8c4a346b060028cd414094c973d050191a2cf4140d25023907017163c85022462cf804540b4a8cf40c1205cf20c00b3d0300409181716bd14140448c5a300909702d8af45830a8b0bd1a301800b45030040805079062e02919f008b94a399024603058e8348a06168e3a7635160c0142e890a00a465d160c022168a022e0148d18046a5e325cf80c01a2cf20c2ca48c348a06471d177605160c0885af468c06160e85d1614022168b022a00b450114d881466f02
private def p_x43 : Point := (73,⟨[47,73,127,431,1531,1951],[],144167475153047699,58,1952⟩)
private def t_x43 : Tree := unpackWide 288 0x109a858d4140a8b1a42816164180b2f350108c5458f4042cbce8b8f61c922e143d050c45968f414168b848cf81c14128ba28381a4a6409c4280167906054167a0a002d141c170b466d0201611204348cbc2cf614002610201068c4042c0b204542c8d4cfe040a3b1a3d8305c023d0300b193c8300b0d3e810ca50680a08196d3460d054601002cf4140942cf40c2e160f20c642c2e6a0a00b35051782e6b020013183008d0a20c0b2e1a808040d318300098818580d4142d1af0b80c0b0b2042d182d8302c2c8101285a28282c5c1140c5c2c8cf4f604190680a0818004720200b348523df2d166c060b118b9e818058790605c5a91ec08ec21167a0a232e049e808bc15167a060ba3093701175e322c3d0502c948cf41cd4bc1a168a12052a04503012173c810ead2e05a2c182e2431450114b946022e8c0a5f4ceb92e05a70382e2c8e629c0a005a32682808c5d160c0106008100168a0a0230b458100168a060011c4180024081008c35341c005a24180bcb8b4583058b8e69a281858bc2e7c1216059025e108b35812f05c59b418b8b035030581a40802cd40c016690221016268282a02d160c230168a0602c1121402c3c831782c448b0600090404460b05d34045e9ad02dda3408bad016268282d0817468301211a2c18462e11a042cbad0468b0605950450301208a0602423470105854132141197121340c0b8b2f1360cb402971361408c2e8a065e0b82d140c460585d34044202c95340c76238a8b4d052300593424230168b020b80a26c1801040810583a5e5d341c11816ed361401020165e5d18040052e8a02058227c021702f169c0600810ec471516ab024216bcaa9bb27008bc29514dea7018465c4d318a6c0822161120c088588a06014a845030048ba241802e05140c00b2a8a06168c07c060081c4180b044810b524605d341416745c1360c232216134140b890c53404170a841340c058a84c8315012194d03048118d4d832d00b814d8117292302d340c167569704d830221622818052a1160c05c488a020322e7b0a0059e4380167a0a0041c4182e12350101034204182e09467b060582e7c020059e818b8840b4681171c8168c0201a02720646450d0b46810b3b08cf60c1785cf60c00b3c83170bc168b02fa5d78c8b4746810ec5968f40c8c5e5d4cf80c16173b3d8359472984a3028d42f0b45050140f2042908c2d34142e00b4c8502c2abc8d320c5402dda54f05002e05360c3b1d2f168f02008c5a68285402d2a6818120450500d0860200410301008102465402d8a68185c481161400ba3c1800b45810020828080690204010600049102722e42bc2eaa700822b416268284d2abc2d141402c5c8a060110b45050040834005020c5c845e168b022a02d89140c00b2e8a0a0008d408317092318a282800d430723005a34180204000a102800b4481000b4c8100028206000295020b0b969ec1805909ec18012790a118127a0602c1745030b008b0600110204230128a020068b450303401388100a842e8b060091120c5404a322c08d4bc0b45030b35a2bf585d380c4622161340c532e248f5d54d810591911ac187a5c28d60c0b909a828035070b81669020125cd20432011a6106165e15467a020b824d40c0b824f604c28c8858f60c170a463d830161a818b88c58d4140d059a438160d2140c869880812345a02178d0b35832f0ba30b3d050b86458f40c0b0d233d0312802c4e40c155e168cf4142e118fa140b069020581e4180b045811784971ac085972107a0a058a8d21401061a0310102e246a0602c350102c543c8304624b8f40c0b858f40c02c5cf40c0173d05002cf60c1602e8b020059e8188c02d18042cbc688cf40c0b810f40c05970f40c2c2a463d830092e3d810585cbcf40c1285a33d030d4c85cf60c0342cf20c5c3532168b02
private def p_x44 : Point := (73,⟨[73,127,383,487,6007],[3],72079013765599443,57,6008⟩)
private def t_x44 : Tree := unpackWide 590 0x2c46c92993170b46ecb6143568166a0a0142153605064483d070680839070140f2048c44043e03232e0a08a0216220450317163a08c02167407b0a008700218408020c20c5c2c233d03090173d03002cf40c2c03c810b0883d010340e60c01038830b232208b02190d0c60c00461062e5e74047b020c890d40c5c121b408050914a9ec19040951c9fc0805968180694818068134830ba3161ac2858463507004082e0d60c0b06a0600810582d8102c2d81046166a0e1a0167a0e01094c4140d3219018021400861021a008710600b1a7a02068427a061d2f0a9f01801279060891825140c051712a2818b874169514041a02cf80c190128b0a0d0104105004342042802c5d120c058bd36a8f0600a2e7b0216230ba6a6818058b9aa7428017169c02005116045c7405784d810b3a022c1822461ec1802071060141120c170591a2819082c2e45030a80b6a8a06004514140b8168b06005d1814010a00810040800b4483000b4d010041802c7b0600810688a168b0201635015f11859b808a8585a0632047a320519023118c282c68348502c1a828004c20404034e2048c2c683d81352e645a3d8302c2a3c850e8b0a8f40c8c448e257a2c282cbcb8c9140c241711a2c3808c2d140c0162e8a020905c7b060059e808b80b5eed1c0c8c3097168c020068b44831508c588a0a1502d19ec185807a0a00810068b3c8123123d2eec8c061702c7b060059e828016790e0081002cf604005a2c0802e7e0e0059f008021401020081002cf20c05e168c022e522c431d18041a06306021a0c40c161a0f40554321a63227a940384c634343205e98c78013234c41c004a214004a21402cb4040d0128811702cb20405e988698c2918b2f1735830581a418058d40c06459b008004c20c190d02620202c34810b8123d030b05cc8f6148c3b163d8100b1a3d010b8246a0a0165c7a0a0053581004180b0d4042c191a828004c2040340984185c0b35030049a819d88c5cd804c4013294e4342cb80f20c5c46c22cfa043518b094f60cbc0973b233e810c80234e43554c204c8d390500098418020d30830041a620202c47a1a73060686409c8181a190273024a020d1c8382c171e8080b0790202c1e40b68698a50274123d49021a720e3d1a6402721692c4009cc58c4caa80508342403d0100168b0206801418d000281020085004080807102000a9b0600050204008390300408680431030081840802040d02f4c98a181802040d0232390300408000a480908165cd8040585cf6046264013907034083903004083234320100168902191a07202ab85299021cc280597370124d5320584e604058690218811a3101002346102008308306468098c180d0131811e99250139050940868e20c7a646808e60c311a02f4e60462346404e40c25021a620202c347b0202c34790202c1e40834629409cc38160d1e808160d1e40816079020083471020081c4080abfc05bfe04ffe046993b872503204e61416170f40402038810253204e41c00239010008e20400138810008e20525280264e60c7a640234e80c0083881128046993903004082c0d20c5d18b06a0217024d20c5cc8b06a060b1a0d40c5e2c6919b00808352b1310500835298c18009931030f404c98c0804352b132810d251902641207a5519f4080a8d80404321af4e61c1603c81058153c810582a3c8100408020c4140d0630a0b86459e848425c04da0c0184185816c08170b37010021a390302a2c3d07005cf60402e6b0616034810122f3d0300b9b40978b86459f0080214010608c5a51ec18020c029010b00f404a40292ecfc051c34e46c0600431030643439030b52460f6040d06b0600431033529010f8040d188e81400839050020e81434010820e0504a5d14040a022408591009a062e2ce84926c080d073060069d018020c040646a04092802106042c340f40cc4022520c180d0c9040c2ca4eeaa123c09243404c434190b1ac181a0d60c00862066225021d00aa8f6481318d02c1a40949d908b3605028b869060161e82802343271022e8cbc59d9ec0844091e4185b53a5e2a45010bc842cf62400269020041c41858085fdd975fc63a3c08048790a0277f5e2e64ecfa0c2c0b9a83816168082e0b35830009881809459e818580d40417059a818160d2042c462a22c09488c544581025290517178b80402883032188091817358118894098828031010c649281398106404a61c4a1a2d050501a43844642cd2040a2e1a818220b3481170a119ac081a04510a068b164191804358501a166902016348302c2e6a0216192e3501002188384a6468c41c0d161ac18010c21c02cb9ac080b1735010b02e6e02320d021c8281404489059d2f622e8a060448c2d140c0022080874bc585d180446142e5e8b06059d05d14045d18505e8b0216741a1ec181a011cc180a079062e05119ec08191a318301a046106160c971ec08c528d193107064b824f21c05918d3d030902e3c85002cf41400b3d0505c586b0205c1ec18008c20c00238810470b3f81231225173d810e868b08a0e2f22028ec51a2402c8c6a2818480b91214005a28282eec0b458302d7a308d0602e8c7b0600234710600b2e4501000281060168d79ec091890945d1604230a2e228388c2d49897450305c3a168a060b814460501608b0202c116040b0224182e3a0b45030164422c180144503004080b0448502c08b0a162f065160401020b08845050021a20418058b899020051140c01020418585c11604230a2e4a8a0a0bb50b5e65140c240c97228380b045010461a2c8a0a0162e45030504622c1801040c2e02c89027617011160c163b195e8b0a017467b0600b2e7a06002d14040465c8b06017164503005c5938045c5e19168b06762c8c1a46031785c028b060597865160c02e2281802c4483002c5d34040581a890a2a04605160c1205c8a062e1182d140c161708a0600b112048e16a48c6a30088c28b895140c2c5da8bcca3018a81181450304817468a06461205d160422023b4a8c0a028b845051194858ba2c08346401408502c08b0a161704581004082c441140c0142281802040830b0ba376230080a2e1945030b1488c6a2c18a81181458104404228180504483173b46145e8b0246d494b849e808320434c214192e12690a068b2536032f00919b018058d20c16171a40978345989f0280b069e42802c790a0b118b9e808b819167a0200d0272020d008710a0b82c79060b05c7902162e07a022e62bc0909ec08598af2136810c528d1939030b8262bc84f604641a29011731059ac084a0264c40464f45c2cf8045c588c6e0203404c42c9201298700a40c01061061674341f0097b110970183414818023430830e858d0f40c22010f60c05170f40c2c0b8f40c5405a33c811281ac28031050357bb1bc18165d18d404641a0e6042c06a064a32069cc187468127a06460a5c2545050582e2242817161140c02cc48a062e04a7514140012e8a0e0aa35e05a7018b8ec5a32f45030b008a02002d140c34026438830b00f2045c84013e010580d3c8302c06a28088c522cb9140c171d0b228180b4644458300b852281802c44830020c1802042cba0af76328b06420baf014505230b8168b0221472ebc051c045c059a808170b3501001326202320b859ec08009443808c85202016408692804c40401a4080d013081001184080d14848f43709502858164080590202051020081004084a05e94c3808144080d2103010410200251020081004c9081802040102
private def p_x45 : Point := (70,⟨[751,863,1531,1951,8191,18541],[],75559033830186616083151,77,18542⟩)
private def t_x45 : Tree := unpackWide 518 0x2502c5e8630e9a646af72b27d0e0082e790a760a8c11450711802a28481622d47e02058e85d140c2c022808a8585e8d14145c02c8a0601d175516042a160fa042e5216468b0646028b9140c2d781722819197816458302c525c8a0a006a541070014ca3018020c2c05e5d3604005328b0600169b02002994503000b4d030b170228180b04485004080b0b918040b1497aa8f0223052e1f0088c2e05450321170b17a2818c950b2f1140c1a2408b06058112140b8168a062e00a7b0a0161ec18058b9e808582e1e818058790200810a4097353e03075d8b293d031702874f6142e051b0082c089e818a8029e81804071060201c42918b2e07c02165c07a02291a0509a9ec282c348c7a0e016348525034c990185c01348300b0f20c118b2e6e0200431030905d19a808160d40c2c462e6a025e01178e7b0623170b1e8182e16467b06461a859e8285d18360302cb86a060021c418020710223be6b2459f40a38e81152945851782a308a2848161a4645070058f214c4321a94e61402c34f214230b5e34f8042305af1a8c02250d0132720602e02651404170b0f40c84160d3d0300b465cf2140b0690205c167a1200810040802040583d810160f40c2cecbe6913d012f0045e0a2c188c2e16d5140c1776163a8b0676234d0545050bbb17a33d89024223d0102c1a4285c2d18d40c0b0b8f2042e168c3d0102c173d050168c5cf40c084b85a28080b4617458102c0f20c05a317228088fb8bbed5e91814bc5c3ac4f60c05888f20c230b114a8a020bc72f3ac5160c0591914a8a0601646452a68088c2e05450704644168a0605c291af46030010e204bc2c74b88a0a4605869162400b2244801a650614000a042802e05180400b814d8100046a08180011a930201632951a0c000a042801a050404006814901002c8a020a05c951a042e058f61400b3d0302c0f2040b0b8fa045c5823228382c232e4507118170a8b0e0bbb0591804172f05a28085c05912040683284060020d40830058353404016652a2c2800140870002810a02e0b629b06002c9a0a00029102002c990202c1120c00420408000a4818011a091060165c268085803514043201a84060005020c0680149010581722828ec5a3095180c845808a2c28545823460302408b06002d140c0ba305a340859501140c09022818021a102048e2c17628d020a5c0450302c172281918059140c1601a8a0a00050214049704c830092e2f4f0300b05d34040b8028c0205af01a9e021717809180c0b05c8a060a01140c0082065e5c8c1645832f0588c6a28185c05914042e0288906058b8450317016468b060b08c5d1404845e38b17a2c1868917a353458500b85a28297d1c321516241182caa24280b089e808585518458102c0f40c0586b021d91805160c0b465c6a8c0602cb8458110978048b0a2e462c527d0a00810581a81802040583c8302e2c3d030020e20c02340e204016748a022f0b8b3b450502c0ba24480599524507004380204010200810044ca2c2800a351414000a042800b26418580229b022e0014681000148831700053804005224180051a9a0200d3a95160c00234ca081800244ca6c085c2c8da9f818b8161e418b8b01ec182c07c022f0b2317450305be8d1c5e4a38180b0e914142cbc11328c0a155e2c324503025181a8a0a0161121c0b80a8a06008100b08a2818024448317005a2c1800b450300d0120408b8462c458102e00a28180b0448317460b08b022d8e8c051a9e0602c0d26818b8bc58329c020341cc18008710602c11204457859d91a2c08058d2345850058f40c00238810008ba2c1805c2d120c1698177a8d0216466a1145850160890e00b11458308e2f245a3419780b627c020b0b84503235e2c2e6a8c02028c2f224583118b0b88b0a0011020cbc0b8ca28182c1497469c0600445a68185e3123169c022e160450505a39d97928d020b01140c0173289063b5e05cca6c09085dd815180c12230ba28180b918b450300b089060b05c7a0600b4a7a0601a3273060011a71060008d410108c2e0a8a065b1c8e9970546813b915e123a8d0616350451614bc76740a8d0a0bc585d160c0b8b2d230180588d160c00ba2c180014083000b4c81058b8228285c161e82816465c7a0602e2c7a060069cc28002710a0009c41801040830b05c2280800140811180d3f8102c0f20c02c64f40c2e004f2142e058f21400b3d010162e3d010b9182c8a0a0118b450101617228091af174cb8ed1804541d82a2c1824ecbc5d140462046990e2146a04ba1413e031741762ddd7a3029d8445a31141c02e297be8b0a11af859745870762ef976b4e89002d1a94d8300164536140b013204005a2408058ba9450301185a2c08058a97a783802f0a9a0200b114040168c5d341400b468d020201c4080b8b467a06160b919e8188c0b2e7c061605c79020465c09161402c8c8a0600b2e45811708c58f60c0165cf40c00b3c81170460a8a0e17178b467b020b05ddaf450302c46bcba2c1802e2d160c000a0408b8b11d1bb460108c0254f60c004a2418582e194503005889060d001408303423168f02170047c1223004b9ec182e02d120c0b8168a0600b85450700b0f20400b2e89021601745010008d39050118b3d8100046a0c08160da042c0b8f4140b82cf20c02502830a008100028106160174581006a33e05002cf40400b3c8302c0ba240858325ced161416068f40c5c00b53d830168b3d0300a853d050041801679020532a151c04bc011a8c8c0a23178117458502c2e3d030034e40c0053d03000a8c020a460b9160c2c2e08a0a460b14c745850b80f60c00b3c810b81d768a0605822bd1a0c168165d341400093214000a040800d029206000491061600ba6c09185a53169c020b0b87d02170047b020440b4487005173d010228dd85a3818020c2c1d973d810b0443d016b35025d0a0a341822bc5875141c2c1288a28482c07a0a0051e40848079020015141c1a00881062e1604505001081022e2c0450300598a28182e06512142f0028c0a0041c4080d005020c005a241802042f8e1d814e850160890203400a4418000a481800124408aa300b4503230b05c8a0a2e016448702c0f6042e230b928b06000504042cb846928b020059141400b224185817314581002c89061605c450101105a281978b81519140c2c5c232281979d8b0b9140c46bc0b22818165c112140163d05004080214020388100808102161746bcf51804162908a2c18a8015180c017168a060d00240830585c94f80c8c034fe142e004f804001388305c2f028d025a06415140c420685a281868488c45031732ec483e010228c48f80402a308a281805c15140c84ec2e0a8d02191a25310503408610a00434c2140b829a4182e053603170b06a02460b829e8182c0790a2e0b07a02020b87a060b01e81801c408b8640949ec081a64c4c60c010698418583519a9ec08646831030b195a6a6c02
private def p_x46 : Point := (68,⟨[61,73,127,751,863,8191,12241,131071],[],1237943172286005559343234971,91,131072⟩)
private def t_x46 : Tree := unpackWide 553 0x7458089127a015191450512b511853d03170283d070580f2142c0b8f4042c03d010b00f41401067605a51f00858079060009c428020400b3d030344a04e4042cb80f40c5c2c0f40c02039031281a390302c0f21401061022e462c4a7b022ac4015120c346578168b0a46bc04b87b0a1746161e8285c581e8380b859e44808c59ec080167b0202e167c020170b46010580f2040b03c8102cb83d0505c2c3d0502c233d0105c58bcf4042e160f40c0b170f40c2f170b3d030b858468a060581e8085a30b87a062e46161f0182cb9187b060b8b179f01801a7202011a8c47458308c09708a06160b8450323165e5c22c0978239d029a1217823b0a8d142402e2c8b1202f2e7c121605cd204040610a5e2c5c35810580f20400b3c850040800b45810004e20c000a040805c15140400b2e8b0a04716b516140122e8a0e0095e7b06002d140c2c0228180204017168a06002c9a0600830b0b8468d02004bb2e9a02015767c060009c4180014101001689025e02dd9d45830b82f0a8a02059d0b9ec18028d20c160b9b808c8a42e2d161c0402e8a0600d01408300680a081805c2d140c016c51a2c1894069cc18004c20c00138812302110f6140b034f6140053d03002cf21c2c171a80805879020460b4581017813e0300c813903010184182c079021746051e81858b81ec18580790a0083004082c07d0201110458505c14228280b04485002d2a2c080804103001a8206000504042c02281858044830034820600ba3470105c1422818b80a29460102d488cba28281d0b8b4505230442cf8040882c8b0600a1160c00e2040442cf20c2e64143d0302c686906460b1a3601394629888b4d0710977602a2c098a1174c2f2e9b0a7a344605a70485c1617a68385846472e9a0e03b1a2e9a6828b447165d180c00238850b8166a021605cc9f008002720205c167906000514140106008100028106160114041d8b97a2c282f0b23450501705a340811858ba781800b45010230ba3c0816171da6c08005a68280b8ec5a6828016790600b1e8180204016468a0a002d120c02e5e25360400b234d8100f4c814903002e8b022e95182c46050b02e228282f170b45830b802d3414002d340c002d34040b022c083b231745850462e168a0a0161746810170b234f03000b4c83000848810016890602305a6808020d1041c0023282060170b448500168a0200b85a6c0801020c72530ba3808004408300591a281808c5d1814bc0b85a2c182c5e5f469f02002d120c002d34044a5c2c3b4d071708c164d8700b535ee5340c29973b464d83005c59320c05e2e2caa020b01e8082c2e3b26828178b23450500640a0c28020401061601160402e0b4d030032052614010200830b004d810be5d1d1ad4e0777298b3b2e85381c466b8e04bd3624170b04d050161122808582e1d26c182c5c1d4683172f0b3b3d8102c5e174d8702e059340c2c0a51974e010025e2f4d3e1402c2240800840830b0172280918042e45050b80b230082c0d20c5c2c1ac08162f17450300208206000502040b0174c8301617974d0301a118b4d83002e2d3c048e230b2e4d0702c2f0baac38170bc05561400b85aa42805e2d1d556030090f204460ec5af4d0300442934157c0154d380c2e0845a2838160d40c2c06b0606804c4140166a060041c8180587a020059e8082e3a167d060083002cf6140043901004180204160548a060049e8180e859ec0800ad69a068e0174d140c545af6a1b4080585c9a06002d120c01060d00871060b01f0082317858d558700b04d01017005340c04012214000922040201a81068e2d79c85d1c042c08c1aab06002c990a0004920600810b2302e8a02460105d2a6c282c01a9c0600050a0c000a04082c079062e1607c021d85c2c9b067617118546051182c6a8f022f058b91e0c1617232282802c7a021602e4583058089021d8b8591404a62f162e8caa0e1185c2c9a0a02c232e9a0600206a4c1800b3299028e170b3b460111c462c5fcab01b58ec5c169d063b0b88c2a7028460b1aa74085e0b1727418161723268280164483004085805c9a061700b268088e462c5c9b020ec5979726828118b8b26c1805e145d541408c1716aa02076230b55030230598aa82802c5d140402e0b4d8102f2e462cab060170b26c080462caa64180ec8c59555010042e1361423af11974d8100584c83005a3af4d8300b918b4d87004320d488301623174c8308c170b4d8302e0b214d8300b08a060081000b2a828462c2e15404008641aa106016231754830460b85aa8180b82c550300584d030040800b45010342dad193a1405c164d850034e40402c5e4d050042802c7e021605c450100b2f2eed341cec0b17234d870088c174aac0e00a4b8156050002488100228c5aa8180014083170053d8105c1622818580450305808a060101c41800271060059ec085e2e05a6c18b81629469c060b01140c1700a8a021729a38b45811794c165d380c0b1785d3414059188c0203446169c0a05c1626c18580270080162680802e2d1a681800b175503003402a10e02e0b4a9b0600b11a040011220c02e164d010b0bc462eaa0200b2f2eed5604002d340c0191a490508405a28080465c9b067602e2c9a060b42017548702ca8ecf5340c2c2e08a0e16011204000a041802c4481170583d030580f40c01060161e408165409906530b2a767a9b063b0d1185a7c282e0029a0602c09a061601140c00220409891978586a68185a52301a9b06191a020920a0685826c1801041030041802045cbcc8588c02162eb4bea68d54054d8811711d380c192e161340c231a16d74d3a0c170246bf1d3a0c0ec2e2d34145a0b0ed360c090174d05000b4d0100409743b0b8b5581473254ec168a062f024611450508c08b88b0605d18b1140c02c228282c044830118ba2c2805c2d1414005a24080162e9c02002d120c002d34040102041800d41830016890608405a6c0846bcb815140c2c465c2281978b11971ec0884b8760a9a061516ec5e469a06762a2d791810bfa3c085c01512042e00a4c830b7a8d7df04536040a088f4140b0b8f20400a6a0602034c20c04063060b034830581a80844522cc51414051d414a8b061d83a05161cb40445a30380167a060059e408b8118545090580ba24285e1889460100545a2809d9708f58546850bd32a89468c022305459140c0c51958e8b0e005a344870004e40400b3d03002cf2045c02d7a30080471c5a683802e2d141c00b3c810016890a0059e408580b9e80800272020118b4583005c5a2838080c2040102005974503002cf4045c02ddaf4e05008c5a2c280167b0200b8b4701058173d0101295768f021704215160c2c2495468e022e0b51854601251202e8a0a0168b45832305e275a2c28034c414002610a009348300408002730200130830004e204161e973f01011a064e40c5c11893d03005a33d070118b3c85002cf404017168b060b80b4501010184282c0d2041603c81011973d83002cf20c005a280800a7902622302974503494a1702a30186416a25d180c5c8c0a3d05058b86a02165c109e81918582a7c060b0467a0600c40c02061060581e808143a8295140c0454993d032d02204f4141a0098408014790616c508227b02
private def p_x47 : Point := (69,⟨[61,73,127,751,6121,8191,13807],[],75559331464262809117709,77,13808⟩)
private def t_x47 : Tree := unpackWide 591 0x2ec173d0b034586a0e02cea535870d350b1b01801144185c16c182c1641816173501016466a0e002510202522e35850582c810b816690601494d4042c232e6b0601110d4048dc42c0a9fd79fc38004c20404522e3d850581a4085c3a167a0600a4a7a024a2c232e7b0a0108919ec0805c59e4080d1674d60c2c044f4140053c810b7617913d03035a858f80c004610617230d41c016690600810581a428165c348300b0f20c00b3c830118b3e0102c5c3c8105d1d35e6e022e0129627b060b07529e818581d4a79060013272060009cc2802046402cf20c64080e40c1603c8302e0abcfa042c64b869120a0b87a060d004c204016690e002308100408582e3503004082c5c35050161a82918165e7b0202cbcda045c0b0f60c02c3d0502c173d0100b0f204bc58c970f60534c578168b0e290d161141c05533a4a8a0a0292e0514240ec2cba2c48475ec45a1458105fc2468af4d0702cbfad2a34380167902000502240462c8b060b82c7b020081004085807b02023167a06017167a0229858d467c0600b35010232e5e2d34148c8e2e2d7a340a38ec2d1916040be88b3d812508a2cf60408e74f61c002610600b427a025e014d40c2e118b3d050102e6a0600230830241a80816768cb9fc08022790601d9145010004e40400238830b0226b02011327a065a0027a0a0103081254202cf20cc468903d03008c8398302cb83c830b8583d810016890e76051791268385d29185a9a6c38048fe02ce974e0302c08a0a0081c4082e1411204ec02225e8d3624ed4c045340c162e0890605a32e09a0223017169b0e2f8042ffdc69d4e830322502830602e05a681802c2e9a0600d00a44182c02e99024600b2e9b0e05c5af46460102f05a2428232e0b450500b173d0100b0ba281800140830172f168b026b1daf47169e0211c01229a0e0161121c230b17528b021182c5d4a6c0859785c8d16042394c0914d8303b2382aa8185823175e55870d762f0b234e830171d0b4c831785c742d360c460b1176bd360c0100d488500b82d380c0102220b2f8a469c020b1788cba6c08016465d540c08ca45c5aa8182c8e1746e5540411ca6048aac08b9dc0b469c0e0bd19d8145830232e5e2d340c016174d0500442d34042e00b4d0300404901076bc2e8b0214c0d3a9b0a0bc768c5a6c384616525fb95c0c00abe2954d83008dc894d03002ca936140102320022483802c2641800b268282c044810b802d36043408322080859701120c8c5970bcf6042cbc5c464f070b858e88a060b0448d1614000a04080145d160c005a24088c5c0b4501118b9482d3404340b08a060d230b767e02032014103011805360446010ba2c185805d140c2c8e0ba341801944830050f2045c0297a34d03171605e8d340cec5811974d0317c702e2d360c23016bd360c058328a0600b1e4181705914040b322e768e02312305afbe9b0a470054fe2dda34e0300b8b228281a009c408016450305c583c813b011117a34d873bbe2c299d4d850baf0ed1a3828160790a02cb87a0202cb8450102c0ba24180b462f2e9c022f76045160c2300a890608d780a9a02230105d160c2c02e8a06163b2f9747030b918168a060059ec08b80a2f469a062e2c0bd1a681a38b0232e9a063ba77c17169b0617c702dda6c1817460b46030040e214008388100208102174a015140c0b0224186890c8450300978d08b060ba3021140c2c2e089062e2d7918458100a112241802889140c19014ba28184834112045c3a29168a02163a1a977a9a0a0b111498a70188e0a3a4a9b0a01aa3029a16016bc69141c1654325e8b120242e7a0a0161e40817059e818580d2040482e8a0e460b859e808008650414005a2808580b9e80811178b45030101a38810121a8cf6145e17013e0502c0f2048c5c166a022f23012e7d0600830810120d2281811009140c010202316790602c3481110462c890a050b979e408291a6768e39e808a67776463a70780942514142f210b3d0505c2c6a0200830811d005a2438148c2e7a020505519e4180b8b35050b118b9a808b81635030585c6a02113b0b427a06052f232a7a06028b96808b81642458505c7395e5cf60c140b8f20c0a232e6d02822ef9d8a9180c0206106760a5ce8da042c118ba2828bd1c70b2a460305c5a30f4040163c830174a24f20c00b3c85004080b859fc0af835dd7813bfa34e070be985a18e8b0217a105950247f4e8302e24228081105914040b88c5936240742c8a020208919160400b2240800b2641802e645a68082e3b05a6848350b1d45030110b3d03002cf204043a08a2838bc0b467c0200b2e450302c5c3d850160f2040483c850b00f20400238810010e20c2c110f40414d1813bf8b4701082170b4d0502246945a2818028baf460100247f3b16749e0611d18497468102e3b05aa8581a858ea68180442d140c08c545a2408083a08a68380165d120c17210b3e811d80b2e4d0302c5d788b0a0081012172282858044810040800440830b0222280814d1813bf8b4f0308e16348b0602e167902082170b550708e0b1a4d8501705a2408887616b49a0a0505c8d1a040a119722c19181716bd180c5c5808a060b3a05d140c000a08080891a5169a06005175e9c020048fe3b1674ae0602e74169a067605d18b470101ad6bc8d380c00b224180bc09745852300b3e010004e20417addc085fca51a240b82cf22c640d026102160348100b0f4040585cf20c01422818001408101705a280800a790a473b029e8182e16bd191e2434004e21400838830b00f8048c580f6040b858f20c02c5cf40c010208c4459140c02c2e8a0a008111016468d0202c74b9f0180b859ec091c76a61516051c5fa674fc0c76044f40c3b29c7228d0200451214238228a0605e8eec5a6c283b0b465d1a04347616468d0208e08a68085c02d14048e0445a281859d8227b0211847029a0e72170169a0e090174503000282020202f229b1223017169b121783b229a0602c0b9540c0bc1732aa0601717815585002c5d340c01020058aa6408a60a45a6c48b82c5e8d14040081a8112002d140c00120418020402c3d010010810600b0ba6c080582e990217811769a0e05c462d181400b3d030024f40404039030041802041787645340c02c172a828005a64080118b550105e299176aa020045120c0ec114d010016bd360c0533aed381c005a240805e45140c005932040045340c00bc8aac08b858114040202e8c060b80b45030b804a30080402e9b060b805a6818bc0169c060178b8e9e022f0230a9a06477c0bc2a7009295058469b060900ba681801d129a0600b8b448101608902620b0bcba641864162e26818340597a68181a0597a7408bf71d0b6a7a9b060154ce92a6828208899458501d05a243928069cc18bc3b2e7e02be470085fc0a38283b02d160c2c03c8502c173d03000984081605d140c00b3c8105e05a2c1858b81e4280167a060011c80800b4503002cea2808c8b81445012d000a282804071024a8402d120cc4689022818048c1160c0b2e08906170b0450300e85a280811c88ca681a881700a682801644813100b174c83174a8405934040c970b3d070442c64f424028b8f40405230d3d012f0291d31a8b0201434810743458f40c2c2208a0a0b62222f478302c089062a0b4a2345810b04422818028b9140c19290b2e8a0600b8b458317058c48a060059e8388cb8027a020009e4081700512045c74044a8a0a0b1107a0a058887b0605c147a0602c447a022e163a5e7d020b01120c5c2c744a8b0235239a1746050a45da88d060e85845030221d164d0511814444d0100a5e444d0303294046a0818a84a0a8d16040b8168a062e521704929a060b1d1752458308c14448a060161120c2c02e8a061180b450318800a0848020710a02c1e4080b044810341939830020e20c02c2240876005140c178114d031702c22418582e2345810ec005340425460b3d050325d29b428058d21c0166b0201634d8042c034f40c2e004f40403459a818b8011ec182c07a061601e81802042c46493d83017523d8300b0f20c5c05a922c0862bc2cd40c5c76166b02
private def p_x48 : Point := (71,⟨[61,73,127,751,863,6121],[],576584086209040291,60,6122⟩)
private def t_x48 : Tree := unpackWide 396 0xb8b35094911cb8b3d8b3b4a02cf62c00117026a7a7b0e002327202058747a060d004720a02c2e7a061602e7a060059e81805c49e808020c20c040610a16462537010b2e06b02058a4c5141476088ca2c282d1ca65d16140bc5c4a28297c5e5639f4381a01308301a0139010bc1664f4140b804f20c0b02e8a020bc166518042f04973d0305e092e8b02046174d141402d0df768c125e05991e8382d782eed160c2c2e76468c020b034830581a4082c0d2040bc4c7468a1200d167a060582e44830b0b822808ec0b4a5d1814170048b024746058d27028165c464503002c890600050204058174d030b17972393a047604a32e8b061181a2c9a0a004102140585c8a0216740b914040582e4d0500b0ba2c1802c448317005a2808582e09b025f0bc4c7469d020192e7b02017628d180c00d16890600345a680b582f5459f418640d310100b1a408160b9e4380b0d4043402cf41494680864e20c5e5c2c328a020102e7b060081c4185807b02161707b02011194583011813e850040868059e818640d02710a1185c59e4182e238146070160f60c010202c887d0a0059ec085807a061601e4080b08d140c2c02281802042305c5a24088c682cd6240b1d1a6b02008e8d3609000984091811027b0200810901a690600a5cd60c0406c06058696418160d2140586a06001308117059d1a8082e0474d80c8d885844f6140117233e030058f40c2c03d03008c83901008b88cf80c02c3d030b00f40c162e0f4042c5c193d050161a828160d20401022e0b0c9e8182c1d1a7a06011027a020059e44888a53459f43800871062ac40a3a7c0200432710a00810905234f61412089a8098811027b0625014b9e419eb532029ec18a468167a06163a5c34830588919b818004c20c016690e00b358100418020400b3d010b075052a2c282c07a0212ec148d460504a3044f404f48c11028d06312e02a345033d6a64582e8b0a291a02d16142c74b83d0305888bcfa0c00e20c00b3c85002cf40c005a280800b45010445822428050450300531468d0201417450300168a061605e8d140c00139010d629408390305a53a5c3d0301a143d85002233f85046173e01010193903002cf20400864e60c00f20c1608cf40c00b3d050080e204004a2808020710a0581e41919881445140c2e4a053d83170043d850080e40c04064e4042c03d030004e20c02e2cf214463b166d022f02e2d14042c2e526a8b02170167a06162e6ab2f5160c46088b3d0302c0f4045c8d04168b022264059e82814681e818b80474458321160888a061684112945030558828ea301800140850012890201081450300545a2818580d2048c28d351ea2c185c04747b064216111e81858111e4182a051e8181207a060201c80800a1a059a81802641c8184a64687206166abd187b0202e2d19e838034850b0b8b20c8c585c6b025223059ec0919782cd40c2e460f40c0b170f40c5ca416228182c745c45830050890603a2cbd160c0163d8111c2e2d1a2c08358864c6143234586a0a00b10d310705c586a0e05c04d41401843802cd21402c3c8305c2c3e0300b0f20c01020462cd40c02c69062f2e16368300b1a41802045dd86579ac0859185c0202c34830b044b60c16232f010162c8100098408b88c587c0e02e027a0a00710e0011a7c06190014103170b179d22808baf06589ec08580d60400588e40c5c059b408058d20c620118818020c01020009c41800869cc180310102e0a690600535030041859703501010d064e414161a1d3d030b3b0d1d3d83017053c85017053e810014f40c0106165c07a022e2c64527b02008510623015e350103b166b0a1a05a3350723020b414160b20c2c06a060103081352e8c1b01889d160d40c2c440f4141a020e4045518503d0100b2e6b063a0167b0601030850d1d161a408580b9e41811161e42805171e81802c79020d05231ec1802171ec180247906046123514053468168cf8043b17466b0a02ce8d40cbc230a3d0123178b8042cbe8cb9ac385ced785358919176af4ba141468c4b414010d2983008d312a0147011d4a6c0a0b6217350501069298818080d31030101a620600b3483118166a06170350302c1a4180b07a0205e2cd80c034a60c0106008105c026b0e2382cd804058b20494162e6a0616343235030c8106206058b8d4041a0228833b0d0b3a6b060053485064b829b0085811350105c2d19b4380d4a530600830b11889ac08b81682828e8ecdc0401020059e828021401068e20cbde82a31122c085888a4c514043b05acb9bc18020c2c220f4041917166a0e004520a4608978080b8d40c14881a81858883a7a0642bc28227a0202e2cd80c740b0fa0c020388301411224182302974503090b82241a98b85e2d16144605cf60c00b3c8302e05a28088c2c5e7c020342c7a060021c818034c40c14069062e143a1e8082e0a5c02010c94818059641802cd404460b2d8318814b80c623464a804298b2e6b0601a5102
private def p_x49 : Point := (72,⟨[61,73,127,751,863,3061],[],288339141951621031,59,3062⟩)
private def t_x49 : Tree := unpackWide 344 0x2e0b466a0e02e2cd42402d79ac188c0b358502c2d0300b1a4082e07a06110b5e1f0098817167b120102e7b0e00834c61401020069e409a9280b46050280ca24380b82d140c06214f40c02c6a32303805c59e818b823167c020232e2d140c00b3c830004e20c010200d0271021482c8d33a9c1a02f2e2d1a0402f2e2d363c02c468a02023021ff165d380c016951a2c080165d16040a62d78d4d890b017768c02005c2a6c1814ca45a6c28b8119ec080bc2d160c00ea0401a02820602502720601785450100c80a0c18002710616035811902f028a16160327b060069c81800469c41808cb8b4503002cf40400b2e8a0e00c41416069020083002173d01030a9168b0e04b4c2c7458500097228380167a061601e8180204017168a060081002cf204002bc8d361c00b22828020c01022e02ced18040232e2d38140102008300342a2828020c2c06b020005020c2c170f404017168a0203d029504240462cf40409414f80c0162241802040250a8a0600caf169c060200d410101edf0ac536040762cf80c010600813c984091fc5974701002cf20c2c2a973e01008173d030b01a818580d40c018818004c20402034e40c5c041ac0800b448317160228182c07a060069c81800279061182e2d180c00138813b023177d360c2e02d1a2c180b87b02014465d141c00b3c85034188085807a0603431010050ba30180807302320167a064634059f0081102a346050014f60c00b3d01005232e8a061a0167a0602032720a00830020e2045c582f3e0102202a34d85000a8b0600050404014465d340c3400282062e0408d140c1603d030b00f40c00e40c0173e8100591468c0202819450300bc6a281a885e0247f1a8e021100b45070040810a0081a65040434020ca549032f005df4d85058f3dd4a34d87024c70a8a0e0161e408010bfc9470a8d060165c26858008d1c41817059e80817971645810008820a2e02c79020011c40805c5914045c2f16238080085fe4a3854e01008cba302802e2d1414017168b060230b26808017169b0200b8b4503002e2d36040dbace974d83030df222d340c0c2be445aac085c79ee2d7a70380045d180c00b3c8102ad3222d3424298b08b0200b8b4685000281061601e828004710e0029ec085c0b467b060059e828020c0188080167c021702d09ec180127a0a008100408462e2cd80c170b1a80800b2e9a061611845050004810a170588514045e17098e8b0200b1e8280b859ec080b8b358105553222d360c0322e2caa1600d0b27048020c2c022808002248280804081000281020059e40801644810d00099490100342caa02000902045c0c85a28081554c88b5601024c7228b060009c418001410108805a2c19d8280ca6818164617529c162f050a91c0c0be3bb0a8b0e0465c59e81802cd404238b2e22c18058b9e4080bcb8b2682802c5d120405e2d1a280811059141c0143d030020e2045c052f3d03003c8302c0f2040142281802040e9705a3029180a2e7b0a0b035010580f20c2c23173d832300b3d8100b0f40c0102761d0b114585118142e8b0a008d072020581120c5c16ec468b021702c7a020745c169b061785c2d1c042c44095340c0282241800b448317816468c020c8167b060069cc28021401060550141010b008a0200830b00ca2808340b3583314a040e60c191a0e40c1d2e0f60c0d020e20c2c3a5c22c0802cb9e828004c40c7402cfa0400b2e8a020d08cd60c1a057af9bc1868081c41859701e80802cd60c02e6a020165cd60c02c810004b823167b0a0b0ecb9ec28622f167b0a320d0c41474b804a4f40c222c0ea28288c2811458502ce82e8a062e02919140c5c0523230082ce817450501776151a2c1802c5d160c8c02cf60404228ebdaa2c182c2f2e7514140168c8b0a02eed1918045c03d812302e0a8b0a0b01141c00d20c08b807a060011c40801c818020c008204085c059160c8c2c0f6040a0228a0600e8b448323089d82a301858231745050d00b3d050c82c3d83005973e03050173d8300408045c1f418008720600850004e204000a040918170b45030b81622818162e1e8180b175e7e02168c0d6040165cf6142c06a061601e81804681c408e8410b46030080d388100610619032010597cba33e8302c466b02
private def p_x50 : Point := (75,⟨[47,61,73,127,383,431],[],1127621743158277,51,432⟩)
private def t_x50 : Tree := unpackWide 402 0x230a35070882d19a84815168cd41c02c8500b2d8102d166a020545a3358300b8b3d050e80b3e830d010c9841800a790605864d40c002610a03204c60406804e4040166a0202a2d19e80800211859a829e894c94c18051061185cd404ec2ebc29b8185c0b350502c1ac28010710616742e52450101a290300418580d2040b108f40c01a620600130830b0e854f404052e2d0102eed19a8394c2cb8d60c230b2e3d0b1ebb1632042fe7e0e16108d41c0b5e2e6a0602dd978085e12368302c5cb204024b40c01020e45c59e858bc7a5c49e4283b02bcd61c008a20c0592418342101017166a060165906014808230535830165cb20c02cb60c020a2140b0b6040b06a02aa2e19127b0605d30d1ec180b8b35050281a818034c40c8c059a8182c07a0a00810040859d0b96c08090d348105af459a828048d40c020a2048d4c1a2cf81c002630e008100408020c044b604160c9a41858b835810587a3c830b5e5c8e98fc040b42cf40cbe48b0a88b060b01e418580b9f018004c2042c2d3d2e8a0a0090d448500468388300b0f20c2e178b3d8305e165cf40c004620600230830058f40c01021d82768d46810210b3d0302c543e0300218408325c587a0a0c45c59ec39481a0b450b08a10c45a2c18090c9120c03204820a00b112141d0b0ba2428020c0106160358100a173c810a8163d03049183d81000881061605c7a021d00b45850580ea2819c829788c1468300b853d050170b3c810058f40c5c06a02058ec3a9a0a00b46629a062e0167a0272052f025ff23053a0c1208c8a38180888d1c0c05e7459340c00b2240844011ec18b82a1045010e8025cf614110168a0e0b0a8448309017228280164501000481021705421141404448f60c0143e81058e9508a02029504503022243d810040e20c2c220f4045d4c50088d3c0c164404d030b0881340c029504d0300905d32040645cf60c00b3c85002cf40c005a28180106902045c0168b02160467b0a0b0360105b9119b808192e2d4d160492162e6a0a11970b35870069a428009481802cd80c002610e0025106016350100418040c20403204e40402a04f4140126906008d0c20c010a40c0106162e16c08024790616035010162d850d00261061101279060501e81800871062a8c161e80805206008102e2cf4f60c820b72b4f80c1d054f6140283d0300098418aa302cd404008610600a1e418088b1ec08325c5964286434520e321a023183088083d051185170f4142e422c3d031504990f4140013881048343d031900439010b17210f40c8416543d01028b83d030b0a83d03150483c8118990d2a83002288506408a6048c5a046b0602434830040858c85b023d192e2cd6047aecb859ac283216590a250114c29491868d6143a2e026c064622b4587c0a0141e8080a07a020d010c21422161a40822161e8180a541e8180d021c41801679020c8694818588c5c02064b8b350108cb86a0a0422cda1400261020123483171182cf40c1617193d01016466a0600b2e7b06007a060009c41858741745010161a4185e8cb8d40c0b8b1a8180b8b767b025f2e462c7b0617a30d350502e2c6a0a0682cd21c0166906162a0d40c008a204008a20c5c0b1a4180a0d414040610200830b01b008b864167c021e8b8b767b0261231b4cda040054d17463603016a2e8c6c0e2e52462c7c12004822166a0a00b34890c85459a838021482805206020308125008630202a2cd40c0125cf40c00d3903004185a31107a020c85459ec0aa8b19170197992e025a0e0585a021702168281616818e808b96808165c5b0a00451020081118d161ac28160d2240586a02118b2e3585001184080b0d404462cb86a06058348300b1a408b918b0d4042e057a39bc18165c358300408625a2cd60c00929884834025206162e8c35831185971a8185c16350300b1a6b061a031030081841816079027ac41a94c9cc38012790a5e222d18458311828b8f60c171d163d0302c2eecfc042ca51854f40452014234f4141152123d0300a5c6a060165cd2042ca5d8846a341858742a4505022a4248a0a00a5c7a0a0168c7a0202e2c7a02014e845030088f20c2e118b3d0700118808160d20c8c059a818058d614008610a002308100b0f2041706c06004308300b0f204160b8f20c32004e40c17230b3d030058f60c00e80c0106008117161d5e3d010068138850004f20c1d2e0922828222d494d16140163c850058f4042411973d8100a3abcf60c0223c8302c2e8cf41408c2cfa0405c2cf4042c3a5d78f4042cd578846a28080699310500118428004c2140586a022e05919f008b801427b02165eec84dc04068c98818585a64d604ecb9e859b4080517350300a40c2c0b20c16119a80801a1622466b0600a5a06014818b85e5b0208858d214028b20c2c222f01171d0b1ac0804e8b970080d3231032102c69065e854c2c7b02
private def p_x51 : Point := (73,⟨[73,127,487,751,1723],[1],4504381175221791,53,1724⟩)
private def t_x51 : Tree := unpackWide 571 0x8d7a522e2e52165a0a0b172481235e0a2e6a0a170596c085c0b3483190b0b9ac18041481802144185816c08c8d1e950a8059682802045ca414b40c161280b699029253020165a0602224d4140c829ac08028d204640834a62c013241021a04cb0a5310505cc459a808340992101001288100408004c204021a4216010c41802310202346452161716164085c5834810086a5290502c49020b059020d021440802208100408020401020218300418082081068440a1a0214c382c465c020b035010102883004080204046991e98c485c0b35010b8166a02170167a024a04685402002510200251020168cd42ca4b9a82cf4140a221a8181a013083170126a0e0b03501000988381a0c404340a40405c59ac18c8165b025e2c0d35030582c83068290302c2c830165c6a028e443a16ed141d545a32e0f40cbcc82970f6241605cf4141d91973d0302c465cf614008610246170b1e80858171e818004c9c8188c161ec182e168cd4042e041ac280308102c1a418580d40c01840834161ec38021c118b9ac08004c2042c06a02460207b0a170167a0a0059e418b4462e2d14040b17a33e010b80b3d0302c5e8cf6040203903002cf20c2c0b8f4041a0418818160d20c5d18586b022f4602d141409a4a8a1202e147a120b859680802cb9e4080a0b9f008148b2e8d140c5c230b3c81003c8105c1698f61c010202e2c7a120e82579e8083a5e12ed140c02864f40c8c161a6b060b05b02008117178b1ac08034831702d830b88cbc0411c885a2848588c5cd404008610200430810b1186a060164188d6859700a3888b085142c2e0b0f42401a40846165c7b060b928b767a02058350123175e2d1cfa045e0a822a8a0e0b87449ec28016790a0161e8080588d14040b828f604177614748c0606402410305fa6bc5a3408b8350945832f03a0a8a0a0b0b87a02233b110b4583170b231ac0817049e4282e161e41805889e8180d009c81848232e7b022e2329127b022f11161140c5c0a8ca48b060b0227a062e00a79060b0b87a064602cd40c160690a0583503004081607a025e222d948516045e053b2e8a065a4602d140c94a85b891a3028040c414018418008c20c0163c810041841859703581068903d030040e60c0583c83058233d0100818428161640858b9487b02016590e0585a02058920c058b40c058b4045c8c166a0217520d60c0b0b20cbd18591926b060b034d40c00263028e8cd4597808ca59202f4c844d4082e6c0e5274681ec480a0d2140503c8700a8c44f4144a004e40c5d7a31d9b4088c0a37010151844f41446170b3d031701ac282c164281616818008c2040b06a020b0348302c0f404460a1b80859701e41908b2e07b022e3a1435010e9102a43d8304428e88a0a2f0546455516140b170ca2828b8085fc0a863a38280029504041605cf60402c1a8a06022a50814683004085cbc58f514140041a8112047465d1824a4118b3e0101797168a0a017164585005bb22c088e3b167f0200589a0a002d1404005a280805c59e8180168d140c005a380802e2d120c00b8b4d810024f20402c3c836b02d1b53e010004e20c5c11893d810290b1a8a16170147a061602a7b060069c818020c0a03c810b81422868161095450102c2e84f4042c0b90a284801279020011a72062e016790a008100588906002d120c047168d020049e418002710a00830040800b448123016b4aa28180465d142401020201c40802e2d180400b3c8308805a28082e05427c0602c3503006202162e231e819182c5c7a061702d79f01834009c4182e02d1404145c0f40c5c16213d032316054f60c0173d850501a4080167a022304405161401038830b0153d011700a22818b8b01e818b8b01e8182c07906462f059ec0804171ec09d8522ee8d4781015188aaa2c18585c8c95160c2c0224385e23124501059791973d8300b2e84f20c0b171a408b8b2f1091604010388704428690a0e8b0d2042c525c3d81088503c83230b829da28196970b0450301034c483120101a710a5e16089f00858089e8088c1a52458702c11228081646224507002e8e0a002d180401060081058173d810580f4145c231ac182c2e35030058f20c06804e2040b231b4085846224505058173e810014f21400b3e030b01a4182c07a022e0167c06462c0dc0402064820676020ec747810c804948206460694916042c7489488c0200434830b0883c8323165245a8f6043234290503408a214028b214008a2042c171a408b87408d6042c742e810c8d06206163aa436010c85c59ac2894085306004308508858690a00a64d414340232620601030830b170b204040698418b8a42cd41408859ac082c1681805106008300408b8054a7a0a1a0087206465c02ec7d022a2c0c9e818b83a167b0a00a1e8082c0d40c01841868c8328117524605a8f60401054f6146abc0c10f80c253234630600230850222c690600a2e7a060059e418160d20c460b1a6a06008308300098408583a5c7b0206424d40c5cd57849b0085a5462e35870345b52f0501a18838340464c40c2c441d3d8311af0a113d03059703c850010e20404110f4142e053a3d030b022bcf80c02e2cf40c00b224085c0a1e818bbb029d1f408340264c41405089ac0858883a7a0616110e9e81805089ec18010710211074d60c02061060282279060029e8184807902068520a0345b060085001288100098418008c2042c0b6056464b8b0fa146a02173e070a4c82cf61c004610e0b828d40400461021601e418b8b0747b020021c428008d1c428162e4a7b0202c5c95160c016328c060051745851180b3e810b0173d81170740a922c085874a47d0600850011a61062e23029e81908b0b87a061a2407f0a0b01e8082c0790a168d781ec085a301f80858113a7a0201a310500098428008c21400461021601e41801679022e0e809ec085874360100d0e40c2c3a0f6049a345d90fa0c0c8698828191a318300118428008c2042c088f6042c52466b020c970b3603034586c06004540601a520603454060083010346102192e0b35030345884f60c629408398300d0e40c2c528c3d8131023528a8140d02290301a2c6b0219021a31850161a4081af408c40c340218818034811285c59a4184a8c5c59ec08046b1614a740e0127f811a9524e814008d18c080d021c808023494c6040d160f2043295e8099008bc165a06325c25050502c830b02c832116152e01068b1241858685b0602c5906008112b10d290b3d1a04c8a43c058997a4306008101321ac6498c78011440802041606a0232021a94c4245cc8b06a020d160d404c46804c98828020c204010610201030810581a4082c0d20402061020b08968082c22350115163a2d0105849020d0264530201a52022e5e465a0206852020c869480978165a0a460b16c38e97296a3681068c8a60c0b12c085c1681816248105849060585a021b26ab102521206992105010808c86884040288100b2c8100d2881128090818020401020025102
private def p_x52 : Point := (76,⟨[47,61,73,127,383],[3],70639877181609,47,384⟩)
private def t_x52 : Tree := unpackWide 574 0x9962345212000804c8a21c323408a444005462e165a06165c0d4144a2c2e6b0a008d313105128c81188281a021c4380b0790e460a089ec182c441e80814089e8197829d889f809182811450501408902170054503150b02241868901140c02462f22c18165c4644831185a39723c0864340529c81858e8b8a5140c2c220ea28284614114605016442280816441140c2c8c0ba30085e8c2845140c232e02a281969da32e8e151a045d4918088a022e5e123581298095393d810545a6b0602434830090f4040b171a81805a3350300b9ac1802cd40c00b3d0105c166a061602e7a0a00b1e4281a059e82894041cc29491869a9161422160f2148c140ba28182c04483118b112f23808b8e85979ec08340410214221608906164605daa683802c5c9a061601745050034830a00591404005a2418000a480801a72060009c4182e8c0b45030b0ba32f3d810d0591ca53c0c2e08c15341c0d002810605c19169a0200589a0a053625c5a6c28231702450300b0f2040bc8c0a3aa838059711a680802e2c9a061605c450100b859320400d16890603b0d169b0246160b89a062e2c045050002810600340a48082c5e2345830016890601705a68082c5c771d4a7c0822165e749a060885979db29e020c868c40c0b86a0605c8cde04008b48a0612868c9c81858bc427a0202d2e7c060059e818e8762c46012488c2cf40c05dd8b3d0300610a190d0c404624a0d390102c2c83174216bc6b0200b11a310d24864098c4806b1310704a04620e1608cd40400262021a02d79e808080c204002610201ac4c41c0406102002308100098408080c20401020940bd3109170b06a0202dff6d4a05e9942806948180814408680130810f404a60401020b0348104a05e9883801325306008100408020493546812a010040984681325406004694c08049fe652812a81004097bb0b8d6047bb40a5290712d50234a42c04cc91a290d3b1abc58b40c8c2e16690a1746163503170b461ac182cc4b8d60c0125188280abb358117c59d9b4091975e2c35030b8b462c830123f8b8b465f020d5e163503230b978b3d050b82c3d0323170b653f813b462e163e010082c83235a04b86a021a4ac408c62c021a64630e11812e368101491a64640a01c2f468c80c190118c18031030040896a811a3203001188180204010d18c088c0972f35010d1902188480434c94828021a52060640948180094c084a04694818011a53020d010c41417161a4081a0648c8040b069020d3206a8c8041a0294a6041a4a046302011a94520600971640804164085e5c5a02178b8d40464342901250d9204620a0d014a310305c2c690200d20402c81094346202020510e765c5e14d60c46175e6a0e128c1735891197059a8382e2936030c83409840816168280d0230830b52232a3e0101a290300418080c20417160f60c6a16843d830643439830020e205263bb178b3d09008d190e42c17829b4081d849e818c994c449fc182c0d358301d026c0600c20c02901024443c8100951d0f40c04888890a2301445141438a3895e8a12160e8d40c06459a80802cd4040d42cf40c0166a0a0081002cf20402e3973d8300b5e6b06230b9741802144180b0d204bc2d182e8a0abea647462d1a1416a41a3d8900408010710205910d40c01020c804740600830040805c59e428465c2cd6042f4617168a025e8c2cb87c020051145033b2f1182a2818162f464507118163d03011813e070161a808020401060009c40805c59e41846059140c1197c5a3408bc171f01802c790608c1645010b0089062e2c84a4e516041a640e42c188297528a120029e42978e85c59ec38b8b035850041802042c0b9a81802cd4042e059a818160d4042e0a233d0302c0f40c5c16aaecfa04845c8e14f6043b0b8b3a8a0e532e8c0545830b02f2e8b0a04a1a4103238b2f7634fc0c0b069062e168c35811700b3c83018973d0503402610602c1e418588c2e7a0602e167a060161e81802071020251679060128b450121a65ef80a8b0e2e0ca385460b0170b2283806459120c019164d0100a993d83000984180027202016f579ec0808c59e81802c7a0a0c834c60401a62020059e448174cc8d1f018c85e14b9e8280518b87a020d5e23167a060b82c7a0a02c35050040802048c5cbc58fa041706d020059e81803473022e0167b020021745870058f60c0163c83002c8a020201c4282c425e7a02165c3d5e7b0202e0b45030b008a060072060cb14a1a7502170ec29f8082e059e828010720a07a2d29f81804869e829280d02740600830b170328a0200d0141830041829703501002cf2040b044f40c1605cf2042aec588cfc0c8c2e166b0a0b05cda0c01669060059ec08680130850059a4180167b020b08cd40c02903004180204c45d180a8a061976a458b9ec18170a34851197970a6c060b858d6142c0690e00830041a38810041802040188180328102c1a81803081175e46146b0217815191450321171782a2818685f462d181c8d780b3e07008a33d01008a33d030bc0a5cf40c17814ba30082c1d1ec28014b9e41800a5d1404018808043b2e458505c5e2c8a0a23016450302c3b257a2c280167a0600830020e2045c06a060b0348302c0f4045e0b85a28282c2fe5dc945870028d3d83000481061600d4581005993d05002cf404017128a0e0049ec180204004a2c1802044402cf6049406988185c01348305c013d0102c193d0105c23168a0600b8b458300588a020059d448508c2f168a061782e2d1614058ea53d8108c1622808b84716a5160546397028123fa9460102ca948f2040d021841817123a7a061186829e81808c59e808020710602c7505140c2f0b8b3a8b0e017167a0a00830162d0111c043fe3459f808171e854501250b80a8a0619058b9ec18b8083583058b86906058b8da0401038830b0a8e88a0200498af11973d83064b86b020588cd4140b06a0e00468710a0052e7a0a46bc581e80848171e418058b9e83834323183004184180b0790201d167a062f2f7dd891f838b8462c7a0e00132720600830040823162a7a0605c127a060162e7c020162a79060162e790201a04c22402c690600b350300418408020c01020bcb81360302e2c6a0602c84d4045c23026b02059797327c0a01a02720e00b348500408020c01020161e80802c79061602e7b0200b350300118408016790605f5a9167d0216d42e860916040c8d290500128810012883170126a0203431030041868011c41804069c40918b82cd60cd4b85a08f80c522c846b060083085170286b022e0507a025f2e8e2cd60c3b2f166a0a02489641858225a0600a5a0601051022f1197368300428830021880801a170b4669065e170b467a02011a94520a7a0132530a254902521212c902530e1a32f4094c483416590646bc08a8d40c2e049a41918baf0936810690859a8191808a979ec188c04547e025a34845c0232016234c8141a013263061be40a49933030081a6206021ffaa0708699808c81068c41404ffe64086d533030161a408160d20410972d010422e6a021a64025112195a2e5a02195a173581251a642901250234f4c98c186408d25318125190d29010641a620231069481805902021a94087fca80c01322903313d1be4a60c320b204021a94a204025e446b02
private def p_x53 : Point := (76,⟨[47,61,73,127,431],[1],8832546291057,44,432⟩)
private def t_x53 : Tree := unpackWide 549 0x20d1485868131148585d4859682858745cdc1c622d166a160c988b3509292e02323d090b02e6a06121d1735810280f2140505cf40c08859a408b8288cd6040b069a4280a07912014447b060081014443d83004085c15a87b0600a34810b2e06a060583483232a2c1b00858e834d60c08809ac18050d20c5cbc14be042d4970648c0616ece81a45850140890e0141745051d85a90ba2c182e0535030161a418b8b08cd40c0166a0a00830850161a4080b079020d03283004180b079020221679020281745030220b3c81170288cf6042f220122c1805044830b0b83d032116172f3e0100232690e05859060b05a0205834d41400861021608919ec0858b8327a06462c5c4a7d024a64345306008510a05859062e162335010b232e1a8085a3128d60c17192d0300434a20c2c2e326b0201254d61c01061603481290322cf61c22bc013e01008184185a322ef2a39f408004c20c2d79d034f6040126e020d04a136090342987051a119ac180a164180821031711938182c24830012881010288100428020c0046988280a0d60c029030b05cb404008a4042c06a02128127a121d1a179f0486808308502ce85cf40c0882cf40c23024f60c762e0b3d83178588cf80c0b0b414010200130810b46bc886b020081c438050d2045e14173d012f3b0a0ba28082204350300a0f214162e8c3d030165c3d830462c3d031900139010597460f6040d021881858441e81858221e818170a1e8180b079061201e818020c8e39784953e810c86a5313a0500418428b8b290c9ec18480790e0251a72020901e818020c0b859a808a89035010b46224a6a020081c4280a0790201464448303a04a2818a8161e8080d1931050742a6b0a0681144081a01308308c89e893d0302da8c973e8500098428021c002610200230830058f40401a04e20446162e6a060b8b17408480b9e43802cb9e418580d2141606a0600810580f4041206a022a2423358100128831776bce809b008bb50167b0600d40c0106161107a0225024d41c0d0630a1a0114818040c21402c6a0617858da040586a020085004085807a02068520a0d0530a00850b8b124091970b5e5a0200830b1706a02230d2601230126c02008318301a29030b46252f810042903314a0218c09192aa97368300868a40c0b0d1ac08940a360525010630a230d07a0a4a646808c414160b9a818a80b35030482e6a0600131010b5e74b83d030b23222f3d0502c173d050118d3d830b1785cf4140b8b253e0300d0138850004e204000a04082cbd18b9f408a8059e818240b9e8180167a0217970a467a06118b0b9e819085c167b060902e7a06046bc69e828b8059e82918059f02804071020085004184080204081058463d83002cf20c005a2c0802cb9fc0874b97bd1f81816079068e222c8d891c0c23058d23028178b1140c08c698a28182d1817450500168a0e008100168a0200bc5a6808585c1e8180b0c9ec1801a73060009c418001408100a0f20c0434190185af170d804321a29030b02d01000988180127b020145cd4140b459a828c86852060a0348505d78b1a8282c2e350303494630242176a2cd2142abcc8b1b018125c5a060025102090b8d40c118b1a818170235010b05c6a06422e16350300b1a828bc1637030069883802cd4042c0b9a408004c20c0053d010c804620617160d6045c059a8282c168194918bbb36830282e6a06763a165cd6042e760b3d8100a20c5e4c7322e81051d172e0500a2d052f054b8045c212d810442cb80c02cb214161241816168097971196c1816248305c58b404323404a44402a32d030172d810004462e5b060b85964191bb970b36812d35172d0300b2c83172d6a166d020d0324c9483928bb50b35030b3229173d851881088f61425028f4148e760a3e832f0153d830d190390511321625768b060501a450322978b81468a062a5a2c8c4505254712173d0b0091951a8480b0d20c2e2c0f40c02c3c8108c5c6a0211970d40c05869061197161e808058d40c940864620a462e2c348300b1b0085c58348302c5c690600810bd082cf4240b893b3e0308c5c6b02462e248e7d0611970d60c058690602c1e418008710205c487a0a0162e790a11858b9e818a45c0b45830742d78ba2c08230b17450100b1ac1802cd20c2e02cf204b4460b3f010697a10b3d87230b890f61416231a80928119189c83918059f4280167b0a00810008e20400b3d850040800469c40a39714d19fc18bc582e7e06058114040b88cfa0c0585cf60c010202e247a0a1208d79e809182e2699f8090808b87c0600b35030241a4282c0d2140b06a061116119ec08162e1e80802cd2140166a060501e4080167a028e65dad059f82817121e83848465e7a060bcb919ec18058b9e418d4462c5d1604170b1ac19782dda335811723160f40c162e0f40c02c3c8308c173d0302e0b3c8301705a28096a3025ca67d0a212e1635830b17179b4180b0d404170b1a8182a2c35050581a4385c16348102c1a81844581e808162e1e808058d21c0086106016348100b1a818040710200b1e80834bd0859e818022e1e81802cd20c5c84166f021576845c71f408043430830b76548c3d81091283d0323137c943f010028f40c54028f804aa34742cf60c0111233e030029a818480d40c34062065a5de9d8de0404c4cbd1a620e01191a94c414170b1a808c80234c40c3262046988085c2c8cd205240e132c46994081a05894809891c1173601190d03552990282e0b34810c813ff8d02f4ca041a012881178b8b40c17162d8525320d1882918d058d42c02c69020b118d404160b20c2c0b40c0d0128810b2e03d0702c0f41c01061060103481034013885002cf21402061021706409ec18760c9e818b88d78d6040b05cf60c01020009c41978059ec082cb8358305c166a0a0043081004184180214418020c2c0b4045c2c0f40c1611973f030008e2042e041a8180214418b82c5a020465cd62d05788c58f40c05911d3f05016746a1205118dc0c05231a8180b24810b0b8b2140b0b40c23165cb8045c2c49060b0920c0106170b25010b828b60c010a20c058b40c160b20446170a3d05004288105c2918fa040ba91a8380b164080b16418165c5a0616171641802045c3a2d810059a40802cd40c00b3c8502e168cf40c05a9973d830059ac1802cd6040b232e3e0100b2c8500841021605cd40c165d786f02014c08051060092948191c2cbcd604542d78b404c4092d529812116112d012532aa04a41c2e5e14b40c0b462d031502cb2142a0b2d830b3b5e466b0a010d0c40c2c17393d831182cb4f40c16054f214118b253d8102c5c6a0276948c5cd6048cac7059b0096a316225a029234f409481a4bd026252020b11164082c445902
private def p_x54 : Point := (79,⟨[37,47,61],[3,1],2208246543,32,62⟩)
private def t_x54 : Tree := unpackWide 543 0xc40a518890699198b010d1046805250305c4a0605172485014b924185d18596c194859716c183414828021442868025102014e973503011166906160348500098418010c20c0586a0a00810042802040102120348301a026102008510616113a358111855a5cb40404bc8e52e852305a92d031716bced31ac28c45c28d4140d06a0e02194a520e2f461a5c0a004510a0b8b1680817163503004082e025a0a168c5c36050581a4085a32e0d40c17161a4081616418b82c5b0201a84d41452ed18a9bc28170934870b850c9ac19181578d4045c58193c85230157bb3d012d2e2c193d810141a428080c20c016690276058e34da040b849a418228c587a0a02970c9e82858441e408002710a128dd8bcb9f4185e5c167b0602c1e80802879061646115e7c0223052e1e818bd182971f40859786a135030b11854f21416a51854f60c5c3a2c3d050588a9993f05010343883002cf204ec058e34fc0416110f40c05c28f40c02c3c812f166a8c54f404049464a40c8c582d012f86a1766d0616068d40d648e028cf80c0325cf40c412f173e030230b3c830b1a918ba2c1808859140c01422c085834348305834bcf404005d9ac2808148280520a021a0c20c5da85a3253e031502c64f60c12068fa0c0023a030008e20c02062022e05b0201084d6040546a062e0bcdc04162e64b40c251634b40c024b21c170b80c008a20c340818419186858d6145c581a8082c0d20c0d06202118a96c18bcb8497008462a350301a0261061652462a7a02160590a02c590e06af0a5a0a05c94040c972d032305cb6045ec45972d0355234b1c59b4283416348d00438681634851702462e030582c8300b2c85008290100a20c020a20c0b069022e64bc2cd6045d1cec2af3e850058f22402171a818058d40c01a620a001318100698c18680131030080e20c2c5c1ac08010710600b2e7a060114a7b060009c8180054501008b83c8300b233d03005973d85002993d0500408001408100e8b3e0500098409280132720a1700a7b06058114045e014ca2c0858d1187a060b1a23827d020013105010288100418582e35010b01a6a0202c64d42c024b20494091a6a0201234810121a69020121a79060c46409c819d85e3459ec1802c790a17118b5e7c060079060161f408ba5463b167b02161a16818580d214160a9ac182e09350302c1a408b8b084d804010d18828640454d60c8c34093d050340af233e071702c3d030581a418170d80c00861060161ec080b859e42846089ec08092832720a02c348500a1a408008710205c0a7b0a02c327d020161945810021a39030b00f20c5c58463d810092834e41c8d78583d030ba3059a81803185004280204010200830040802462e7b062e11859e818b8b1187b060b1797358305c8c59a809180bb0b9ec0858151e41858153279061282469e8183262027206034bc59e81858322e7a061602e7906232e059e818160790602c8cb9f4081a1635030b00f2141606a06162e0d4045c58423d01230d0b313d810bc0a3a66d0e02c5a0a32068c4140a441a818050d20c1606a0600c2040206106469a157c7767b060009c8180167a0201a520600830b08af766c0205d08b35870011a610216035870008e20c2ce81522808034c61419011a6102009350100620600830b0113c8100b2a3d831482e3d850040e20400138830b4a3a0aa2808058d34851702d19a8182c0b9e8180167a06088327c060041c418b80a114040345af3d011776922d19b009082e5b06150596418b84928d40c1617326a0612808d310300690e0b824d414010a00810b00f60434064e8140203885471a148cbcfa048c6852f1da2c0804071062e0a06514042c5c5a6b063a02a7b0a110127b020049e41822025140c05022418c8010d4083094676bc2e8a060b97a30b450302c8cb88a06017168d140c0162e8a06002d120cec1723168c020b8127a021a0588841c245e4a020208305919340808208505919280804208100a49020885250100241060048204346442226203552948487a2c94d42c004b60c01104181481002346206004820c3402410217a32e5a0e3a2c6a35830022885004080220830b11124085c2c5a0a03204c2040b0b604059241858b85a0602c5a027a7605796c18c4bc5a335031499172e030342cb20c11021a8280a5c3503004686102014b9641858ba3525b06120b9641817165a0602c590235b1174cda04640c91a290d168b8b4045a171ac08c8d052021a4ac408c42c021a64620e0b890d20417121a4080234c8c6042e241a4088ca82cd2041a04ca52a0106a5620464020d0294520600851020106944080590200d2041a94090849a85d19682817165a160048204004a20c3408410201a04c214f4585cb40c6408288100b466a0662178b3583001184181623358300128830059a40802040b1a4d06008c4080896838325c5c120245a0200852f162a4c022e21125a060b155a5b0600830584a0202c590a02c940c0102160d0d40c16232e0101649062e2d165f020b0920c1a0a40c010a20c2ca468c9a80805964382cb8920d042cb8ba04165c4906190b168181a148181a045206160348317161d1a8085d19d8b3501191a024112231725011185cb404646842024a3408c944186468162520200a5a0623175e5a06422e165a062e26088cdc1416bce86b0a0c970a35030325c28f604bc64886b0200b35050c4e859a8285c0b350702c2d83004288102c463d05113a0b4f80c0a03c83014882281805044830b3b2e8c5e8a0600591458902e0b7a8a0a0085017193c810170ca240812459f008b91817ad1814010a05c32790205c19448105df309d3e8301a18c18010c204005a240805e15140c5e0b473e010e8173d83002cf20c2c3b1c2e8c0232020c40c1a0630600830830b0883d011186852d0305c046a0652622c64d40c2ceb54a1ac1822a4c8d60c010d1841858454991f008626404c40c014b20c05c29a8080420833d013242020008014042089010d4a4206091796808021c02324106462f2e5b06172316590646162e35030b8166a06058350301a188185c0d405246813d290300b2040102008300408340b1148086804820c014b20494086908280120830052c8112810d290103442020c8121052304912d0100242023202310602492049404690818092259024a34c8120890d4af4099298f012446a020245902320922350101244b204026434a41c010200451020c8d0252060081004080114408023451020088204011a28813d32946910381a65e948081a2081310d3229010684102
private def p_x55 : Point := (80,⟨[37,31,47],[3,1],1122223653,31,48⟩)
private def t_x55 : Tree := unpackWide 383 0xd0622c0432411a000804690468086929489800a2f0b2d03058a462e0100244834c9681864164282c8d7968197b10b96c28059642832165a067a620434c414190b9ac2858669973605001298500620a010d0c404020610a1244463581191a040e40c0163c830140f40c00434e20c01034e2140585cf4040582e8a020148180214040a2042c681a80a681b1c59f81806469c8280227a060059e4280507a0a0222cd20403404e20c2578173e8305c0b3e032f08e2cf60c1611af3d03068188182e0dc048c681422828ec220b460702c0f204765c53168b060b8b07b020581e4085c08467a0642160b9e41854059e8282407b060041c4081207a060081053517a33d8101a2b010c868a40c2c6434b40c068098818010c40c45058811b00858c85cd40c1694686d0201659061646945cd40c058d1a818008c40c018818b80d60424ba53b2d8101068a20c5d897812e033d1646bcb40c25888cb60c76945cb60c190b2c830b0c8b9a818008c40c004610616190d404c5e409929090bbb012d050165cb2242c232d8100b2d0701a288300b2c83010184180b164180840c0b9340803485069086c0a009348100218428090d4040243d03004973c8100b1a81825069c818016790616822117450100a20c0c8a80405972d830b01a828040c60c01038850081a3885002a33d032d00a8cf8048c0157a28196970168d140c64a91c168b0601017450502c0f2145c058f40c1605cf40c00b3c850040e204005a280858171ec082e02d120c2d785c768b022e740411404320b9a808b80b35030581a8181a0c40c0b949b008a858590622245e5a06055e465b0602e5b0601659062e02cd4046409ec9290915462ddc72d0309172f2d851785a32e8500b2c8700b2d0500428081735070168cb9a818465c24d6140586a060144094c25e8de0400861060b85964180b1681802042c05cf40c5d788c2cf60c16170f40c0b859a418058d40c0102068b170180310506818818020c21412069022e05081e8182c541e41884595179ec1854257919ec180b859e82805879020021c4182c119e81801a73060009c40829d036010b6206a060d023131853101094e61406864e41400434e21c0093c870542918f60cbc24e8b8f4041a0a0f40c00834e21425185e5cf60cd45cbd18b3e03017163c830044f41c0163c81170053d050008e20c0588cf60416022418b858467b020029e41800545010b5e2ad63a33e01230d5a14ec8b060b0a8448509463b2f2e8b0a05918b9160c02e168b026a2e2f462d180c02e2c89060b01d460500680a100918015141416022828004710602c1e808b858847c0223002a6c08bc58ab5234583118254bb2e8c06058451916144402c8a02002974583001689060081212901153d030b4315482a8c0616bcab93a116140a852322c197824e8b914042312b4888b06058a844853b2309531cba2c188c2c45791614742c1722c2814045830004810205011414010600810020818580448305804d0105c05468b0602c17450317005a2c08a978248d140c12460ba28180ba30b450300b2e8c8a062f3a0597450302c2322c19180b9160c2e02c8a060581727008bb129012145810b29084f80414322d3d830b62a4213d8321293b153e030024f20c153a04a281812448d79180c00b22428160c9140c009dfd19716bd1c042e235e168b060165c44850165e328b0600d01410500b80a28180162e9a062e00b5e9b0200b80a68085d1a38b62458302cb8948c020083103010c9298818b850b4d6040b8b2d030b3b175e6b0619170d40c0d0620e0a05c7a0200431030b4203d83059503c8100d19018020c34008e2045c46166b02620b970180596818580d40c321a1881802045e2c8cb80cf4172e0300b2d030b01a818946468c40c0106019027106231797167a061a1623767a06011d8b9ec182e46167a06160b87a0600b1e80805902023529894c28046d54a53067a125cbcd404120690201640800964096a3011a5a02068296808011441801144080114408052259061d8296c18588d79741805964385c165b0a02e5a060165a0600b3501310bea466d022e059681988b08cd40c0bc59a828058d21c230a1a8080496418028d20c14441a818050d40c2c0b9a809185a2c7a02ca82bee859f408ba3358b3681003468048204011a41020046944098869902521600468c20c2c22746a02da9408d6253120b059024a2c443481008c8d290900a44b204008a204008a204013234a404008d288100228810042881002346102011a64520202643482140210408046851020081004435e8c829280b12105311a0264a61c01489a4086802510200234c204008a20419104280d14408082041a1041aab102f4c9481802041a624102
set_option maxHeartbeats 4000000 in
private theorem ok_x0 : check [] p_x0.1 p_x0.2 t_x0 = true := by decide +kernel
private theorem h_x0 : Closed p_x0 := join p_x0 [] t_x0 ok_x0
set_option maxHeartbeats 4000000 in
private theorem ok_x1 : check [] p_x1.1 p_x1.2 t_x1 = true := by decide +kernel
private theorem h_x1 : Closed p_x1 := join p_x1 [] t_x1 ok_x1
set_option maxHeartbeats 4000000 in
private theorem ok_x2 : check [] p_x2.1 p_x2.2 t_x2 = true := by decide +kernel
private theorem h_x2 : Closed p_x2 := join p_x2 [] t_x2 ok_x2
set_option maxHeartbeats 4000000 in
private theorem ok_x3 : check [p_x2,p_x1,p_x0] p_x3.1 p_x3.2 t_x3 = true := by decide +kernel
private theorem h_x3 : Closed p_x3 := join p_x3 [⟨p_x2,h_x2⟩,⟨p_x1,h_x1⟩,⟨p_x0,h_x0⟩] t_x3 ok_x3
set_option maxHeartbeats 4000000 in
private theorem ok_x4 : check [] p_x4.1 p_x4.2 t_x4 = true := by decide +kernel
private theorem h_x4 : Closed p_x4 := join p_x4 [] t_x4 ok_x4
set_option maxHeartbeats 4000000 in
private theorem ok_x5 : check [] p_x5.1 p_x5.2 t_x5 = true := by decide +kernel
private theorem h_x5 : Closed p_x5 := join p_x5 [] t_x5 ok_x5
set_option maxHeartbeats 4000000 in
private theorem ok_x6 : check [] p_x6.1 p_x6.2 t_x6 = true := by decide +kernel
private theorem h_x6 : Closed p_x6 := join p_x6 [] t_x6 ok_x6
set_option maxHeartbeats 4000000 in
private theorem ok_x7 : check [] p_x7.1 p_x7.2 t_x7 = true := by decide +kernel
private theorem h_x7 : Closed p_x7 := join p_x7 [] t_x7 ok_x7
set_option maxHeartbeats 4000000 in
private theorem ok_x8 : check [p_x7,p_x4,p_x5,p_x6] p_x8.1 p_x8.2 t_x8 = true := by decide +kernel
private theorem h_x8 : Closed p_x8 := join p_x8 [⟨p_x7,h_x7⟩,⟨p_x4,h_x4⟩,⟨p_x5,h_x5⟩,⟨p_x6,h_x6⟩] t_x8 ok_x8
set_option maxHeartbeats 4000000 in
private theorem ok_x9 : check [] p_x9.1 p_x9.2 t_x9 = true := by decide +kernel
private theorem h_x9 : Closed p_x9 := join p_x9 [] t_x9 ok_x9
set_option maxHeartbeats 4000000 in
private theorem ok_x10 : check [p_x8,p_x9] p_x10.1 p_x10.2 t_x10 = true := by decide +kernel
private theorem h_x10 : Closed p_x10 := join p_x10 [⟨p_x8,h_x8⟩,⟨p_x9,h_x9⟩] t_x10 ok_x10
set_option maxHeartbeats 4000000 in
private theorem ok_x11 : check [] p_x11.1 p_x11.2 t_x11 = true := by decide +kernel
private theorem h_x11 : Closed p_x11 := join p_x11 [] t_x11 ok_x11
set_option maxHeartbeats 4000000 in
private theorem ok_x12 : check [] p_x12.1 p_x12.2 t_x12 = true := by decide +kernel
private theorem h_x12 : Closed p_x12 := join p_x12 [] t_x12 ok_x12
set_option maxHeartbeats 4000000 in
private theorem ok_x13 : check [p_x12] p_x13.1 p_x13.2 t_x13 = true := by decide +kernel
private theorem h_x13 : Closed p_x13 := join p_x13 [⟨p_x12,h_x12⟩] t_x13 ok_x13
set_option maxHeartbeats 4000000 in
private theorem ok_x14 : check [] p_x14.1 p_x14.2 t_x14 = true := by decide +kernel
private theorem h_x14 : Closed p_x14 := join p_x14 [] t_x14 ok_x14
set_option maxHeartbeats 4000000 in
private theorem ok_x15 : check [p_x14] p_x15.1 p_x15.2 t_x15 = true := by decide +kernel
private theorem h_x15 : Closed p_x15 := join p_x15 [⟨p_x14,h_x14⟩] t_x15 ok_x15
set_option maxHeartbeats 4000000 in
private theorem ok_x16 : check [p_x11,p_x10] p_x16.1 p_x16.2 t_x16 = true := by decide +kernel
private theorem h_x16 : Closed p_x16 := join p_x16 [⟨p_x11,h_x11⟩,⟨p_x10,h_x10⟩] t_x16 ok_x16
set_option maxHeartbeats 4000000 in
private theorem ok_x17 : check [] p_x17.1 p_x17.2 t_x17 = true := by decide +kernel
private theorem h_x17 : Closed p_x17 := join p_x17 [] t_x17 ok_x17
set_option maxHeartbeats 4000000 in
private theorem ok_x18 : check [p_x17] p_x18.1 p_x18.2 t_x18 = true := by decide +kernel
private theorem h_x18 : Closed p_x18 := join p_x18 [⟨p_x17,h_x17⟩] t_x18 ok_x18
set_option maxHeartbeats 4000000 in
private theorem ok_x19 : check [] p_x19.1 p_x19.2 t_x19 = true := by decide +kernel
private theorem h_x19 : Closed p_x19 := join p_x19 [] t_x19 ok_x19
set_option maxHeartbeats 4000000 in
private theorem ok_x20 : check [p_x19] p_x20.1 p_x20.2 t_x20 = true := by decide +kernel
private theorem h_x20 : Closed p_x20 := join p_x20 [⟨p_x19,h_x19⟩] t_x20 ok_x20
set_option maxHeartbeats 4000000 in
private theorem ok_x21 : check [] p_x21.1 p_x21.2 t_x21 = true := by decide +kernel
private theorem h_x21 : Closed p_x21 := join p_x21 [] t_x21 ok_x21
set_option maxHeartbeats 4000000 in
private theorem ok_x22 : check [] p_x22.1 p_x22.2 t_x22 = true := by decide +kernel
private theorem h_x22 : Closed p_x22 := join p_x22 [] t_x22 ok_x22
set_option maxHeartbeats 4000000 in
private theorem ok_x23 : check [] p_x23.1 p_x23.2 t_x23 = true := by decide +kernel
private theorem h_x23 : Closed p_x23 := join p_x23 [] t_x23 ok_x23
set_option maxHeartbeats 4000000 in
private theorem ok_x24 : check [p_x23,p_x20,p_x21,p_x22] p_x24.1 p_x24.2 t_x24 = true := by decide +kernel
private theorem h_x24 : Closed p_x24 := join p_x24 [⟨p_x23,h_x23⟩,⟨p_x20,h_x20⟩,⟨p_x21,h_x21⟩,⟨p_x22,h_x22⟩] t_x24 ok_x24
set_option maxHeartbeats 4000000 in
private theorem ok_x25 : check [] p_x25.1 p_x25.2 t_x25 = true := by decide +kernel
private theorem h_x25 : Closed p_x25 := join p_x25 [] t_x25 ok_x25
set_option maxHeartbeats 4000000 in
private theorem ok_x26 : check [] p_x26.1 p_x26.2 t_x26 = true := by decide +kernel
private theorem h_x26 : Closed p_x26 := join p_x26 [] t_x26 ok_x26
set_option maxHeartbeats 4000000 in
private theorem ok_x27 : check [p_x24,p_x25] p_x27.1 p_x27.2 t_x27 = true := by decide +kernel
private theorem h_x27 : Closed p_x27 := join p_x27 [⟨p_x24,h_x24⟩,⟨p_x25,h_x25⟩] t_x27 ok_x27
set_option maxHeartbeats 4000000 in
private theorem ok_x28 : check [] p_x28.1 p_x28.2 t_x28 = true := by decide +kernel
private theorem h_x28 : Closed p_x28 := join p_x28 [] t_x28 ok_x28
set_option maxHeartbeats 4000000 in
private theorem ok_x29 : check [] p_x29.1 p_x29.2 t_x29 = true := by decide +kernel
private theorem h_x29 : Closed p_x29 := join p_x29 [] t_x29 ok_x29
set_option maxHeartbeats 4000000 in
private theorem ok_x30 : check [p_x28,p_x29] p_x30.1 p_x30.2 t_x30 = true := by decide +kernel
private theorem h_x30 : Closed p_x30 := join p_x30 [⟨p_x28,h_x28⟩,⟨p_x29,h_x29⟩] t_x30 ok_x30
set_option maxHeartbeats 4000000 in
private theorem ok_x31 : check [p_x30] p_x31.1 p_x31.2 t_x31 = true := by decide +kernel
private theorem h_x31 : Closed p_x31 := join p_x31 [⟨p_x30,h_x30⟩] t_x31 ok_x31
set_option maxHeartbeats 4000000 in
private theorem ok_x32 : check [] p_x32.1 p_x32.2 t_x32 = true := by decide +kernel
private theorem h_x32 : Closed p_x32 := join p_x32 [] t_x32 ok_x32
set_option maxHeartbeats 4000000 in
private theorem ok_x33 : check [p_x18,p_x26,p_x27,p_x31] p_x33.1 p_x33.2 t_x33 = true := by decide +kernel
private theorem h_x33 : Closed p_x33 := join p_x33 [⟨p_x18,h_x18⟩,⟨p_x26,h_x26⟩,⟨p_x27,h_x27⟩,⟨p_x31,h_x31⟩] t_x33 ok_x33
set_option maxHeartbeats 4000000 in
private theorem ok_x34 : check [] p_x34.1 p_x34.2 t_x34 = true := by decide +kernel
private theorem h_x34 : Closed p_x34 := join p_x34 [] t_x34 ok_x34
set_option maxHeartbeats 4000000 in
private theorem ok_x35 : check [p_x34] p_x35.1 p_x35.2 t_x35 = true := by decide +kernel
private theorem h_x35 : Closed p_x35 := join p_x35 [⟨p_x34,h_x34⟩] t_x35 ok_x35
set_option maxHeartbeats 4000000 in
private theorem ok_x36 : check [p_x16,p_x13,p_x15] p_x36.1 p_x36.2 t_x36 = true := by decide +kernel
private theorem h_x36 : Closed p_x36 := join p_x36 [⟨p_x16,h_x16⟩,⟨p_x13,h_x13⟩,⟨p_x15,h_x15⟩] t_x36 ok_x36
set_option maxHeartbeats 4000000 in
private theorem ok_x37 : check [] p_x37.1 p_x37.2 t_x37 = true := by decide +kernel
private theorem h_x37 : Closed p_x37 := join p_x37 [] t_x37 ok_x37
set_option maxHeartbeats 4000000 in
private theorem ok_x38 : check [p_x37] p_x38.1 p_x38.2 t_x38 = true := by decide +kernel
private theorem h_x38 : Closed p_x38 := join p_x38 [⟨p_x37,h_x37⟩] t_x38 ok_x38
set_option maxHeartbeats 4000000 in
private theorem ok_x39 : check [] p_x39.1 p_x39.2 t_x39 = true := by decide +kernel
private theorem h_x39 : Closed p_x39 := join p_x39 [] t_x39 ok_x39
set_option maxHeartbeats 4000000 in
private theorem ok_x40 : check [p_x38,p_x39] p_x40.1 p_x40.2 t_x40 = true := by decide +kernel
private theorem h_x40 : Closed p_x40 := join p_x40 [⟨p_x38,h_x38⟩,⟨p_x39,h_x39⟩] t_x40 ok_x40
set_option maxHeartbeats 4000000 in
private theorem ok_x41 : check [] p_x41.1 p_x41.2 t_x41 = true := by decide +kernel
private theorem h_x41 : Closed p_x41 := join p_x41 [] t_x41 ok_x41
set_option maxHeartbeats 4000000 in
private theorem ok_x42 : check [] p_x42.1 p_x42.2 t_x42 = true := by decide +kernel
private theorem h_x42 : Closed p_x42 := join p_x42 [] t_x42 ok_x42
set_option maxHeartbeats 4000000 in
private theorem ok_x43 : check [] p_x43.1 p_x43.2 t_x43 = true := by decide +kernel
private theorem h_x43 : Closed p_x43 := join p_x43 [] t_x43 ok_x43
set_option maxHeartbeats 4000000 in
private theorem ok_x44 : check [] p_x44.1 p_x44.2 t_x44 = true := by decide +kernel
private theorem h_x44 : Closed p_x44 := join p_x44 [] t_x44 ok_x44
set_option maxHeartbeats 4000000 in
private theorem ok_x45 : check [] p_x45.1 p_x45.2 t_x45 = true := by decide +kernel
private theorem h_x45 : Closed p_x45 := join p_x45 [] t_x45 ok_x45
set_option maxHeartbeats 4000000 in
private theorem ok_x46 : check [] p_x46.1 p_x46.2 t_x46 = true := by decide +kernel
private theorem h_x46 : Closed p_x46 := join p_x46 [] t_x46 ok_x46
set_option maxHeartbeats 4000000 in
private theorem ok_x47 : check [] p_x47.1 p_x47.2 t_x47 = true := by decide +kernel
private theorem h_x47 : Closed p_x47 := join p_x47 [] t_x47 ok_x47
set_option maxHeartbeats 4000000 in
private theorem ok_x48 : check [p_x46,p_x47] p_x48.1 p_x48.2 t_x48 = true := by decide +kernel
private theorem h_x48 : Closed p_x48 := join p_x48 [⟨p_x46,h_x46⟩,⟨p_x47,h_x47⟩] t_x48 ok_x48
set_option maxHeartbeats 4000000 in
private theorem ok_x49 : check [p_x48] p_x49.1 p_x49.2 t_x49 = true := by decide +kernel
private theorem h_x49 : Closed p_x49 := join p_x49 [⟨p_x48,h_x48⟩] t_x49 ok_x49
set_option maxHeartbeats 4000000 in
private theorem ok_x50 : check [p_x40,p_x43,p_x41,p_x42] p_x50.1 p_x50.2 t_x50 = true := by decide +kernel
private theorem h_x50 : Closed p_x50 := join p_x50 [⟨p_x40,h_x40⟩,⟨p_x43,h_x43⟩,⟨p_x41,h_x41⟩,⟨p_x42,h_x42⟩] t_x50 ok_x50
set_option maxHeartbeats 4000000 in
private theorem ok_x51 : check [] p_x51.1 p_x51.2 t_x51 = true := by decide +kernel
private theorem h_x51 : Closed p_x51 := join p_x51 [] t_x51 ok_x51
set_option maxHeartbeats 4000000 in
private theorem ok_x52 : check [p_x50,p_x44,p_x45,p_x49] p_x52.1 p_x52.2 t_x52 = true := by decide +kernel
private theorem h_x52 : Closed p_x52 := join p_x52 [⟨p_x50,h_x50⟩,⟨p_x44,h_x44⟩,⟨p_x45,h_x45⟩,⟨p_x49,h_x49⟩] t_x52 ok_x52
set_option maxHeartbeats 4000000 in
private theorem ok_x53 : check [p_x51] p_x53.1 p_x53.2 t_x53 = true := by decide +kernel
private theorem h_x53 : Closed p_x53 := join p_x53 [⟨p_x51,h_x51⟩] t_x53 ok_x53
set_option maxHeartbeats 4000000 in
private theorem ok_x54 : check [p_x52,p_x53] p_x54.1 p_x54.2 t_x54 = true := by decide +kernel
private theorem h_x54 : Closed p_x54 := join p_x54 [⟨p_x52,h_x52⟩,⟨p_x53,h_x53⟩] t_x54 ok_x54
set_option maxHeartbeats 4000000 in
private theorem ok_x55 : check [p_x36,p_x32,p_x33,p_x35,p_x54] p_x55.1 p_x55.2 t_x55 = true := by decide +kernel
private theorem h_x55 : Closed p_x55 := join p_x55 [⟨p_x36,h_x36⟩,⟨p_x32,h_x32⟩,⟨p_x33,h_x33⟩,⟨p_x35,h_x35⟩,⟨p_x54,h_x54⟩] t_x55 ok_x55
end OMA.ElevenGuidedChunks

namespace OMA.Eleven3147Budget
open Finset ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

def root (parts : List ℕ) : Node :=
  ⟨[37,31,47],parts,257*3^4*37*31*47,31,48⟩

set_option maxHeartbeats 4000000 in
private theorem chk4 : run true 26 (root [4]) = true := by decide +kernel

private theorem four_counts {R : Finset ℕ} (total : ∑ r ∈ R, cost r = 4)
    {p : ℕ} (hp : p ∈ R) (hc : cost p = 4) (j : ℕ) (hj : 0 < j) :
    ([4] : List ℕ).count j = count R j := by
  have small : ∀ r ∈ R, cost r ≤ 5 := fun r hr =>
    ((Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hr).trans total.le).trans (by decide)
  have value_four := (partition_value R small).trans total
  change count R 1 + 2*count R 2 + 3*count R 3 + 4*count R 4 + 5*count R 5 = 4 at value_four
  have h4pos : 0 < count R 4 := hc ▸ count_pos hp
  have h4 : count R 4 = 1 := by omega
  by_cases j4 : j = 4
  · subst j; rw [h4]; decide
  have zero : count R j = 0 := by
    by_cases j1 : j = 1
    · subst j; omega
    by_cases j2 : j = 2
    · subst j; omega
    by_cases j3 : j = 3
    · subst j; omega
    by_cases j5 : j = 5
    · subst j; omega
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r hr
    obtain ⟨mem, _⟩ := Finset.mem_filter.mp hr
    have := small r mem
    omega
  simp [zero, Ne.symm j4]

private theorem three_one_counts {R : Finset ℕ} (total : ∑ r ∈ R, cost r = 4)
    {p : ℕ} (hp : p ∈ R) (hc : cost p = 3) (j : ℕ) (hj : 0 < j) :
    ([3,1] : List ℕ).count j = count R j := by
  have small : ∀ r ∈ R, cost r ≤ 5 := fun r hr =>
    ((Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hr).trans total.le).trans (by decide)
  have value_four := (partition_value R small).trans total
  change count R 1 + 2*count R 2 + 3*count R 3 + 4*count R 4 + 5*count R 5 = 4 at value_four
  have h3pos : 0 < count R 3 := hc ▸ count_pos hp
  have h3 : count R 3 = 1 := by omega
  have h1 : count R 1 = 1 := by omega
  by_cases j3 : j = 3
  · subst j; rw [h3]; decide
  by_cases j1 : j = 1
  · subst j; rw [h1]; decide
  have zero : count R j = 0 := by
    by_cases j2 : j = 2
    · subst j; omega
    by_cases j4 : j = 4
    · subst j; omega
    by_cases j5 : j = 5
    · subst j; omega
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r hr
    obtain ⟨mem, _⟩ := Finset.mem_filter.mp hr
    have := small r mem
    omega
  simp [zero, Ne.symm j3, Ne.symm j1]

private theorem two_two_counts {R : Finset ℕ} (total : ∑ r ∈ R, cost r = 4)
    (small : ∀ r ∈ R, cost r ≤ 2) (two : 2 ≤ count R 2) (j : ℕ) (hj : 0 < j) :
    ([2,2] : List ℕ).count j = count R j := by
  have value_four := (partition_value R (fun r hr => (small r hr).trans (by decide))).trans total
  change count R 1 + 2*count R 2 + 3*count R 3 + 4*count R 4 + 5*count R 5 = 4 at value_four
  have h2 : count R 2 = 2 := by omega
  by_cases j2 : j = 2
  · subst j; rw [h2]; decide
  have zero : count R j = 0 := by
    by_cases j1 : j = 1
    · subst j; omega
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r hr
    obtain ⟨mem, _⟩ := Finset.mem_filter.mp hr
    have := small r mem
    omega
  simp [zero, Ne.symm j2]

theorem budget_classification :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro a R ha pr bal blocked budget
  have hbal : (2^a+1)*2^31*(∏ r ∈ R,(r+1)) = 2^(a+1)*(3^4*257*37*31*47)*(∏ r ∈ R,r) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    calc
      3*((2^a+1)*2^31*(∏ r ∈ R,(r+1))) = (2^a+1)*2^27*(47+1)*(∏ r ∈ R,(r+1)) := by ring
      _ = 2^(a+1)*(3^5*257*37*31*47)*(∏ r ∈ R,r) := bal
      _ = 3*(2^(a+1)*(3^4*257*37*31*47)*(∏ r ∈ R,r)) := by ring
  have htotal : ∑ r ∈ R, cost r = 4 := by
    rw [show (47+1 : ℕ).factorization 3 = 1 by decide +kernel] at budget
    change (∑ r ∈ R, cost r) + 1 = 5 at budget
    omega
  let O := ([37,31,47] : List ℕ).toFinset
  have hden : denominator 4 O = 3^4*257*37*31*47 := by decide
  have hstate : State a 31 4 O R := by
    refine ⟨?_,fun r hr => ⟨(pr r hr).2.1,by have := (pr r hr).1; omega⟩,?_,
      fun r hr => (blocked r hr).2.2,htotal,?_⟩
    · intro r hr
      simp only [O,List.toFinset_cons,List.toFinset_nil,mem_insert,notMem_empty,or_false] at hr
      rcases hr with rfl|rfl|rfl <;> decide
    · apply disjoint_left.mpr
      intro r hr hR
      have lo := (pr r hR).1
      have exc := (pr r hR).2.2.2
      simp only [O,List.toFinset_cons,List.toFinset_nil,mem_insert,notMem_empty,or_false] at hr
      rcases hr with rfl|rfl|rfl
      · exact exc (by decide)
      · omega
      · omega
    · simpa only [hden] using hbal
  have hexc : Disjoint (excluded true).toFinset R := by
    apply disjoint_left.mpr
    intro r hr hR
    exact (pr r hR).2.2.2 ((show (excluded true).toFinset ⊆
      ({3,5,7,11,17,19,37,43,67,83,257,331,661}:Finset ℕ) by decide) hr)
  have hno27 : ∀ r ∈ R, ¬27 ∣ r + 1 := by
    intro r hr h27
    have hrpos : r + 1 ≠ 0 := by omega
    have h3le : 3 ≤ cost r :=
      (Nat.prime_three.pow_dvd_iff_le_factorization hrpos).mp
        (by simpa only [show (27 : ℕ) = 3^3 by decide] using h27)
    have hle4 : cost r ≤ 4 :=
      (Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hr).trans htotal.le
    rcases (by omega : cost r = 3 ∨ cost r = 4) with h3 | h4
    · have hr31 : Realizes true a (root [3,1]) R :=
        ⟨hstate,(by decide),(by decide),(by decide),three_one_counts htotal hr h3,(by decide),
          fun r hr => (pr r hr).1,hexc,(by decide)⟩
      obtain ⟨t, ht⟩ := OMA.ElevenGuidedChunks.h_x55
      exact ElevenRapid.Guided.run_sound ha 80 (root [3,1]) t R hr31 ht
    · have hr4 : Realizes true a (root [4]) R :=
        ⟨hstate,(by decide),(by decide),(by decide),four_counts htotal hr h4,(by decide),
          fun r hr => (pr r hr).1,hexc,(by decide)⟩
      exact ElevenReplayCap.closed_of_replay ha 26 (root [4]) R chk4 hr4
  refine ⟨hno27, ?_⟩
  by_contra! hmany
  have hsmall : ∀ r ∈ R, cost r ≤ 2 := by
    intro r hr
    by_contra! hgt
    have hrpos : r + 1 ≠ 0 := by omega
    have h27 : 27 ∣ r + 1 := by
      simpa only [show (27 : ℕ) = 3^3 by decide] using
        (Nat.prime_three.pow_dvd_iff_le_factorization hrpos).mpr hgt
    exact hno27 r hr h27
  have hsub : R.filter (fun r => 9 ∣ r + 1) ⊆ R.filter (fun r => cost r = 2) := by
    intro r hr
    obtain ⟨hm, h9⟩ := Finset.mem_filter.mp hr
    have hrpos : r + 1 ≠ 0 := by omega
    have h2le : 2 ≤ cost r :=
      (Nat.prime_three.pow_dvd_iff_le_factorization hrpos).mp
        (by simpa only [show (9 : ℕ) = 3^2 by decide] using h9)
    have hle2 := hsmall r hm
    exact Finset.mem_filter.mpr ⟨hm, by omega⟩
  have htwo_ge : 2 ≤ count R 2 := Nat.succ_le_of_lt (hmany.trans_le (Finset.card_le_card hsub))
  have hr22 : Realizes true a (root [2,2]) R :=
    ⟨hstate,(by decide),(by decide),(by decide),two_two_counts htotal hsmall htwo_ge,(by decide),
      fun r hr => (pr r hr).1,hexc,(by decide)⟩
  obtain ⟨t, ht⟩ := OMA.ElevenGuidedChunks.h_x3
  exact ElevenRapid.Guided.run_sound ha 80 (root [2,2]) t R hr22 ht

end OMA.Eleven3147Budget

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H1_R1.H2 :=
  OMA.Eleven3147Budget.budget_classification
