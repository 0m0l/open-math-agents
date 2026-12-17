import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H3_R1_H4_R1

/-! Uniform bound in the two-one-one profile of Erdős 1052 after removing 73, 127 and 1471.
The exact denominator is 257 times 3^4 times the four remaining prime factors.
One successor uses two units of ternary valuation and two successors each use one.
The certified search excludes every realization at exponent at least 262.
Consequently zero witnesses the bound. Credits for the inherited forest bounds,
dyadic enumeration and row validation appear in their respective sections. -/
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

def excludesComposite (p : ℕ) : Bool :=
  Core243Event.trialReject p || Core243Event.fermatReject 128 p 2 || Core243Event.fermatReject 128 p 3

theorem excludesComposite_sound {p : ℕ} (h : excludesComposite p = true) : ¬p.Prime := by
  simp only [excludesComposite,Bool.or_eq_true] at h
  rcases h with (ha|hb)|hc
  · exact Core243Event.trialReject_sound ha
  · exact Core243Event.fermatReject_sound hb
  · exact Core243Event.fermatReject_sound hc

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

end OMA.ElevenReplaySound

/-! A faster rational upper bound for each of the four remaining distributions. -/
namespace OMA.ElevenRemainingWeight
open Finset ElevenForest ElevenPartitionBridge
private theorem rapid_smooth_empty {p k j : ℕ} (h : p+1=2^k*3^j) : used p=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
  rw [h] at dv
  rcases pr.dvd_mul.mp dv with d|d
  · exact c2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow d))
  · exact c3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow d))

private theorem rapid_smooth_bound {a z b : ℕ} {O S R : Finset ℕ} {es : List Entry} {C : ℕ}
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
      have empty := rapid_smooth_empty shape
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

private theorem rapid_tail_frac (first : ℕ) (hfirst : 1≤first) :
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

private theorem rapid_cap_take (f n : ℕ) (l : List ℕ) :
    ((l.take n).map BW).prod * BW f^(n-(l.take n).length)=rootCap f n l := by
  induction n generalizing l with
  | zero => simp [rootCap]
  | succ n ih =>
    cases l with
    | nil => simp [rootCap]
    | cons x l => simpa [rootCap,mul_assoc] using congrArg (BW x * ·) (ih l)

private theorem rapid_smooth_value (xs : List ℕ) (s : Node) (hi j : ℕ) (v : Ratio)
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
    rw [rapid_fold_factor _ includePath BW (by
      intro a p hp
      have eq := (List.mem_replicate.mp hp).2
      exact rapid_inc_val a (eq ▸ fl))]
    rw [rapid_fold_factor _ includePath BW (by
      intro a p hp
      have mem := List.mem_of_mem_take hp
      exact rapid_inc_val a ((by decide : 1≤2).trans (bounded _ (List.mem_filter.mp mem).1)))]
    rw [List.map_replicate,List.prod_replicate,mul_assoc,rapid_cap_take]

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
def floorReference (remaining : Bool) (p : Nat) : Nat :=
  (((factors remaining).filter (fun k=> !parentReject (2*k*p-1))).foldr min 23)

/- Repeated candidate primes share the same two multiplier bounds. The table validates both against the reference predicate. -/
namespace MultiplierTable
inductive Memo where
  | nil
  | branch (p dyadic smooth : Nat) (left right : Memo)

def find (p : Nat) : Memo → Option (Nat × Nat)
  | .nil => none
  | .branch q u v left right =>
      if p<q then find p left else if q<p then find p right else some (u,v)

def valid : Memo → Bool
  | .nil => true
  | .branch p u v left right =>
      (u==floorReference false p && v==floorReference true p) && valid left && valid right

theorem valid_branch {p u v left right}
    (values : (u==floorReference false p && v==floorReference true p)=true)
    (hl : valid left=true) (hr : valid right=true) : valid (.branch p u v left right)=true := by
  simp only [valid,values,hl,hr,Bool.true_and]

theorem find_valid (p : Nat) (t : Memo) (ok : valid t=true) {u v}
    (found : find p t=some (u,v)) : u=floorReference false p ∧ v=floorReference true p := by
  induction t with
  | nil => simp [find] at found
  | branch q a b left right il ir =>
    simp only [valid,Bool.and_eq_true,beq_iff_eq] at ok
    unfold find at found
    split at found
    · exact il ok.1.2 found
    · split at found
      · exact ir ok.2 found
      · have eq : p=q := by omega
        cases eq
        cases found
        exact ok.1.1
private def block64 : Memo := (.branch 195071 23 23 (.branch 131071 16 16 (.branch 73727 23 23 (.branch 70607 2 2 .nil .nil) .nil) (.branch 149503 23 9 .nil .nil)) (.branch 282427 16 16 (.branch 262111 1 1 (.branch 196583 8 8 .nil .nil) .nil) (.branch 294911 23 23 .nil .nil)))
private def block65 : Memo := (.branch 672767 2 2 (.branch 589751 23 23 (.branch 524287 1 1 (.branch 524221 23 9 .nil .nil) .nil) (.branch 644297 2 2 .nil .nil)) (.branch 761623 23 23 (.branch 761567 23 3 .nil .nil) (.branch 780287 23 6 .nil .nil)))
private def block32 : Memo := (.branch 393143 23 23 block64 block65)
private def block66 : Memo := (.branch 1048447 1 1 (.branch 896927 2 2 (.branch 847283 23 18 (.branch 786431 23 6 .nil .nil) .nil) (.branch 1015423 4 4 .nil .nil)) (.branch 1142333 8 3 (.branch 1120901 23 9 (.branch 1048573 23 3 .nil .nil) .nil) (.branch 1158217 23 6 .nil .nil)))
private def block67 : Memo := (.branch 1780007 23 6 (.branch 1572607 23 3 (.branch 1523107 23 6 (.branch 1345471 23 23 .nil .nil) .nil) (.branch 1769111 23 23 .nil .nil)) (.branch 2031103 4 4 (.branch 1793983 4 4 .nil .nil) (.branch 2096893 23 3 .nil .nil)))
private def block33 : Memo := (.branch 1335023 23 3 block66 block67)
private def block16 : Memo := (.branch 786271 23 9 block32 block33)
private def block68 : Memo := (.branch 2373247 1 1 (.branch 2285047 23 23 (.branch 2284703 8 3 (.branch 2284691 23 23 .nil .nil) .nil) (.branch 2358911 23 6 .nil .nil)) (.branch 2690783 23 9 (.branch 2670011 23 6 (.branch 2577187 23 12 .nil .nil) .nil) (.branch 2691053 2 2 .nil .nil)))
private def block69 : Memo := (.branch 3511223 23 23 (.branch 3145327 23 23 (.branch 3121087 23 12 (.branch 3120643 23 23 .nil .nil) .nil) (.branch 3145721 23 6 .nil .nil)) (.branch 3587707 16 16 (.branch 3587657 23 12 .nil .nil) (.branch 3587711 23 23 .nil .nil)))
private def block34 : Memo := (.branch 2691067 16 3 block68 block69)
private def block70 : Memo := (.branch 4681471 23 23 (.branch 4570087 16 16 (.branch 4483607 23 12 (.branch 4194271 4 4 .nil .nil) .nil) (.branch 4632871 1 1 .nil .nil)) (.branch 4717631 23 23 (.branch 4681727 8 8 (.branch 4681631 2 2 .nil .nil) .nil) (.branch 4717997 23 18 .nil .nil)))
private def block71 : Memo := (.branch 6778271 23 23 (.branch 6290681 23 23 (.branch 6241033 23 9 (.branch 5978143 23 9 .nil .nil) .nil) (.branch 6291437 23 23 .nil .nil)) (.branch 8073203 2 2 (.branch 7120031 23 23 .nil .nil) (.branch 8123383 23 23 .nil .nil)))
private def block35 : Memo := (.branch 5382107 23 12 block70 block71)
private def block17 : Memo := (.branch 4036601 23 23 block34 block35)
private def block8 : Memo := (.branch 2267203 23 23 block16 block17)
private def block72 : Memo := (.branch 9437171 23 6 (.branch 9435263 23 23 (.branch 9363443 23 9 (.branch 9361931 23 6 .nil .nil) .nil) (.branch 9435977 2 2 .nil .nil)) (.branch 10764211 16 12 (.branch 10423961 23 6 (.branch 9492991 23 9 .nil .nil) .nil) (.branch 12050431 1 1 .nil .nil)))
private def block73 : Memo := (.branch 14350631 23 6 (.branch 14155727 23 3 (.branch 13898603 2 2 (.branch 12581357 23 23 .nil .nil) .nil) (.branch 14240047 23 3 .nil .nil)) (.branch 16248703 23 23 (.branch 16123903 23 3 .nil .nil) (.branch 16248823 23 23 .nil .nil)))
private def block36 : Memo := (.branch 12484543 23 9 block72 block73)
private def block74 : Memo := (.branch 18280447 1 1 (.branch 18277327 1 1 (.branch 18075391 23 23 (.branch 17934431 23 12 .nil .nil) .nil) (.branch 18279791 23 23 .nil .nil)) (.branch 18874343 23 3 (.branch 18874313 2 2 (.branch 18874111 16 12 .nil .nil) .nil) (.branch 18874367 2 2 .nil .nil)))
private def block75 : Memo := (.branch 25161727 23 23 (.branch 24369727 23 18 (.branch 24100861 23 9 (.branch 24097921 23 23 .nil .nil) .nil) (.branch 24966167 8 6 .nil .nil)) (.branch 27113087 23 23 (.branch 27112991 2 2 .nil .nil) (.branch 27796793 8 8 .nil .nil)))
private def block37 : Memo := (.branch 20847923 2 2 block74 block75)
private def block18 : Memo := (.branch 16777183 23 3 block36 block37)
private def block76 : Memo := (.branch 33548287 23 23 (.branch 30926303 23 18 (.branch 28703743 23 23 (.branch 28480063 23 3 .nil .nil) .nil) (.branch 33292033 23 23 .nil .nil)) (.branch 36555227 23 23 (.branch 36554653 23 23 (.branch 33554167 16 3 .nil .nil) .nil) (.branch 36555247 23 3 .nil .nil)))
private def block77 : Memo := (.branch 37453631 23 9 (.branch 36560893 23 9 (.branch 36560767 16 16 (.branch 36559583 23 12 .nil .nil) .nil) (.branch 37062967 23 3 .nil .nil)) (.branch 37743983 23 23 (.branch 37743907 23 3 .nil .nil) (.branch 37744073 23 3 .nil .nil)))
private def block38 : Memo := (.branch 36555263 8 8 block76 block77)
private def block78 : Memo := (.branch 41234341 23 9 (.branch 40669487 23 23 (.branch 38273023 23 18 (.branch 37748663 23 23 .nil .nil) .nil) (.branch 40669631 23 23 .nil .nil)) (.branch 43057151 23 9 (.branch 42720091 23 9 .nil .nil) (.branch 48363631 23 23 .nil .nil)))
private def block79 : Memo := (.branch 54831983 23 23 (.branch 49930303 23 18 (.branch 48746111 2 2 (.branch 48740287 1 1 .nil .nil) .nil) (.branch 49938431 23 9 .nil .nil)) (.branch 56960191 23 23 (.branch 56623031 23 23 .nil .nil) (.branch 66572383 23 3 .nil .nil)))
private def block39 : Memo := (.branch 48371711 23 23 block78 block79)
private def block19 : Memo := (.branch 37748651 2 2 block38 block39)
private def block9 : Memo := (.branch 28305791 23 23 block18 block19)
private def block4 : Memo := (.branch 9037663 23 23 block8 block9)
private def block80 : Memo := (.branch 73121791 23 6 (.branch 73110143 23 3 (.branch 72550273 23 9 (.branch 71737663 23 3 .nil .nil) .nil) (.branch 73121407 1 1 .nil .nil)) (.branch 74906087 23 23 (.branch 74903551 23 23 (.branch 74125927 16 16 .nil .nil) .nil) (.branch 74907631 16 16 .nil .nil)))
private def block81 : Memo := (.branch 75497467 23 3 (.branch 75497251 23 9 (.branch 75487967 23 3 (.branch 75487823 23 23 .nil .nil) .nil) (.branch 75497327 2 2 .nil .nil)) (.branch 85440191 23 9 (.branch 83390381 2 2 .nil .nil) (.branch 86114143 23 9 .nil .nil)))
private def block40 : Memo := (.branch 75483647 23 23 block80 block81)
private def block82 : Memo := (.branch 97509343 23 23 (.branch 97480573 23 23 (.branch 96747583 4 4 (.branch 96717611 23 23 .nil .nil) .nil) (.branch 97487743 23 23 .nil .nil)) (.branch 100663097 23 23 (.branch 100650623 8 8 (.branch 100646911 23 9 .nil .nil) .nil) (.branch 107606573 23 23 .nil .nil)))
private def block83 : Memo := (.branch 128160287 23 12 (.branch 114806623 23 23 (.branch 113920511 2 2 (.branch 112359131 2 2 .nil .nil) .nil) (.branch 114818303 8 8 .nil .nil)) (.branch 143473423 4 3 (.branch 128958847 16 16 .nil .nil) (.branch 144605171 23 23 .nil .nil)))
private def block41 : Memo := (.branch 109682303 8 8 block82 block83)
private def block20 : Memo := (.branch 93355543 23 23 block40 block41)
private def block84 : Memo := (.branch 149814787 23 3 (.branch 146242813 23 18 (.branch 146242783 23 23 (.branch 146220287 8 3 .nil .nil) .nil) (.branch 149812183 23 9 .nil .nil)) (.branch 150975647 2 2 (.branch 150964223 23 3 (.branch 150964031 23 23 .nil .nil) .nil) (.branch 150976367 23 3 .nil .nil)))
private def block85 : Memo := (.branch 193486847 23 3 (.branch 161407601 23 6 (.branch 153064063 4 4 (.branch 151895047 23 3 .nil .nil) .nil) (.branch 166780763 23 3 .nil .nil)) (.branch 194975743 4 3 (.branch 194961407 23 3 .nil .nil) (.branch 199753471 23 23 .nil .nil)))
private def block42 : Memo := (.branch 151887871 1 1 block84 block85)
private def block86 : Memo := (.branch 219331487 23 23 (.branch 216904447 23 3 (.branch 216881297 23 23 (.branch 201326143 23 23 .nil .nil) .nil) (.branch 218190487 23 6 .nil .nil)) (.branch 226492127 23 23 (.branch 224721773 2 2 .nil .nil) (.branch 227807011 1 1 .nil .nil)))
private def block87 : Memo := (.branch 257917441 23 9 (.branch 229636607 23 6 (.branch 229610047 23 6 (.branch 229600621 1 1 .nil .nil) .nil) (.branch 229637851 1 1 .nil .nil)) (.branch 259979263 23 18 (.branch 258342431 23 9 .nil .nil) (.branch 292437503 2 2 .nil .nil)))
private def block43 : Memo := (.branch 227840383 23 23 block86 block87)
private def block21 : Memo := (.branch 201325001 2 2 block42 block43)
private def block10 : Memo := (.branch 145076417 8 8 block20 block21)
private def block88 : Memo := (.branch 301989307 23 3 (.branch 299593507 23 3 (.branch 299581823 23 12 (.branch 296503807 16 16 .nil .nil) .nil) (.branch 301928447 8 8 .nil .nil)) (.branch 306151423 23 23 (.branch 303792127 23 3 (.branch 301989503 23 23 .nil .nil) .nil) (.branch 344415167 23 3 .nil .nil)))
private def block89 : Memo := (.branch 399456401 23 23 (.branch 389916671 23 9 (.branch 386870447 2 2 (.branch 344454911 2 2 .nil .nil) .nil) (.branch 389955583 23 3 .nil .nil)) (.branch 402603647 23 3 (.branch 399458671 1 1 .nil .nil) (.branch 402650111 23 23 .nil .nil)))
private def block44 : Memo := (.branch 344454751 16 16 block88 block89)
private def block90 : Memo := (.branch 444755273 23 23 (.branch 438655871 23 23 (.branch 438655807 1 1 (.branch 433815497 2 2 .nil .nil) .nil) (.branch 444748687 1 1 .nil .nil)) (.branch 452984801 23 9 (.branch 452978663 23 23 (.branch 449436671 23 6 .nil .nil) .nil) (.branch 455678701 23 23 .nil .nil)))
private def block91 : Memo := (.branch 536866807 23 23 (.branch 519962623 4 4 (.branch 459275701 4 4 (.branch 459259903 23 23 .nil .nil) .nil) (.branch 532610821 16 6 .nil .nil)) (.branch 578350127 23 23 (.branch 578326591 23 12 .nil .nil) (.branch 580401937 23 12 .nil .nil)))
private def block45 : Memo := (.branch 459218471 23 23 block90 block91)
private def block22 : Memo := (.branch 402651967 23 3 block44 block45)
private def block92 : Memo := (.branch 603905023 23 9 (.branch 593007031 16 16 (.branch 584884207 23 23 (.branch 584883647 8 8 .nil .nil) .nil) (.branch 599261183 23 23 .nil .nil)) (.branch 603978587 23 6 (.branch 603971551 23 6 (.branch 603906047 2 2 .nil .nil) .nil) (.branch 607551103 23 9 .nil .nil)))
private def block93 : Memo := (.branch 688840703 23 23 (.branch 612366631 23 23 (.branch 612228103 23 23 (.branch 607576063 4 4 .nil .nil) .nil) (.branch 650714111 23 23 .nil .nil)) (.branch 798914327 23 6 (.branch 765202303 4 4 .nil .nil) (.branch 799013387 23 6 .nil .nil)))
private def block46 : Memo := (.branch 607551487 23 3 block92 block93)
private def block94 : Memo := (.branch 805304831 23 23 (.branch 805300007 23 3 (.branch 805300003 23 23 (.branch 805203967 23 23 .nil .nil) .nil) (.branch 805300211 23 23 .nil .nil)) (.branch 867631031 23 12 (.branch 867618767 2 2 .nil .nil) (.branch 872808877 23 23 .nil .nil)))
private def block95 : Memo := (.branch 911376383 2 2 (.branch 911228047 23 6 (.branch 905785343 23 23 (.branch 898891583 23 12 .nil .nil) .nil) (.branch 911363071 4 4 .nil .nil)) (.branch 918550531 1 1 (.branch 918545567 23 23 .nil .nil) (.branch 918550823 23 23 .nil .nil)))
private def block47 : Memo := (.branch 877458431 23 12 block94 block95)
private def block23 : Memo := (.branch 799014911 23 6 block46 block47)
private def block11 : Memo := (.branch 584875007 23 23 block22 block23)
private def block5 : Memo := (.branch 292485631 23 9 block10 block11)
private def block2 : Memo := (.branch 67108351 4 4 block4 block5)
private def block96 : Memo := (.branch 1156606111 1 1 (.branch 1147787383 23 23 (.branch 1147780111 4 4 (.branch 1073733343 23 23 .nil .nil) .nil) (.branch 1147803583 23 23 .nil .nil)) (.branch 1169944543 23 9 (.branch 1160804383 23 9 (.branch 1160611343 23 23 .nil .nil) .nil) (.branch 1198513223 23 9 .nil .nil)))
private def block97 : Memo := (.branch 1377819647 2 2 (.branch 1319498797 23 3 (.branch 1224734431 23 23 (.branch 1207956031 23 6 .nil .nil) .nil) (.branch 1334244943 23 3 .nil .nil)) (.branch 1493865223 23 3 (.branch 1377828827 2 2 .nil .nil) (.branch 1542443527 23 6 .nil .nil)))
private def block48 : Memo := (.branch 1198520831 23 23 block96 block97)
private def block98 : Memo := (.branch 1610600063 23 23 (.branch 1610409967 23 23 (.branch 1610407423 23 23 (.branch 1610283007 23 23 .nil .nil) .nil) (.branch 1610416127 2 2 .nil .nil)) (.branch 1759174783 23 23 (.branch 1735261987 23 23 (.branch 1735237631 23 23 .nil .nil) .nil) (.branch 1778994751 23 23 .nil .nil)))
private def block99 : Memo := (.branch 2079833983 23 9 (.branch 1837092847 23 23 (.branch 1836806143 23 23 (.branch 1822743277 23 3 .nil .nil) .nil) (.branch 2063339281 16 16 .nil .nil)) (.branch 2147205121 23 23 (.branch 2130434143 23 23 .nil .nil) (.branch 2147477503 23 18 .nil .nil)))
private def block49 : Memo := (.branch 1822728191 23 23 block98 block99)
private def block24 : Memo := (.branch 1547498047 23 6 block48 block49)
private def block100 : Memo := (.branch 2339534591 23 23 (.branch 2313212221 16 16 (.branch 2313209281 23 23 (.branch 2295574783 23 23 .nil .nil) .nil) (.branch 2313367747 23 3 .nil .nil)) (.branch 2372029663 4 4 (.branch 2339889151 23 23 (.branch 2339766271 23 23 .nil .nil) .nil) (.branch 2396913151 23 23 .nil .nil)))
private def block101 : Memo := (.branch 2430205927 23 23 (.branch 2415624187 23 3 (.branch 2415610111 23 23 (.branch 2415427583 23 3 .nil .nil) .nil) (.branch 2415916031 23 12 .nil .nil)) (.branch 2449165183 23 23 (.branch 2430205951 1 1 .nil .nil) (.branch 2639044607 23 12 .nil .nil)))
private def block50 : Memo := (.branch 2397044191 1 1 block100 block101)
private def block102 : Memo := (.branch 3196035263 8 8 (.branch 3195664931 23 6 (.branch 3084522247 23 12 (.branch 3060809473 23 23 .nil .nil) .nil) (.branch 3195665947 1 1 .nil .nil)) (.branch 3220676611 1 1 (.branch 3196050503 23 3 .nil .nil) (.branch 3220827647 8 8 .nil .nil)))
private def block103 : Memo := (.branch 3674205607 23 23 (.branch 3623878463 23 23 (.branch 3623829311 23 23 (.branch 3221219327 2 2 .nil .nil) .nil) (.branch 3645500863 4 4 .nil .nil)) (.branch 4126683103 23 23 (.branch 4126679071 4 4 .nil .nil) (.branch 4159668223 23 23 .nil .nil)))
private def block51 : Memo := (.branch 3221200127 23 23 block102 block103)
private def block25 : Memo := (.branch 2668930807 23 3 block50 block51)
private def block12 : Memo := (.branch 2147483647 23 23 block24 block25)
private def block104 : Memo := (.branch 4591133311 23 23 (.branch 4294148101 16 16 (.branch 4261412863 23 9 (.branch 4260888607 23 18 .nil .nil) .nil) (.branch 4480995503 23 9 .nil .nil)) (.branch 4591214591 23 9 (.branch 4591208707 23 6 (.branch 4591149313 23 23 .nil .nil) .nil) (.branch 4626719113 23 23 .nil .nil)))
private def block105 : Memo := (.branch 4679794303 23 12 (.branch 4679000063 23 18 (.branch 4679000047 23 6 (.branch 4678995967 23 23 .nil .nil) .nil) (.branch 4679626751 23 23 .nil .nil)) (.branch 4830855151 23 23 (.branch 4793827327 1 1 .nil .nil) (.branch 4831800047 2 2 .nil .nil)))
private def block52 : Memo := (.branch 4627300351 23 23 block104 block105)
private def block106 : Memo := (.branch 5205694463 23 23 (.branch 4898908381 16 16 (.branch 4898342047 23 3 (.branch 4860608503 23 18 .nil .nil) .nil) (.branch 4898937727 23 23 .nil .nil)) (.branch 5511315307 23 23 (.branch 5510725631 23 6 (.branch 5236853267 23 12 .nil .nil) .nil) (.branch 6121618423 23 23 .nil .nil)))
private def block107 : Memo := (.branch 6391339007 23 12 (.branch 6391314623 8 3 (.branch 6391074847 23 3 (.branch 6239501951 23 23 .nil .nil) .nil) (.branch 6391329863 23 23 .nil .nil)) (.branch 6441271103 23 9 (.branch 6392101007 2 2 .nil .nil) (.branch 6441639871 1 1 .nil .nil)))
private def block53 : Memo := (.branch 6169774111 16 6 block106 block107)
private def block26 : Memo := (.branch 4860062161 1 1 block52 block53)
private def block108 : Memo := (.branch 7247658611 23 23 (.branch 6940954687 23 23 (.branch 6442432511 2 2 (.branch 6442431487 1 1 .nil .nil) .nil) (.branch 7115979263 23 23 .nil .nil)) (.branch 7291011047 23 23 (.branch 7290908671 16 9 (.branch 7290904063 23 23 .nil .nil) .nil) (.branch 7347219871 1 1 .nil .nil)))
private def block109 : Memo := (.branch 8961991007 23 23 (.branch 8522760703 23 18 (.branch 8522758417 23 23 (.branch 8253357127 23 23 .nil .nil) .nil) (.branch 8588877823 23 23 .nil .nil)) (.branch 9254705297 23 23 (.branch 9253602047 23 23 .nil .nil) (.branch 9358138351 23 23 .nil .nil)))
private def block54 : Memo := (.branch 7348406591 23 23 block108 block109)
private def block110 : Memo := (.branch 9662441471 2 2 (.branch 9488121823 23 23 (.branch 9488112511 23 23 (.branch 9359589247 23 23 .nil .nil) .nil) (.branch 9662103551 23 23 .nil .nil)) (.branch 9662496751 23 23 (.branch 9662459903 8 8 .nil .nil) (.branch 9663663103 23 23 .nil .nil)))
private def block111 : Memo := (.branch 11022615727 16 6 (.branch 11022480823 23 9 (.branch 10556177117 23 23 (.branch 9796632583 23 3 .nil .nil) .nil) (.branch 11022610303 4 4 .nil .nil)) (.branch 12477530047 23 23 (.branch 11022630623 23 23 .nil .nil) (.branch 12781635631 23 23 .nil .nil)))
private def block55 : Memo := (.branch 9720307711 23 6 block110 block111)
private def block27 : Memo := (.branch 9358147583 23 23 block54 block55)
private def block13 : Memo := (.branch 6441664507 16 3 block26 block27)
private def block6 : Memo := (.branch 4159700983 23 23 block12 block13)
private def block112 : Memo := (.branch 12884862973 23 23 (.branch 12882804607 16 12 (.branch 12882796543 23 3 (.branch 12879921631 23 12 .nil .nil) .nil) (.branch 12883310591 23 23 .nil .nil)) (.branch 14495513663 23 3 (.branch 14495464447 23 23 (.branch 12884877307 23 23 .nil .nil) .nil) (.branch 14582021851 4 4 .nil .nil)))
private def block113 : Memo := (.branch 18364481791 1 1 (.branch 17042530303 23 23 (.branch 14696822527 1 1 (.branch 14696822431 16 9 .nil .nil) .nil) (.branch 17043546271 23 23 .nil .nil)) (.branch 18509322323 23 23 (.branch 18509201407 16 16 .nil .nil) (.branch 18509428247 23 23 .nil .nil)))
private def block56 : Memo := (.branch 14696742847 23 23 block112 block113)
private def block114 : Memo := (.branch 18976224991 23 12 (.branch 18719080063 4 4 (.branch 18716000167 23 23 (.branch 18572870143 23 23 .nil .nil) .nil) (.branch 18719105023 23 18 .nil .nil)) (.branch 19324915711 1 1 (.branch 19323748363 23 9 (.branch 18976237303 23 23 .nil .nil) .nil) (.branch 19324919807 2 2 .nil .nil)))
private def block115 : Memo := (.branch 25769730043 23 23 (.branch 24486477823 23 3 (.branch 22045114367 8 3 (.branch 19327351807 23 12 .nil .nil) .nil) (.branch 25766559743 2 2 .nil .nil)) (.branch 25769752831 16 9 (.branch 25769730047 2 2 .nil .nil) (.branch 29388898303 23 23 .nil .nil)))
private def block57 : Memo := (.branch 19327296511 23 9 block114 block115)
private def block28 : Memo := (.branch 18509463551 23 9 block56 block57)
private def block116 : Memo := (.branch 37018644671 23 23 (.branch 33277345663 23 3 (.branch 33273350167 23 23 (.branch 29393485567 23 23 .nil .nil) .nil) (.branch 37018400767 23 23 .nil .nil)) (.branch 37438226431 23 12 (.branch 37432000351 16 16 (.branch 37018927103 23 23 .nil .nil) .nil) (.branch 38352713743 23 23 .nil .nil)))
private def block117 : Memo := (.branch 42224710223 23 23 (.branch 40329023831 23 23 (.branch 39186755071 23 23 (.branch 38883294847 16 16 .nil .nil) .nil) (.branch 41645703167 23 6 .nil .nil)) (.branch 48972951583 23 23 (.branch 42696548351 23 23 .nil .nil) (.branch 49352355967 23 23 .nil .nil)))
private def block58 : Memo := (.branch 38654656511 23 6 block116 block117)
private def block118 : Memo := (.branch 51533242351 1 1 (.branch 51130655167 23 6 (.branch 49910065151 23 23 (.branch 49909858303 23 3 .nil .nil) .nil) (.branch 51136954367 23 23 .nil .nil)) (.branch 51539509183 23 23 (.branch 51539200463 23 18 .nil .nil) (.branch 51539607551 23 23 .nil .nil)))
private def block119 : Memo := (.branch 66537655423 23 23 (.branch 58777796023 23 12 (.branch 57981268991 23 23 (.branch 56147948543 2 2 .nil .nil) .nil) (.branch 66026856991 16 6 .nil .nil)) (.branch 73459424327 23 3 (.branch 68718952447 23 23 .nil .nil) (.branch 74036805631 23 23 .nil .nil)))
private def block59 : Memo := (.branch 55859768191 23 9 block118 block119)
private def block29 : Memo := (.branch 49358181127 23 23 block58 block59)
private def block14 : Memo := (.branch 29390536607 23 23 block28 block29)
private def block120 : Memo := (.branch 76688253247 16 16 (.branch 75903271111 16 16 (.branch 74865180671 23 23 (.branch 74855756267 23 23 .nil .nil) .nil) (.branch 75904950271 16 9 .nil .nil)) (.branch 77309190107 23 23 (.branch 76705431533 23 3 (.branch 76705415167 1 1 .nil .nil) .nil) (.branch 77309312767 23 23 .nil .nil)))
private def block121 : Memo := (.branch 103058112511 4 4 (.branch 85393096703 2 2 (.branch 84449416943 8 8 (.branch 84448231423 23 23 .nil .nil) .nil) (.branch 98704523647 23 6 .nil .nil)) (.branch 103078920187 1 1 (.branch 103078428671 23 23 .nil .nil) (.branch 111055208447 23 23 .nil .nil)))
private def block60 : Memo := (.branch 77766541183 23 23 block120 block121)
private def block122 : Memo := (.branch 137437872127 23 3 (.branch 136348565503 23 3 (.branch 132053714047 1 1 (.branch 112599227263 23 18 .nil .nil) .nil) (.branch 137422045183 4 4 .nil .nil)) (.branch 151809916927 23 3 (.branch 149752901503 23 23 (.branch 149727862783 23 23 .nil .nil) .nil) (.branch 156765068191 23 23 .nil .nil)))
private def block123 : Memo := (.branch 206156853887 23 23 (.branch 204547555327 23 23 (.branch 197432771551 23 9 (.branch 191189141503 23 12 .nil .nil) .nil) (.branch 206116487167 23 23 .nil .nil)) (.branch 206157807103 23 23 (.branch 206156857343 8 8 .nil .nil) (.branch 206158036927 23 23 .nil .nil)))
private def block61 : Memo := (.branch 176361764863 23 23 block122 block123)
private def block30 : Memo := (.branch 111719536237 16 16 block60 block61)
private def block124 : Memo := (.branch 274842779713 23 3 (.branch 272729643007 23 3 (.branch 272696870911 23 23 (.branch 235149160447 23 6 .nil .nil) .nil) (.branch 274842779647 23 6 .nil .nil)) (.branch 313532612461 1 1 (.branch 309198716927 23 12 (.branch 306821660671 23 23 .nil .nil) .nil) (.branch 352724189183 23 3 .nil .nil)))
private def block125 : Memo := (.branch 592302784511 2 2 (.branch 549686607871 23 23 (.branch 412316045311 23 6 (.branch 412266135503 23 23 .nil .nil) .nil) (.branch 592294445023 23 23 .nil .nil)) (.branch 824627417087 23 18 (.branch 824532271103 23 23 .nil .nil) (.branch 824632147967 23 23 .nil .nil)))
private def block62 : Memo := (.branch 399274672127 8 8 block124 block125)
private def block126 : Memo := (.branch 1236933804031 23 23 (.branch 1099503239167 23 23 (.branch 1099376361463 4 4 (.branch 940597813247 23 23 .nil .nil) .nil) (.branch 1184605519871 23 23 .nil .nil)) (.branch 1254128058367 23 12 (.branch 1254122061823 23 23 .nil .nil) (.branch 1567134316543 4 4 .nil .nil)))
private def block127 : Memo := (.branch 8796067856383 23 23 (.branch 3158948052991 23 23 (.branch 2369177779711 23 23 (.branch 2199006445567 23 12 .nil .nil) .nil) (.branch 3298534881791 23 23 .nil .nil)) (.branch 26388279066623 23 3 (.branch 20066086682623 4 4 .nil .nil) (.branch 35184094183423 23 23 .nil .nil)))
private def block63 : Memo := (.branch 2129202942751 23 23 block126 block127)
private def block31 : Memo := (.branch 824633720831 23 23 block62 block63)
private def block15 : Memo := (.branch 206158430111 23 23 block30 block31)
private def block7 : Memo := (.branch 74037848063 23 23 block14 block15)
private def block3 : Memo := (.branch 12784138007 23 3 block6 block7)
private def block1 : Memo := (.branch 1033370333 8 8 block2 block3)
set_option maxRecDepth 6000 in
private theorem valid64 : valid block64=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid65 : valid block65=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid32 : valid block32=true := by
  apply valid_branch (by decide +kernel) valid64 valid65
set_option maxRecDepth 6000 in
private theorem valid66 : valid block66=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid67 : valid block67=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid33 : valid block33=true := by
  apply valid_branch (by decide +kernel) valid66 valid67
set_option maxRecDepth 6000 in
private theorem valid16 : valid block16=true := by
  apply valid_branch (by decide +kernel) valid32 valid33
set_option maxRecDepth 6000 in
private theorem valid68 : valid block68=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid69 : valid block69=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid34 : valid block34=true := by
  apply valid_branch (by decide +kernel) valid68 valid69
set_option maxRecDepth 6000 in
private theorem valid70 : valid block70=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid71 : valid block71=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid35 : valid block35=true := by
  apply valid_branch (by decide +kernel) valid70 valid71
set_option maxRecDepth 6000 in
private theorem valid17 : valid block17=true := by
  apply valid_branch (by decide +kernel) valid34 valid35
set_option maxRecDepth 6000 in
private theorem valid8 : valid block8=true := by
  apply valid_branch (by decide +kernel) valid16 valid17
set_option maxRecDepth 6000 in
private theorem valid72 : valid block72=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid73 : valid block73=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid36 : valid block36=true := by
  apply valid_branch (by decide +kernel) valid72 valid73
set_option maxRecDepth 6000 in
private theorem valid74 : valid block74=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid75 : valid block75=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid37 : valid block37=true := by
  apply valid_branch (by decide +kernel) valid74 valid75
set_option maxRecDepth 6000 in
private theorem valid18 : valid block18=true := by
  apply valid_branch (by decide +kernel) valid36 valid37
set_option maxRecDepth 6000 in
private theorem valid76 : valid block76=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid77 : valid block77=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid38 : valid block38=true := by
  apply valid_branch (by decide +kernel) valid76 valid77
set_option maxRecDepth 6000 in
private theorem valid78 : valid block78=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid79 : valid block79=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid39 : valid block39=true := by
  apply valid_branch (by decide +kernel) valid78 valid79
set_option maxRecDepth 6000 in
private theorem valid19 : valid block19=true := by
  apply valid_branch (by decide +kernel) valid38 valid39
set_option maxRecDepth 6000 in
private theorem valid9 : valid block9=true := by
  apply valid_branch (by decide +kernel) valid18 valid19
set_option maxRecDepth 6000 in
private theorem valid4 : valid block4=true := by
  apply valid_branch (by decide +kernel) valid8 valid9
set_option maxRecDepth 6000 in
private theorem valid80 : valid block80=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid81 : valid block81=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid40 : valid block40=true := by
  apply valid_branch (by decide +kernel) valid80 valid81
set_option maxRecDepth 6000 in
private theorem valid82 : valid block82=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid83 : valid block83=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid41 : valid block41=true := by
  apply valid_branch (by decide +kernel) valid82 valid83
set_option maxRecDepth 6000 in
private theorem valid20 : valid block20=true := by
  apply valid_branch (by decide +kernel) valid40 valid41
set_option maxRecDepth 6000 in
private theorem valid84 : valid block84=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid85 : valid block85=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid42 : valid block42=true := by
  apply valid_branch (by decide +kernel) valid84 valid85
set_option maxRecDepth 6000 in
private theorem valid86 : valid block86=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid87 : valid block87=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid43 : valid block43=true := by
  apply valid_branch (by decide +kernel) valid86 valid87
set_option maxRecDepth 6000 in
private theorem valid21 : valid block21=true := by
  apply valid_branch (by decide +kernel) valid42 valid43
set_option maxRecDepth 6000 in
private theorem valid10 : valid block10=true := by
  apply valid_branch (by decide +kernel) valid20 valid21
set_option maxRecDepth 6000 in
private theorem valid88 : valid block88=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid89 : valid block89=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid44 : valid block44=true := by
  apply valid_branch (by decide +kernel) valid88 valid89
set_option maxRecDepth 6000 in
private theorem valid90 : valid block90=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid91 : valid block91=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid45 : valid block45=true := by
  apply valid_branch (by decide +kernel) valid90 valid91
set_option maxRecDepth 6000 in
private theorem valid22 : valid block22=true := by
  apply valid_branch (by decide +kernel) valid44 valid45
set_option maxRecDepth 6000 in
private theorem valid92 : valid block92=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid93 : valid block93=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid46 : valid block46=true := by
  apply valid_branch (by decide +kernel) valid92 valid93
set_option maxRecDepth 6000 in
private theorem valid94 : valid block94=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid95 : valid block95=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid47 : valid block47=true := by
  apply valid_branch (by decide +kernel) valid94 valid95
set_option maxRecDepth 6000 in
private theorem valid23 : valid block23=true := by
  apply valid_branch (by decide +kernel) valid46 valid47
set_option maxRecDepth 6000 in
private theorem valid11 : valid block11=true := by
  apply valid_branch (by decide +kernel) valid22 valid23
set_option maxRecDepth 6000 in
private theorem valid5 : valid block5=true := by
  apply valid_branch (by decide +kernel) valid10 valid11
set_option maxRecDepth 6000 in
private theorem valid2 : valid block2=true := by
  apply valid_branch (by decide +kernel) valid4 valid5
set_option maxRecDepth 6000 in
private theorem valid96 : valid block96=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid97 : valid block97=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid48 : valid block48=true := by
  apply valid_branch (by decide +kernel) valid96 valid97
set_option maxRecDepth 6000 in
private theorem valid98 : valid block98=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid99 : valid block99=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid49 : valid block49=true := by
  apply valid_branch (by decide +kernel) valid98 valid99
set_option maxRecDepth 6000 in
private theorem valid24 : valid block24=true := by
  apply valid_branch (by decide +kernel) valid48 valid49
set_option maxRecDepth 6000 in
private theorem valid100 : valid block100=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid101 : valid block101=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid50 : valid block50=true := by
  apply valid_branch (by decide +kernel) valid100 valid101
set_option maxRecDepth 6000 in
private theorem valid102 : valid block102=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid103 : valid block103=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid51 : valid block51=true := by
  apply valid_branch (by decide +kernel) valid102 valid103
set_option maxRecDepth 6000 in
private theorem valid25 : valid block25=true := by
  apply valid_branch (by decide +kernel) valid50 valid51
set_option maxRecDepth 6000 in
private theorem valid12 : valid block12=true := by
  apply valid_branch (by decide +kernel) valid24 valid25
set_option maxRecDepth 6000 in
private theorem valid104 : valid block104=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid105 : valid block105=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid52 : valid block52=true := by
  apply valid_branch (by decide +kernel) valid104 valid105
set_option maxRecDepth 6000 in
private theorem valid106 : valid block106=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid107 : valid block107=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid53 : valid block53=true := by
  apply valid_branch (by decide +kernel) valid106 valid107
set_option maxRecDepth 6000 in
private theorem valid26 : valid block26=true := by
  apply valid_branch (by decide +kernel) valid52 valid53
set_option maxRecDepth 6000 in
private theorem valid108 : valid block108=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid109 : valid block109=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid54 : valid block54=true := by
  apply valid_branch (by decide +kernel) valid108 valid109
set_option maxRecDepth 6000 in
private theorem valid110 : valid block110=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid111 : valid block111=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid55 : valid block55=true := by
  apply valid_branch (by decide +kernel) valid110 valid111
set_option maxRecDepth 6000 in
private theorem valid27 : valid block27=true := by
  apply valid_branch (by decide +kernel) valid54 valid55
set_option maxRecDepth 6000 in
private theorem valid13 : valid block13=true := by
  apply valid_branch (by decide +kernel) valid26 valid27
set_option maxRecDepth 6000 in
private theorem valid6 : valid block6=true := by
  apply valid_branch (by decide +kernel) valid12 valid13
set_option maxRecDepth 6000 in
private theorem valid112 : valid block112=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid113 : valid block113=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid56 : valid block56=true := by
  apply valid_branch (by decide +kernel) valid112 valid113
set_option maxRecDepth 6000 in
private theorem valid114 : valid block114=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid115 : valid block115=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid57 : valid block57=true := by
  apply valid_branch (by decide +kernel) valid114 valid115
set_option maxRecDepth 6000 in
private theorem valid28 : valid block28=true := by
  apply valid_branch (by decide +kernel) valid56 valid57
set_option maxRecDepth 6000 in
private theorem valid116 : valid block116=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid117 : valid block117=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid58 : valid block58=true := by
  apply valid_branch (by decide +kernel) valid116 valid117
set_option maxRecDepth 6000 in
private theorem valid118 : valid block118=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid119 : valid block119=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid59 : valid block59=true := by
  apply valid_branch (by decide +kernel) valid118 valid119
set_option maxRecDepth 6000 in
private theorem valid29 : valid block29=true := by
  apply valid_branch (by decide +kernel) valid58 valid59
set_option maxRecDepth 6000 in
private theorem valid14 : valid block14=true := by
  apply valid_branch (by decide +kernel) valid28 valid29
set_option maxRecDepth 6000 in
private theorem valid120 : valid block120=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid121 : valid block121=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid60 : valid block60=true := by
  apply valid_branch (by decide +kernel) valid120 valid121
set_option maxRecDepth 6000 in
private theorem valid122 : valid block122=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid123 : valid block123=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid61 : valid block61=true := by
  apply valid_branch (by decide +kernel) valid122 valid123
set_option maxRecDepth 6000 in
private theorem valid30 : valid block30=true := by
  apply valid_branch (by decide +kernel) valid60 valid61
set_option maxRecDepth 6000 in
private theorem valid124 : valid block124=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid125 : valid block125=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid62 : valid block62=true := by
  apply valid_branch (by decide +kernel) valid124 valid125
set_option maxRecDepth 6000 in
private theorem valid126 : valid block126=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid127 : valid block127=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid63 : valid block63=true := by
  apply valid_branch (by decide +kernel) valid126 valid127
set_option maxRecDepth 6000 in
private theorem valid31 : valid block31=true := by
  apply valid_branch (by decide +kernel) valid62 valid63
set_option maxRecDepth 6000 in
private theorem valid15 : valid block15=true := by
  apply valid_branch (by decide +kernel) valid30 valid31
set_option maxRecDepth 6000 in
private theorem valid7 : valid block7=true := by
  apply valid_branch (by decide +kernel) valid14 valid15
set_option maxRecDepth 6000 in
private theorem valid3 : valid block3=true := by
  apply valid_branch (by decide +kernel) valid6 valid7
set_option maxRecDepth 6000 in
private theorem valid1 : valid block1=true := by
  apply valid_branch (by decide +kernel) valid2 valid3
def table : Memo := block1
theorem table_valid : valid table=true := valid1
end MultiplierTable

def multFloor (s : Node) (p : Nat) : Nat :=
  match MultiplierTable.find p MultiplierTable.table with
  | none => floorReference (!s.parts.isEmpty) p
  | some (u,v) => if s.parts.isEmpty then u else v

theorem multFloor_spec (s : Node) (p : Nat) :
    multFloor s p = floorReference (!s.parts.isEmpty) p := by
  unfold multFloor
  cases e : MultiplierTable.find p MultiplierTable.table with
  | none => rfl
  | some pair =>
    obtain ⟨u,v⟩ := pair
    obtain ⟨hu,hv⟩ := MultiplierTable.find_valid p _ MultiplierTable.table_valid e
    cases t : s.parts.isEmpty <;> simp [t,hu,hv]
def shifted (p t : Nat) := 1 + 2*(t*p-1)/(t+1)
def enabled (s : Node) : Bool := 23 ≤ s.first && s.openPrimes.all (fun p=>23 ≤ p)
def effect (s : Node) (p : Nat) : Nat := if enabled s then shifted p (multFloor s p) else p

private theorem factors_ok (remaining : Bool) : ∀ k : Fin 23, k.val=0 ∨ k.val∈factors remaining ∨
    ∃c : Fin 23, 3 ≤ c.val ∧ c.val.Prime ∧ c.val ∣ k.val ∧ (c.val ≠ 3 ∨ remaining=false) := by
  cases remaining <;> decide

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
theorem multi_pos (s : Node) (p : Nat) : 1 ≤ multFloor s p := by
  rw [multFloor_spec]
  apply default_lo
  intro x hx
  have h := (List.mem_filter.mp hx).1
  cases he : (!s.parts.isEmpty) <;> simp [factors,he] at h <;> omega

private theorem mult_max (s : Node) (p : Nat) : multFloor s p ≤ 23 := by
  rw [multFloor_spec]; exact default_hi _
private theorem first_le {s : Node} {p k : Nat} (mem : k∈factors (!s.parts.isEmpty))
    (h : parentReject (2*k*p-1)=false) : multFloor s p ≤ k := by
  rw [multFloor_spec]
  exact item_hi _ (List.mem_filter.mpr ⟨mem, by simp [h]⟩)

private theorem parent_possible {a s S p} (r : Realizes side a s S) (hp : p∈S) :
    parentReject p=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rcases Bool.or_eq_true_iff.mp h with fixed|bad
  · have incl : (excluded true).toFinset ⊆ (excluded side).toFinset := by cases side <;> decide
    exact Finset.disjoint_left.mp r.fixed (incl (List.mem_toFinset.mpr (List.contains_iff_mem.mp fixed))) hp
  · exact excludesComposite_sound bad (r.state.future _ hp).1

theorem edge_mult {a s S r p} (st : Realizes side a s S) (en : enabled s=true)
    (hr : r∈S) (hp : p∈S) (dv : r∣p+1) : 2*multFloor s r*r  ≤  p+1 := by
  simp only [enabled,Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq,List.all_eq_true] at en
  obtain ⟨lower,old⟩ := en
  obtain ⟨rpr,r5⟩ := st.state.future _ hr
  obtain ⟨ppr,p5⟩ := st.state.future _ hp
  have odd := Nat.odd_iff.mp (ppr.odd_of_ne_two (by omega))
  have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have co := (Nat.coprime_primes Nat.prime_two rpr).mpr (by omega)
  obtain ⟨k,form⟩ := co.mul_dvd_of_dvd_of_dvd even dv
  have kpos : 0  <  k := by by_contra! no; simp [Nat.eq_zero_of_le_zero no] at form
  have mult : multFloor s r  ≤  k := by
    by_cases kbig : 23  ≤  k
    · exact (mult_max s r).trans kbig
    rcases factors_ok (!s.parts.isEmpty) ⟨k,by omega⟩ with zer|good|⟨c,lc,prime,dc,ternary⟩
    · exact False.elim (kpos.ne' zer)
    · apply first_le good
      have e : 2*k*r-1=p := by rw [mul_right_comm,←form]; omega
      rw [e]
      exact parent_possible st hp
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
  · exact shifted_ge hp (multi_pos s _)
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

end OMA.ElevenParentRapid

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

namespace OMA.ElevenParentRapid
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

private theorem apos (p : Nat) : 0 < AW p := by unfold AW; positivity
private theorem bpos {n : Nat} (h : 2 ≤ n) : 0 < BW n :=
  (apos n).trans_le (one_add_le_B h)
private theorem bone {n : Nat} (hn : 2 ≤ n) : 1  ≤  BW n :=
  (le_add_of_nonneg_right (by positivity : 0  ≤  1/(n:ℚ))).trans (one_add_le_B hn)

theorem path_effect {a s S} (r : Realizes side a s S) :
    (∏p∈S,AW p)  ≤  ∏p∈ElevenMinimalRoots.roots S,BW (effect s p) := by
  apply ElevenMinimalRoots.path_roots S (fun p=>BW (effect s p)) r.state.future
  · intro x hx p hp q hq vp vq
    obtain ⟨pr,ge⟩ := r.state.future _ hx
    exact (graph r.state).2.1 p hp q hq x pr (by omega) (by omega) vp vq
  · intro p hp
    have p5 := (r.state.future _ hp).2
    by_cases en : enabled s=true
    · have mp := multi_pos s p
      have step := shifted_cap (p:=p) (by omega) mp
      have h : 2  ≤  2*multFloor s p*p-1 := by rw [Nat.mul_assoc]; have h:=Nat.mul_le_mul_right p mp; omega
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
      have t := multi_pos s x
      have h : 2  ≤  2*multFloor s x*x-1 := by rw [Nat.mul_assoc]; have h:=Nat.mul_le_mul_right x t; omega
      have hB := B_anti h (show 2*multFloor s x*x-1 ≤ p by omega)
      rw [effect,if_pos en]
      exact (mul_le_mul_of_nonneg_left hB (apos _).le).trans (shifted_cap (by omega) t)
    · rw [effect,if_neg en]
      apply B_step (by omega) ordinary

theorem root_old {a s S} (st : Realizes side a s S) {p} (hp : p∈ElevenMinimalRoots.roots S) :
    used p ⊆ s.openPrimes.toFinset := by
  obtain ⟨mem,leaf⟩ := mem_filter.mp hp
  intro c hc
  obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
  exact (mem_union.mp ((graph st.state).1 p mem _ pr c2 c3 dv)).resolve_right fun hh => leaf _ hh dv

set_option maxHeartbeats 1000000 in
theorem owned_forest {a s S} (st : Realizes side a s S) (F : Nat→Nat) (smooth mers : ℚ)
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

end OMA.ElevenParentRapid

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
    rw [rapid_smooth_value vs s C j v (fun p hp=>(bounds _ hp).1) (by omega)]
    simp only [sm,rs,rapid_smooth_tags,r.counts j (mem_Icc.mp jmem).1]
  have jint:=List.prod_toFinset sm (l:=[1,2,3,4,5]) (by decide)
  rw [jset] at jint
  have ws : P.map (fun q=>BW q.2)=s.openPrimes.map (fun r=>BW (F r)) := by
    rw [←hP,List.map_map]
    apply List.map_congr_left
    intro q hq
    simp [hF q hq]
  have sint:=List.prod_toFinset (fun r=>BW (F r)) r.nodup
  have mt:=congrArg Core243Large.Frac.val (rapid_tail_frac x (by omega))
  change val (mersenneTail x)=_ at mt
  unfold upper
  rw [rapid_fold_factor _ (smoothCap vs s C) sm (fun v j hj=>valJ j hj v),←jint]
  rw [rapid_fold_factor _ _ (fun w : Nat×Nat => BW w.2) (fun v w hw=>rapid_inc_val v (by have h:=pos w hw; omega)),
    ws,←sint,mt]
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
    exact ElevenRemainingWeight.rapid_smooth_bound r.state cat (by omega)
      (bounded_cost (r.state.total.le.trans r.small)) sub sm
  · intro R sub h
    apply Core243Large.mersenne_dynamic (x-1) R (fun p hp=>(r.state.future _ (sub hp)).1) h
    intro p hp
    have := lo p (sub hp)
    change x  ≤  p at this
    have hx : 2 ≤ x := hh.1
    omega

end OMA.ElevenParentRapid

/-! The guided prefix and chunk proofs are adapted from the registered
37/23/31 two-and-two certificate. The candidate catalogue may retain
composites, and any rejected candidate must pass a sound compositeness check.
The original cut uses the unshifted weight when the parent estimate is
disabled, including states with an open 19. -/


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
    P.any (fun (r,L)=>(p+1)%r==0 && (L ≤ p || (rich && L ≤ effect s p))))

def failure (s : Node) (scan : Nat) (rich : Bool) (codes : List Nat) (x : Nat) (xs : List Nat) : Bool :=
  let ps:=x::xs
  let P:=getPrices s ps scan codes
  let v:=upper s ps x scan P
  2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold) &&
    valid s ps scan P rich

def run (side : Bool) : Nat→Node→Plan→Bool
  | 0,_,_=>false
  | k+1,s,.node scale rich codes kids=>
    let N:=2^s.twos
    let hi:=ceiling s
    let scan:=max hi (scale*hi)
    if 2*s.denominator ≤ N then true else
    if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ scan+1 then false else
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
    · exact decide_eq_true ((of_decide_eq_true small).trans (effect_ge s (pos _ hp)))
    · exact (Bool.and_eq_true_iff.mp eff).2

private theorem no_failure {side : Bool} {a s S x xs scan rich codes} (r : Realizes side a s S)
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
      then false else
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
    let ps:=pool side s (floor s) scan
    let n:=kids.length
    let suff:=ps.drop n
    (match suff with | []=>true | q::qs=>hi < q || failure s scan rich codes q qs) &&
      n ≤ ps.length && (kids.zip ps).all (fun (t,p)=>checkWith pool side refs k (after s p) t)

abbrev check := checkWith (choicesWith hints)

/-- A table or specialized enumerator can prove the same subtree claim by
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
          simp only [good,Bool.false_eq_true,if_false,Bool.and_eq_true] at h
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

theorem atRoot {side : Bool} {p : Point} {fuel : Nat} {s : Node} (eq : p=(fuel,s)) (done : Closed side p) :
    ∃t,ElevenParentRapid.GuidedFull.run side fuel s t=true := by
  subst p
  exact done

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

/-! Extract a short, exhaustive list of possible minima after a verified tail cut. -/
namespace OMA.Eleven283Prefix
open Finset ElevenCensusReplay ElevenReplayCap ElevenPartitionBridge ElevenReplaySound
  ElevenParentRapid ElevenParentRapid.GuidedFull
private theorem choice_bounds {present s lo hi p} (h : p∈choices present s lo hi) :
    lo ≤ p ∧ p ≤ hi := by
  have raw := (List.mem_filter.mp ((List.mem_insertionSort _).mp h)).1
  have limits : lo-1<p ∧ p≤hi := of_decide_eq_true (List.mem_filter.mp raw).2
  omega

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

private theorem no_failure {side : Bool} {a s S x xs scan rich codes} (r : Realizes side a s S)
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


theorem next_in_prefix {s : Node} {a C n : Nat} {S : Finset Nat} {rich : Bool} {codes : List Nat}
    (real : Realizes true a s S) (ha : 262≤a) (below : 2^s.twos<2*s.denominator)
    (gap : 2^s.twos<threshold*(2*s.denominator-2^s.twos)) (wide : ceiling s≤C)
    (lim : C+1<2^128)
    (cut : (match (choices true s (floor s) C).drop n with
            | []=>true | x::xs=>ceiling s<x || ElevenParentRapid.GuidedFull.failure s C rich codes x xs)=true) :
    ∃p∈(choices true s (floor s) C).take n,p∈S ∧ (∀q∈S,p≤q) ∧ p+1<2^128 := by
  obtain ⟨p,hm,hp,least,short⟩ := next_live real ha below gap (by omega)
  obtain ⟨low,hi⟩ := choice_bounds hm
  have raw := mem_candidates real.state hp least s.openPrimes real.nodup rfl low (hi.trans wide) lim.le
  have mem := choice_mem real hp raw short
  have cat := choices_catalog (present:=true) real.state real.nodup (real.first_two.trans (le_max_left _ _))
    (fun q hq=>low.trans (least q hq)) lim (fun q hq rw bound=>choice_mem real hq rw bound)
  exact ⟨p,take_covers real ha hp least hi wide n _ mem cat cut,hp,least,short⟩

end OMA.Eleven283Prefix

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

private def block128 : Cache := (row 93 16 [3, 4, 7, 10, 15] (row 9 52 [1, 3, 7, 13, 15, 21, 43] (row 3 60 [1, 2, 3, 4, 6, 7, 11, 18, 34, 38, 43, 55] (row 1 62 [1, 2, 3, 5, 7, 13, 17, 19, 31, 61] .nil .nil) .nil) (row 73 47 [7, 11, 19] (row 31 45 [1, 5, 7, 11, 13, 23, 33, 35, 37] .nil .nil) .nil)) (row 279 16 [1, 4, 12] (row 219 41 [7] (row 127 43 [25] .nil .nil) .nil) (row 657 34 [5, 10, 16, 29, 30] (row 381 40 [1, 2, 7, 9, 11, 17, 21, 27] .nil .nil) .nil)))
private def block129 : Cache := (row 6143 36 [2, 8, 12, 14] (row 3967 37 [1, 5, 9, 17] (row 3937 21 [1, 13] (row 1471 43 [13] .nil .nil) .nil) (row 4463 38 [2, 6, 12, 14, 24, 30] (row 4413 35 [4, 22, 23] .nil .nil) .nil)) (row 8191 41 [1, 5, 7, 37, 41] (row 7933 44 [3, 7] (row 7873 38 [3, 11] .nil .nil) .nil) (row 9271 34 [1, 3, 15, 31] .nil .nil)))
private def block64 : Cache := (row 1143 38 [4, 12, 19, 31] block128 block129)
private def block130 : Cache := (row 17851 33 [5, 17] (row 13239 28 [] (row 11903 31 [8, 26] (row 11901 29 [1, 11, 23] .nil .nil) .nil) (row 16381 37 [11] (row 13389 33 [1, 7, 8, 11, 12, 28, 33] .nil .nil) .nil)) (row 18541 35 [7, 9, 13, 15, 17, 23, 27, 29] (row 18429 28 [1, 7, 19, 20] (row 18287 30 [8, 12, 18] .nil .nil) .nil) (row 23619 28 [1, 11, 13, 16] (row 21023 28 [6, 18] .nil .nil) .nil)))
private def block131 : Cache := (row 28029 27 [5, 7, 25] (row 24573 32 [3, 16, 24] (row 24571 38 [5, 23, 35] (row 23801 26 [2, 14] .nil .nil) .nil) (row 27813 29 [15] (row 26777 31 [10] .nil .nil) .nil)) (row 36857 24 [4, 10, 12, 18] (row 35703 17 [2] (row 28031 27 [6, 10, 14] .nil .nil) .nil) (row 45601 14 [7] .nil .nil)))
private def block65 : Cache := (row 23799 32 [3, 5, 13] block130 block131)
private def block32 : Cache := (row 9343 40 [15] block64 block65)
private def block132 : Cache := (row 55623 28 [7, 26] (row 53553 22 [2, 4, 12, 20] (row 49143 31 [3, 23, 24] (row 48767 32 [6, 26] .nil .nil) .nil) (row 55287 28 [1, 4, 26] (row 54861 24 [1, 3, 6, 10] .nil .nil) .nil)) (row 63463 41 [] (row 63069 17 [16] (row 62983 26 [] .nil .nil) .nil) (row 70607 30 [2, 8, 16, 18, 20] (row 63487 24 [] .nil .nil) .nil)))
private def block133 : Cache := (row 74167 27 [13, 21] (row 73713 30 [6, 7, 11, 12, 15, 22] (row 71403 16 [2, 3, 7, 8, 10] (row 71397 30 [5, 9, 17, 20] .nil .nil) .nil) (row 73727 39 [8, 24] (row 73719 26 [3, 13] .nil .nil) .nil)) (row 95203 18 [3, 11] (row 84087 25 [5, 13, 16, 18] (row 83439 26 [4, 23, 25] .nil .nil) .nil) (row 95231 20 [] .nil .nil)))
private def block66 : Cache := (row 70857 23 [20] block132 block133)
private def block134 : Cache := (row 142811 29 [26] (row 110573 23 [2, 4, 14] (row 109721 35 [6, 10] (row 107383 31 [] .nil .nil) .nil) (row 131071 35 [5, 9, 19, 23] (row 126943 32 [7, 11, 15] .nil .nil) .nil)) (row 149503 35 [23] (row 147429 23 [9] (row 146301 26 [1, 5, 11, 19] .nil .nil) .nil) (row 166869 24 [1, 4, 16] .nil .nil)))
private def block135 : Cache := (row 211821 29 [2, 5, 7, 13, 19] (row 190391 25 [18] (row 190389 30 [1, 11, 21, 23, 25, 29] (row 188949 15 [4, 11] .nil .nil) .nil) (row 196583 29 [4, 12, 24] (row 195071 31 [6, 22] .nil .nil) .nil)) (row 221139 27 [3, 7, 12, 19] (row 214211 18 [] (row 214209 15 [3, 4, 7, 12, 13] .nil .nil) .nil) (row 221181 37 [19, 27] .nil .nil)))
private def block67 : Cache := (row 186817 31 [5, 17] block134 block135)
private def block33 : Cache := (row 107127 17 [6, 9, 12, 17] block66 block67)
private def block16 : Cache := (row 47237 15 [4, 8, 10, 14] block32 block33)
private def block136 : Cache := (row 289633 32 [] (row 282427 29 [5] (row 262111 39 [1, 21, 31] (row 253951 29 [1, 5, 7, 17, 25, 27] .nil .nil) .nil) (row 289591 13 [7] (row 285631 31 [1, 3, 7, 13, 17, 23] .nil .nil) .nil)) (row 322149 29 [1, 13] (row 294911 33 [] (row 292601 24 [] .nil .nil) .nil) (row 333737 14 [2, 4] (row 325799 16 [12, 16] .nil .nil) .nil)))
private def block137 : Cache := (row 438903 24 [3, 10, 15, 19] (row 393213 33 [10, 18, 19, 30] (row 393143 28 [28] (row 380829 28 [7] .nil .nil) .nil) (row 438887 13 [] (row 428433 19 [7, 8, 10, 19] .nil .nil) .nil)) (row 448509 28 [8, 9, 23] (row 448439 21 [12, 16] (row 445001 24 [2, 6] .nil .nil) .nil) (row 503809 30 [5] .nil .nil)))
private def block68 : Cache := (row 380777 31 [2, 6, 24] block136 block137)
private def block138 : Cache := (row 566847 12 [5] (row 524287 38 [1, 5, 29] (row 524221 37 [19, 27] (row 507901 23 [19] .nil .nil) .nil) (row 566801 26 [2] (row 560451 26 [1, 3, 5, 13] .nil .nil) .nil)) (row 571223 18 [4, 10] (row 571173 17 [2, 7, 8] (row 571167 30 [1, 9, 10, 13, 25] .nil .nil) .nil) (row 571261 31 [3, 7, 9, 21, 27, 29] (row 571231 27 [15] .nil .nil) .nil)))
private def block139 : Cache := (row 597943 34 [] (row 589711 13 [1, 9] (row 585213 22 [6] (row 579109 30 [1, 3, 9] .nil .nil) .nil) (row 589751 25 [10] (row 589749 24 [5, 8] .nil .nil) .nil)) (row 667503 21 [2, 18] (row 644297 21 [2, 20] (row 635463 24 [6, 10, 16, 20, 24] .nil .nil) .nil) (row 672767 24 [2, 24] .nil .nil)))
private def block69 : Cache := (row 574729 32 [1, 13, 17, 19, 25] block138 block139)
private def block34 : Cache := (row 507811 31 [5, 19, 29] block68 block69)
private def block140 : Cache := (row 786333 25 [7, 15, 22] (row 780161 22 [2, 6] (row 761701 18 [] (row 761623 27 [7] .nil .nil) .nil) (row 786271 33 [11, 17, 25] (row 780287 29 [8, 18] .nil .nil) .nil)) (row 847283 26 [8, 20] (row 847281 22 [5, 14] (row 786431 36 [] .nil .nil) .nil) (row 856893 23 [4, 7, 10] (row 856847 18 [4, 12, 14] .nil .nil) .nil)))
private def block141 : Cache := (row 1015423 31 [3] (row 896927 19 [2] (row 890003 23 [4, 6, 10] (row 884733 25 [4, 19, 20] .nil .nil) .nil) (row 1007491 27 [7, 21] (row 966447 19 [5, 16, 17] .nil .nil) .nil)) (row 1048573 40 [11, 23] (row 1048447 32 [1, 13, 17] (row 1040257 28 [17] .nil .nil) .nil) (row 1120901 23 [6, 18, 22] .nil .nil)))
private def block70 : Cache := (row 884591 14 [14] block140 block141)
private def block142 : Cache := (row 1179639 28 [24] (row 1149457 20 [] (row 1142487 22 [4, 5, 12, 18] (row 1142333 28 [4, 12, 28] .nil .nil) .nil) (row 1179421 18 [1, 5] (row 1158217 24 [] .nil .nil) .nil)) (row 1334951 18 [] (row 1195813 31 [7, 23] (row 1186561 24 [13, 17, 23] .nil .nil) .nil) (row 1335003 16 [3, 6, 16] .nil .nil)))
private def block143 : Cache := (row 1523107 28 [] (row 1345527 19 [1, 2, 8, 10, 14, 17] (row 1345471 17 [17] (row 1345317 19 [4] .nil .nil) .nil) (row 1511681 20 [6] (row 1511427 15 [1, 14] .nil .nil) .nil)) (row 1572861 29 [1, 9, 11, 19, 25] (row 1572663 25 [20, 22] (row 1572607 30 [13] .nil .nil) .nil) (row 1681353 18 [10, 16] .nil .nil)))
private def block71 : Cache := (row 1335023 16 [] block142 block143)
private def block35 : Cache := (row 1142331 17 [] block70 block71)
private def block17 : Cache := (row 761567 28 [6] block34 block35)
private def block8 : Cache := (row 222501 26 [1, 2, 3, 5, 9, 13, 21] block16 block17)
private def block144 : Cache := (row 1724187 15 [4, 5, 6, 8, 9] (row 1713693 18 [10] (row 1713671 19 [] (row 1713519 16 [] .nil .nil) .nil) (row 1713791 17 [] (row 1713783 24 [11, 23] .nil .nil) .nil)) (row 1769111 19 [] (row 1755639 17 [9] (row 1737327 19 [17] .nil .nil) .nil) (row 1769247 15 [12] (row 1769167 23 [5, 13] .nil .nil) .nil)))
private def block145 : Cache := (row 1932891 12 [7, 9] (row 1793683 26 [3, 11] (row 1780007 24 [12, 22] (row 1780003 17 [7] .nil .nil) .nil) (row 1793983 16 [3] (row 1793829 21 [1, 3, 16] .nil .nil) .nil)) (row 2080387 22 [5, 13] (row 2031103 26 [3] (row 2018301 20 [1, 2, 17] .nil .nil) .nil) (row 2096893 32 [] .nil .nil)))
private def block72 : Cache := (row 1769253 16 [] block144 block145)
private def block146 : Cache := (row 2285559 20 [7, 12, 13] (row 2284701 17 [1, 2, 3, 7, 9, 13] (row 2284691 17 [14] (row 2267203 15 [] .nil .nil) .nil) (row 2285047 20 [13] (row 2284703 20 [4, 16] .nil .nil) .nil)) (row 2358813 18 [4, 6, 15] (row 2340861 17 [2, 9] (row 2340483 19 [2, 7, 10, 16] .nil .nil) .nil) (row 2358999 25 [1, 4, 5, 12, 13, 17, 24] (row 2358911 18 [] .nil .nil) .nil)))
private def block147 : Cache := (row 2670009 14 [1, 5, 9] (row 2577187 19 [] (row 2541843 20 [4, 11] (row 2373247 20 [1] .nil .nil) .nil) (row 2669921 17 [] (row 2633409 15 [3, 12] .nil .nil) .nil)) (row 2691053 24 [2, 20] (row 2690783 26 [24] (row 2670011 16 [10, 14] .nil .nil) .nil) (row 2691067 26 [5, 13] .nil .nil)))
private def block73 : Cache := (row 2359293 25 [2, 3, 7, 10, 14] block146 block147)
private def block36 : Cache := (row 2267077 9 [] block72 block73)
private def block148 : Cache := (row 3120771 17 [3, 11, 13, 14] (row 3047167 20 [5] (row 3046269 25 [24] (row 3022727 19 [4, 16] .nil .nil) .nil) (row 3120643 23 [] (row 3120517 16 [1] .nil .nil) .nil)) (row 3145341 30 [1, 7, 18, 21] (row 3145327 23 [9] (row 3121087 25 [] .nil .nil) .nil) (row 3145721 23 [6] (row 3145719 39 [1, 11, 13] .nil .nil) .nil)))
private def block149 : Cache := (row 3511223 17 [6] (row 3427583 17 [4] (row 3426999 21 [1, 4, 7, 21] (row 3426993 10 [] .nil .nil) .nil) (row 3511103 16 [2, 16] (row 3474651 17 [2] .nil .nil) .nil)) (row 3559991 17 [10] (row 3559683 17 [] (row 3538287 15 [5, 12] .nil .nil) .nil) (row 3587439 15 [15] .nil .nil)))
private def block74 : Cache := (row 3362703 20 [4, 10] block148 block149)
private def block150 : Cache := (row 4036601 15 [] (row 4005009 14 [5] (row 3587711 21 [] (row 3587707 29 [5, 17] .nil .nil) .nil) (row 4036413 11 [] (row 4005069 13 [1, 12, 13] .nil .nil) .nil)) (row 4569321 26 [2, 26] (row 4483607 28 [16, 18, 24] (row 4194271 32 [3, 15] .nil .nil) .nil) (row 4570087 19 [5] .nil .nil)))
private def block151 : Cache := (row 4717631 25 [] (row 4681471 24 [9, 15, 17] (row 4632871 22 [1, 3, 15, 19, 21] (row 4632799 31 [] .nil .nil) .nil) (row 4681727 29 [4, 14, 16] (row 4681631 15 [2, 10] .nil .nil) .nil)) (row 4717997 29 [12] (row 4717989 19 [1, 4, 5, 11, 17] (row 4717821 21 [1, 9, 13] .nil .nil) .nil) (row 4718583 26 [3, 4, 19] .nil .nil)))
private def block75 : Cache := (row 4597759 17 [1, 7, 9] block150 block151)
private def block37 : Cache := (row 3587657 19 [6, 12] block74 block75)
private def block18 : Cache := (row 3022473 18 [] block36 block37)
private def block152 : Cache := (row 5340021 16 [2] (row 5307333 18 [7, 10] (row 5211981 18 [1, 2, 13, 14] (row 5154311 23 [14] .nil .nil) .nil) (row 5340017 16 [12] (row 5340009 13 [7, 12] .nil .nil) .nil)) (row 5382071 22 [18] (row 5381487 18 [6, 12, 14] (row 5381049 22 [1, 15] .nil .nil) .nil) (row 5835457 19 [] (row 5382107 17 [] .nil .nil) .nil)))
private def block153 : Cache := (row 6291437 34 [6, 10, 18] (row 6241161 18 [1, 3, 9, 18] (row 6241033 26 [] (row 6093309 21 [7, 11, 13, 17] .nil .nil) .nil) (row 6290681 27 [26] (row 6290679 26 [1, 9, 11, 24] .nil .nil) .nil)) (row 6853997 18 [2, 6, 14] (row 6778271 19 [14] (row 6565073 25 [6, 8] .nil .nil) .nil) (row 6854103 14 [8] .nil .nil)))
private def block76 : Cache := (row 5978143 31 [7] block152 block153)
private def block154 : Cache := (row 7119741 17 [6, 13] (row 7022583 16 [] (row 7022143 14 [] (row 6855141 16 [9] .nil .nil) .nil) (row 7077879 21 [3, 5] (row 7076439 18 [1, 9, 11] .nil .nil) .nil)) (row 7625547 16 [2, 4, 8, 14] (row 7120031 23 [22] (row 7119743 17 [2, 16] .nil .nil) .nil) (row 7731561 17 [3] .nil .nil)))
private def block155 : Cache := (row 8073201 15 [1, 2, 5, 11, 14] (row 8072343 9 [] (row 8059801 27 [] (row 8010033 10 [2, 6] .nil .nil) .nil) (row 8073159 12 [3, 4, 7, 12] (row 8072349 14 [3, 4] .nil .nil) .nil)) (row 8126431 14 [1, 3, 5] (row 8123383 26 [] (row 8073203 17 [2, 4, 8, 12] .nil .nil) .nil) (row 8967089 21 [4, 8, 16] .nil .nil)))
private def block77 : Cache := (row 8010027 16 [9, 14] block154 block155)
private def block38 : Cache := (row 6854109 15 [1, 5, 9] block76 block77)
private def block156 : Cache := (row 9361929 13 [8, 13] (row 9138807 15 [2, 6, 8] (row 9067419 17 [9, 15] (row 9037663 22 [] .nil .nil) .nil) (row 9266839 18 [7] (row 9265741 24 [3, 13, 15] .nil .nil) .nil)) (row 9363261 20 [3, 10, 14] (row 9362313 17 [7, 12, 15] (row 9361931 22 [6, 14, 18] .nil .nil) .nil) (row 9363443 16 [16] (row 9363329 21 [20] .nil .nil) .nil)))
private def block157 : Cache := (row 9437163 18 [2, 8] (row 9435981 15 [10] (row 9435977 15 [2, 8] (row 9435641 14 [] .nil .nil) .nil) (row 9437157 31 [1, 16] (row 9436023 20 [4, 16, 19] .nil .nil) .nil)) (row 9568183 27 [] (row 9492991 20 [15] (row 9437171 23 [10] .nil .nil) .nil) (row 10088109 12 [1] .nil .nil)))
private def block78 : Cache := (row 9435263 19 [6, 8, 12, 16] block156 block157)
private def block158 : Cache := (row 10763133 20 [6, 7, 14, 16] (row 10680023 15 [2] (row 10679049 14 [5, 8, 12] (row 10423961 10 [] .nil .nil) .nil) (row 10762971 18 [3] (row 10762097 20 [10, 12] .nil .nil) .nil)) (row 11669443 17 [3] (row 11581183 17 [15] (row 10764211 20 [5] .nil .nil) .nil) (row 12048961 28 [1, 17, 19] .nil .nil)))
private def block159 : Cache := (row 13707963 15 [8] (row 12582813 22 [7, 8, 18] (row 12581357 25 [20] (row 12484543 23 [] .nil .nil) .nil) (row 13637641 24 [] (row 13450821 13 [3, 11] .nil .nil) .nil)) (row 13710261 14 [10] (row 13709551 13 [1] (row 13708217 16 [4, 12, 16] .nil .nil) .nil) (row 13710287 16 [2, 4, 8, 14] .nil .nil)))
private def block79 : Cache := (row 12050431 38 [1] block158 block159)
private def block39 : Cache := (row 10423953 16 [14] block78 block79)
private def block19 : Cache := (row 9036353 17 [6] block38 block39)
private def block9 : Cache := (row 4746493 26 [7] block18 block19)
private def block4 : Cache := (row 1700403 21 [6] block8 block9)
private def block160 : Cache := (row 14045181 18 [6, 9] (row 13898603 16 [2, 4, 14] (row 13898543 14 [10] (row 13898397 19 [1, 9] .nil .nil) .nil) (row 14044413 17 [6, 8] (row 13898613 17 [8] .nil .nil) .nil)) (row 14153991 15 [5, 7, 9, 15] (row 14153463 8 [] (row 14152877 15 [12] .nil .nil) .nil) (row 14239479 18 [] (row 14155727 25 [10] .nil .nil) .nil)))
private def block161 : Cache := (row 15462933 16 [2, 8] (row 14350559 23 [] (row 14349463 19 [] (row 14240183 15 [] .nil .nil) .nil) (row 14351863 16 [] (row 14350631 14 [] .nil .nil) .nil)) (row 16121761 15 [9] (row 16020063 16 [6, 10, 11] (row 16020027 13 [] .nil .nil) .nil) (row 16121887 16 [1, 9, 13] .nil .nil)))
private def block80 : Cache := (row 14240047 19 [9] block160 block161)
private def block162 : Cache := (row 16252861 16 [] (row 16146401 12 [2] (row 16146321 10 [3] (row 16146213 17 [12] .nil .nil) .nil) (row 16248823 29 [] (row 16248703 20 [7] .nil .nil) .nil)) (row 17506371 15 [13] (row 16777183 31 [] (row 16646017 22 [1, 9] .nil .nil) .nil) (row 17934429 28 [28] (row 17509313 14 [10, 14] .nil .nil) .nil)))
private def block163 : Cache := (row 18280447 18 [1, 17] (row 18277327 23 [1, 13] (row 18277283 14 [8, 10] (row 18075391 24 [11, 19] .nil .nil) .nil) (row 18279927 19 [5, 13] (row 18279791 11 [] .nil .nil) .nil)) (row 18872037 24 [1, 12] (row 18871967 17 [4, 10, 12] (row 18726523 15 [3, 11, 15] .nil .nil) .nil) (row 18872043 21 [14] .nil .nil)))
private def block81 : Cache := (row 17934431 17 [6] block162 block163)
private def block40 : Cache := (row 16123903 27 [] block80 block81)
private def block164 : Cache := (row 19134103 21 [7] (row 18874343 21 [] (row 18874313 22 [2, 6, 10, 16] (row 18874311 18 [11, 14] .nil .nil) .nil) (row 18986881 21 [3] (row 18874367 29 [2, 10] .nil .nil) .nil)) (row 20847923 8 [2, 6] (row 20617171 23 [1, 19] (row 19695219 22 [1, 9] .nil .nil) .nil) (row 21359223 16 [2, 8, 14] (row 20851063 15 [] .nil .nil) .nil)))
private def block165 : Cache := (row 24100861 32 [17] (row 21528503 27 [22] (row 21525071 13 [] (row 21360093 13 [6] .nil .nil) .nil) (row 24097921 19 [] (row 24096451 19 [13, 19] .nil .nil) .nil)) (row 24369727 21 [] (row 24179657 15 [6, 8] (row 24179403 21 [2, 4] .nil .nil) .nil) (row 24370149 19 [11] .nil .nil)))
private def block82 : Cache := (row 21360083 11 [] block164 block165)
private def block166 : Cache := (row 26901267 15 [14] (row 25161727 28 [] (row 24966167 15 [4, 10] (row 24966041 17 [] .nil .nil) .nil) (row 26900177 18 [10, 14] (row 26258821 15 [5, 13] .nil .nil) .nil)) (row 27112991 23 [2, 6] (row 27112989 15 [] (row 27109059 10 [3, 4, 7] .nil .nil) .nil) (row 27113087 14 [] .nil .nil)))
private def block167 : Cache := (row 27796793 14 [4, 6, 10] (row 27419101 19 [5, 19] (row 27416209 15 [] (row 27415987 21 [] .nil .nil) .nil) (row 27796721 25 [] (row 27424503 13 [10] .nil .nil) .nil)) (row 28089987 14 [] (row 28089783 19 [2, 11] (row 27797223 17 [7, 8] .nil .nil) .nil) (row 28305791 19 [6, 14] .nil .nil)))
private def block83 : Cache := (row 27273811 21 [3] block166 block167)
private def block41 : Cache := (row 24373247 11 [2] block82 block83)
private def block20 : Cache := (row 18874111 29 [5] block40 block41)
private def block168 : Cache := (row 28703743 18 [11] (row 28478971 14 [1] (row 28311489 13 [9] (row 28307943 11 [4, 10] .nil .nil) .nil) (row 28480063 18 [] (row 28478973 17 [12, 14] .nil .nil) .nil)) (row 32039919 9 [3, 9] (row 30924833 17 [] (row 28704549 18 [5, 15, 17] .nil .nil) .nil) (row 32292633 10 [3] (row 32289363 13 [] .nil .nil) .nil)))
private def block169 : Cache := (row 35008329 14 [7, 12] (row 33548287 28 [] (row 33292033 29 [23] (row 33288097 20 [] .nil .nil) .nil) (row 34743549 11 [] (row 33554167 26 [5] .nil .nil) .nil)) (row 36143941 22 [5] (row 35868229 16 [7] (row 35011271 11 [] .nil .nil) .nil) (row 36146883 21 [4, 8] .nil .nil)))
private def block84 : Cache := (row 32505727 12 [] block168 block169)
private def block170 : Cache := (row 36560767 22 [5] (row 36555227 14 [12] (row 36554653 19 [] (row 36275137 15 [1, 5, 9, 13] .nil .nil) .nil) (row 36555263 14 [4] (row 36555247 16 [] .nil .nil) .nil)) (row 37063681 11 [] (row 37062967 20 [] (row 36560893 19 [7] .nil .nil) .nil) (row 37453631 12 [] (row 37453629 13 [] .nil .nil) .nil)))
private def block171 : Cache := (row 37744073 21 [14] (row 37743907 15 [9] (row 37741567 22 [] (row 37741007 19 [2] .nil .nil) .nil) (row 37744071 14 [11, 14] (row 37743983 20 [8, 14] .nil .nil) .nil)) (row 37748663 19 [16] (row 37748651 13 [2] (row 37748439 23 [16] .nil .nil) .nil) (row 38268133 20 [] .nil .nil)))
private def block85 : Cache := (row 37453697 23 [2] block170 block171)
private def block42 : Cache := (row 36151293 37 [2, 11, 14, 24] block84 block85)
private def block172 : Cache := (row 41230659 11 [5] (row 40669487 20 [16] (row 40352463 12 [3] (row 38273023 30 [19, 23] .nil .nil) .nil) (row 40912923 17 [7, 12] (row 40669631 16 [] .nil .nil) .nil)) (row 41695191 18 [1, 2] (row 41234341 15 [] (row 41233601 15 [] .nil .nil) .nil) (row 41702053 23 [19] (row 41695839 17 [11] .nil .nil) .nil)))
private def block173 : Cache := (row 46388799 15 [7, 9, 12] (row 42720549 10 [8] (row 42720141 10 [1] (row 42718437 17 [10] .nil .nil) .nil) (row 43057151 16 [] (row 43051823 16 [] .nil .nil) .nil)) (row 48371709 19 [1, 8] (row 48363839 20 [20] (row 48358679 11 [] .nil .nil) .nil) (row 48371711 16 [] .nil .nil)))
private def block86 : Cache := (row 42467181 12 [1, 10] block172 block173)
private def block174 : Cache := (row 49938051 18 [6] (row 48746469 18 [] (row 48746111 18 [2] (row 48746109 17 [7] .nil .nil) .nil) (row 49930303 17 [] (row 49929161 12 [] .nil .nil) .nil)) (row 50331549 26 [1, 16, 24, 25] (row 50317313 12 [] (row 49938431 24 [] .nil .nil) .nil) (row 53803287 17 [1, 10] .nil .nil)))
private def block175 : Cache := (row 55594391 11 [10] (row 54831983 17 [6, 8, 12] (row 54831981 20 [10] (row 54226173 14 [4, 14] .nil .nil) .nil) (row 54841341 16 [10] (row 54841147 13 [] .nil .nil) .nil)) (row 56622333 20 [3, 6, 10, 19] (row 56616129 16 [15] (row 56169297 14 [1, 9, 12] .nil .nil) .nil) (row 56622933 29 [6, 16] .nil .nil)))
private def block87 : Cache := (row 53803293 15 [3, 7, 11, 15] block174 block175)
private def block43 : Cache := (row 48740287 18 [1] block86 block87)
private def block21 : Cache := (row 38272951 26 [5, 7, 15, 21, 25] block42 block43)
private def block10 : Cache := (row 28307931 10 [] block20 block21)
private def block176 : Cache := (row 56960951 16 [6] (row 56951753 14 [2, 4] (row 56623101 18 [6] (row 56623031 17 [] .nil .nil) .nil) (row 56960643 16 [] (row 56960191 17 [] .nil .nil) .nil)) (row 57402309 19 [3, 11, 19] (row 57397783 23 [3] (row 57394049 20 [16] .nil .nil) .nil) (row 61851513 12 [6, 12] (row 57409463 21 [2, 8, 12] .nil .nil) .nil)))
private def block177 : Cache := (row 65011447 13 [5, 9] (row 64585509 12 [] (row 64503427 11 [1] (row 64487743 19 [19] .nil .nil) .nil) (row 64983427 13 [13] (row 64979203 17 [15] .nil .nil) .nil)) (row 66584449 23 [23] (row 66576067 23 [5] (row 66572383 12 [] .nil .nil) .nil) (row 67108351 34 [3, 15] .nil .nil)))
private def block88 : Cache := (row 61851659 20 [16] block176 block177)
private def block178 : Cache := (row 72538971 9 [2, 7] (row 72293763 15 [] (row 72289353 13 [] (row 71737663 14 [11] .nil .nil) .nil) (row 72538209 17 [1, 4, 7, 15] (row 72302583 23 [14, 18] .nil .nil) .nil)) (row 73109181 17 [7] (row 72550147 19 [] (row 72546337 20 [] .nil .nil) .nil) (row 73110447 20 [14] (row 73110143 12 [10] .nil .nil) .nil)))
private def block179 : Cache := (row 74898377 12 [2] (row 73557439 20 [11] (row 73546843 16 [] (row 73121791 16 [7] .nil .nil) .nil) (row 74125927 23 [5] (row 74125879 21 [3, 7] .nil .nil) .nil)) (row 74907631 25 [5, 11] (row 74906087 15 [] (row 74903551 21 [] .nil .nil) .nil) (row 75485181 23 [] .nil .nil)))
private def block89 : Cache := (row 73121407 19 [1] block178 block179)
private def block44 : Cache := (row 71736257 16 [4, 8] block88 block89)
private def block180 : Cache := (row 76528513 19 [3, 19] (row 75497327 20 [2, 20] (row 75497251 15 [] (row 75487967 13 [] .nil .nil) .nil) (row 75938761 16 [9] (row 75497467 29 [] .nil .nil) .nil)) (row 80703801 17 [1, 3, 7, 15, 17] (row 76545829 26 [3, 15, 19] (row 76536631 20 [9] .nil .nil) .nil) (row 81821433 12 [] (row 81338967 14 [6, 10] .nil .nil) .nil)))
private def block181 : Cache := (row 84917373 13 [10] (row 83390381 13 [2] (row 83390309 14 [4] (row 81825773 17 [] .nil .nil) .nil) (row 84917367 15 [4] (row 83391669 10 [5] .nil .nil) .nil)) (row 85440189 13 [1] (row 85436919 10 [1, 8] (row 84934539 12 [3, 5] .nil .nil) .nil) (row 85440191 10 [6] .nil .nil)))
private def block90 : Cache := (row 81825719 14 [4] block180 block181)
private def block182 : Cache := (row 96717611 13 [] (row 92647993 15 [11] (row 86114143 22 [7, 11] (row 86113647 10 [5] .nil .nil) .nil) (row 93355543 19 [] (row 93354073 25 [11, 19] .nil .nil) .nil)) (row 97480573 17 [] (row 96747583 14 [3] (row 96719009 14 [] .nil .nil) .nil) (row 97487743 15 [] .nil .nil)))
private def block183 : Cache := (row 100628483 10 [] (row 99864291 15 [3, 6] (row 99856417 14 [] (row 97509343 19 [11] .nil .nil) .nil) (row 99876737 23 [] (row 99876099 23 [11, 13, 20] .nil .nil) .nil)) (row 100650623 19 [4, 6, 18] (row 100646911 23 [7] (row 100644861 16 [6] .nil .nil) .nil) (row 100662501 20 [1, 3, 15, 18] .nil .nil)))
private def block91 : Cache := (row 97497473 15 [6, 8] block182 block183)
private def block45 : Cache := (row 85441409 13 [] block90 block91)
private def block22 : Cache := (row 75487823 12 [12] block44 block45)
private def block184 : Cache := (row 108440649 10 [1, 9] (row 107604687 12 [4] (row 105024987 14 [12] (row 104230647 10 [4, 10] .nil .nil) .nil) (row 108431823 13 [] (row 107604941 13 [] .nil .nil) .nil)) (row 108453879 27 [3] (row 108452417 18 [6] (row 108451963 14 [] .nil .nil) .nil) (row 109099657 13 [] (row 108825411 11 [] .nil .nil) .nil)))
private def block185 : Cache := (row 111188901 15 [1, 13] (row 109682303 14 [4] (row 109682301 20 [5, 10] (row 109665741 12 [1, 2, 6, 9] .nil .nil) .nil) (row 111186811 16 [] (row 109682679 16 [8] .nil .nil) .nil)) (row 112360887 11 [1] (row 112359131 13 [2] (row 111209729 11 [] .nil .nil) .nil) (row 112361091 11 [11] .nil .nil)))
private def block92 : Cache := (row 109663959 14 [5, 8] block184 block185)
private def block186 : Cache := (row 114804399 15 [8] (row 113909729 10 [] (row 113245989 11 [4, 8, 9] (row 113232219 8 [1] .nil .nil) .nil) (row 114800311 17 [1, 17] (row 113920511 13 [2, 6] .nil .nil) .nil)) (row 114818853 22 [3, 6] (row 114818303 16 [4, 8] (row 114806623 16 [11] .nil .nil) .nil) (row 114819069 20 [13, 17] .nil .nil)))
private def block187 : Cache := (row 128967613 24 [15] (row 128160423 8 [3, 8] (row 125106159 18 [] (row 123691977 14 [2, 4, 5, 6, 10, 13] .nil .nil) .nil) (row 128958847 19 [5] (row 128958721 15 [1, 5, 13] .nil .nil) .nil)) (row 133168771 19 [11] (row 133152769 21 [5, 11] (row 129171453 8 [7] .nil .nil) .nil) (row 143473423 15 [3] .nil .nil)))
private def block93 : Cache := (row 122738769 12 [9, 12] block186 block187)
private def block46 : Cache := (row 113232213 11 [6] block92 block93)
private def block188 : Cache := (row 146242813 18 [7] (row 145115127 17 [10, 16] (row 145076417 11 [4, 6] (row 145076291 14 [6] .nil .nil) .nil) (row 146242783 18 [11] (row 146238327 11 [5] .nil .nil) .nil)) (row 149812183 15 [7, 15] (row 149790909 14 [13] (row 147093559 17 [] .nil .nil) .nil) (row 149814787 14 [] (row 149814153 10 [3] .nil .nil) .nil)))
private def block189 : Cache := (row 151895047 22 [] (row 150976367 19 [] (row 150975647 24 [2, 20] (row 150964223 19 [6] .nil .nil) .nil) (row 151887871 19 [1, 19] (row 150994647 22 [2, 21] .nil .nil) .nil)) (row 162678519 16 [] (row 153073189 21 [5] (row 153047683 23 [] .nil .nil) .nil) (row 166780763 10 [6, 10] .nil .nil)))
private def block94 : Cache := (row 149815293 14 [] block188 block189)
private def block190 : Cache := (row 172206927 13 [5, 8] (row 170855259 12 [] (row 169869087 15 [] (row 166808431 14 [5, 7] .nil .nil) .nil) (row 170882853 8 [] (row 170881929 12 [7] .nil .nil) .nil)) (row 192805441 16 [3, 5] (row 186733153 16 [3] (row 172228389 16 [11] .nil .nil) .nil) (row 193434589 15 [11] .nil .nil)))
private def block191 : Cache := (row 199721089 18 [5] (row 194975743 16 [3] (row 194961407 16 [6] (row 194937609 10 [7] .nil .nil) .nil) (row 194984443 10 [] (row 194983043 10 [] .nil .nil) .nil)) (row 199753471 19 [13, 19] (row 199753347 17 [2, 17] (row 199728201 17 [1, 13] .nil .nil) .nil) (row 201325001 16 [2] .nil .nil)))
private def block95 : Cache := (row 193447483 9 [7] block190 block191)
private def block47 : Cache := (row 166783319 11 [8] block94 block95)
private def block23 : Cache := (row 144605171 17 [] block46 block47)
private def block11 : Cache := (row 100663097 23 [8, 12] block22 block23)
private def block5 : Cache := (row 56622939 17 [9] block10 block11)
private def block2 : Cache := (row 13743553 18 [7] block4 block5)
private def block192 : Cache := (row 219327543 13 [2, 4] (row 216904447 15 [] (row 216881289 10 [] (row 201326143 21 [] .nil .nil) .nil) (row 217650441 15 [1, 10] (row 216907749 28 [1, 13, 21] .nil .nil) .nil)) (row 219918913 21 [] (row 219364221 12 [2, 9, 11] (row 219331471 12 [1] .nil .nil) .nil) (row 222377637 15 [1, 8] (row 222372743 9 [2] .nil .nil) .nil)))
private def block193 : Cache := (row 226492127 15 [] (row 226464437 12 [6] (row 226455543 10 [4, 8] (row 224722893 19 [7] .nil .nil) .nil) (row 226491981 11 [7] (row 226491753 11 [7] .nil .nil) .nil)) (row 227807011 12 [1, 5] (row 227806939 11 [5] (row 226492401 19 [1, 6] .nil .nil) .nil) (row 227816283 10 [3, 10] .nil .nil)))
private def block96 : Cache := (row 222377781 18 [] block192 block193)
private def block194 : Cache := (row 229636607 20 [6, 8, 14] (row 229600621 16 [1, 5, 15] (row 229566853 18 [] (row 227840383 17 [11] .nil .nil) .nil) (row 229609893 15 [] (row 229608871 8 [1] .nil .nil) .nil)) (row 229637851 24 [1] (row 229637633 13 [2] (row 229637487 16 [16] .nil .nil) .nil) (row 256320567 14 [2, 12] (row 250170927 11 [2, 5] .nil .nil) .nil)))
private def block195 : Cache := (row 266305411 21 [1, 17, 19] (row 258342429 17 [4] (row 257950081 15 [] (row 257917441 17 [9, 15, 17] .nil .nil) .nil) (row 260045791 11 [5, 9, 11] (row 259979263 24 [7, 19] .nil .nil) .nil)) (row 280066629 10 [] (row 280065161 14 [] (row 280062219 18 [4, 5] .nil .nil) .nil) (row 286949441 13 [] .nil .nil)))
private def block97 : Cache := (row 256324227 11 [2, 9] block194 block195)
private def block48 : Cache := (row 227839351 12 [1, 9] block96 block97)
private def block196 : Cache := (row 292485631 17 [9] (row 292437503 15 [2, 4, 10, 14] (row 292417231 11 [7] (row 290200969 12 [1] .nil .nil) .nil) (row 292475009 13 [4] (row 292468613 16 [2, 4] .nil .nil) .nil)) (row 299593507 13 [] (row 299592873 12 [2, 4] (row 296503807 16 [5] .nil .nil) .nil) (row 299630211 16 [5] (row 299628297 10 [8] .nil .nil) .nil)))
private def block197 : Cache := (row 301989307 13 [] (row 301951869 10 [] (row 301940733 17 [4, 10] (row 301934583 15 [] .nil .nil) .nil) (row 301989291 12 [] (row 301987503 14 [4, 14] .nil .nil) .nil)) (row 303775741 17 [3, 7, 11, 17] (row 303720121 14 [] (row 301989503 16 [8] .nil .nil) .nil) (row 303792127 20 [] .nil .nil)))
private def block98 : Cache := (row 301928447 16 [4] block196 block197)
private def block198 : Cache := (row 327303311 9 [] (row 325295469 11 [] (row 322814061 11 [2, 3] (row 306181783 21 [] .nil .nil) .nil) (row 327302749 11 [] (row 325357251 12 [] .nil .nil) .nil)) (row 341747383 14 [] (row 341729441 9 [] (row 333616351 10 [3] .nil .nil) .nil) (row 341765509 9 [] .nil .nil)))
private def block199 : Cache := (row 344457207 15 [2, 5, 14] (row 344454751 10 [5] (row 344413781 15 [10] (row 344413197 12 [1] .nil .nil) .nil) (row 344456559 12 [5] (row 344454911 15 [2, 6, 10] .nil .nil) .nil)) (row 386870447 12 [2] (row 385565281 13 [3, 7, 13] (row 373561921 13 [7] .nil .nil) .nil) (row 386876163 10 [6] .nil .nil)))
private def block99 : Cache := (row 341766071 12 [] block198 block199)
private def block49 : Cache := (row 306151423 20 [] block98 block99)
private def block24 : Cache := (row 289173593 11 [4] block48 block49)
private def block200 : Cache := (row 399456529 14 [7, 13] (row 389955583 12 [7] (row 389916671 22 [] (row 386990209 12 [] .nil .nil) .nil) (row 399456401 9 [] (row 399450497 14 [4] .nil .nil) .nil)) (row 399506313 13 [3, 4, 10] (row 399458671 14 [1] (row 399458307 16 [] .nil .nil) .nil) (row 402497551 15 [5, 11] (row 399506567 14 [10] .nil .nil) .nil)))
private def block201 : Cache := (row 433815497 24 [2, 10] (row 420163201 14 [7, 11] (row 402651967 20 [9] (row 402650111 20 [10] .nil .nil) .nil) (row 433814081 15 [] (row 430420269 10 [1, 5] .nil .nil) .nil)) (row 438655807 25 [1, 9] (row 436404439 25 [1, 7, 21] (row 435228873 12 [10] .nil .nil) .nil) (row 438655871 16 [] .nil .nil)))
private def block100 : Cache := (row 402603647 18 [12, 18] block200 block201)
private def block202 : Cache := (row 452978663 14 [8, 12] (row 449436671 25 [10] (row 444748687 16 [1] (row 438728349 11 [5, 9] .nil .nil) .nil) (row 452929101 17 [1, 6, 9, 13] (row 449444361 11 [1, 7] .nil .nil) .nil)) (row 455614021 9 [7, 9] (row 455570911 9 [1, 9] (row 452984801 14 [14] .nil .nil) .nil) (row 455632439 12 [8, 12] (row 455630081 19 [] .nil .nil) .nil)))
private def block203 : Cache := (row 459219713 13 [] (row 455685141 11 [1] (row 455663613 11 [8, 10] (row 455639297 14 [8, 10] .nil .nil) .nil) (row 459219567 20 [9, 10, 13] (row 459201241 12 [] .nil .nil) .nil)) (row 494813783 10 [10] (row 459275701 22 [3, 5, 21] (row 459274901 22 [14] .nil .nil) .nil) (row 512641719 14 [4, 7, 9, 12] .nil .nil)))
private def block101 : Cache := (row 455638789 15 [11] block202 block203)
private def block50 : Cache := (row 438662583 14 [7] block100 block101)
private def block204 : Cache := (row 560122967 8 [8] (row 532610821 18 [5, 13, 17] (row 519962623 19 [3, 11] (row 519825433 24 [7, 23] .nil .nil) .nil) (row 536866807 22 [17] (row 532672417 21 [] .nil .nil) .nil)) (row 578341937 10 [2] (row 578326591 10 [] (row 560125331 18 [] .nil .nil) .nil) (row 578416323 12 [6, 7] (row 578350127 16 [8, 16] .nil .nil) .nil)))
private def block205 : Cache := (row 588366811 14 [] (row 584883647 13 [4] (row 584876291 18 [] (row 584875007 17 [] .nil .nil) .nil) (row 588365473 16 [15] (row 584884207 14 [] .nil .nil) .nil)) (row 593007031 20 [5] (row 593006959 14 [] (row 588374617 12 [] .nil .nil) .nil) (row 593078401 10 [] .nil .nil)))
private def block102 : Cache := (row 580401049 10 [] block204 block205)
private def block206 : Cache := (row 603905023 16 [] (row 603856831 11 [] (row 599261183 15 [] (row 599260413 9 [] .nil .nil) .nil) (row 603902587 16 [1] (row 603897857 13 [8] .nil .nil) .nil)) (row 603975159 25 [] (row 603971551 20 [] (row 603906047 11 [2, 4] .nil .nil) .nil) (row 603978429 18 [] .nil .nil)))
private def block207 : Cache := (row 612366631 17 [] (row 607551487 15 [] (row 607551103 15 [7] (row 607501897 9 [] .nil .nil) .nil) (row 612228103 26 [] (row 607576063 18 [3] .nil .nil) .nil)) (row 654597497 11 [] (row 654596471 9 [6] (row 650714111 13 [] .nil .nil) .nil) (row 659681201 11 [] .nil .nil)))
private def block103 : Cache := (row 603978587 23 [] block206 block207)
private def block51 : Cache := (row 599260041 17 [] block102 block103)
private def block25 : Cache := (row 516685167 8 [1, 2] block50 block51)
private def block12 : Cache := (row 386876541 17 [7, 10] block24 block25)
private def block208 : Cache := (row 688831361 11 [10] (row 667231889 18 [] (row 661921587 11 [1] (row 659756739 17 [9, 13, 16] .nil .nil) .nil) (row 688829679 11 [4] (row 683523017 9 [4] .nil .nil) .nil)) (row 688913483 16 [2, 4] (row 688912461 13 [2, 3] (row 688840703 10 [] .nil .nil) .nil) (row 765202303 20 [3, 11] (row 688913553 23 [3, 6, 19] .nil .nil) .nil)))
private def block209 : Cache := (row 798914327 11 [] (row 779937789 14 [] (row 773980663 12 [] (row 771226177 22 [] .nil .nil) .nil) (row 798852227 14 [4] (row 779943551 14 [] .nil .nil) .nil)) (row 798917341 9 [1] (row 798916487 20 [2, 6, 20] (row 798916233 12 [2, 3, 8, 12] .nil .nil) .nil) (row 799012499 17 [] .nil .nil)))
private def block104 : Cache := (row 771129091 19 [7] block208 block209)
private def block210 : Cache := (row 805300211 14 [] (row 805203967 12 [] (row 805169153 8 [2] (row 799014911 18 [10] .nil .nil) .nil) (row 805300007 15 [10] (row 805300003 18 [15] .nil .nil) .nil)) (row 860840417 9 [2] (row 840199887 11 [4] (row 805304831 24 [6, 18] .nil .nil) .nil) (row 867631031 16 [] (row 867618767 11 [2, 4] .nil .nil) .nil)))
private def block211 : Cache := (row 879574153 9 [7] (row 877312509 12 [] (row 877311613 9 [] (row 877310171 12 [6] .nil .nil) .nil) (row 877456893 11 [3] (row 877411231 14 [] .nil .nil) .nil)) (row 898890633 14 [14] (row 889497373 18 [] (row 879681463 20 [7, 19] .nil .nil) .nil) (row 905785343 15 [] .nil .nil)))
private def block105 : Cache := (row 872808877 19 [17] block210 block211)
private def block52 : Cache := (row 799013387 18 [] block104 block105)
private def block212 : Cache := (row 918439061 12 [] (row 911376381 18 [1, 3, 18] (row 911371639 8 [1] (row 911363071 15 [3, 11] .nil .nil) .nil) (row 918396929 14 [4] (row 911376383 16 [2, 4] .nil .nil) .nil)) (row 918545567 10 [] (row 918545349 11 [7, 11] (row 918454269 14 [5] .nil .nil) .nil) (row 989640257 13 [] (row 918550823 14 [10, 14] .nil .nil) .nil)))
private def block213 : Cache := (row 1147783201 15 [] (row 1073602561 16 [1] (row 1039786243 14 [] (row 1031921983 10 [] .nil .nil) .nil) (row 1147780111 17 [3, 9] (row 1073733343 27 [15] .nil .nil) .nil)) (row 1147803583 16 [] (row 1147802177 19 [2, 14, 18] (row 1147787383 14 [] .nil .nil) .nil) (row 1156604641 16 [1, 5] .nil .nil)))
private def block106 : Cache := (row 1031669641 19 [1, 3, 7] block212 block213)
private def block214 : Cache := (row 1169750011 17 [1, 5] (row 1156840001 15 [10] (row 1156695843 9 [] (row 1156613267 11 [] .nil .nil) .nil) (row 1160804383 10 [] (row 1160611343 20 [6] .nil .nil) .nil)) (row 1176749107 13 [] (row 1169944543 19 [7] (row 1169750013 11 [10] .nil .nil) .nil) (row 1177037119 12 [7] .nil .nil)))
private def block215 : Cache := (row 1198519701 9 [7] (row 1198253957 14 [6, 8] (row 1186028449 12 [] (row 1186007299 17 [] .nil .nil) .nil) (row 1198518939 11 [3] (row 1198374921 13 [] .nil .nil) .nil)) (row 1207956031 14 [] (row 1207721987 9 [] (row 1198520717 16 [] .nil .nil) .nil) (row 1215159241 14 [9] .nil .nil)))
private def block107 : Cache := (row 1177044919 9 [] block214 block215)
private def block53 : Cache := (row 1156606111 9 [1] block106 block107)
private def block26 : Cache := (row 911327223 13 [4, 6] block52 block53)
private def block216 : Cache := (row 1301446539 11 [] (row 1224734431 17 [] (row 1224734359 16 [] (row 1224596353 16 [] .nil .nil) .nil) (row 1301446491 9 [6] (row 1301442243 9 [3, 6] .nil .nil) .nil)) (row 1319498797 12 [] (row 1309213463 10 [10] (row 1309213317 13 [2, 10] .nil .nil) .nil) (row 1334244871 17 [] (row 1319503543 11 [] .nil .nil) .nil)))
private def block217 : Cache := (row 1377824849 16 [12] (row 1377810103 16 [3] (row 1377659139 9 [4] (row 1377658701 9 [] .nil .nil) .nil) (row 1377824703 12 [] (row 1377819647 10 [2] .nil .nil) .nil)) (row 1377828791 23 [6] (row 1377827103 17 [6] (row 1377827039 13 [8] .nil .nil) .nil) (row 1377828827 9 [2, 6] .nil .nil)))
private def block108 : Cache := (row 1366972307 8 [2] block216 block217)
private def block218 : Cache := (row 1542450883 18 [] (row 1530404737 20 [1, 5, 13] (row 1530218047 14 [] (row 1493865223 12 [] .nil .nil) .nil) (row 1542443527 17 [] (row 1542265537 18 [] .nil .nil) .nil)) (row 1559476299 16 [15] (row 1547498243 14 [] (row 1547481787 11 [] .nil .nil) .nil) (row 1597826561 12 [] .nil .nil)))
private def block219 : Cache := (row 1610407423 11 [7] (row 1598017251 15 [3, 7, 13, 14, 15] (row 1597834681 9 [1, 3] (row 1597832463 15 [2, 12] .nil .nil) .nil) (row 1610283007 15 [] (row 1610147873 12 [] .nil .nil) .nil)) (row 1610600063 17 [] (row 1610416127 20 [2, 16] (row 1610409967 11 [] .nil .nil) .nil) (row 1610600421 18 [7] .nil .nil)))
private def block109 : Cache := (row 1597832339 11 [] block218 block219)
private def block54 : Cache := (row 1493687233 18 [7] block108 block109)
private def block220 : Cache := (row 1735261987 20 [] (row 1735231423 12 [] (row 1703737207 11 [] (row 1680375993 16 [4, 6] .nil .nil) .nil) (row 1735248969 9 [4, 7] (row 1735237631 15 [] .nil .nil) .nil)) (row 1759362853 21 [15] (row 1759174783 18 [] (row 1759148233 13 [] .nil .nil) .nil) (row 1778990071 12 [7] (row 1765096419 12 [12] .nil .nil) .nil)))
private def block221 : Cache := (row 1822728191 11 [] (row 1811914653 15 [2] (row 1811715069 11 [] (row 1811570623 12 [] .nil .nil) .nil) (row 1822728189 9 [] (row 1822653309 13 [] .nil .nil) .nil)) (row 1836806143 10 [] (row 1836806071 22 [] (row 1822752761 10 [2] .nil .nil) .nil) (row 1837092847 12 [] .nil .nil)))
private def block110 : Cache := (row 1779020877 11 [9] block220 block221)
private def block222 : Cache := (row 2130434143 22 [] (row 2066101677 10 [5] (row 2063585281 13 [1] (row 2063339281 17 [5] .nil .nil) .nil) (row 2079833983 17 [11] (row 2079326563 15 [15] .nil .nil) .nil)) (row 2147205121 14 [7] (row 2147074051 16 [1] (row 2130702241 19 [] .nil .nil) .nil) (row 2147477503 22 [15] .nil .nil)))
private def block223 : Cache := (row 2313387273 14 [] (row 2295606909 15 [7] (row 2295574783 12 [] (row 2295574657 12 [1] .nil .nil) .nil) (row 2313359557 13 [1] (row 2313304897 17 [] .nil .nil) .nil)) (row 2321834303 20 [] (row 2321220529 13 [13] (row 2313678531 11 [3, 11] .nil .nil) .nil) (row 2339500021 15 [3] .nil .nil)))
private def block111 : Cache := (row 2147483647 26 [] block222 block223)
private def block55 : Cache := (row 1837099893 11 [7, 8, 10] block110 block111)
private def block27 : Cache := (row 1680371843 9 [] block54 block55)
private def block13 : Cache := (row 1224579073 10 [3] block26 block27)
private def block6 : Cache := (row 659749399 10 [1, 7] block12 block13)
private def block224 : Cache := (row 2396749461 14 [] (row 2353650163 9 [] (row 2339889151 13 [] (row 2339813367 11 [2, 4, 5, 6, 8] .nil .nil) .nil) (row 2396748699 15 [] (row 2372029663 12 [3] .nil .nil) .nil)) (row 2397037497 8 [4] (row 2397012097 12 [] (row 2396913151 16 [] .nil .nil) .nil) (row 2397044609 17 [4] (row 2397044191 14 [1, 7] .nil .nil) .nil)))
private def block225 : Cache := (row 2430205927 13 [] (row 2415916031 16 [6] (row 2415616001 10 [10] (row 2415427583 15 [10, 12] .nil .nil) .nil) (row 2430187411 9 [] (row 2430031081 12 [1] .nil .nil) .nil)) (row 2448903073 10 [] (row 2430318409 16 [] (row 2430205951 14 [1] .nil .nil) .nil) (row 2449024951 9 [1] .nil .nil)))
private def block112 : Cache := (row 2415427327 13 [] block224 block225)
private def block226 : Cache := (row 2668935991 14 [5] (row 2638715461 7 [] (row 2618426631 15 [] (row 2449454191 16 [1, 13] .nil .nil) .nil) (row 2668489669 11 [] (row 2639044389 13 [4] .nil .nil) .nil)) (row 2755636047 9 [1] (row 2755362807 12 [] (row 2755353473 10 [2] .nil .nil) .nil) (row 2755653931 9 [1] (row 2755649843 24 [6] .nil .nil) .nil)))
private def block227 : Cache := (row 3094955329 12 [] (row 3060809347 17 [] (row 3060435967 10 [] (row 2987752513 9 [] .nil .nil) .nil) (row 3084529603 17 [] (row 3060809473 22 [7] .nil .nil) .nil)) (row 3195539329 16 [] (row 3119116453 12 [7] (row 3095008923 8 [3] .nil .nil) .nil) (row 3195665947 15 [1] .nil .nil)))
private def block113 : Cache := (row 2968920771 10 [6, 7, 10] block226 block227)
private def block56 : Cache := (row 2449165183 15 [] block112 block113)
private def block228 : Cache := (row 3221200127 17 [12] (row 3220807683 11 [7] (row 3220695041 11 [] (row 3220545541 16 [5] .nil .nil) .nil) (row 3221200029 17 [4, 11] (row 3220827647 15 [4] .nil .nil) .nil)) (row 3509250033 13 [] (row 3443362149 13 [4, 8, 9] (row 3221219327 16 [2, 6] .nil .nil) .nil) (row 3509833629 14 [] (row 3509256323 15 [4, 6] .nil .nil) .nil)))
private def block229 : Cache := (row 3674203293 14 [12] (row 3644912119 11 [3] (row 3623867703 9 [] (row 3623829311 15 [6] .nil .nil) .nil) (row 3674203077 8 [8] (row 3645505463 13 [2] .nil .nil) .nil)) (row 4126683103 13 [] (row 4002734613 14 [8] (row 3674205607 16 [] .nil .nil) .nil) (row 4127711551 19 [] .nil .nil)))
private def block114 : Cache := (row 3558040951 8 [5, 7] block228 block229)
private def block230 : Cache := (row 4260632449 9 [] (row 4158645193 25 [] (row 4133474109 10 [3] (row 4133430309 8 [4] .nil .nil) .nil) (row 4159668223 22 [] (row 4159168771 17 [3, 7] .nil .nil) .nil)) (row 4261412863 24 [] (row 4261379209 16 [1, 11] (row 4260888607 14 [] .nil .nil) .nil) (row 4294148101 21 [5, 13] .nil .nil)))
private def block231 : Cache := (row 4627330581 11 [2, 5, 10] (row 4591214211 12 [] (row 4591208707 15 [] (row 4591118977 9 [9] .nil .nil) .nil) (row 4627300351 20 [9] (row 4626796611 10 [6] .nil .nil) .nil)) (row 4642440931 11 [] (row 4627355591 12 [6] (row 4627352649 14 [1, 8] .nil .nil) .nil) (row 4643217409 9 [] .nil .nil)))
private def block115 : Cache := (row 4294434817 13 [] block230 block231)
private def block57 : Cache := (row 4132977417 9 [] block114 block115)
private def block28 : Cache := (row 3220289603 11 [8] block56 block57)
private def block232 : Cache := (row 4706996809 11 [] (row 4679218961 15 [2] (row 4679000063 18 [] (row 4679000047 14 [] .nil .nil) .nil) (row 4679794303 14 [] (row 4679781299 16 [] .nil .nil) .nil)) (row 4794088381 18 [] (row 4794051753 12 [] (row 4745319043 6 [] .nil .nil) .nil) (row 4831800047 11 [2] (row 4830937091 19 [2] .nil .nil) .nil)))
private def block233 : Cache := (row 4897796803 11 [3] (row 4860608503 16 [] (row 4860411901 21 [] (row 4860052891 11 [] .nil .nil) .nil) (row 4860673921 18 [9, 11] (row 4860664777 15 [] .nil .nil) .nil)) (row 4898908381 13 [5] (row 4898413441 16 [] (row 4898342047 13 [] .nil .nil) .nil) (row 4898909623 17 [] .nil .nil)))
private def block116 : Cache := (row 4831801263 9 [6] block232 block233)
private def block234 : Cache := (row 5510634497 9 [2] (row 5278088559 16 [1, 4, 16] (row 5205642289 7 [7] (row 5041127979 9 [3] .nil .nil) .nil) (row 5296160731 11 [] (row 5295289257 11 [4] .nil .nil) .nil)) (row 6169772641 16 [3, 9] (row 6121618423 17 [] (row 5511315091 14 [] .nil .nil) .nil) (row 6169774111 12 [5] .nil .nil)))
private def block235 : Cache := (row 6391302429 8 [] (row 6238757123 14 [] (row 6237979689 12 [5] (row 6191571263 12 [8] .nil .nil) .nil) (row 6239830021 11 [] (row 6239501949 9 [] .nil .nil) .nil)) (row 6392106723 11 [6] (row 6391939457 9 [8] (row 6391330817 12 [] .nil .nil) .nil) (row 6441222153 9 [4, 6] .nil .nil)))
private def block117 : Cache := (row 6190016449 7 [1] block234 block235)
private def block58 : Cache := (row 4898937727 17 [] block116 block117)
private def block236 : Cache := (row 6442432511 19 [2] (row 6441656321 13 [] (row 6441639871 11 [1] (row 6441615363 9 [7] .nil .nil) .nil) (row 6442432509 14 [9] (row 6442431487 18 [1] .nil .nil) .nil)) (row 6886820417 19 [14] (row 6814847329 12 [7, 9] (row 6442450941 23 [5, 9, 17] .nil .nil) .nil) (row 7018500063 12 [7] (row 6963661587 12 [1, 4, 5] .nil .nil) .nil)))
private def block237 : Cache := (row 7347224503 13 [3] (row 7247700063 9 [3] (row 7246258181 11 [] (row 7115979263 19 [10] .nil .nil) .nil) (row 7291001801 11 [6] (row 7290221441 12 [6, 10] .nil .nil) .nil)) (row 7348362573 10 [] (row 7347624833 15 [4] (row 7347495479 10 [] .nil .nil) .nil) (row 7348406081 11 [] .nil .nil)))
private def block118 : Cache := (row 7018545041 14 [] block236 block237)
private def block238 : Cache := (row 8522760577 14 [] (row 8318158873 16 [] (row 8317330051 10 [] (row 8317329793 8 [] .nil .nil) .nil) (row 8522758417 15 [] (row 8318329609 14 [] .nil .nil) .nil)) (row 8588861443 19 [] (row 8588345347 18 [] (row 8522760703 22 [] .nil .nil) .nil) (row 8588877823 24 [] .nil .nil)))
private def block239 : Cache := (row 9358147583 12 [] (row 9254530097 10 [4] (row 9253591751 16 [] (row 9253588809 14 [3, 8] .nil .nil) .nil) (row 9286418689 11 [] (row 9254703827 14 [12] .nil .nil) .nil)) (row 9488112511 10 [] (row 9487908889 16 [3] (row 9359126561 13 [] .nil .nil) .nil) (row 9586617987 10 [4] .nil .nil)))
private def block119 : Cache := (row 9182428041 12 [3] block238 block239)
private def block59 : Cache := (row 8253357127 15 [] block118 block119)
private def block29 : Cache := (row 6441383939 8 [] block58 block59)
private def block14 : Cache := (row 4678995967 18 [] block28 block29)
private def block240 : Cache := (row 9721320283 13 [11] (row 9663600087 18 [10, 13] (row 9663471617 16 [6] (row 9662459903 11 [4, 10] .nil .nil) .nil) (row 9720152137 10 [] (row 9663663103 14 [7] .nil .nil) .nil)) (row 10556177117 15 [10] (row 9796817539 16 [5] (row 9795640321 13 [] .nil .nil) .nil) (row 11022609879 13 [4, 13] (row 10675725349 6 [] .nil .nil) .nil)))
private def block241 : Cache := (row 12784213319 10 [] (row 12782157697 15 [13] (row 11949496393 7 [] (row 11855967271 11 [] .nil .nil) .nil) (row 12784137627 8 [4] (row 12782629121 9 [] .nil .nil) .nil)) (row 12882255877 13 [] (row 12881213699 10 [] (row 12784238589 15 [8] .nil .nil) .nil) (row 12882796543 17 [11] .nil .nil)))
private def block120 : Cache := (row 11022610303 15 [3, 11] block240 block241)
private def block242 : Cache := (row 14495400567 8 [] (row 12884862973 18 [15] (row 12883310591 20 [18] (row 12883279741 16 [3, 15] .nil .nil) .nil) (row 14037000189 12 [9] (row 13881901053 13 [10] .nil .nil) .nil)) (row 14582021763 11 [7] (row 14582003383 10 [7] (row 14495513663 15 [] .nil .nil) .nil) (row 14696728869 10 [] (row 14695026141 6 [1, 6] .nil .nil) .nil)))
private def block243 : Cache := (row 18364855269 15 [15] (row 15834265677 9 [] (row 14696822527 14 [1] (row 14696822431 16 [5] .nil .nil) .nil) (row 17176674313 16 [11] (row 16638545953 13 [7] .nil .nil) .nil)) (row 18509317923 11 [] (row 18509201407 19 [5] (row 18506871377 11 [4] .nil .nil) .nil) (row 18509463551 11 [10] .nil .nil)))
private def block121 : Cache := (row 14696813181 12 [10] block242 block243)
private def block60 : Cache := (row 12882804607 18 [5] block120 block121)
private def block244 : Cache := (row 19327294461 11 [11] (row 18976595329 6 [] (row 18719080063 15 [3, 11] (row 18716000167 18 [] .nil .nil) .nil) (row 19324919807 13 [2, 6] (row 19324657697 7 [] .nil .nil) .nil)) (row 19327352823 21 [] (row 19327351807 15 [] (row 19327297527 9 [2, 6, 8] .nil .nil) .nil) (row 19591271299 14 [7] (row 19440295003 10 [] .nil .nil) .nil)))
private def block245 : Cache := (row 25764487183 10 [] (row 24679236193 14 [11] (row 24486477823 15 [] (row 21871853559 7 [5] .nil .nil) .nil) (row 25568420161 14 [] (row 24954476619 13 [3, 9] .nil .nil) .nil)) (row 25769730047 18 [2] (row 25766633469 15 [4, 13] (row 25766559743 11 [2] .nil .nil) .nil) (row 25769752831 15 [5] .nil .nil)))
private def block122 : Cache := (row 19595507713 10 [] block244 block245)
private def block246 : Cache := (row 33273151843 14 [] (row 27764193857 10 [] (row 27763817281 10 [5] (row 27547284123 9 [7] .nil .nil) .nil) (row 33272825881 17 [7, 17] (row 27929701951 10 [] .nil .nil) .nil)) (row 34355273761 19 [] (row 34355150881 9 [] (row 33273350167 17 [] .nil .nil) .nil) (row 35847868417 8 [5] .nil .nil)))
private def block247 : Cache := (row 38352715767 20 [1, 13] (row 37432518939 11 [] (row 37432000351 17 [5, 11] (row 37018927103 10 [] .nil .nil) .nil) (row 38348025857 16 [] (row 37947256609 18 [1, 15] .nil .nil) .nil)) (row 38883294847 27 [5, 17] (row 38881230721 13 [5] (row 38654656511 18 [] .nil .nil) .nil) (row 38885086441 12 [] .nil .nil)))
private def block123 : Cache := (row 37018332209 9 [] block246 block247)
private def block61 : Cache := (row 26885948017 8 [1] block122 block123)
private def block30 : Cache := (row 18713939067 12 [2] block60 block61)
private def block248 : Cache := (row 49358179657 12 [] (row 41645703159 11 [] (row 39191276911 13 [] (row 39187073953 11 [3, 7] .nil .nil) .nil) (row 48966969313 18 [] (row 44090079233 12 [12] .nil .nil) .nil)) (row 51136954367 9 [] (row 49909270553 14 [] (row 49358181127 11 [] .nil .nil) .nil) (row 51539509183 10 [] (row 51539200463 15 [] .nil .nil) .nil)))
private def block249 : Cache := (row 66537655423 10 [] (row 56299616833 18 [] (row 55859768119 10 [1] (row 55527604221 9 [6] .nil .nil) .nil) (row 66537591961 13 [5] (row 58328014027 10 [] .nil .nil) .nil)) (row 68710170691 14 [13] (row 68182084489 12 [] (row 66545588299 16 [] .nil .nil) .nil) (row 68718821377 10 [9] .nil .nil)))
private def block124 : Cache := (row 51539607551 21 [] block248 block249)
private def block250 : Cache := (row 77299900407 13 [12] (row 76705415167 20 [1] (row 74865180671 10 [] (row 74036805631 16 [11, 13] .nil .nil) .nil) (row 77298851969 11 [] (row 76705431533 21 [14] .nil .nil) .nil)) (row 78382534039 16 [7] (row 78372612163 11 [] (row 77308141571 12 [6] .nil .nil) .nil) (row 98716384321 15 [] .nil .nil)))
private def block251 : Cache := (row 136364134561 13 [9] (row 112587176833 17 [] (row 103078920187 12 [1] (row 103078297601 7 [6] .nil .nil) .nil) (row 117573804599 11 [] (row 112599227263 13 [] .nil .nil) .nil)) (row 137422045183 15 [3] (row 137421389857 20 [1] (row 137420996737 15 [] .nil .nil) .nil) (row 137437511683 11 [3] .nil .nil)))
private def block125 : Cache := (row 103057432741 16 [] block250 block251)
private def block62 : Cache := (row 68718952447 17 [] block124 block125)
private def block252 : Cache := (row 154599940097 16 [16] (row 149727862783 12 [] (row 149727811659 9 [5, 8] (row 148051606081 12 [1, 7] .nil .nil) .nil) (row 153410830333 15 [3] (row 149752247321 13 [] .nil .nil) .nil)) (row 156764809219 12 [] (row 156749220769 16 [13] (row 156745971841 10 [5] .nil .nil) .nil) (row 156766306231 15 [1] (row 156765857719 16 [15] .nil .nil) .nil)))
private def block253 : Cache := (row 274842779647 14 [] (row 235109464321 9 [] (row 223439082331 8 [] (row 206158430111 13 [] .nil .nil) .nil) (row 272730423169 12 [] (row 235147602117 11 [1, 4, 8] .nil .nil) .nil)) (row 303619891459 14 [5, 7] (row 296144892497 8 [] (row 296091140101 8 [] .nil .nil) .nil) (row 309231018017 6 [] .nil .nil)))
private def block126 : Cache := (row 206116487167 17 [9] block252 block253)
private def block254 : Cache := (row 549684503041 12 [7] (row 409092403683 10 [] (row 379390889209 15 [11] (row 313532612461 10 [1] .nil .nil) .nil) (row 412313616381 7 [1] (row 412232163493 9 [] .nil .nil) .nil)) (row 626988081079 11 [1, 11] (row 549687132289 10 [1] (row 549686607871 13 [13] .nil .nil) .nil) (row 627065224921 18 [9] .nil .nil)))
private def block255 : Cache := (row 1529512941643 16 [7, 11] (row 1064730364729 10 [] (row 824633720831 13 [] (row 824630312963 9 [] .nil .nil) .nil) (row 1099503239167 16 [] (row 1099376361463 15 [3] .nil .nil) .nil)) (row 3158948052991 16 [] (row 2199002152993 11 [] (row 2199001759777 12 [9] .nil .nil) .nil) (row 3158948444737 12 [] .nil .nil)))
private def block127 : Cache := (row 789731073097 10 [1] block254 block255)
private def block63 : Cache := (row 311083138999 15 [] block126 block127)
private def block31 : Cache := (row 137437872127 19 [13] block62 block63)
private def block15 : Cache := (row 39186380833 9 [7] block30 block31)
private def block7 : Cache := (row 9588178309 17 [17] block14 block15)
private def block3 : Cache := (row 2339528963 16 [] block6 block7)
private def block1 : Cache := (row 201325053 33 [2, 12, 23, 32] block2 block3)
def table : Cache := block1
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified128 : validate block128 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified129 : validate block129 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified64 : validate block64 = true :=
  checked_row (by decide +kernel) verified128 verified129
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified130 : validate block130 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified131 : validate block131 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified65 : validate block65 = true :=
  checked_row (by decide +kernel) verified130 verified131
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified32 : validate block32 = true :=
  checked_row (by decide +kernel) verified64 verified65
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified132 : validate block132 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified133 : validate block133 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified66 : validate block66 = true :=
  checked_row (by decide +kernel) verified132 verified133
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified134 : validate block134 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified135 : validate block135 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified67 : validate block67 = true :=
  checked_row (by decide +kernel) verified134 verified135
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified33 : validate block33 = true :=
  checked_row (by decide +kernel) verified66 verified67
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified16 : validate block16 = true :=
  checked_row (by decide +kernel) verified32 verified33
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified136 : validate block136 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified137 : validate block137 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified68 : validate block68 = true :=
  checked_row (by decide +kernel) verified136 verified137
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified138 : validate block138 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified139 : validate block139 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified69 : validate block69 = true :=
  checked_row (by decide +kernel) verified138 verified139
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified34 : validate block34 = true :=
  checked_row (by decide +kernel) verified68 verified69
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified140 : validate block140 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified141 : validate block141 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified70 : validate block70 = true :=
  checked_row (by decide +kernel) verified140 verified141
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified142 : validate block142 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified143 : validate block143 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified71 : validate block71 = true :=
  checked_row (by decide +kernel) verified142 verified143
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified35 : validate block35 = true :=
  checked_row (by decide +kernel) verified70 verified71
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified17 : validate block17 = true :=
  checked_row (by decide +kernel) verified34 verified35
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified8 : validate block8 = true :=
  checked_row (by decide +kernel) verified16 verified17
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified144 : validate block144 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified145 : validate block145 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified72 : validate block72 = true :=
  checked_row (by decide +kernel) verified144 verified145
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified146 : validate block146 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified147 : validate block147 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified73 : validate block73 = true :=
  checked_row (by decide +kernel) verified146 verified147
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified36 : validate block36 = true :=
  checked_row (by decide +kernel) verified72 verified73
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified148 : validate block148 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified149 : validate block149 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified74 : validate block74 = true :=
  checked_row (by decide +kernel) verified148 verified149
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified150 : validate block150 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified151 : validate block151 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified75 : validate block75 = true :=
  checked_row (by decide +kernel) verified150 verified151
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified37 : validate block37 = true :=
  checked_row (by decide +kernel) verified74 verified75
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified18 : validate block18 = true :=
  checked_row (by decide +kernel) verified36 verified37
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified152 : validate block152 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified153 : validate block153 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified76 : validate block76 = true :=
  checked_row (by decide +kernel) verified152 verified153
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified154 : validate block154 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified155 : validate block155 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified77 : validate block77 = true :=
  checked_row (by decide +kernel) verified154 verified155
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified38 : validate block38 = true :=
  checked_row (by decide +kernel) verified76 verified77
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified156 : validate block156 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified157 : validate block157 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified78 : validate block78 = true :=
  checked_row (by decide +kernel) verified156 verified157
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified158 : validate block158 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified159 : validate block159 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified79 : validate block79 = true :=
  checked_row (by decide +kernel) verified158 verified159
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified39 : validate block39 = true :=
  checked_row (by decide +kernel) verified78 verified79
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified19 : validate block19 = true :=
  checked_row (by decide +kernel) verified38 verified39
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified9 : validate block9 = true :=
  checked_row (by decide +kernel) verified18 verified19
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified4 : validate block4 = true :=
  checked_row (by decide +kernel) verified8 verified9
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified160 : validate block160 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified161 : validate block161 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified80 : validate block80 = true :=
  checked_row (by decide +kernel) verified160 verified161
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified162 : validate block162 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified163 : validate block163 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified81 : validate block81 = true :=
  checked_row (by decide +kernel) verified162 verified163
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified40 : validate block40 = true :=
  checked_row (by decide +kernel) verified80 verified81
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified164 : validate block164 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified165 : validate block165 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified82 : validate block82 = true :=
  checked_row (by decide +kernel) verified164 verified165
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified166 : validate block166 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified167 : validate block167 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified83 : validate block83 = true :=
  checked_row (by decide +kernel) verified166 verified167
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified41 : validate block41 = true :=
  checked_row (by decide +kernel) verified82 verified83
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified20 : validate block20 = true :=
  checked_row (by decide +kernel) verified40 verified41
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified168 : validate block168 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified169 : validate block169 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified84 : validate block84 = true :=
  checked_row (by decide +kernel) verified168 verified169
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified170 : validate block170 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified171 : validate block171 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified85 : validate block85 = true :=
  checked_row (by decide +kernel) verified170 verified171
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified42 : validate block42 = true :=
  checked_row (by decide +kernel) verified84 verified85
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified172 : validate block172 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified173 : validate block173 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified86 : validate block86 = true :=
  checked_row (by decide +kernel) verified172 verified173
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified174 : validate block174 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified175 : validate block175 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified87 : validate block87 = true :=
  checked_row (by decide +kernel) verified174 verified175
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified43 : validate block43 = true :=
  checked_row (by decide +kernel) verified86 verified87
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified21 : validate block21 = true :=
  checked_row (by decide +kernel) verified42 verified43
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified10 : validate block10 = true :=
  checked_row (by decide +kernel) verified20 verified21
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified176 : validate block176 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified177 : validate block177 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified88 : validate block88 = true :=
  checked_row (by decide +kernel) verified176 verified177
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified178 : validate block178 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified179 : validate block179 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified89 : validate block89 = true :=
  checked_row (by decide +kernel) verified178 verified179
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified44 : validate block44 = true :=
  checked_row (by decide +kernel) verified88 verified89
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified180 : validate block180 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified181 : validate block181 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified90 : validate block90 = true :=
  checked_row (by decide +kernel) verified180 verified181
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified182 : validate block182 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified183 : validate block183 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified91 : validate block91 = true :=
  checked_row (by decide +kernel) verified182 verified183
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified45 : validate block45 = true :=
  checked_row (by decide +kernel) verified90 verified91
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified22 : validate block22 = true :=
  checked_row (by decide +kernel) verified44 verified45
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified184 : validate block184 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified185 : validate block185 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified92 : validate block92 = true :=
  checked_row (by decide +kernel) verified184 verified185
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified186 : validate block186 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified187 : validate block187 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified93 : validate block93 = true :=
  checked_row (by decide +kernel) verified186 verified187
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified46 : validate block46 = true :=
  checked_row (by decide +kernel) verified92 verified93
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified188 : validate block188 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified189 : validate block189 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified94 : validate block94 = true :=
  checked_row (by decide +kernel) verified188 verified189
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified190 : validate block190 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified191 : validate block191 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified95 : validate block95 = true :=
  checked_row (by decide +kernel) verified190 verified191
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified47 : validate block47 = true :=
  checked_row (by decide +kernel) verified94 verified95
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified23 : validate block23 = true :=
  checked_row (by decide +kernel) verified46 verified47
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified11 : validate block11 = true :=
  checked_row (by decide +kernel) verified22 verified23
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified5 : validate block5 = true :=
  checked_row (by decide +kernel) verified10 verified11
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified2 : validate block2 = true :=
  checked_row (by decide +kernel) verified4 verified5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified192 : validate block192 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified193 : validate block193 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified96 : validate block96 = true :=
  checked_row (by decide +kernel) verified192 verified193
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified194 : validate block194 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified195 : validate block195 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified97 : validate block97 = true :=
  checked_row (by decide +kernel) verified194 verified195
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified48 : validate block48 = true :=
  checked_row (by decide +kernel) verified96 verified97
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified196 : validate block196 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified197 : validate block197 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified98 : validate block98 = true :=
  checked_row (by decide +kernel) verified196 verified197
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified198 : validate block198 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified199 : validate block199 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified99 : validate block99 = true :=
  checked_row (by decide +kernel) verified198 verified199
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified49 : validate block49 = true :=
  checked_row (by decide +kernel) verified98 verified99
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified24 : validate block24 = true :=
  checked_row (by decide +kernel) verified48 verified49
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified200 : validate block200 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified201 : validate block201 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified100 : validate block100 = true :=
  checked_row (by decide +kernel) verified200 verified201
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified202 : validate block202 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified203 : validate block203 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified101 : validate block101 = true :=
  checked_row (by decide +kernel) verified202 verified203
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified50 : validate block50 = true :=
  checked_row (by decide +kernel) verified100 verified101
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified204 : validate block204 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified205 : validate block205 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified102 : validate block102 = true :=
  checked_row (by decide +kernel) verified204 verified205
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified206 : validate block206 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified207 : validate block207 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified103 : validate block103 = true :=
  checked_row (by decide +kernel) verified206 verified207
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified51 : validate block51 = true :=
  checked_row (by decide +kernel) verified102 verified103
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified25 : validate block25 = true :=
  checked_row (by decide +kernel) verified50 verified51
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified12 : validate block12 = true :=
  checked_row (by decide +kernel) verified24 verified25
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified208 : validate block208 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified209 : validate block209 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified104 : validate block104 = true :=
  checked_row (by decide +kernel) verified208 verified209
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified210 : validate block210 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified211 : validate block211 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified105 : validate block105 = true :=
  checked_row (by decide +kernel) verified210 verified211
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified52 : validate block52 = true :=
  checked_row (by decide +kernel) verified104 verified105
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified212 : validate block212 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified213 : validate block213 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified106 : validate block106 = true :=
  checked_row (by decide +kernel) verified212 verified213
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified214 : validate block214 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified215 : validate block215 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified107 : validate block107 = true :=
  checked_row (by decide +kernel) verified214 verified215
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified53 : validate block53 = true :=
  checked_row (by decide +kernel) verified106 verified107
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified26 : validate block26 = true :=
  checked_row (by decide +kernel) verified52 verified53
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified216 : validate block216 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified217 : validate block217 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified108 : validate block108 = true :=
  checked_row (by decide +kernel) verified216 verified217
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified218 : validate block218 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified219 : validate block219 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified109 : validate block109 = true :=
  checked_row (by decide +kernel) verified218 verified219
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified54 : validate block54 = true :=
  checked_row (by decide +kernel) verified108 verified109
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified220 : validate block220 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified221 : validate block221 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified110 : validate block110 = true :=
  checked_row (by decide +kernel) verified220 verified221
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified222 : validate block222 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified223 : validate block223 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified111 : validate block111 = true :=
  checked_row (by decide +kernel) verified222 verified223
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified55 : validate block55 = true :=
  checked_row (by decide +kernel) verified110 verified111
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified27 : validate block27 = true :=
  checked_row (by decide +kernel) verified54 verified55
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified13 : validate block13 = true :=
  checked_row (by decide +kernel) verified26 verified27
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified6 : validate block6 = true :=
  checked_row (by decide +kernel) verified12 verified13
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified224 : validate block224 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified225 : validate block225 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified112 : validate block112 = true :=
  checked_row (by decide +kernel) verified224 verified225
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified226 : validate block226 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified227 : validate block227 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified113 : validate block113 = true :=
  checked_row (by decide +kernel) verified226 verified227
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified56 : validate block56 = true :=
  checked_row (by decide +kernel) verified112 verified113
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified228 : validate block228 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified229 : validate block229 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified114 : validate block114 = true :=
  checked_row (by decide +kernel) verified228 verified229
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified230 : validate block230 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified231 : validate block231 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified115 : validate block115 = true :=
  checked_row (by decide +kernel) verified230 verified231
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified57 : validate block57 = true :=
  checked_row (by decide +kernel) verified114 verified115
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified28 : validate block28 = true :=
  checked_row (by decide +kernel) verified56 verified57
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified232 : validate block232 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified233 : validate block233 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified116 : validate block116 = true :=
  checked_row (by decide +kernel) verified232 verified233
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified234 : validate block234 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified235 : validate block235 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified117 : validate block117 = true :=
  checked_row (by decide +kernel) verified234 verified235
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified58 : validate block58 = true :=
  checked_row (by decide +kernel) verified116 verified117
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified236 : validate block236 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified237 : validate block237 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified118 : validate block118 = true :=
  checked_row (by decide +kernel) verified236 verified237
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified238 : validate block238 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified239 : validate block239 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified119 : validate block119 = true :=
  checked_row (by decide +kernel) verified238 verified239
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified59 : validate block59 = true :=
  checked_row (by decide +kernel) verified118 verified119
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified29 : validate block29 = true :=
  checked_row (by decide +kernel) verified58 verified59
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified14 : validate block14 = true :=
  checked_row (by decide +kernel) verified28 verified29
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified240 : validate block240 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified241 : validate block241 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified120 : validate block120 = true :=
  checked_row (by decide +kernel) verified240 verified241
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified242 : validate block242 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified243 : validate block243 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified121 : validate block121 = true :=
  checked_row (by decide +kernel) verified242 verified243
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified60 : validate block60 = true :=
  checked_row (by decide +kernel) verified120 verified121
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified244 : validate block244 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified245 : validate block245 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified122 : validate block122 = true :=
  checked_row (by decide +kernel) verified244 verified245
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified246 : validate block246 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified247 : validate block247 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified123 : validate block123 = true :=
  checked_row (by decide +kernel) verified246 verified247
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified61 : validate block61 = true :=
  checked_row (by decide +kernel) verified122 verified123
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified30 : validate block30 = true :=
  checked_row (by decide +kernel) verified60 verified61
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified248 : validate block248 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified249 : validate block249 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified124 : validate block124 = true :=
  checked_row (by decide +kernel) verified248 verified249
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified250 : validate block250 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified251 : validate block251 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified125 : validate block125 = true :=
  checked_row (by decide +kernel) verified250 verified251
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified62 : validate block62 = true :=
  checked_row (by decide +kernel) verified124 verified125
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified252 : validate block252 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified253 : validate block253 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified126 : validate block126 = true :=
  checked_row (by decide +kernel) verified252 verified253
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified254 : validate block254 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified255 : validate block255 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified127 : validate block127 = true :=
  checked_row (by decide +kernel) verified254 verified255
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified63 : validate block63 = true :=
  checked_row (by decide +kernel) verified126 verified127
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified31 : validate block31 = true :=
  checked_row (by decide +kernel) verified62 verified63
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified15 : validate block15 = true :=
  checked_row (by decide +kernel) verified30 verified31
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified7 : validate block7 = true :=
  checked_row (by decide +kernel) verified14 verified15
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified3 : validate block3 = true :=
  checked_row (by decide +kernel) verified6 verified7
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified1 : validate block1 = true :=
  checked_row (by decide +kernel) verified2 verified3
theorem all_checked : validate table = true := verified1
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

namespace PP77TwoOneOne
open Finset OMA.ElevenCensusReplay OMA.ElevenPartitionBridge OMA.ElevenReplaySound
open OMA.ElevenGuidedFullChunks

theorem profile_counts {S : Finset ℕ} (total : ∑ p ∈ S,cost p = 4)
    (small : ∀ p ∈ S, cost p ≤ 2) (two : count S 2 = 1) (j : ℕ) (hj : 0 < j) :
    ([1,1,2] : List ℕ).count j = count S j := by
  have high (k : ℕ) (hk : 2 < k) : count S k = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨inS,e⟩ := Finset.mem_filter.mp hp
    have h := small p inS
    omega
  have sum := (partition_value S (fun p hp => (small p hp).trans (by decide))).trans total
  change count S 1 + 2*count S 2 + 3*count S 3 + 4*count S 4 + 5*count S 5 = 4 at sum
  rw [two, high 3 (by decide), high 4 (by decide), high 5 (by decide)] at sum
  have one : count S 1 = 2 := by omega
  by_cases h1 : j=1
  · subst j; rw [one]; decide
  by_cases h2 : j=2
  · subst j; rw [two]; decide
  rw [high j (by omega)]
  simp [Ne.symm h1,Ne.symm h2]

theorem realize_profile {a : ℕ} {S : Finset ℕ} (s : Node)
    (parts : s.parts = [1,1,2]) (den : s.denominator = denominator 4 s.openPrimes.toFinset)
    (nd : s.openPrimes.Nodup)
    (slots : ∀ q ∈ s.openPrimes.toFinset, q.Prime ∧ 5 ≤ q ∧ q < s.first)
    (sf : 2 ≤ s.first)
    (pr : ∀ p ∈ S,s.first ≤ p ∧ p.Prime ∧ 5 ≤ p ∧ p ∉ (excluded true).toFinset)
    (bal : (2^a+1)*2^s.twos*(∏ p∈S,(p+1)) = 2^(a+1)*s.denominator*(∏ p∈S,p))
    (no : ∀ p∈S, ¬257∣p+1) (total : ∑ p ∈ S,cost p = 4)
    (small : ∀ p ∈ S, cost p ≤ 2) (two : count S 2 = 1) : Realizes true a s S := by
  have sum : s.parts.sum=4 := by rw [parts]; decide
  have disj : Disjoint s.openPrimes.toFinset S := by
    apply Finset.disjoint_left.mpr
    intro p slot hp
    exact (not_lt_of_ge (pr p hp).1) (slots p slot).2.2
  have state : State a s.twos 4 s.openPrimes.toFinset S :=
    ⟨fun q h=>⟨(slots q h).1,(slots q h).2.1⟩,fun q h=>⟨(pr q h).2.1,(pr q h).2.2.1⟩,
     disj,no,total,by simpa only [←den] using bal⟩
  refine ⟨sum.symm ▸ state,?_,nd,?_,?_,sum ▸ (by decide : 4≤5),fun q h=>(pr q h).1,?_,sf⟩
  · simpa only [sum] using den
  · rw [parts]; decide
  · rw [parts]; exact profile_counts total small two
  · exact Finset.disjoint_left.mpr (fun {q} old h => (pr q h).2.2.2 old)

def residual1471 : Node := ⟨[31,73,127,1471],[1,1,2],8800737953607,44,1472⟩

theorem uniform1471 (closed : Closed true (81,residual1471)) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H3_R1_H4_R1.H3 := by
  refine ⟨0,?_⟩
  intro a S ha pr bal no total small two
  apply False.elim
  apply close closed a S ha
  apply realize_profile residual1471 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
  · intro q h
    obtain ⟨low,prime,_,free⟩ := pr q h
    exact ⟨low,prime,by omega,fun bad => free
      ((show (excluded true).toFinset ⊆ ({3,5,7,11,17,19,37,43,67,83,257,331,661}:Finset ℕ) by decide) bad)⟩
  · exact bal
  · exact no
  · exact total
  · exact small
  · exact two

end PP77TwoOneOne

namespace PP77TwoOneOne
open OMA.ElevenGuidedFullChunks OMA.ElevenCensusReplay

private def box0 : Box := ((76,⟨[73, 1471, 18287, 24571, 126943],[1],4722412995542897483223,73,126944⟩),PP77Packing.unpack 311 0x12704e4fda87d2901246eda274841f0000d05a5280656222821f27e900811f4004821f42280036300cb2c1021029650826e0f9411792763e04041800365804024892a148b0a88bc2c87d2795002018314993a64fc0248924cb0042a408a0d2964418316009a41244445544a488fb69460a525281488f869d270002c0a0852a4920d0c1b080492991f696140a24a56d4b585b4a96848b450c3ca644560942c09cb4d705961803015a56294a052a5364d4a180224308040a8409c0b45e194b3425848245084a8128400240450)
private def box1 : Box := ((72,⟨[18541, 24571, 126943, 131071, 1048573, 12050431],[1, 2],664614014540240648360426084371922031,120,12050432⟩),PP77Packing.unpack 208 0xbcb2d11097a1f44f501b52458490b5082658004a25623e89d08f80016591f40814a08528152504c328140a492a22f6c009392746e07c24bd038222081274c012848542ca0807d80824181014a452a23e1481480b2c8098939272816040104c0a052a2161840aa16663e87c0f96902d3204ca0052d249248c0285a42c89a6594a050484a129229582c164)
private def box2 : Box := ((71,⟨[1471, 24571, 126943, 524287, 4194271, 4746493],[1, 2],332307062498003301226996903930592277,119,4746494⟩),PP77Packing.unpack 315 0x13726e87ca05a140a50804802502a1f0c19b280ca045027e89d0fb4b00942726e92901f00005e01000023e195936690026000d68418b2e22654841a81404e89c890f8600586801029100014097b272ca0089c98f8340a047cb2f80b2c802108f94a1208326d0b1521c594a1229430024e54b5110a20019492047d324e9294800a18fa5272a42452c2010294a142c880a93860bc888f80214a102224e47ca904223e58142452c240929430529420d000814211804134cb24e5803658140b0063e47cb002c201029418a88412b619b449645002)
private def box3 : Box := ((73,⟨[1471, 18541, 24571, 126943, 131071, 1048573],[1, 2],81129647179316158379578852417071,107,1048574⟩),PP77Packing.unpack 242 0x19fa3f4ca0122c821064e07c0380f80240328358ad68db0d2904804221043e07d3042834241943828986923e5002a9582c90c22f204e18216525e008500294824419509a520ca8401fed4964bc97e1f060c21f0002c009380001604c9c93a1f00c041000b2803274c080808f940008fc265800242418650b480ac94c30206b5a1042cb2f323e0012229529aa521c54e2659647c938006041248958a5296a582a17254)
private def box4 : Box := ((74,⟨[1471, 18541, 24571, 126943, 131071, 524287],[1, 2],40564862275399166990142086242149,106,524288⟩),PP77Packing.unpack 272 0x26e01fe89cb02cb48506830914a12d11f63e128600509143047c93952102c0828102951380600584121885a4b0da1801632d209558518a52a0509391f26e16094a5602f1fa40921409386852965a600452290101f290012705e4dd0f95ad08065c2c6010023e59408298028348b23e0400502d3045910000ff91f24e9965028499346022b321f0ca8418101707d1391f04c26416c1a847c28d2a5124818c85030042cac7c3294a441810165862ca54a5132a521460942852)
private def box5 : Box := ((76,⟨[1471, 18541, 24571, 126943],[1, 2],590302066632593825637,70,126944⟩),PP77Packing.unpack 136 0x87c8f807f9497950fa4a0502206e4bc8a80450a5e52971324e47c208059403068b61002914b4e30082420de647c1a1483065028c32b1151a14840b293434cb00e04a8b2c8252b65a480ac4c54002a1f2090214250848ad2905212)
private def box6 : Box := ((77,⟨[1471, 3967, 18541, 24571],[1, 2],18447084898982218053,65,24572⟩),PP77Packing.unpack 271 0x26e09d8f940b4cb290040308014300a8403008600991f24e09d8090aa001b27249400f8640100684000b0c08a12a4a0991f43e902c9391f00b4b0c8982529659420989827400085120d6c28196c56c42045294250a265a1f2cb4c0f960010b101f2c002128408b50c0225a4249091114028528424586194b009214a9462b04803fd0f81fa3e47c8fa64c47ca40522865a10243422c25284a120b340f9111687c93840b48c3e000c3142104d248212028658228652022)
private def box7 : Box := ((78,⟨[1471, 3967, 6143, 18541],[1, 2],4611958916383043649,63,18542⟩),PP77Packing.unpack 223 0x45f09c258650a24b280901f491f29408294952120a610a069409152890c1212816c801fe07c32861827282700c08a5026e32c2106815a05a58f9420580150b281532ca05029420929607c30008400a9860010294a5a532c00b008286dc1f2cb50d11652c116c1494129220c93d530d8a04807c8fc006994020528488fb6c124ca5948a580214a9295025a092114a4504d21242)
private def box8 : Box := ((78,⟨[73, 1471, 3967, 6143, 18287],[1],36895643692863626571,66,18288⟩),PP77Packing.unpack 199 0x979612284a591f4c8a8450a50a9294a44bc342c2529483847c0292c8f8510a01a42052842584a830a5021815003fc8f827825f991f44e18021f24c008b00081111f23e4bc8b4a4340242c8fa11014209240194b02a26f120c0a93964bca9965281048a980104890a10c002540911f090490888f94a16429588a92d2d02a4008a0526849a564)
private def box9 : Box := ((78,⟨[127, 1471, 3967, 6143, 9343],[1, 2],295149699788705067429,69,9344⟩),PP77Packing.unpack 143 0x979652848323e0100225e8fd17812763e41280649191f04d08a502d20c52c6814830046ed09168447d92948314b006cb2c2c85249647ca1222822c10930a04a04450a24289294b029112f2c3452848b2d14a522c2108614122942c5200)
private def box10 : Box := ((74,⟨[73, 1471, 48767, 262111, 524287, 1015423],[1, 2],5070605149008371226120517165869,103,1015424⟩),PP77Packing.unpack 213 0x29782f4c4e8bda58322722c0290b24e00000c529337009480fc430812142499021165821031f85e87c08f96500c2055081023f0c24010821f23e5806005060c21622a2610008112530029432492d30291364452043e4594830d28683687050824e9a1518f92763e92ca14a0081372a0370c10a100c244048885002951a4194a445003e59652a1488a4109294a50)
private def box11 : Box := ((75,⟨[73, 1471, 7933, 48767, 262111, 524287],[1, 2],39614141739042161677265595399,96,524288⟩),PP77Packing.unpack 280 0xa790274c30d14a120841f65e80bc90fa4208405800440a50d316582502989ca142850a9222a013725e40000c52812783e92c420d87c88a04050280007fa3f2c0f91f23e85904285085088b0028113f6ca5a40f80014a0054d2102a521045e96286526002084a087c218294a44005904a9a4189782f6812f4a607c8300d90600020c5950a8001914130ca5242ca852496445044e52ca50c290c000100f960000502c34897c1f49161422c3694a522082601a6a84a5081214ac52)
private def box12 : Box := ((76,⟨[73, 1471, 7933, 48767, 262111],[1, 2],75558123201685644841977,77,262112⟩),PP77Packing.unpack 140 0x51fa50296808bc134840b2cb04905221264ed2c0524122c8113a1f2e1396010222948b50296548034a90c11212911f23e18140b2ca4d8648052a040212a48a122911f2ca12b40a12229007f94a9a4a0407d28524961940f91601604806)
private def box13 : Box := ((76,⟨[73, 1471, 7933, 8191, 48767, 524287],[1, 2],1237946652313311331071502119,91,524288⟩),PP77Packing.unpack 138 0x22f43e52a1161285b03294b23e180160141961800104a5224e54a6128590b2c8f960504952050b54a144a6c452c97a374ca18001272081249210494a4d4c7c938482494c92094447c88800a5848028c594a52cb2cb22028115214)
private def box14 : Box := ((74,⟨[73, 127, 1471, 131071, 380777, 1048447],[1, 2],4951764060358270661259569451,93,1048448⟩),PP77Packing.unpack 302 0xc9c893a2f25e992724e0098400447d82058614208148a48c47e34463e47ca528421043e50024091699112160542848a506d248996925866e4dc025a5091394f24ec40449c0020502c8f800111f48c8111792f00024e0800091c00a146c93802121f0082205205000026c1320821f496408fda0c9424e90048014a0408124916142c888f948888a1243e5022284238811f80a5908fa53029614d021009258a50d607c8f81644007c800121082698160454c48b2cb23e1a22840b2284a052b14ad4624e050969812482108)
private def box15 : Box := ((73,⟨[73, 1471, 63463, 131071, 524287, 780287, 1048447],[1, 2],2658456591116246168276303306210637243,122,1048448⟩),PP77Packing.unpack 174 0x113b3743e18131f4282b148f860008a492b111f26e0991031f4200064e085881311fa4e49c8fb2241f4d2010294a50d1688fc124099791f291430029409f9510fb42522942529508b4d90193a48a050281112649c24104858918f9652a23e88522222b2647d8b23ec7ca1009048898f9278464000a1352414)
private def box16 : Box := ((71,⟨[73, 63463, 131071, 786431, 1048447, 5978143, 16777183],[1, 2],348449146743161023053131215044300292406523,139,16777184⟩),PP77Packing.unpack 225 0x127a272db23e47c0b00000022842058c83e4502d028c7cb408164102c82c4fcb44ed000853432c030580160528408f8024a047c10ba85308f942902eb428261102d0f86528508ba4fd59000048a592f0942284bc8f91f220224c8932cb202694aa414528114a109142450922723e9094a90940250284a90911f0cb0a48a50812520847c32cb0c90a447c80210d12524c92a5521a4d2)
private def box17 : Box := ((70,⟨[73, 127, 63463, 131071, 786431, 1048447, 16777183, 24100861],[1, 2],178405970768120111494005161908147957329344367,148,24100862⟩),PP77Packing.unpack 173 0x88e87d0f94a5242c00891f96c89264e10848013486595210914a50268224933f25e1229425622223e000d7c30fc168b091598f940b05866e5248421b0815204487ca908433694b52c52c21f4cc881245973655224821f0002243e087cb100049c197950258004d080a259222f08531f220220)
private def box18 : Box := ((72,⟨[73, 127, 63463, 131071, 524287, 786431, 1048447, 12050431],[1, 2],2787593575069357764299296416232621940771973,142,12050432⟩),PP77Packing.unpack 260 0x117a4744ed9026001423e40051ca94960580510f92652948a14065ec9d1792f24e0087c304400000cfc8000000a10426814a044400594281294913b4744c48b292427494b2c140a549270081140a5296405297913222244263e4444401fed2921f2ca0444da50a50a663e87ca509285e8bd0b209000240b43e94900012412449c97b4a85961868964447c2349e96684024c849c2412294111126005294b45292224b1791f4c00890f91401a2d222)
private def box19 : Box := ((72,⟨[73, 127, 1471, 63463, 131071, 524287, 1048447, 9437171],[2],1361129644048928658280443688313421216171,131,9437172⟩),PP77Packing.unpack 168 0x87c9fa2f43e89c21024e1948a5223e562d19a9203e108140a5428641625e8585a9208488f925b69248292cda8b10911f084212294a1915158fa248b002b560459424522223e4c01494093a2f4d8f80124a87c212948a0580527422222220062c8020f865b75a65428114a5022b3165008)
private def box20 : Box := ((72,⟨[73, 63463, 131071, 524287, 786431, 1048447, 5978143],[1, 2],10889036484762171533412790773154889435547,134,5978144⟩),PP77Packing.unpack 149 0x55c03fc97c50b094820920044e4fd2549040a9b1f0000844827e87d1b968547cb22864c49c2c591f200028209040b0824a8858426218205932c322c220020102b22644089ca5284808fa1f0c888f81425009143226404c532423e189265964404044900)
private def box21 : Box := ((72,⟨[73, 127, 8191, 63463, 131071, 786431, 1048573, 12050431],[1, 2],43556149615450713722906747315832010292751,136,12050432⟩),PP77Packing.unpack 211 0x11791f2850a184d2090bd0f952d0832489ba65851a12806142c624d294b45a658411188f8164dca09083261082222814a1c8294252e0a54422d0f95290862490fe687c01a1202960044bc9ba6d8688d0a161a216108e3220a34ac5c69091513447c0b47e58026180041a52a24e18044a85442224814a52952122948a5294b8841a5a41111251a65622)
private def box22 : Box := ((72,⟨[73, 8191, 63463, 131071, 786431, 1048573, 5978143],[1, 2],170141195093908923314838714537323025489,128,5978144⟩),PP77Packing.unpack 194 0x8fc8f964dc83428510f90011f0848908029445e09cb002860452c0a4447ca2580041928a489d8f92f20208011f60402c30810f93765e1a4482013f8c403024c01a845002b510099f81f0c02348142004bcb0043e49d02a101207c028449c939532080058a8c04489c88f960047c1000323e44405068412122ca50429148b04c1614622)
private def box23 : Box := ((72,⟨[73, 1471, 8191, 63463, 131071, 786431, 1048573, 4681727],[1],21778071963252211810462780430825182120599,135,4681728⟩),PP77Packing.unpack 190 0x9d2f27e04dc212c08978408a3484880a3f40a044c49d2122ca5496111111f0000063e447c1f9232742d013281110100011f000684199129029593429122764e49d30c182c5d429216489589b9434c7c0f9601281601283520194a508296d2c021b2cb2c08b0d4d40ad4e41b0ca47d204984420a5964500494a9284422)
private def box24 : Box := ((73,⟨[73, 127, 1471, 8191, 131071, 524287, 786431, 1142333],[1],5316913652260635729878366880190191471,123,1142334⟩),PP77Packing.unpack 280 0xaae50848a7826d6424850093a5f23e0c98164107cb118112658304a0bc452b111349208512da5144e49c01b20c098328134a0586da5a4888a05b4130b032f0d10a0184b0804a1323e49d0f9113641813424522ca908224a98490a092c01343e54e25b5b402950a887ca523fc14b4158a5858a1526c5b0003e9b641423e9a1f2d2a059605022a1240a14a162d8321272d247c0025447c97a1f0b340a089e34961009144a12e36db258ac542943085292444ad2812268942)
private def box25 : Box := ((73,⟨[73, 127, 1471, 8191, 63463, 131071, 786431, 1048573],[1, 2],5316913236076618328954028723253872591,123,1048574⟩),PP77Packing.unpack 255 0x57c9b81f0000023e54c65b518b0944001fe03fe8dcb2d32979207c8a58584a4a07cb102942444dd13942456c01a1860c1448428fa24004b0286044bca5284828054091c4a0052243e4bea392f4802f44ec07c900010f968c5604cac49282365a60894815290694b49141917920065481148b303e5914201084a0499650a115130542b2513e02c376db042cb4cb12c54b23f644949088888898a1123e001e891f200a580bfc3020c0128566)
private def box26 : Box := ((68,⟨[73, 127, 63463, 1048447, 6291437, 24100861, 33554167],[1, 2],21778071521716820954543862030505538792571,135,33554168⟩),PP77Packing.unpack 252 0x14725e445800016408bc8a058140b1029409bb160520c08b003e5002c14a0d2922f24e0c0102c01f282410a54850a9694a109d9fc1f286930002ca404dc2c7eb03f16004840a1860400cbe3204b14a85224e004449801021f25e0047c8b2c25242022912f00000045e12a21f24e982000042722840a10243e049db023e0991480089ac4523e0004529164924860b2965806004852ca523e87c0008f927408402c5000281521043e4c94)
private def box27 : Box := ((70,⟨[73, 127, 63463, 1048447, 4194271, 6291437, 12050431],[1, 2],1361129567148826206221980852191893575233,131,12050432⟩),PP77Packing.unpack 312 0x23724e58161a40a108bd138502449c0a05910048b4ccd22266e01fe8fc13a4b02821f44e4500914a489d13860019112723e118000488f94700009211658001600445802488f841a4c81423e07c2090640a05888f9240a1224f1948b294a1084a10b409139652cac0410b498a50804899796528141300804a091b92f06941299400b2284a1681601283e5c1151b45848a090925036249424c87c8898fa1102048fb1f069424142d8f841b4c012c5a692d2010644a94a12c4e8fcb081498fa52450c099a528490fb112490093900016404522)
private def box28 : Box := ((71,⟨[73, 127, 1471, 63463, 1048573, 4194271, 6290681],[1, 2],166153525399853110659517792410519351,118,6290682⟩),PP77Packing.unpack 298 0x49d17a1f06cb44087c893a750824208880c9dab937228140000b022cb000812f2004046e47c0a00d80481a490024e8890026ec9cb222d8120095d179482447cb0b4080fa5000b222203e50c800008f90111f2000029131410f96900228114a05924285a69965494c1924887d1a84cbc9786888bc93911231f42848a489c939498a528026452840110f964560242da58532525464c3004a42487c8f80124209293694841292942160412a652a42052b4a8c7c9391684d047c000a05b59a12a4a102c8a522c8a92)
private def box29 : Box := ((72,⟨[73, 127, 1471, 63463, 131071, 1048573, 2096893],[1, 1, 2],5192297255904662740073276326964409,113,2096894⟩),PP77Packing.unpack 264 0x29f968bd1b822f0816011581f00002845309140139408a90203e87ca98040b43e1a008116981f000022f11714961022960504c8fd60096853424d81f00b1340b4d2500ca84909352904a490fa1f03e88c1960908fd50f91f83e00045228412849a4a122c893294890fa2723e8d2a51832940aa56243ed23e89c8b2024e400010492a21f4d32a4a8a952a63274cb4829649b62b1508f91482d4f3002b42458524934cb6c300092421124e9c242090a1521028)
private def box30 : Box := ((71,⟨[73, 127, 131071, 524287, 1142333, 2096893, 12050431],[1, 1],42535298920068532939878931974267076569,126,12050432⟩),PP77Packing.unpack 267 0x85e9a3f2816d200c102414091518fa58a18115ab93d0fa274062c40a560814f8e3002d326814a089c10a050843722940a04dc993804a1003e400005801400a0509247286687c0300024a2512181113350fa140a102d21542c8f94001020502b420f960147c08811b96008fd2000447d30048011413460244a270800148f858b2202cbe280148f84810a8c9d8f940fa65604c3000262a12f24e562b160144c089794820102922424454242a1658150256)
private def box31 : Box := ((72,⟨[73, 127, 1471, 131071, 524287, 1142333, 2096893],[1, 1],5192297662334302561838817958805529,113,2096894⟩),PP77Packing.unpack 213 0x26e47cb28408fa43026cb0842148a54860049e2844401fe8bcb23e8bc0b0000026e99002608004500904a52c208194295c1f03e049c0000110939211142124a1274ca5489c247c979372c6e100850a809c0f800060b0044140022422002a2f286952811f02a70924843116258948a4c52914b083f24e1801400030209441b0c808f91114a04144f047c00f94000a0cd94)
private def box32 : Box := ((73,⟨[73, 127, 1471, 131071, 524287, 1048447, 1142333],[1, 1],2596150069260287729537092818973491,112,1142334⟩),PP77Packing.unpack 265 0x46e01fe4dc97814252821f22c343e580003101140a5a1161a2d25440db2a65801647c0099b22629647ca4852c250a40a05804a54840a54d8a44bc13801647ea05a0504a1c87c8f9024a5184925029591391f0c92d2b04a502811f63e49eb2c81252c10a51296012c011f23e526a4b045900165800271949a8dc00a052a3658003165a4020b4595a90294a5062cb23e47cb23e0528403647cb0b048a94941284502d323f4400502940a528418a544914a89e)
private def box33 : Box := ((73,⟨[73, 127, 1471, 63463, 131071, 1048447, 1048573],[1, 1, 2],2596149866045370906308336355349011,112,1048574⟩),PP77Packing.unpack 231 0x86e01fecfc93b1f4848b20295a049ca191270452b4241009165224e2992f423e4104a165091150893a1f04c20058434a892b3316d084a550952403fe47c0bfcb1094b09050b22b48b662816d008161a5125d4a94c020509272801f0022a2052586596128868b52a428d2a521284209491f2c8f927284990a087c80000f80016528069084496d0c2459430085a986041090500b294a5948a12ca9450)
private def box34 : Box := ((74,⟨[73, 127, 1471, 8191, 63463, 131071, 524287, 786431],[1, 2],2658459153347360645212418074114633029,122,786432⟩),PP77Packing.unpack 292 0x8fcaba2f0904800b294248da2727e100a4e49da904a652a261b2cb4e042c10d143290154306a410f84254043e44449b270a0420c40888528411093c272da1662d21c42a31f23e522c8a128c2c584a452a16581f2ca10482424c45084b05294b844401fed1d1bb472c20858050a2102949930ad2a05008a45a52d2c24182a212f22c880020b2281100ff817f91f2b15a50841241029101ff9691ca81427e8c7da05911600097942454002a302400f858a804450604ff43e5244f904c19303e05028140a89456)
private def box35 : Box := ((74,⟨[73, 127, 1471, 8191, 63463, 131071, 1048573],[1, 1, 2],20282440173683202959779162024083,105,1048574⟩),PP77Packing.unpack 237 0x21f2ca47ca1a6005081436c02490c2004d0822f65e47c8f82f0c890f940a1089c8f965800214b0026e529116580140b2843102940090024444522cb23f10c892120c2444520916162a14b194002c8bc138004a0c87cb24b4a52849b22840244bc8f81f2295307f0b20840a885911418fc418f92722a0649ca052a424546282c250a04b2870205965910040b62f23527594a0594a0528401289229412458)
private def box36 : Box := ((74,⟨[127, 1471, 8191, 63463, 131071, 524287, 672767],[1, 1],10384603836827642736631664542062687,114,672768⟩),PP77Packing.unpack 218 0x65f591f2a26528c88bcc9e0f860047c22c10446e1625f5450029111132fc5e000122c888889b22a264bcb228064542c012487c8b26244ec7c1381f422806441226d420548411792f00c00b2d168288909221369b4209084348a47c91205a2726e49c8f80442889a4449d1ba13702c802410092272290014a104220a4244902c112492487cb2b649216494b4594b4623e0124)
private def box37 : Box := ((74,⟨[73, 1471, 8191, 63463, 131071, 524287, 780287],[1, 2],20769211927577810193887912675768379,115,780288⟩),PP77Packing.unpack 218 0x44e01ff0be0f950f86459410210c082447c88f949b4d12522c24c5294a88487d0f9644047c801a5069490f81f0ca4c194b02529169c165b1f00c01214469690821279b165a1f2c1030048491b23e98600104841ad080124091b84a50922743e4bd309421002933600444c109432c0db83ec8444591f29412928149390942007d3482612e40a0569601026c329483054c629442)
private def box38 : Box := ((75,⟨[73, 127, 1471, 8191, 63463, 131071, 524287],[1, 1, 2],10141229758290405560865802876977,104,524288⟩),PP77Packing.unpack 270 0x24f495363e58600596100814209a649c02108040209494a104a53891420447c8fb1612c824584a5a0202911f43e47d88802124c8b2c8a412284003fc07fc0bfd1781ff91f85f4dc00b00b26591f04c0244580a434a08dc9381424942916580050b0da1040911f23e11a2c8082102d0ad0594a12a16944502a2f285091391f0c00a12208490f922014a4452ca8009fe47c8f84a85b4b00084a05296298040b03ec4528409290a56249d0a59529048249817fca07c214b5029094a1066)
private def box39 : Box := ((75,⟨[73, 127, 1471, 8191, 131071, 380777],[1, 2],38685693619605564216767403,86,380778⟩),PP77Packing.unpack 147 0x27b1f44e87f1210423e50824208584c8803224e990413281420852826e004447d0f806034284834864c81442969b647c8a9281420194a120842052865a0131649ca50c090fc11f081111f2a00269a69285393494a65800204803fc210096992490a58)
private def box40 : Box := ((75,⟨[127, 1471, 8191, 63463, 131071, 672767],[1, 1],19807097709513382434871863201,95,672768⟩),PP77Packing.unpack 145 0x23e595ac4bc8f94812c49cb084a5225e98148f81270022802510882509502885094210c0134602c9fa2f64b4088f84b092824011bf6089c9b924a9852814d20522a424c84000407c244014ca4140b164450d991381604880502a4b40f9402410)
private def box41 : Box := ((74,⟨[127, 1471, 8191, 63463, 149503, 524287, 786431],[1, 2],41538463342819682539641240069756189,116,786432⟩),PP77Packing.unpack 210 0x12746e55c9384a14a40000a0c7cb4c8f94801b41243e18011f2c0925049412126d8fb6c90912764840b6824a444522d10a5603e80047cb2a9248a5914120449447e18011f00cb0002826d20848a59701a5d148b2cb2b15204526922f66e85024e0191f22950a508020403285348dc650881449b09324424908fa421b840b02806d662941252925244502)
private def box42 : Box := ((75,⟨[127, 1471, 8191, 63463, 149503, 524287],[1, 1, 2],158456864020440506057014182057,98,524288⟩),PP77Packing.unpack 174 0x14bd0fa421184008939499393740ca058482816c25860a14a40ad003e50002c252904a92024ed8502052c8a258141250852447c8f865044c52549842934938612914210840a52494a08401fe47d8f91f43e444580232704e47f9a1300c3092742081110425622c892944b358b2c8fb06102090149a252)
private def box43 : Box := ((75,⟨[127, 1471, 8191, 149503, 380777],[1, 2],604464531375694911677523,80,380778⟩),PP77Packing.unpack 125 0x65e4bd9791f83e5940ac4d42916048be0f841250284113b4a922222925a12228168529265811f449021272c8205283158b64200c0a059648522c8f94991a447d36081649e13840252841b296508248034242224)
private def box44 : Box := ((75,⟨[73, 127, 1471, 262111, 380777],[1, 2],9444785443585053112053,74,380778⟩),PP77Packing.unpack 206 0x44e4bc2381f4805009780149303e00166814a5282490f84a52a4124849c09b84a0fc2705e01085001413a610816181800408a982420d2942119270c00300684a82c102c88b444602081f296122b1480a98050a8047ca85440464e52a618002272850b582c097a272e249da10801f084021816808a4549420447c82d0a240080a048162c30814080300)
private def box45 : Box := ((76,⟨[73, 127, 1471, 8191, 63463, 131071],[1, 1, 2],19342897608161952443729871,85,131072⟩),PP77Packing.unpack 274 0x15724e8bc8f927282483228412050831f2948b2803369965a4a1688286102094a4c7ea522c02010824b2a4b2a6d960182065890c204452942052d148908fa1f43e19106041084e87d0f96010858b0c002458600096c08ad811647c032224cb081408b4942cc21817420c01fe03fe47c8218a0488f8659488a1091647ca8410295125961a2650cd340a5202ff2e256b6c9ea1082272a22c0a44bc348492487d13804032264c22064294a59111f23e9085292c15289c0b0222620c)
private def box46 : Box := ((76,⟨[73, 1471, 8191, 63463, 195071],[1, 2],75558382911695136543291,77,195072⟩),PP77Packing.unpack 263 0x48e1a01370ca52c0082986594200500d25804a0b25e4bd80a80189c9b94a8c7e8fb060012296542491510a0849da9442814a049e29d4121042814a0d94a0f81400b69448898f91f2ca54028501f6e324c01309152102c8f91f2002c120452294a850f050281024e129509381788f92f23e00c948148a09062890435447c138163102ca548048f91f24e07d21043e010090140938014808b4858a845950188021a64e5a12432b521002cad42d14a58826)
private def box47 : Box := ((76,⟨[127, 1471, 8191, 63463, 149503],[1, 1, 2],302233059412956083322711,79,149504⟩),PP77Packing.unpack 209 0x12781f6c8fb40b0022f2124294a048bcb22480659428104ca045948a5914091392705e01084002850280650028539228e58052768509380412102002c009391f02cb202a681f23e47c28800088832c20409864922a6458132449093a2f6813f00c003002c024194a04529231f04e401222e112449c13820488b60925290f910111614600ff01ffa843a52a15250)
private def box48 : Box := ((72,⟨[127, 7933, 70607, 262111, 4194271, 1224734431],[1, 2],664613998407203261676263040492747873,120,1224734432⟩),PP77Packing.unpack 127 0x10bd13800040a053d1fa3f42b16d0284097a24120850811f83e8906a4008b00045e447c0fa016591011227000c0008897a412087d98a0881008041ad801272c08b2c17080b0c081a1029248a4449463e9a40a3000)
private def box49 : Box := ((73,⟨[73, 127, 7933, 70607, 262111, 524287, 4194271],[1, 2],20769187467183217029338006103537033,115,4194272⟩),PP77Packing.unpack 320 0x32e8bca009c22050a11f8c300068001012f49790f91408000938640520044ed9100023724e480547d1024440053ca39412489c2142223e0008000047c205280111652831f022c214000087c9794408f8041211f03e04c48da0491792f4423ec12810104a4596000980012f2083e164c24059480a10200ff64e00984b8128152f4aed294189fa272c12059200465502d01102370220900404a120009649420d524d17b22703e4100000222287e47c934802644da656223e584a4528142044bd2db4010f91111022f43ed910061f00400024894520d226)
private def box50 : Box := ((74,⟨[73, 127, 7933, 70607, 131071, 262111, 524287],[1, 2],649037263093198183725458321123433,110,524288⟩),PP77Packing.unpack 302 0xab807f92f64d17969a4a00580483200d020a5023e98412044daca1068600d91f0c9a0f8060562a408b8c0a050822272c9381f24914292c080f86812c2852084b448c40581f2c8302a48a5a222d2195881139370a16934c0322940a8a8848c9d3481f6825b6044c8a0f81f2f111370c108fa607c938001400000a58402450b1425824a2538c02104841a2a3f372848a50922434b09211f24848a52b4249094204bd110a00488584b687c10fa110132744e49cb23e58410012047ca05b650291148a0b222933591134020)
private def box51 : Box := ((74,⟨[73, 127, 7933, 70607, 131071, 524221],[1, 2],2475880672215805568533426149,92,524222⟩),PP77Packing.unpack 231 0x51ca3a4a087c8250086100862b0444e59013f46e18040b02223e0124865200101334a0d8418fb002513a124a100a4e5860c1991f0c800120892813272921f24e549048201465e49c0f91f23e44400000194200c49c032e825023e000102968205e0a165805082548241f05e407c8a12859a542ca58141308043452c2102c092005224e47c90a56284a102a127d948b2c00fb7509424444544922)
private def box52 : Box := ((73,⟨[73, 127, 7933, 8191, 282427, 524287, 4194271],[1, 2],2596149145881261666955401448508253,112,4194272⟩),PP77Packing.unpack 271 0x10fd23b2743e49280031f290002720a04348416858a50a02f2af09ca05a6e1a184fda0d02c00b2024e447c0b23e000050c01b8482048a522848a124d120f91f00682232709242012226243e84d224e140202443e520802121f2d08a568db69260b2246e47c32202811fab151913a27464ec8bd139600f86d00a20ca04122a40b692412452291261593126129650814a847c0a405c6149625a42124095188fa4b48400a0c594a52840a5242c24b020ca4119644504)
private def box53 : Box := ((74,⟨[73, 127, 7933, 8191, 131071, 282427, 524287],[1, 2],81129680151760066993647149470653,107,524288⟩),PP77Packing.unpack 220 0xcff1f94b0202e9b93f002c002018000048b060a34248847c8890f842052821408f8645a106052243e49e0f9502c5a1f642c216814284a1060243ed2978b4ca140b104003fe13a6584a418951259011f85e87ca4c9d13950b2922610a2649164487c8f9111121f000b1f04c0008f9064c12629592c7cb4095252850ad4840b2840a1044c8f9274b51b82c252953211160454814a490)
private def box54 : Box := ((74,⟨[73, 127, 8191, 131071, 282427, 1015423],[1, 2],19807069091099564448737338689,95,1015424⟩),PP77Packing.unpack 163 0x592787e90926590061624c24cc7d320a489a0914425e47c1386109640184811f22042925647d25a4a088447e25c085212024ed83e09d0201042224e9a607d32c010f9482054094a441850810f941a0bd9a05914a0122429148a859509a92cb24d8a0485814b40951ad291f0068)
private def box55 : Box := ((74,⟨[73, 127, 7933, 8191, 131071, 282427, 786431],[2],40564865866359977929315382227263,106,786432⟩),PP77Packing.unpack 113 0x13723ecdcb04292f008427002810718a50c25094103224e07c2012220c284814845e87ca920ca44122c88b68520324a2121f84f07c80b43e5800490258684612840a0804d9610c20002c454)
private def box56 : Box := ((73,⟨[127, 8191, 70607, 131071, 524287, 672767, 1015423],[1],2658460202496527835729747543227711853,122,1015424⟩),PP77Packing.unpack 191 0x1346e4bd8a92942447d280c5a058b6c02c48bc8fa4a10ec979112702c0a47ca0500a11049205242cb064b721f2d0322b42089c938525044ec5884124090048312490a5229645023e54a314b2c294a14a12c340a2a022744e985920dc30025e5024811f00400c28550a1588a9094810f94342a6d08049362029488fb114a540)
private def box57 : Box := ((73,⟨[73, 127, 7933, 70607, 131071, 524287, 786431, 1048447],[2],680565979156652054749786501054386298557,130,1048448⟩),PP77Packing.unpack 189 0x24e4dc8f8530d10200050bd1b94117c529a4a928252194a0514a687c0b49412500924b03e52814a502a44c9088812049d1b81f2864447c3442b4a8542d408f942414cb042a0508f943222d4b48214a9082688851a613044405062cb294a1b69911508f81f0cb02842529488284509124a001028609ca059480a000892)
private def box58 : Box := ((74,⟨[73, 127, 7933, 70607, 131071, 524287, 589751],[1],162259659688909033895424614567817,108,589752⟩),PP77Packing.unpack 249 0x4dc247c8f910687c24445a314281423e5a4a50a149088f969a14b4c0125911641ab59888f95a54804bc12915343e5525e986041243e00184200983420548652229424c7d1f92700081409381040b0065e47d90a1648400f864454a1242494d2681848888808fd272db09024370e220f84130812610264e55b607c00b0c00089381f0023e4180036204447d17927004400002644e5062d2045833618004aa12291521262062a4b20)
private def box59 : Box := ((74,⟨[127, 7933, 8191, 70607, 131071, 524287, 672767],[1],20769240785766084992012281837643463,115,672768⟩),PP77Packing.unpack 243 0x2372c287c802960a601495a5423e92c102584a52809608fa4b400c583047cb2c8a58508ac94925003fd345e49ca596524a618160285b412144826554624ec7ca448bdb2ea5520922764e59618420c502c309418a087cb48241305e8bc021396001800014134c000a16801f2222c93827004022228216502862047c8fa4132a240fa420005a22934281264e190c89a191443286580160050222816000880d180016d42)
private def box60 : Box := ((74,⟨[73, 127, 7933, 8191, 70607, 131071, 524287, 786431],[2],5316926783396907025777651354943529021,123,786432⟩),PP77Packing.unpack 170 0x87d323e9224e8fd93a261a148b09222fcc8fa4b400a165002429048b028223f4c9ac9b652295201445f929610081654e8a10643e994b4404c4c8500a5e54a611b9221656a26904c0a400444529521084e4458005a6096d65b214b4c01b002961029580f969a2290168a45a14803fcb20)
private def box61 : Box := ((74,⟨[73, 127, 7933, 8191, 131071, 524287, 847283],[2],81129871657718897086773263822679,107,847284⟩),PP77Packing.unpack 161 0x10fa6d842099272d12f05f12811f43e00049ca85a042121848910b4422d2c7c08fb16a0308114a1840a934424c880212971a849d9796562b012723e014a650c00a50805097827aa424544ec0195244122c32a12116568604400087ca5094b0c082458000114a45295090b20)
private def box62 : Box := ((74,⟨[73, 7933, 8191, 70607, 131071, 524287, 780287],[2],41538490079390783385554198099151171,116,780288⟩),PP77Packing.unpack 150 0x23e1948f93727e99414a80bd0a50821f644284b02094241a0a048293922f0a5a056a40a5481532848a44cc52921f2220003e59680a0084d9272b42449c9b912f2d0a45a14821296005b2112014093f272222b1652b14b0000508094a5008732ca40504)
private def box63 : Box := ((75,⟨[73, 127, 7933, 8191, 70607, 131071, 524287],[1, 2],20282491852674578033334080249673,105,524288⟩),PP77Packing.unpack 237 0x14f00ff01ff2cb23e52821f45e8dc8813910151386c447d32940a52091460191243c1860502559614a4a102cb0a421894a43052c82928400f96184d0f969082420585121d2e1654848a58296458243e90941214242a4a5284a59788a0104402ff03ff04ff2d323e49c9780012408888fd2763e5e16908f9699604120494245c4cbaa5247c8f9125a050b21040b2c8808fa6d004802488ac56a0408f91f49647cb00004a8208)
private def box64 : Box := ((75,⟨[73, 127, 7933, 8191, 70607, 131071, 294911],[1],1267653860229673290135743493441,101,294912⟩),PP77Packing.unpack 230 0x9f9270ca94e9647c20542d48f9105136965024094a166d139641045e92c8f96540b00591139021f294921049511362d1b94a4529224ac92952124c04911290acb28152040d20850fa06942c04a94acb520ca94494656a0652a44b2c24128a4a8d842960c102da27494193944a580015324694b28419299420904c252848f940208459649cb2811f63e904844a5023e8908250b8000506)
private def box65 : Box := ((75,⟨[73, 127, 7933, 8191, 131071, 282427],[1, 2],154742879666594950844951619,88,282428⟩),PP77Packing.unpack 219 0x2a7807fa429094b2942094a43042e1659274291f03e92904b00821144a182dad22946984b416a09430f81f05e903f01281215b84847c2528148fb1f42a22094888f91f0d250c80a50814a50914252c2012004a4a5285007fc0bfd1391f45e145e92860087ca504c0012100914a108802f28403404b1591a5814a50443e5842050924a10960450914b2990400f84b690252194a504220)
private def box66 : Box := ((75,⟨[127, 7933, 70607, 149503, 262111],[1, 2],19342872844125113590685919,85,262112⟩),PP77Packing.unpack 276 0x13704e49c00801b96881024e87d2414c2506840b6d30f08309111269b0411161b1f4c188008244004de0f91f0400026e47d0925081270000c7e8dc9ba1f008420594a140b542447d324806192106c3081049350822f03e100c219404212c32131464899641266843e89d2d0811121f03f0047ca040445969109121f2d09ad087d100a190fa747c313943060842108a092229104724e49c0a8144004bc0a45a1148330044e9965095224a8009a3060000845002941a58014300)
private def box67 : Box := ((75,⟨[127, 7933, 8191, 149503, 282427],[1, 2],2417859769069523956238379,82,282428⟩),PP77Packing.unpack 212 0xfe1f91f03e09a647c000a8c45a59080f91f23e0c44050003e87d0f91f09102480a14028012f83e87d3083222744824d0000f9402c092cad03e004124965288253c4fdb4a4204bca18148ac503e010229421047ca90810408f91f2280040a41953c052a14a05864e47c08211c64cd42868a8487c000292c2109016503e5208016591016181f4c08b20004c8f910004a504)
private def box68 : Box := ((75,⟨[73, 127, 7933, 262111, 282427],[1, 2],37779167455144389471069,76,282428⟩),PP77Packing.unpack 270 0x22f25e503e4005927202c001811097b3f4848324e47d2005914b2a618004220f85a120b4a81044043e4bc9f840a580058308161009938011f08402816594820404bc9384a50a04ad0d10888000b4c82000dc97947223e444407c0207c0108008a1b9270d020942968cc52c00b447c88800b144d88097a27a8161044400047c20d9402040045c272c0a5003e994a045202cb2002804936ca480047c021280425002444e49c3110b72216a14a52462ca520c013000)
private def box69 : Box := ((76,⟨[73, 127, 7933, 8191, 70607, 131071],[1, 2],38685856892645779951313079,86,131072⟩),PP77Packing.unpack 251 0x6ce508161496050094a184801ba489a52d245003ec7c8fa4032840a1242a681a94c800a5084a1960847c0290455c03fc07fc8f9689ca444dc32204f07cba2811f0811f03ec7c0a1028412004943e40101043e904841212811064450a80102516528140139420c5284210942149588979618801316584250cb0a488b0c0102108500a04bda56022c32200816591f020c18a8800bfc0ffc13fc8f8112274484a5094252484a5296259160a18228)
private def box70 : Box := ((76,⟨[73, 7933, 8191, 70607, 195071],[2],151117006747125652558659,78,195072⟩),PP77Packing.unpack 153 0x49c9391f44e19408218013700280040088f80652008024a52816180503c47c32a5a0012224e580610444e9952902964007c2d8040328152c12858a192f83e4500c2140085270280311134b4d30c88120594a45965860005029400a122965294a502a40b04)
private def box71 : Box := ((73,⟨[73, 127, 1471, 7933, 73727, 262111, 524287, 4194271],[1, 1],10633830356490282213129324627347352141,124,4194272⟩),PP77Packing.unpack 261 0xb0c659270821f00000adb6c1251b60050a016591f00003e00012811f2cb291f2a6184a012ca00900ca05c54864dc93848b0228213764e499148fa4322004d0a59688150860047c0241423e0140a21f0cb0024cb2c020250284a5049424c4bd30c0921a2490f86841932430841a087c8f9600594089323e5a260019140252d2150a5293224b28234a898dc96591f23ec9c0088f824b0c000a04bc89a4089a26d059014245a647c0000a50294a506)
private def box72 : Box := ((74,⟨[73, 127, 1471, 7933, 73727, 131071, 262111, 524287],[1, 1],332307277869154801861175328973984941,119,524288⟩),PP77Packing.unpack 209 0x107c8f9272da500912f22a11f43e47d2050b14a054c0125825108b2002d323e92d3408142509c8f810408f80402049ca1128040a88010a4a102934b2cb62811482549708f9647c8b24e407c2500d4a045026940a16c8f806010f0645091492542f0fc2724e089d93801400b047c8f8402050226c89324e500c083048444c9212965a2294a11594a48845296d001fe12)
private def box73 : Box := ((74,⟨[73, 127, 1471, 7933, 73727, 131071, 262111, 786431],[1],166153744572417575349942541102068111,118,786432⟩),PP77Packing.unpack 190 0x11f44e8de88fa64fda9023e4902952724e09c02109242044010458041207c008b2023e47d08f8002311488f961009215a289c0b0008161917812783e5a492128509380483000444e5b1f43e81223e100280610209314a56848a84502492605a4091247d00289d65804a54841a597044c485694a058511210d2050c3513926cd052)
private def box74 : Box := ((73,⟨[73, 1471, 8191, 73727, 131071, 524287, 780287, 1015423],[1],2722265436492707047507981815081018203877,132,1015424⟩),PP77Packing.unpack 181 0x22992f65e5950f9204a08986001243ed864412906509104aad08112f4ca41b1f02044d3081640192f629513043e0005282252c47c0b43e09c0a45284a0407d8a1622b16452295b24e4d6c0208c892c00a52948fb1f4c02110c8930c240184a4452861002495290a6d0914ac92a5254c249491428194a144)
private def box75 : Box := ((69,⟨[73, 73727, 786431, 1015423, 1048447, 1048573, 4194271, 5978143],[1],91343860095718819877376642810754862468253623919,157,5978144⟩),PP77Packing.unpack 199 0x4cb09f09cb2263e044490dd8f941929396011840a9686ea16c44899411139274c180f901065914248f960090494197a1f42858a407c8088f91f6a60044859012f2c82049cb006c2009940a005044281f6464941032940893c71004d218021684047d323e8c47ca04449910150893961816434d4921525145e180040b894225003e1008401a14)
private def box76 : Box := ((73,⟨[73, 127, 1471, 8191, 73727, 131071, 524287, 786431, 1015423],[1],348449979359866695462055891160085313276827,139,1015424⟩),PP77Packing.unpack 286 0xdc1f47e87cb694b2840a1268248f801fe59528969647d030048412997d4c838a45b4b22959a47c8f91f281534122c34ca1223e40045091525491f0a21521097841f65e53d241a326419900694935252a06030b4a12814a858934230c08acc9c3220d10b2c980b00896009263e52a536850245444c249302e2448923e80164d32c0252a430049692262423e52840a5094a092942892a5247ea14444952923e54294b062a161640d32c24542d2d8490a52904a582ca584a5c0a760c96)
private def box77 : Box := ((74,⟨[127, 7933, 8191, 73727, 131071, 524287, 644297],[1],20769251869501373446032252154592913,115,644298⟩),PP77Packing.unpack 144 0x4bc32c25a6410814301688ca129601a6864528623294ad6686945a1f23e4454c938321521006db23e89da8c9c08100a38d08f841108b022dac54d88a52a4211086992d4971a2687c93a60047e192b6402d320c01219488b4c030048652202)
private def box78 : Box := ((74,⟨[73, 1471, 7933, 8191, 73727, 131071, 524287, 780287],[1],21267719667268365014265798331372952367,125,780288⟩),PP77Packing.unpack 144 0x43e47cb23e9223e96e0205848b891f28048254d22942549428da48b2c0f80017523e5810601108169a487ca96a6d2a150b460ca991f4294a18142136c0340825b1094a4003fcb6c9392709692d92488b495127094a0129431088b2a65092510a52)
private def box79 : Box := ((75,⟨[73, 127, 1471, 7933, 73727, 131071, 196583],[1],158456558748071466208664431593,98,196584⟩),PP77Packing.unpack 283 0x8de289c3496010423e0112c3040b342582d052d2848b483534a69b5134dc965e09212f83e89c93c0600194012102a424509159b08a4609d0fa2490b2a424560a4248d807c52c300c84e166c323e984182812814a120f1ba410f80058a40542cbe004d25082521843093a1f43e47c08a089263e4414904825a504da5804b2a40a92a253949124261940a5008690284252d1689cb45f1224e4dca004004c500880612440804258600d0286980410a5496050a6540c02447c8ac52)
private def box80 : Box := ((75,⟨[73, 127, 1471, 7933, 8191, 73727, 131071, 524287],[1, 1],10384642052513045931093647804273421,114,524288⟩),PP77Packing.unpack 271 0x8dc03fe0f94b8c1f2b4a91b14a122a4a50c20010914b8b2723e98026d2a14309014a529654d0b00443e52d4b005969a1f0028610f8024250840ac5291f2c08b022c003092160b05a6523e0d2f00a5cca604403fe87c0bfd0f9274ca92804b4814b04dd9ba11f6222a40f914a08d94a580a41511b92274466294b052942905202c00888fa74c7d30c648b05a21651a49291524544a5352db4c1b90600c9c08fa2f202240023e001004840ad240ca0425285b0842529294b40)
private def box81 : Box := ((75,⟨[73, 1471, 7933, 8191, 73727, 131071, 195071],[1],10141219360022900556576751481553,104,195072⟩),PP77Packing.unpack 248 0x12f24e581508f860014293699400a522859323e07c008b481512059689a840a1443ed91644c9c9b91036c7d2448059015913a65059026da2f02a412d06c8f848308610204d22e814b09941a96c6904c020496b4a5024ed0ca52263e19689ca087d18a084500a21f42848b48489b23e52c20520c8f914290293052059659268885223f1a21759699717845804a52805a85965949247c20924829582c52cb496990142106a)
private def box82 : Box := ((76,⟨[73, 127, 1471, 7933, 8191, 73727, 131071],[1, 1],19807170600287716329212144883,95,131072⟩),PP77Packing.unpack 263 0x14f25ed6a2612848093b1f24e8fc328102702b04a40d4951a186108890f861222968002a0591f44e1970849a9508800a0452a15a985362a60d09531007f80ffb37696149647c08f800035207c1204594a1c2b017f942523e5915802447e307ca526d20a929421164e596122840a5294b087c2509016924e000852948309116088f952d4ca4542c8f91f02e32c9790000148a892294b2d311258015252969a40b08048a508142852f100ffc13fc8f914245091644544)
private def box83 : Box := ((76,⟨[127, 1471, 7933, 8191, 73727, 149503],[1, 1],309487331738409942030394203,89,149504⟩),PP77Packing.unpack 203 0x43724e49c8b0dc12081601264e92d245284a100b61008069801650a0965b4a0c5425e991f44cb2c329114240944e5823e19048988fb42049224a0605096902a400258148258148304bc939601943890917e272a652a1488b4c03a5858252d224250b36581425950a805491160050960922b41f23e142a626594a582490a542cb168420cd2)
private def box84 : Box := ((74,⟨[1471, 7933, 74167, 131071, 262111, 524287],[1, 1, 2],324518852156655958970786371655019,109,524288⟩),PP77Packing.unpack 276 0x12f44e87c8a452a12f26edb1f080482d2c02c47ca4bc8f800424018220a040250b4493481224113850250822f4cb4d17b10060005066423f14800160004594129b581b44e08840902c0f961268482852d10285a4a4447c8f8581386c9463e87ca583418b2c1106445858a0019a1f2804a5081647c880b004db24e0444944ec54e2018114b090600182cb63e49c8a5481f6c000030812424580141ad0296580140b0584a500b1647cb2801f2c21202d001a594254294024c56)
private def box85 : Box := ((74,⟨[1471, 7933, 74167, 131071, 262111, 786431],[1, 2],162259529240289575791728892157049,108,786432⟩),PP77Packing.unpack 144 0x49c8f81f44f47d000b0a143b24e00c1024835003844dc2047d212086421425e47c0a49c24d0932101f2e2a047d2142c8f80004051f2c25047e342cb685116da270c1a90081616292064059600054d102492cb8540ca449a420184a41229592c540)
private def box86 : Box := ((74,⟨[1471, 7933, 8191, 74167, 131071, 294911, 524287],[1, 1],332307445613911448517710711586819981,119,524288⟩),PP77Packing.unpack 239 0x4fcb43edc45224f1894113a1f23e440885ac3012a2494a124964449d88f960902cb0c889a122b65d01600d4948a1e25f12821f2a649c02010263e49c2580305890f841908b22c80b4842092811f23e10462e201642cb2c93958000a5080b34272cb2ca010907cb44e0840007d0f968508b685811650b3518ac192702c20400cd86145a4314094a0969488f91f0c97810314003468a48fa6412462ca4542849256)
private def box87 : Box := ((72,⟨[1471, 131071, 445001, 524287, 1015423, 1048447],[1, 2],332307181450318038109044542343501453,119,1048448⟩),PP77Packing.unpack 262 0x26e8bc8fa1f22482430246da94892272924020549711132e2d9424850ca4162ca50d02102a12f64e19042f2a4161008d36404c0132c80a0849c93840340844124c9d0f91f603e181148a11384b022a514a17965093126106294205243e45b610606c8f94244009969840205243ed284924452db004824ba91f422294100fc1f43e807c8f81f0002852050901640904e40b6d108a4059659659684c52804a50294248c5b4b6d4a1282142059521244)
private def box88 : Box := ((73,⟨[1471, 7933, 131071, 445001, 524287, 1048447],[1, 2],2596152411798209215587051262785063,112,1048448⟩),PP77Packing.unpack 292 0x24e8dc93a1f884936d4024447c0f80400b0c25000c25840252800270a1b821f480241214841324ed22c1500a504c9392720004c328408241204940b22b11f6b11f2e30c003284880b23e50c0025a200cb200644e47d13e60007c018b02a6010284088b43e07c80254841b248614228508b4ca5a29700b220a111f83e50a0647cbc585294094a500063e49c93865a4a054522c25a02811f2cb6d189343e844059712a408fe1101418a502cb0052cc245a4b20894a12b498b4ca5842010d493091644852)
private def box89 : Box := ((73,⟨[1471, 8191, 131071, 445001, 524287, 1015423],[1, 2],2596152331266678287172535994986509,112,1015424⟩),PP77Packing.unpack 116 0x11f00ff83e8bc9391270940a01a2724e010481614a884104a50b049c938442205063e47c0b402c32840808f81694840132d21848081a05284b89284a5003e47d3504f40bc045a2024a54894a052a4a52)
private def box90 : Box := ((71,⟨[1471, 74167, 131071, 786431, 1015423, 1048447, 1048573],[1, 2],87112335685381419275506150216057116274599,137,1048574⟩),PP77Packing.unpack 270 0x2472d019ba2743e01a22424d286502642494a5281600d4a5290225e44909041210a13f24e50a532c002449ca4522ca980600080047cb92c24196920a111f2a165a650285000a0009f36843e90a24389480022723e51049c0fa16c9cb2c1384a44445a400a5d223e07c10fc4000824418408a0528168543e0d9604580242059789c979607c888a9043e09c0888a102d32002925743447c322896c450629152056409269968bc047d8a440595a0852c44a902ca504)
private def box91 : Box := ((74,⟨[1471, 7933, 8191, 74167, 131071, 524287, 786431],[1, 2],2658465198940636270290681791699201703,122,786432⟩),PP77Packing.unpack 310 0x10f81f0c8f92f44e9296818a4cdcb2003f047c2410402803723e595290802224049d908a04c7c8fa1f6941250a300141a0595285224c0fc65826047ca0445284a452a4a44908161948110fa2f2cb22645e90281408fb6c4109624e5028442495447c0f965284a10294250c0089a005a401b2c1392f2d2405d140b0b140b6c18a0b44002940a5496982413509420c5b2700ff2a609e8f92f220004c0a0487d0fb42b2c001208d681400a90811f4d210911faca52826c5242814a14291492447d0f9659169910211fac93b211408ad22904a0c52)
private def box92 : Box := ((74,⟨[1471, 7933, 8191, 131071, 524287, 890003],[1, 2],40564965703251958307401694243517,106,890004⟩),PP77Packing.unpack 280 0xb29689d2391f64e4bc2809c13a00400a522b16093a52456094bc5924889a12484024da4a454224e90c20094841099381f0802116012c2452a112f23e59521222a6d91f2c010fc000048a9081420ad2972184464e89c8b002c00b00b4ad68411396594200502cb2861000281692c9709a00f968800180012f4db23e5229050030223e87d8fc4b10c2005a48a182d2450a5a100c8800f964400504d323e19690a3430122d258284a1209048329024b2c880ac852c150ad2a4b22)
private def box93 : Box := ((75,⟨[1471, 7933, 8191, 131071, 445001],[1, 2],38685796257386168112971097,86,445002⟩),PP77Packing.unpack 273 0x32726e994a1408480f81f24e09cb0023f180498fa1480a052d281024d302c80ad8b01f4ca85961284020484c5295088fa1f4d302c00a9ca2698164056c5210285090a548481792725e47c0b2840888f9492045842092cd0f80152050c7d0fc430023ed0a24a14a942d32204c131f83e0502c008f91f2ca050a169842084c852804013a60504d1000b294a90860056200ff01ff6952594b2042c8a50d182418432c8f861a841a849c8b023e50811f0480410881252914a50814a12)
private def box94 : Box := ((75,⟨[1471, 7933, 74167, 131071, 262111],[1, 1, 2],618971769577838014237977237,90,262112⟩),PP77Packing.unpack 224 0x46e49d13a612423e544e4000485284b00423ed643e07da12004d3284180b4c80188f9618401f8801f00023e00052ca5a2b04920f91f24e524cb04e4142a121f494002012816502b14a01090492596410494a87e0a5860201c600ff24e47e0a0d294b847c8f92f0a21f8941088f81607c0a0854528169328061009142852d2056a60a102201ff29687c8f8343495a106a428b0d3291428010294a45a)
private def box95 : Box := ((75,⟨[1471, 7933, 8191, 74167, 131071, 524287],[1, 1, 2],10141252820427868192978208355339,104,524288⟩),PP77Packing.unpack 212 0x13724e49ca54961a6100a0502410911f0a26440087d88f8690a315a102e1285a4254841241a4250a214a5b618140ad29211f0d323ed2b1652968a529600349612680490a19649c17d058b486005229747c0be83403412c0f860a182484108f940a0122850a562d2004991f2a5b23e96941312814a80d9687c252821116405c200ff01ff294b2940fa4a52297004528)
private def box96 : Box := ((75,⟨[1471, 7933, 74167, 131071, 196583],[1, 2],154742745603860108062289487,88,196584⟩),PP77Packing.unpack 164 0x1372ca90ca445294a5094b859652c2052848020981f2d290c210050a424529600fa1f481616a50a052815009780690951a10a589384ba294201a5083491f23e001911607ca18014a45450911488fb650b1690b158b4cb0b04b00806992f22e102418221412d08684a12942)
private def box97 : Box := ((76,⟨[1471, 7933, 8191, 74167, 131071],[1, 1, 2],19342941595782211256388597,85,131072⟩),PP77Packing.unpack 194 0x29e4bcb284b88294ab40ca54a01272931f08240b8c8f92644087e10f800016a05409105003fc07fd9b91f6b530d43e923e129102480a929480bfc8f9121f284a90831f25e456c0025094ad693652860a5090213408f937050ca108136564c9385a8b22020ca4bd0a0499430528214a5931432d8f84a1023f16002c89ac54a4a5003ff04ff2ca08528)
private def box98 : Box := ((73,⟨[127, 1471, 131071, 149503, 190391, 524221],[1, 2],2535307440932503827340484346009,102,524222⟩),PP77Packing.unpack 280 0x12729e49d09796041023e45491525284088b24424e09c0ac0087e13914913b01f085a012222024e447da102a5a52a2001364dc0f9116221f00000ecb0022812f694a10429750523e16c180a52c121229709fb65a3e00508141364e052848008f927420022811f43e991227200004c08f800111f2d0f94ad2c111272848000b43e9d16c1244c01b2262c8f92743e04509ca3960d693607c285224840892444000087c0000b2f1381010140a50491692cb43e44d20281150b2044281148b262)
private def box99 : Box := ((72,⟨[1471, 131071, 149503, 195071, 262111, 524287, 1015423],[1, 2],5444526597596215893249838770506691813957,133,1015424⟩),PP77Packing.unpack 166 0x368bc97a61a658004881bc24ca45a1f2049114b2e25a8408a4c8bc8fb14205948f861002c3aae429408f936580142219412087c8fa687e2502c201282a4129424c8f9508fa652840000a085023e47c8f96981412d02d32c09209c81524562e3400b2c881b12b2525286210494a124)
private def box100 : Box := ((73,⟨[1471, 7933, 131071, 149503, 195071, 262111, 524287],[1, 2],42535405933025724925623086109364852047,126,524288⟩),PP77Packing.unpack 200 0x93968bd93a6d0a4140a05848a45a4120596145603e994a5a294a582248112726e8dea11084ecbca49294125482a0001409380000164447d8b280841f24e8dcb082420140a21600107c08f811f22202294250811f2202c8f865242220801f23f99421023e44445029024204bf139272800012f43e180261801580108911305282659101408803fcb20)
private def box101 : Box := ((74,⟨[1471, 7933, 131071, 149503, 195071, 262111],[1, 2],81130003095681802000856565410481,107,262112⟩),PP77Packing.unpack 210 0x5e523e98340b4449d97c1f443ec7c2449cb20000691f60049424596d8264445248608fa6d84a5b6418151361a59528596c962294a5a412724fc596529712851b2708260542a42092242948212970a1223e92cb4d002904a5205696294c27200088652220911f25e49c8f95210008d00a0502d83047cb0a31647cb0941a124a814a128482452a6925222200ff02)
private def box102 : Box := ((71,⟨[127, 1471, 131071, 149503, 294911, 524221, 524287, 1015423],[1, 1],696899284546964917168215716856517538862363,140,1015424⟩),PP77Packing.unpack 131 0x26c9d17a492c7c88a50d4692860234d138490f816504c002049cb293165242b4208c7da106840245901649d00a80092cb64f503e1801408ac7c83220914a1840100a058041292969b4925a4285092171a9410b22a4218)
private def box103 : Box := ((75,⟨[1471, 7933, 8191, 131071, 149503, 195071],[1, 2],2535322269407730466058334550161,102,195072⟩),PP77Packing.unpack 270 0x2272a2785e84bca0500d9b9260524c02c87ea0592251508a05023f01a0482447c8f91f8c2490804a500806014d08a50c4201843248604489965942106229227487b0024f142cb63e0d81f209401a122a420008852816181014a5294a50840a5494a5285b008007f91f24ed49618501392c8a0dd24b28618343e47cb0482121fae0b0c7c93a2743e847c880a07ca000580521102cb680141328140888fb652814a044922a4a4885496994a502d240445843e581134a52)
private def box104 : Box := ((75,⟨[127, 1471, 7933, 131071, 149503, 262111],[1, 1, 2],158457849600682656890703135891,98,262112⟩),PP77Packing.unpack 258 0x11f63e49c97b1f64e9264e889d13a420d8600124da52291112f24e00100831f03e0090c87c0f804320264f211148f84322004ca104d38424b1113689cada4b0029116591248fb420d0209508fb5ac49824e8dc8fc482cda423276c6e49c10a44924a42089042a64447cb04043f05222b164c0cbd323e5b425494864452c02709295b8503e18015212c0b8447d2094690040803fca528160058463e47d118b4a051b169241247cb222b4a52494a49860052)
private def box105 : Box := ((76,⟨[127, 1471, 7933, 8191, 131071, 149503],[1, 1, 2],4951826692047230534360440371,93,149504⟩),PP77Packing.unpack 271 0x22f45e07c8fa27063e47c13294800b08340a942ca441044e047c2c54a1528594a45290201050fc27491061b412980da12ca70122e20a503e1b4258568126240bcb0600ff64e9927222d18088fa374914a58848893869060d2102a7089388024821f23e502c001b42c0088008f9276a4a946a4b09513047c93812f245e8580148b440028132410a4502243e5812200ff9649e9384a50d210864481a525c42a834a48f941a14a43081351699248f9149080888f811017f948f9644544)
private def box106 : Box := ((77,⟨[73, 127, 7933, 8191, 70607],[1, 2],295151916843892088649,69,70608⟩),PP77Packing.unpack 314 0xbe47d32a04890b491f0b1215003fcaf84b6c0008fa4201203e54000cb08640d2001ff02ff85f4dc0000a45927228141819a12684921046e89c8a142850a142850b29434c205a4008a5281692c8fa1f2a1413880102152502ca92c8f811014a50294a30002204e49c2005a0161046c2087d830c040b0c8a405a403ff4cb484a1823e186942940a4529403000a32704ff44e49f17a268129268129438d3002b34a8590482804487c08801324ec7c110888b0063e47c0000093a1f83e85942102c1652942c7c0b442a70112f4c008f91211112148f81116490)
private def box107 : Box := ((77,⟨[73, 1471, 7933, 8191, 48767],[1, 2],2361200358416881080537,72,48768⟩),PP77Packing.unpack 285 0x95d1796124e000010a0652c888b2940a84594a0c09c93a1f4020d0f91425805023e01202a842c10ca52223ec9d2012811f8ca12a59880a059140803fd139521225e1831520049d2887ca010004e50921f23e89ca10404d1224007d32842104200811580b63e010080106128132727fd0aa95b22c2008bda0504cb54404dca92911f0c1582489c8fa1f42c1659224112a0f81f088ac8f9048a5222d90285943228169094205462912703e1228490b249580a5180c210462c258649492900ffa400b22)
private def box108 : Box := ((77,⟨[73, 127, 1471, 8191, 63463],[1, 1, 2],147575723143654602801,68,63464⟩),PP77Packing.unpack 260 0x14700ff01ff02ff25e0bca84bc218114928963e0900a1000148f975a096098a06502a50893849324229401193b2745e87d1205294113a360524cb2cb050840a05d6329400a50220a050939792c19302c0ac18004910f91f00860441a2171006801ffa1f44e47c30960081965800205232cab8c241222c97a2f06c00212d12100924082889ad223e584008121449cb4a2ca485228c93a27496502840a54a14a964a588888f9688544692f8c0093242243ec504)
private def box109 : Box := ((77,⟨[1471, 7933, 8191, 74167],[1, 1, 2],147576058745124484107,68,74168⟩),PP77Packing.unpack 227 0x65e01fe4bc3608491396001b0687d020102a168bc138127000029011f0c8f801403007cb095a8a128015913a161442c245020c02c2c447ca585808f94210284216294898b28111f04e12c329142528142087c8bc140046831f43ec7c8f91f42960050800421223e10916549042050d4a10a4008f92723e009223e007c900245292f484080b2222a1409349250b29649084a524814b2811652c91a52)
private def box110 : Box := ((76,⟨[127, 1471, 9343, 63463, 73727],[1, 1],18889720670811394427103,75,73728⟩),PP77Packing.unpack 186 0x23ec9d25296502d12727e5029365191f0442ca050822f4c190f91f2a6908314a8922c0290c012944e89ca8f83344285244ed904817860058021f23e502c0009b8227200000000091152104249214a92c024589692c8285a84025294a447ca9049647c000b1592111011f2c25294a01494a4585292c025229158a1d46)
private def box111 : Box := ((78,⟨[73, 127, 1471, 7933, 8191],[1, 1, 2],18447256065717220491,65,8192⟩),PP77Packing.unpack 313 0x93c03fc07fc0bfe1f84b4c34202d01ff827fc2729502487c93a27084908f914258404a50000043e844047c8898f84b291f029134a52821f24e4bc93860418126014284a363e9c22a16c546c8fa14a5822d529691647d3002cb294b6841421a969050a529428090fa488b091f0b14a568488a5294008f911263002e2c7c8f811740a492c0017fc9b837fa274c8f8681628712c8a9622951488fb69a1f22208c00a980600852821f4a11f4d323e528610a512681b202a60581214a0529412d2a5a0889c939790c110a49c94b00423e524c4a5812148a847d25222916452)
private def box112 : Box := ((75,⟨[127, 1471, 9343, 23801, 524287, 1048447],[1, 2],158456626246995620714315013501,98,1048448⟩),PP77Packing.unpack 124 0x9394724e90c80a18480a410a42189c2c0d0449e4bd8fb512040000c7ca588652649654849a2907c88f9421228432913400a047c254d0281094a85244e50281410a1029412887c0a04926046c03002940b22)
private def box113 : Box := ((73,⟨[1471, 3967, 9343, 48767, 73727, 131071, 524287, 1048447],[1],10889059879979074236238785328787428375491,134,1048448⟩),PP77Packing.unpack 248 0x23f09c9792f09412d1c91f8171f20024e40444fc8188088018f906001223e18400bac880b0084a42059520c52ec259600d6848a52a4a059482123e47cb490a04938c82098482058849ad88530024e94d090f912607cbe861121a525e4bc2084bc8f80011f20222281525c58600908152106da19132150a852a4a506ca9494a48449d0f94a5223e5243e59016592625a65800492180415090b05c1145088f91f2e02c445204)
private def box114 : Box := ((75,⟨[1471, 3967, 8191, 9343, 48767, 73727, 131071],[1],162260100769496324950622007133629,108,131072⟩),PP77Packing.unpack 302 0x189db2861047cb4968494c0f91f0824b044292403a9270d939000141934821140a5294a052a4a52814b2b621280518f9719647ca45904b6859212084b28152122c8f91f2002c0250284b052c17123e52c188252c15ad0a69048744d2db2944247d30c002110c021a5960050a4a54848b24e52ca01391f2806012d2090904292942447c29081252922c9384a50281f0841a0854942010848a5286028d81f294b2861640896c98a5294a522e323e16da104848a08d63e10fb8a09d30022a6004108270028114a1200ff4)
private def box115 : Box := ((76,⟨[3967, 8191, 9343, 48767, 70607],[2],2417880914738234555602887,82,70608⟩),PP77Packing.unpack 281 0x13724e09c09791f220cc08000b049026c8b23e04bd24500022c1789392f03e5d508240122c8fc43294302c085a8a020d9270801f2d4a0591114932c287c8f954a8854811424522948b22942847d2181f6642cb0028408fa2f63e47cb4849210220c8800f960400122a1f2a4a580c042d05d1f2b368dc93b3111658624e997528121101508f8000462100a6594a8528158a1494a05a294b007c02560a2607c825c276802f24e1009248a14024e591100248120526084aa1a91425294a582)
private def box116 : Box := ((76,⟨[1471, 8191, 9343, 48767, 126943],[1, 2],4835792223694360756553157,83,126944⟩),PP77Packing.unpack 262 0x22725ed0a1f2283728521008142847caa85228116522812703e5294380523e922c25284a07c295447da000447cb2c8a52cc301a151f4c8b291408f96ad02d0a52c15893d1f694647cb428604c7ca9860188405a0d14a984cad4b42cc40596583f92c16d94a52850f806001004e59100012048f9647d17961940a450912f63e90482647cb23e0018582700004f15294a4205052950a52b15830200224914a1229480a49297a529432b48925a222165464)
private def box117 : Box := ((73,⟨[127, 8191, 9343, 70607, 73727, 126943, 131071, 524287],[1],340282923520771604887374674345886767859,129,524288⟩),PP77Packing.unpack 310 0x1372a1f49690a59132d165482a65942410a260502a1f23e94db4903408b1f6010681f0002d129a6100826a852094a50b06992525096a093c27291f2a48a850921f23e52d32802408a5860185a24b6841218114a594a89623e87cb22f648c7d93801f0a1541f48135088b6d0f868899488f81116990241252e10a47cad0c012db420194a485442a649c97b684180164492c0208b2422814938c93a647f2a84da24a904a4254296c522a5314a2364414cb29536814a0596191153452969a4a12d1248a816e3848a358b0b62892)
private def box118 : Box := ((75,⟨[127, 3967, 8191, 9343, 70607, 73727, 131071],[1],20282641241639385102085102423533,105,131072⟩),PP77Packing.unpack 247 0x25e07c3481f094250843441384a12095218329689e02582958b9092529244484b2c8f904b24095292c008fa161695a28a9294a9224e49c93a272a490f961965a06580481082523e898d14934d25c24209b21f4a4a50d2e348a509512d4a61a92294b0962050814a5a71625850b849ca523e12a40b20840a14840a923e99094a9499685a0cb2977290840a9294132ca92c025f71508008f9274424004c0813cd100b00)
private def box119 : Box := ((77,⟨[127, 1471, 8191, 9343, 23801],[1, 2],2361194485641981378819,72,23802⟩),PP77Packing.unpack 267 0xa7a2f83e5081483850a12140a49ca0104848b00bca9960102840a8909c2520481023f23e09d2447d9784908f91f0915a5062222c00a14690480138261091432a111121f224e44129645e968b2202c93811f24e5a40a104a6902002d001888f81111f25e047d9ba274ca05a43e47cb0842888a40499400a87c8a524802f49249322b22011265800aa1112708432c121101649c30645e409e92c18094a508240b2c800329004320e1508fb614803fcad00c09b00482)
private def box120 : Box := ((77,⟨[127, 3967, 8191, 9343, 70607],[1, 2],18890081992233833651541,75,70608⟩),PP77Packing.unpack 232 0x11392f26e4dd1bb52887c08fa1f280014a05022ca08d0801fe1209504a30c8a5c482434c7c9382726e48509048a562900131f0020023e87c888013004d32206800ff94a50911525824e4bc8fa607c02195323e4009289491a12c5212494a8552b21f23f191f43e1294a54c3000804a5228652943ceb0c00ac908152908300264452c098b49600902a24ad244a4a4452912723e52a42849695209494892544)
private def box121 : Box := ((74,⟨[3967, 16381, 18541, 70607, 73727, 131071],[1],633827499050824855961391098043,100,131072⟩),PP77Packing.unpack 309 0x87c30c0bec20a52284a47ca4522912f2da894a4247d802056c32c14a928165c424d08512744e447c9381f44282647d324ecc0040923e92285a10f81f494088342db4400a2689c0fa4a04447da847c93822230265249242e0b494c0fa215420529647c3002c4918b44e996d948b0062d8a104d4914254da40594a5865022b4205095913a149254914a8fa4b2814025285a5868890914a549425a02d30c8f86522906c1284034a6f32849a0942d8f9410f927224804a0d06a4132cb24e0410a84e004d05e47c00000002c59402884524)
private def box122 : Box := ((75,⟨[16381, 18541, 70607, 126943],[1, 2],18889782987549034383219,75,126944⟩),PP77Packing.unpack 235 0x10fb2724e592f26ed2904834a21659688186005b4288591f60ca4885860047d221248a4baa15245223e87c99362906d0d08a56094b047d0fa149328482506a4281423e92850a5294a08252a400f840b0d312094a412cb496504824a502a3040fa2f24e5284a54f32f21c5a48488a50c14a1e24e9095a9081110600005291f04e5a408b2200484120452949308654c1285942c25285a12492165282)
private def box123 : Box := ((77,⟨[73, 127, 1471, 16381, 23801],[1, 2],36895360314383668719,66,23802⟩),PP77Packing.unpack 256 0x11ba1f20d12d23e18865028428502ca0050942c47cb6284b4cb60a242894eb00686962da4582cb0c32d210c294259042102962529428452404e47d20586126e10481f0028102420929419a5482eb03e52cb23e9002a040b10c228109142562b14a492cb2860a888f869a27284ad0948fa1f0068413448412d0914b24ec9c0160162c14a5a607c982c9229408f91f296d22c04b2849ad2ca94860050c5111409245696848194a8454)
private def box124 : Box := ((77,⟨[73, 1471, 3967, 16381, 18287],[1, 1],295159143415008497571,69,18288⟩),PP77Packing.unpack 206 0x1139270a4897c1f2840a10a150290c2c12b4a2996005804a447c30a2953892d29244084252824a58231f23e584300c050b084a90094ad9272281f000094308051652b601029610c00250c00a12ac978696284a047c259647c82909148a9296120924b4a242900914250c21221f23e108602412222d0f91f096a52094a12b40a444922ca92c250454)
private def box125 : Box := ((78,⟨[73, 127, 1471, 3967, 16381],[1, 1, 2],18448455237237092619,65,16382⟩),PP77Packing.unpack 175 0x8fc03fc9392f24e47c21024e52b488f81658a42016284a5294a887cbac2cc5294b0ca1812050a942cb0ca0580962824403fe1849880bfd0fa6584a1829116522911406549608a8887c97811f25e050c04a5861809051401b0d8808080fa612091f295214290718c31534420cb14203ff23ed69492909234a854)
private def box126 : Box := ((79,⟨[73, 127, 1471, 7933],[1, 1, 2],2252137231805301,52,7934⟩),PP77Packing.unpack 314 0x9b807fb2725e89c21b4b00c23e1091272c31f060850a000128687c03220811654423f09ca10800610000c2500c29940a52810509391f2a142c418a2c008f950a48487c97a3f03e540a50013960929508f934a5222cb0d2d220284205604e4448123e4dc9bb04332200028a6581400b00220969428040978652b64401969295080348425200ca18652a492c90940020005860508301fac2504c0892019240807fcb4a4908f92746e12a1429b6c892922706e4448da65a5b48418a4549432912201122702220044823ec5291488ac52ca854852)
private def box127 : Box := ((79,⟨[73, 127, 1471, 3967, 8191],[1, 1, 2],9224790723900190809,64,8192⟩),PP77Packing.unpack 284 0x33726e01fe4fc07fd17a2740911f8c5299600500cb6c3447d800252cb084a0a16284a52c350f92723e123f10859302c20902a741223ed49600d294a9c29498ac5824901017f911f484a12a4a05292101ffb2743e447ea162b48a088595125442c109013fcb491f4ca2528222151017fcb23e597982723e9a510b229160b297194a8a54094a50a680594a52a04a8a5961904a5094ac12294a49094212c3242c56292534c3296586d296d29143094b0c02a0144b4b26c4290804a0825294a0a5b211f422)
private def box128 : Box := ((72,⟨[127, 1471, 4463, 6143, 131071, 149503, 1048573, 2096893],[1],170141256175423022851159111207262615691,128,2096894⟩),PP77Packing.unpack 305 0x14f2c32b121f0c0030900488fa1f023e050223e986100e202814ad8c3660a1497a432a4888a050294a568489f91f62a14b90c25094008f9690931158a1026e581489b91f03e5840205224a121f481f00a02223724e047d30063e00005424c300083274c1380040321953050d2202263e455a14b222225e87c8ab4c344a8914117d6c7db004c208da00240f80400a487c93a1f0c02b2ca5029403090911f2244204481136147c2c4d8121684923e4922815a90494a5042ca5a24b494a052d43282314a94cb029690814a1226a)
private def box129 : Box := ((74,⟨[127, 1471, 4463, 6143, 131071, 149503, 524287, 1048447],[1],42535374893751178851583656101045279091,126,1048448⟩),PP77Packing.unpack 308 0x47e93f09fa2f2ce47e0f825930815000304624fd4842050948a14426ed948028884410086e849c80008f84a108214900090fa640005000242c090a52d0fa65209450fa1f03e400092cb0008127023e47d3202ca800902940b2940a50262b42805a58b0c2da52942d22c025e69650952102c0a52864452c5136c00ff43e407ca0502b114b2814a50921f2c3694960094964048c7c0a44194b8968b00094284bd252ca9282411391f49482528150a9842d14d24452ca054b436224e4d4642cac5222294a1424e585909244520)
private def box130 : Box := ((72,⟨[73, 127, 1471, 6143, 285631, 524221, 524287, 4194271],[1],21267648748271834721015188414840681871,125,4194272⟩),PP77Packing.unpack 237 0x8bd23c1f0c4e87c0803022d205009327092610081654268493283510f92f281402059647c000020448489d09391424852222263e0448bca79374962089c9380002278222084650040811270028032723e502842b23e19000140120492d13723e4bc01125620020f106099f9164524948b2b65022d360543e00c844445100d19472d1688f954a87c21602294ac18488b08340b2a1252d02a40ad86081022)
private def box131 : Box := ((73,⟨[73, 127, 1471, 6143, 131071, 524221, 571261],[1],2535302299798084890204348012723,102,571262⟩),PP77Packing.unpack 246 0xcbca52281f2c30a0135b202a2272db23e8bc97964d404e49c88030020004e80000008508140256642e4a4594a1889da1443e09c93860a09c93a48213a1f88340a4840500004942494834938060852821212723e47ca016683e0bc889396160b2270c04b012d21608018244229685a2851a9294a108c2854841303eda27028419258210430c909340f84a41444023e87d8a122c8a52848210a608fc4719160524e058142094492)
private def box132 : Box := ((73,⟨[73, 127, 1471, 6143, 131071, 285631, 524221, 524287],[1],664614181841072655705409059338698671,120,524288⟩),PP77Packing.unpack 236 0x21b807f91f02c02984a010284a50812703e54914ba3e900083312f62c22059153694b23f854a40b6c48a50a04b450911f20d080a50449424bd00321062a6991f08148a0522c2981f48040930b04025297093f68bf324e018488a14424f10945916908a842047ca09483411f23e4412b14a0d4841139530095310812764f05924b00b12702e346481f40810480a250a91f4b158a5a4d088fa4a9c827345222a4)
private def box133 : Box := ((70,⟨[73, 127, 6143, 262111, 524287, 571261, 4194271, 24100861],[1],348449168451794063946047151714491606211981,139,24100862⟩),PP77Packing.unpack 262 0x45e49cb3800034223f2ae090023e522c0a502cb291402108519a1222a1694a4009300204c0f90101040b886122443e5b6168105226c9b8001049244512a1f203e12c201242948f9068289095a1392748e00000507c10b002c099ba13f0004463e89c8f9330315140a4844456d300ca0244591f23e49c00ba8222a4125810124298493447c8fa4979641464e1649512847c83054c20d28265aa70b1492050b2c1114a45423e56861022a5925444)
private def box134 : Box := ((72,⟨[73, 127, 1471, 6143, 262111, 524287, 571261, 4194271],[1],21267652088968484074682450563571863791,125,4194272⟩),PP77Packing.unpack 285 0x65e47c93b2704a6044410428c97942089d20908a44c1623e54a4032848b197a47425e4fc88a110c305063e87c8a4504449102709161262a424447c028852861042c098f91248a3a6104446e9a40b091247684601023e010223e0508179212c01a502ca984d83253228401097b2360a549148ac546426e8909c8f9111102688005c70c05c6cb222685003fe323ec7d9b94205081420892a14a4c410a430911644584908f91f496445449490893a699042092c42045b69840b22229153826)
private def box135 : Box := ((72,⟨[73, 127, 1471, 6143, 131071, 262111, 524287, 4570087],[1],5316913126486769997748227922901875197,123,4570088⟩),PP77Packing.unpack 210 0x12724e899372848008b204223e85c5a14824a12629434184a5a42145294a049e1f858a3a1f043e1023e000005a111f2c0a0564b24ad464e9a6591409134d143022c8a1023e5c852044994a18214a104426e5082131f696c58425a48a10a4a5205484089383e0009244e47d8fb420844496a11f4e1889245281411f43f9d81597a4a10811123416885a149b60)
private def box136 : Box := ((73,⟨[73, 127, 1471, 6143, 131071, 262111, 285631, 1048573],[1],664614815826146994632797933728957519,120,1048574⟩),PP77Packing.unpack 165 0x19384b2cb4cb08041312b1140a54a52d0812f2e20c7d13a1f0c012d2291510b4c8f81f2c20102c4a0407cb2c82450915a5294a0498650a104908a504a12f223e07c32284a1663e05a65b52904960300c021250b26252840a5020a525a04a10093014088f94a5c48121a211f0222)
private def box137 : Box := ((74,⟨[73, 127, 1471, 6143, 131071, 262111, 285631, 524287],[1],332307724827020273624292948875237061,119,524288⟩),PP77Packing.unpack 267 0x47e91d0b43e5a65094200447c9ba4209091582050814929960909342089835647cb2860452a26440569464bca8929221fa3e0c9a34a847ca52d26854848925a4cb28658a508ac9294205a4a16284803fc807fc908f91402902c32c8f86001843e50690214b45296981f22a161245284250911f03e47cb2b69c25218523e47c300826c7c0a1108552094a1510b2202d4a591f4826181142850911f0e08be095168b2969122c8f860a850961a9d6c5a414a80bfca50e)
private def box138 : Box := ((76,⟨[127, 1471, 4463, 6143, 8191, 131071, 149503],[1],633828291202457200354858582029,100,149504⟩),PP77Packing.unpack 314 0x297a3f825e8bc091204854a65a5b23e9940a05800240a12069610960b0284a10294b629170b2094a12814b2814a50916588484e8dd1796122224e942d0011f0c011161262cb2094a852a59343e45280258252955b996c52d206ad64db2841f4c2049c29895294926184888a4412a4a186008939352a1b294245a45e99687c8f91426504b79329165a482905494a52870a5443e49d0fa1f04a14a1224e52a148a14a63e5222c1a594a092c11359148b28952859652c0a0892953447cb929165059510a52d007fa1f094a580569044812)
private def box139 : Box := ((76,⟨[73, 127, 1471, 6143, 8191, 131071, 285631],[1],19807197241204970105082580443,95,285632⟩),PP77Packing.unpack 235 0x31f64e89da47c93854b6c78fd0169a142c88a124b434948a52294a10d15a59616965968d0c89a195b4ca0520a15049294927ac3002b516d4860b07d03000a270ad23e586594329224baa6012681f0a14a5805892969532cb082c3824194a528226981f4c00f840a102242d25249c939692c920909c2c090826891a9b42049b52102db8e8b485247d0a088889082d3295252a4245420a3311f2220)
private def box140 : Box := ((76,⟨[73, 1471, 4463, 6143, 8191, 131071, 195071],[],158457320386995641582221098649,98,195072⟩),PP77Packing.unpack 192 0xf8654865c647c0b222835a05a62a647c8fa1f64ec508dc16100a24ad191f02c88a0d6972534d3004914a146494a528500f9659647d1b281f0814080b896942c54a4b46491f63e59021f6028b59323e8054849a92294a102cb4c8250824305a6981f4849a1a124c0f9430224484032d210ca16811421c2960a92869094a1044)
private def box141 : Box := ((76,⟨[73, 127, 1471, 4463, 6143, 131071, 262111],[1],9903595509329604495602466219,94,262112⟩),PP77Packing.unpack 189 0x49c9ba3700ff01ff23e0100a1692cb2cb2914112184284a52842906e247cb4d647c1a4526482724e502c920996845b014a0122a116440584b120cb0a142528418a5002ff24e47c0b202848a58525965484252961a19430a408a02459619650924b68412144a5a50ca1220ca5248400263e89ca996050442a4a58290011f0020)
private def box142 : Box := ((77,⟨[127, 1471, 4463, 6143, 8191, 149503],[1],4835762992595289578586099,83,149504⟩),PP77Packing.unpack 208 0x44ed864524c8f91f491428144d312c24012494a500865294152996591480fa0792342c2814d11f84e49d17a2f0cb8a619410250c929163820970a5297810f91f02d0f8165006ea12102b2285020fa4b452c0a444489d1ba7852948b2c0a447ca416445e124e8444049d292494a900a14a92093134b0052a14b42850ac581014b22681647c8f848a8c4490)
private def box143 : Box := ((77,⟨[73, 127, 1471, 4463, 6143, 8191, 131071],[1],309488540415773433482302539,89,131072⟩),PP77Packing.unpack 187 0x9b807f80ffa4324e07c8fb4b63ed84c120124c424540296549276831f008140b2860412284a0b847ca58148b64e94d216296093c588125a21652264a425081647c0252848218961208353ec8a94958a110d3a260865294b8447c8f941395113186409060c32c82092a6104968122a6210c88329511a584a948048b405fe07fe90)
private def box144 : Box := ((78,⟨[73, 127, 1471, 4463, 6143, 8191],[1],2361228192474105129909,72,8192⟩),PP77Packing.unpack 237 0x51c93a41a528242528152982511b9434c29081429091327200c0009ba27224e98270814a052a4088b0ca19418ad09400b00c4cb010b1647d132028152059609c0800a50805212494a05484e87c888328048b2e0b26e2950647c8829861840a0500a141f296412c143081f23e98502090c8825484928528331f24f07c20508664444102c000803fc07fe250ca50d2924969a4a850095910a5b4b6c0012506)
private def box145 : Box := ((73,⟨[127, 1471, 9343, 16381, 131071, 285631, 3145721],[1],2596149427646189886047451117185601,112,3145722⟩),PP77Packing.unpack 183 0x12f6b68549605065e4bc9784980f91f08150b25801149117a2f4c8f80400a050944358b25e07d250080321f085314098fa420584a0925281213f63e19111f46ec580014100b08211f00644e984020d2917523e92204a6940908f94b1803125001395088a4450952102ca529428509425829429824a104c4a00c90)
private def box146 : Box := ((75,⟨[127, 1471, 9343, 16381, 131071, 285631],[1, 1],2475886540140899227281234843,92,285632⟩),PP77Packing.unpack 250 0x4dd0f831425841290812784e07ca922a491252815a5294a522ca5948a052d8a5094a1000ff44e8bd39782411fc2f40836120a16449d684007d0828fa5284458600400906c8f93700eb2c0008a0d801647ca04885226f0888922044e8fe2d24a4209484112929271091148003004969002940a5b54936a40a528032410f9490a85b609c88fc619264407c98f9690898a10b600044d223e584b18162a11f0d290524a24b00e5a16)
private def box147 : Box := ((75,⟨[127, 1471, 9343, 17851, 131071, 262111],[1, 1],2475898208064639463581596493,92,262112⟩),PP77Packing.unpack 235 0xc9c93a2f25e87c210b04a522d29429425444e19160b22958978161202940b2d245491603272ca582926d91f23e05294a052911f46e108844861026a101161082489b22ca4d2c301a943e4414948a507ca4bcb00a115205483530491430c528850b31f28694495304e47c0003222a4244d4840a1932513291f0a0483856494a144da0524814113a1f4ca1829704994b629148a544c88b222864a050)
private def box148 : Box := ((77,⟨[127, 1471, 8191, 9343, 17851],[1, 1],590306888550831331923,70,17852⟩),PP77Packing.unpack 270 0x4dd2390589fa2412050a14258024a852d302044e160b0482109111122f46ec12a4a00de304a11f00d2409295b29480b2a48a586c9940f8011142040509d0f96594ac4595a0542c8f8214a188c12119272a488fa2743c81644cc5b314a5294a90a4a45094a9896218204256a4b026a112f025ec9ca182860c923e0c52b428928111016000049c9796562c090f943022865862c1000093850a81428400803fc8fa6922914988f9152162ca594018a45694b004)
private def box149 : Box := ((78,⟨[73, 127, 1471, 4463, 16381],[1, 1],2306121494658408099,62,16382⟩),PP77Packing.unpack 319 0x18f92743e49cb4948a1244e8dc97960047ca1025e00000858524904423e01266e4205b621044951ac49d12194a052da529111f26e98021f08c01a0f8060052c02047d320a1f000891f2814978402d08452c00ac52a211f6c12104a42052a4a6594a102da5291142849cb481f2ca5042a104a807da1352d0f85024568114b8865260d29a349024d4b6323e504a609264962968600d24e85294b4d04ca12d34b28408a191f2c0032942459052061284a100905a1203e54968d2c0218115a52c9783600580508a852a428502848a45684a12848b22)
private def box150 : Box := ((79,⟨[73, 127, 1471, 4463, 8191],[1, 1],1153131137460901089,61,8192⟩),PP77Packing.unpack 244 0xc3e49d0f93723e54a6244c01fe49d1fb40fc645228256b43e44856c11f4c11f60ca5096412848a52c0a9280654cb0ac42c328124b04bc2c5804252942050c8a5094a054d1258011f22848a840c00087d38094a144ca5961e950252814b092240a5028101f63ed09529223e47cb23e12491428549400f964184c3108d96052c21018612b4a10904a5c444281216591f23e040009049650201ff03e52a4212942d8d1708ac05fed2)
private def box151 : Box := ((75,⟨[1471, 6143, 7873, 9343, 131071, 1048447],[1, 2],633825591006531042250197124581,100,1048448⟩),PP77Packing.unpack 201 0x45ec47cb4224e089c0a458482048508a4647ca50a66405494a45294013b64087c1391f4c8a452b151324e5961a20648523e87d08801300a461810684922951249ca5263e100c892123e07c00000b8424911f24e981f2811040939650091274d247c2844010229111499324e47c201970b2280488890b42941258cb891140a5294a445e94a5694a10)
private def box152 : Box := ((76,⟨[1471, 6143, 7873, 9343, 262111],[1, 2],1208932138676464488808443,81,262112⟩),PP77Packing.unpack 201 0x49cb02a490fa3725e1465f489c888f914204849c2aa8440c7c93a420528413286054452a0272000e94b045914ac49d13914a012914b44840b23e980260050814b007d32c8a562d1688ac4dc9b24c1993c4290912742d08b22286445a301652d329424850942a52842586a43e9a4a8a4920814110fa60191f4943024250284b4ca1081790020)
private def box153 : Box := ((72,⟨[73, 1471, 7873, 16381, 24571, 131071, 294911, 1048573],[1],10633828699518990294308107934134369407,124,1048574⟩),PP77Packing.unpack 167 0x9bb372c11b24c8a87c30003e9801789a542c30c24007ca412801411b91f40223f0524c818fc4292c564bca05860818221f43e9a1f63e581400000020487c211029124a4c5243e5860054848888fa40b64f18169042002835a4852a40b8824a052852454b4b0c1f0048428a9295216428)
private def box154 : Box := ((74,⟨[73, 1471, 7873, 16381, 24571, 131071, 294911],[1],10141238330110531450178583593259,104,294912⟩),PP77Packing.unpack 196 0x12f244e8dca3a5f291f2208014b000d244d2949210686930ca109304912582a012702026a4a18011f44e47c82c1288400295b26822604949127a942047c29c42185429348b149ca47c3000a122f4cc8f860012220b61c1449248bc2812509391f440c326503e412249252001fe89c2489d20923e4014296980142194a5a0841494a4922)
private def box155 : Box := ((76,⟨[73, 1471, 7873, 16381, 24571],[1, 2],2361217068956478507651,72,24572⟩),PP77Packing.unpack 215 0x8bc1391f2ca10040821f6d0128c9491123745e09cb28270502c4024947ca5090b248b50c208595212200ff2c1394a591f002291652cb1884125a420449cb222220e207d0fc42a0d00024224e50842502cb2a5b24e404504924ad09324a12c13b270c3000c02b04ac10b4b240888a0560423e47d8b2b1f44e09c88f960447c0900294400042d2001485210a0942104948b24)
private def box156 : Box := ((77,⟨[73, 1471, 6143, 7873, 16381],[1, 2],590328291669026391783,70,16382⟩),PP77Packing.unpack 305 0x3470c241200ff24e5c52047c8a87da0d090521009647e32d1012018c50ca992700ca0902c00a0d4c00b2d0f91f09610082412047c32814b89028252182a52181420991f484b904c112892d1488fa1f23e4584309144b0b5a120494a54c08b0c24850ca4191f2c00252941250242cb4096184b03e0949410a991f000ab69025092a11f2942854224e87cb0c0fa5209c4a12850b2c287e201048050a56294a12942052b4939408f8652c1165952142814a0122289169906109529481152124cb484a5222914ac1426ca8122)
private def box157 : Box := ((77,⟨[1471, 6143, 7873, 8191, 21023],[1],9445379976833362329507,74,21024⟩),PP77Packing.unpack 220 0x24e49c323e129402d4c10ac596d2d88b452d21f24e9859b0904a089c93a60991f43e194098800a45924a487ca450b371840a0596983420852223e54b050a5942913c2f24e129409102cc9c24522942c1281132743e0942ca052a48a948142524c2889a2015329521801684194b22948a52b05103296928408a122c8f81f091482407e0328060a52974a9c915a129488a5428)
private def box158 : Box := ((73,⟨[127, 1471, 9343, 11903, 24571, 131071, 524287, 1048447],[2],85070664334175345519028416416604402541,127,1048448⟩),PP77Packing.unpack 269 0x22fad2474a489795209c0089a5b4a12295925494a504c532942c52950a12f2d952092c0255cbca3a65490498fa40939440a102840a40c996d0814b512c241022044e92a61801518a52db03e0009086158808a5c4ad4c23e1484120009c2487d0fb4a50811f42294b45c9801400b05a481329612a1f4c8000b407ca05b0312725e92c92123e047c080bc47c8fb12524c447d13942449c3047ca50892849188b2c322284a1229410b2ca54a1489108a5463e4cd4)
private def box159 : Box := ((75,⟨[127, 1471, 8191, 9343, 11903, 24571, 131071],[2],1267655309047470790769107362579,101,131072⟩),PP77Packing.unpack 313 0x1791f2ea90ca9016b400288bcb2950f8140a05066ed2d249025e47c25965496848b2cb2c2d16290224e92b48b2c65b4b08a950a81b2f64ed03e014463e908169624848888a5acc88ab48024b2d300926d2840a1950b28a58a14a929123723e485243e458530c0121910409a59011f294a56c2100834a5285294b4088a4850200ff44e9c92652979326912745e96a5a104d190f9687d3440c083002c97d34b29226180342454842134860094c02054a4a104b70b220222c31f2669104a50c25a6010284182591f49492dc140a0450)
private def box160 : Box := ((72,⟨[1471, 9343, 16381, 24571, 48767, 131071, 253951, 524287],[2],10889039318091870352237911621607195118151,134,524288⟩),PP77Packing.unpack 297 0x117a4b1964128048b4427e47ca0d204d138619042d00cbd320c02850c8345024d0a108022f493652447e8520b160907c1a0049940111fa4c2c0138b01f6a705402286d0a1212745e4fc0fa11111f44ed248141ac89266e0b850c9d88f92724e1020ca4490911122f26e58c325b024ed0a1400a4140932270c0020d24444914a120c90329370c825284834468412106662d3242d25449d258060047c32294a56495a9a840244c89965a27094924100815ac7c8024509607c001a90811500b494a5294a102)
private def box161 : Box := ((75,⟨[31, 127, 9343, 16381, 24571, 70607],[2],2417900348919596016695031,82,70608⟩),PP77Packing.unpack 168 0x117a658114287cab22d2458225e1b58a303e12cb29490b0523e49c8f86596928262050a087c938420d091431049ca18034329408a588428b0a682844881948f94a52ca89c8f80001f0228840245082700002e1090328687c88fc31414a92940f814254812265486108525020921124a892)
private def box162 : Box := ((76,⟨[31, 127, 1471, 9343, 16381, 24571],[1, 2],151120912087784174680629,78,24572⟩),PP77Packing.unpack 229 0x11b9272ca092842447d0f9645400ff63e5a7d91148f9740a122852948165a647ea5854625940a0c45042958a5acb4402ca5244a425094889781f0c880b2927084a47c0f964452469620c4900825e5484e5224e485204424801270ca54b4b6c2445084998f8590f91644004906401ff24e5294b2094b487ca5b7324e4922914252840b2952c52494ac87d21284ac47d0f9164400c47c8a004885443e4c52)
private def box163 : Box := ((78,⟨[31, 127, 1471, 6143, 8191, 9343],[1, 2],18892036027236647196027,75,9344⟩),PP77Packing.unpack 292 0x1376c8f807fa61a5322940a52b65a5a08540942526427e4dc9384b280911f49428929538d2c081b0c2194a452950323e07c8a852ac98a142cb4e24522950b169425429493848a47c02c1460848a103e47c92546a52104ca452294a5284a8594b2cb0d2090296201294ad0836596903e010924e59113364529162188f927484b490a262450222900ffa6d2a3269a2127142491264bc8f91f2cb2c88322094a49961293524140a25a194a92c40a54850b24925294a6195a92940824c542423ec54222)
private def box164 : Box := ((79,⟨[73, 1471, 6143, 7873],[1, 2],36037378161835443,56,7874⟩),PP77Packing.unpack 257 0x347e4bc9ba1f63f8da274002821f2848b6c32208221618022f09421390400208908111f2ca909152d09065294242c92ca2322d2459141f8e8fb21f091482452814a0f91006529528401fe47ea47ca047d3006f640502852052cb4a50a18a81842c9916da490fb656c02502b61940a0120c880807fd323e5694b822965a482c50950a596241024ca0805fe07fe89d34cb03e923e87c028859114a49295b069161a1294925429150b0cb448524949092d2)
private def box165 : Box := ((80,⟨[73, 127, 1471, 3967],[1, 1, 2],1126210563288999,51,3968⟩),PP77Packing.unpack 238 0x11395700ff01ff02ff44e9284a969610d06528600409c2581f429418a584ca14940303e59216322d20900a414b096584309c024140a168d2c3280850216881215649c8f85252c0028529532296590140b0da10914a122b1659699270958f9158a48544b4a8459647c13b6cbca9850ba2a689203e00009c3000c88a1024b42098652c8082494c13800022222140b2209410a48849ead0a159a94849110880ffc13fda14)
private def box166 : Box := ((80,⟨[31, 73, 127, 1471, 6143],[1, 2],18020977749669267,55,6144⟩),PP77Packing.unpack 210 0x47c03fc9780ffd689ca5295247c300a26d222d11f23e4bca0104c32008242099224ecbca968411381f60060ca900424e98221f491650c032813150a926964041225e49d3204420942907d0f96845694245694328111f0ea1a420852e1710db0c2410c52848a50cb4804142b4b52222294b23ec924c5b00c94939104a18032508b494a14225e5b5092596099240456)
private def box167 : Box := ((81,⟨[31, 73, 127, 1471],[1, 1, 2],8800737953607,44,1472⟩),PP77Packing.unpack 176 0x17807f964fc07fc139607c21094258095252094218948607cb294a0522b4b4c2412840a1080508f916523f140940252805210c04245894a5291f294b43ec4087e080320085210970993a607db62a04212094201284a90d28489d212a685281503094252910488932ca9ac0fa0104300622c88000bfc0ffc2c5e)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts :
  (((((((rowGood true box0 [] ∧ rowGood true box1 []) ∧ (rowGood true box2 [] ∧ (rowGood true box3 [box1] ∧ rowGood true box4 [box3,box2]))) ∧ ((rowGood true box5 [box4] ∧ rowGood true box6 [box5]) ∧ (rowGood true box7 [box6] ∧ (rowGood true box8 [box0] ∧ rowGood true box9 [])))) ∧ (((rowGood true box10 [] ∧ rowGood true box11 [box10]) ∧ (rowGood true box12 [box11] ∧ (rowGood true box13 [] ∧ rowGood true box14 []))) ∧ ((rowGood true box15 [] ∧ (rowGood true box16 [] ∧ rowGood true box17 [])) ∧ (rowGood true box18 [box17] ∧ (rowGood true box19 [] ∧ rowGood true box20 [box16]))))) ∧ ((((rowGood true box21 [] ∧ rowGood true box22 []) ∧ (rowGood true box23 [] ∧ (rowGood true box24 [] ∧ rowGood true box25 [box23,box22,box21]))) ∧ ((rowGood true box26 [] ∧ rowGood true box27 [box26]) ∧ (rowGood true box28 [] ∧ (rowGood true box29 [] ∧ rowGood true box30 [])))) ∧ (((rowGood true box31 [box30] ∧ rowGood true box32 [box31]) ∧ (rowGood true box33 [box29,box28,box27] ∧ (rowGood true box34 [box20,box19,box18,box25,box24] ∧ rowGood true box35 []))) ∧ ((rowGood true box36 [] ∧ (rowGood true box37 [box15] ∧ rowGood true box38 [box36,box37,box34,box33,box32,box35])) ∧ (rowGood true box39 [box14] ∧ (rowGood true box40 [] ∧ rowGood true box41 [])))))) ∧ (((((rowGood true box42 [box41] ∧ rowGood true box43 []) ∧ (rowGood true box44 [] ∧ (rowGood true box45 [box39,box38,box40] ∧ rowGood true box46 []))) ∧ ((rowGood true box47 [box43,box42] ∧ rowGood true box48 []) ∧ (rowGood true box49 [box48] ∧ (rowGood true box50 [box49] ∧ rowGood true box51 [])))) ∧ (((rowGood true box52 [] ∧ rowGood true box53 [box52]) ∧ (rowGood true box54 [] ∧ (rowGood true box55 [] ∧ rowGood true box56 []))) ∧ ((rowGood true box57 [] ∧ (rowGood true box58 [] ∧ rowGood true box59 [box56])) ∧ (rowGood true box60 [box57] ∧ (rowGood true box61 [] ∧ rowGood true box62 []))))) ∧ ((((rowGood true box63 [box58,box59,box62,box60,box61] ∧ rowGood true box64 []) ∧ (rowGood true box65 [box53,box55,box54] ∧ (rowGood true box66 [] ∧ rowGood true box67 []))) ∧ ((rowGood true box68 [] ∧ rowGood true box69 [box51,box50,box65,box64,box63]) ∧ (rowGood true box70 [] ∧ (rowGood true box71 [] ∧ rowGood true box72 [box71])))) ∧ (((rowGood true box73 [] ∧ rowGood true box74 []) ∧ (rowGood true box75 [] ∧ (rowGood true box76 [box75] ∧ rowGood true box77 []))) ∧ ((rowGood true box78 [box74] ∧ (rowGood true box79 [] ∧ rowGood true box80 [box77,box78,box76])) ∧ (rowGood true box81 [] ∧ (rowGood true box82 [box81,box79,box72,box73,box80] ∧ rowGood true box83 []))))))) ∧ ((((((rowGood true box84 [] ∧ rowGood true box85 []) ∧ (rowGood true box86 [] ∧ (rowGood true box87 [] ∧ rowGood true box88 []))) ∧ ((rowGood true box89 [box87] ∧ rowGood true box90 []) ∧ (rowGood true box91 [box90] ∧ (rowGood true box92 [] ∧ rowGood true box93 [box89,box88])))) ∧ (((rowGood true box94 [box84,box85] ∧ rowGood true box95 [box91,box92]) ∧ (rowGood true box96 [] ∧ (rowGood true box97 [box96,box94,box86,box93,box95] ∧ rowGood true box98 []))) ∧ ((rowGood true box99 [] ∧ (rowGood true box100 [box99] ∧ rowGood true box101 [box100])) ∧ (rowGood true box102 [] ∧ (rowGood true box103 [box101] ∧ rowGood true box104 [box102]))))) ∧ ((((rowGood true box105 [box98,box103,box104] ∧ rowGood true box106 [box69,box66,box67,box70,box68]) ∧ (rowGood true box107 [box12,box13] ∧ (rowGood true box108 [box45,box47,box46,box44] ∧ rowGood true box109 [box97]))) ∧ ((rowGood true box110 [] ∧ rowGood true box111 [box107,box108,box106,box82,box83,box109,box105]) ∧ (rowGood true box112 [] ∧ (rowGood true box113 [] ∧ rowGood true box114 [box113])))) ∧ (((rowGood true box115 [] ∧ rowGood true box116 []) ∧ (rowGood true box117 [] ∧ (rowGood true box118 [] ∧ rowGood true box119 [box112]))) ∧ ((rowGood true box120 [box117,box118] ∧ (rowGood true box121 [] ∧ rowGood true box122 [])) ∧ (rowGood true box123 [] ∧ (rowGood true box124 [] ∧ rowGood true box125 [box124,box121,box122,box123])))))) ∧ (((((rowGood true box126 [box111,box110] ∧ rowGood true box127 [box119,box115,box114,box116,box120,box125]) ∧ (rowGood true box128 [] ∧ (rowGood true box129 [box128] ∧ rowGood true box130 []))) ∧ ((rowGood true box131 [] ∧ rowGood true box132 [box130]) ∧ (rowGood true box133 [] ∧ (rowGood true box134 [box133] ∧ rowGood true box135 [])))) ∧ (((rowGood true box136 [] ∧ rowGood true box137 [box134,box135,box136]) ∧ (rowGood true box138 [box129] ∧ (rowGood true box139 [] ∧ rowGood true box140 []))) ∧ ((rowGood true box141 [box132,box131,box137] ∧ (rowGood true box142 [] ∧ rowGood true box143 [box138,box140,box141,box139])) ∧ (rowGood true box144 [box143,box142] ∧ (rowGood true box145 [] ∧ rowGood true box146 [box145]))))) ∧ ((((rowGood true box147 [] ∧ rowGood true box148 [box147]) ∧ (rowGood true box149 [] ∧ (rowGood true box150 [box146,box148,box149] ∧ rowGood true box151 []))) ∧ ((rowGood true box152 [] ∧ rowGood true box153 []) ∧ (rowGood true box154 [box153] ∧ (rowGood true box155 [box154] ∧ rowGood true box156 [box155])))) ∧ (((rowGood true box157 [] ∧ rowGood true box158 []) ∧ (rowGood true box159 [box158] ∧ (rowGood true box160 [] ∧ rowGood true box161 []))) ∧ ((rowGood true box162 [box160,box161] ∧ (rowGood true box163 [box159,box162] ∧ rowGood true box164 [box151,box152,box156,box157])) ∧ (rowGood true box165 [box9,box8,box7,box126,box127] ∧ (rowGood true box166 [box164,box163] ∧ rowGood true box167 [box165,box144,box150,box166])))))))) :=
  ⟨⟨⟨⟨⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩⟩⟩⟩

private def ticket0 : Ticket true := giveRows box0 [] facts.1.1.1.1.1.1.1
private def ticket1 : Ticket true := giveRows box1 [] facts.1.1.1.1.1.1.2
private def ticket2 : Ticket true := giveRows box2 [] facts.1.1.1.1.1.2.1
private def ticket3 : Ticket true := giveRows box3 [ticket1] facts.1.1.1.1.1.2.2.1
private def ticket4 : Ticket true := giveRows box4 [ticket3,ticket2] facts.1.1.1.1.1.2.2.2
private def ticket5 : Ticket true := giveRows box5 [ticket4] facts.1.1.1.1.2.1.1
private def ticket6 : Ticket true := giveRows box6 [ticket5] facts.1.1.1.1.2.1.2
private def ticket7 : Ticket true := giveRows box7 [ticket6] facts.1.1.1.1.2.2.1
private def ticket8 : Ticket true := giveRows box8 [ticket0] facts.1.1.1.1.2.2.2.1
private def ticket9 : Ticket true := giveRows box9 [] facts.1.1.1.1.2.2.2.2
private def ticket10 : Ticket true := giveRows box10 [] facts.1.1.1.2.1.1.1
private def ticket11 : Ticket true := giveRows box11 [ticket10] facts.1.1.1.2.1.1.2
private def ticket12 : Ticket true := giveRows box12 [ticket11] facts.1.1.1.2.1.2.1
private def ticket13 : Ticket true := giveRows box13 [] facts.1.1.1.2.1.2.2.1
private def ticket14 : Ticket true := giveRows box14 [] facts.1.1.1.2.1.2.2.2
private def ticket15 : Ticket true := giveRows box15 [] facts.1.1.1.2.2.1.1
private def ticket16 : Ticket true := giveRows box16 [] facts.1.1.1.2.2.1.2.1
private def ticket17 : Ticket true := giveRows box17 [] facts.1.1.1.2.2.1.2.2
private def ticket18 : Ticket true := giveRows box18 [ticket17] facts.1.1.1.2.2.2.1
private def ticket19 : Ticket true := giveRows box19 [] facts.1.1.1.2.2.2.2.1
private def ticket20 : Ticket true := giveRows box20 [ticket16] facts.1.1.1.2.2.2.2.2
private def ticket21 : Ticket true := giveRows box21 [] facts.1.1.2.1.1.1.1
private def ticket22 : Ticket true := giveRows box22 [] facts.1.1.2.1.1.1.2
private def ticket23 : Ticket true := giveRows box23 [] facts.1.1.2.1.1.2.1
private def ticket24 : Ticket true := giveRows box24 [] facts.1.1.2.1.1.2.2.1
private def ticket25 : Ticket true := giveRows box25 [ticket23,ticket22,ticket21] facts.1.1.2.1.1.2.2.2
private def ticket26 : Ticket true := giveRows box26 [] facts.1.1.2.1.2.1.1
private def ticket27 : Ticket true := giveRows box27 [ticket26] facts.1.1.2.1.2.1.2
private def ticket28 : Ticket true := giveRows box28 [] facts.1.1.2.1.2.2.1
private def ticket29 : Ticket true := giveRows box29 [] facts.1.1.2.1.2.2.2.1
private def ticket30 : Ticket true := giveRows box30 [] facts.1.1.2.1.2.2.2.2
private def ticket31 : Ticket true := giveRows box31 [ticket30] facts.1.1.2.2.1.1.1
private def ticket32 : Ticket true := giveRows box32 [ticket31] facts.1.1.2.2.1.1.2
private def ticket33 : Ticket true := giveRows box33 [ticket29,ticket28,ticket27] facts.1.1.2.2.1.2.1
private def ticket34 : Ticket true := giveRows box34 [ticket20,ticket19,ticket18,ticket25,ticket24] facts.1.1.2.2.1.2.2.1
private def ticket35 : Ticket true := giveRows box35 [] facts.1.1.2.2.1.2.2.2
private def ticket36 : Ticket true := giveRows box36 [] facts.1.1.2.2.2.1.1
private def ticket37 : Ticket true := giveRows box37 [ticket15] facts.1.1.2.2.2.1.2.1
private def ticket38 : Ticket true := giveRows box38 [ticket36,ticket37,ticket34,ticket33,ticket32,ticket35] facts.1.1.2.2.2.1.2.2
private def ticket39 : Ticket true := giveRows box39 [ticket14] facts.1.1.2.2.2.2.1
private def ticket40 : Ticket true := giveRows box40 [] facts.1.1.2.2.2.2.2.1
private def ticket41 : Ticket true := giveRows box41 [] facts.1.1.2.2.2.2.2.2
private def ticket42 : Ticket true := giveRows box42 [ticket41] facts.1.2.1.1.1.1.1
private def ticket43 : Ticket true := giveRows box43 [] facts.1.2.1.1.1.1.2
private def ticket44 : Ticket true := giveRows box44 [] facts.1.2.1.1.1.2.1
private def ticket45 : Ticket true := giveRows box45 [ticket39,ticket38,ticket40] facts.1.2.1.1.1.2.2.1
private def ticket46 : Ticket true := giveRows box46 [] facts.1.2.1.1.1.2.2.2
private def ticket47 : Ticket true := giveRows box47 [ticket43,ticket42] facts.1.2.1.1.2.1.1
private def ticket48 : Ticket true := giveRows box48 [] facts.1.2.1.1.2.1.2
private def ticket49 : Ticket true := giveRows box49 [ticket48] facts.1.2.1.1.2.2.1
private def ticket50 : Ticket true := giveRows box50 [ticket49] facts.1.2.1.1.2.2.2.1
private def ticket51 : Ticket true := giveRows box51 [] facts.1.2.1.1.2.2.2.2
private def ticket52 : Ticket true := giveRows box52 [] facts.1.2.1.2.1.1.1
private def ticket53 : Ticket true := giveRows box53 [ticket52] facts.1.2.1.2.1.1.2
private def ticket54 : Ticket true := giveRows box54 [] facts.1.2.1.2.1.2.1
private def ticket55 : Ticket true := giveRows box55 [] facts.1.2.1.2.1.2.2.1
private def ticket56 : Ticket true := giveRows box56 [] facts.1.2.1.2.1.2.2.2
private def ticket57 : Ticket true := giveRows box57 [] facts.1.2.1.2.2.1.1
private def ticket58 : Ticket true := giveRows box58 [] facts.1.2.1.2.2.1.2.1
private def ticket59 : Ticket true := giveRows box59 [ticket56] facts.1.2.1.2.2.1.2.2
private def ticket60 : Ticket true := giveRows box60 [ticket57] facts.1.2.1.2.2.2.1
private def ticket61 : Ticket true := giveRows box61 [] facts.1.2.1.2.2.2.2.1
private def ticket62 : Ticket true := giveRows box62 [] facts.1.2.1.2.2.2.2.2
private def ticket63 : Ticket true := giveRows box63 [ticket58,ticket59,ticket62,ticket60,ticket61] facts.1.2.2.1.1.1.1
private def ticket64 : Ticket true := giveRows box64 [] facts.1.2.2.1.1.1.2
private def ticket65 : Ticket true := giveRows box65 [ticket53,ticket55,ticket54] facts.1.2.2.1.1.2.1
private def ticket66 : Ticket true := giveRows box66 [] facts.1.2.2.1.1.2.2.1
private def ticket67 : Ticket true := giveRows box67 [] facts.1.2.2.1.1.2.2.2
private def ticket68 : Ticket true := giveRows box68 [] facts.1.2.2.1.2.1.1
private def ticket69 : Ticket true := giveRows box69 [ticket51,ticket50,ticket65,ticket64,ticket63] facts.1.2.2.1.2.1.2
private def ticket70 : Ticket true := giveRows box70 [] facts.1.2.2.1.2.2.1
private def ticket71 : Ticket true := giveRows box71 [] facts.1.2.2.1.2.2.2.1
private def ticket72 : Ticket true := giveRows box72 [ticket71] facts.1.2.2.1.2.2.2.2
private def ticket73 : Ticket true := giveRows box73 [] facts.1.2.2.2.1.1.1
private def ticket74 : Ticket true := giveRows box74 [] facts.1.2.2.2.1.1.2
private def ticket75 : Ticket true := giveRows box75 [] facts.1.2.2.2.1.2.1
private def ticket76 : Ticket true := giveRows box76 [ticket75] facts.1.2.2.2.1.2.2.1
private def ticket77 : Ticket true := giveRows box77 [] facts.1.2.2.2.1.2.2.2
private def ticket78 : Ticket true := giveRows box78 [ticket74] facts.1.2.2.2.2.1.1
private def ticket79 : Ticket true := giveRows box79 [] facts.1.2.2.2.2.1.2.1
private def ticket80 : Ticket true := giveRows box80 [ticket77,ticket78,ticket76] facts.1.2.2.2.2.1.2.2
private def ticket81 : Ticket true := giveRows box81 [] facts.1.2.2.2.2.2.1
private def ticket82 : Ticket true := giveRows box82 [ticket81,ticket79,ticket72,ticket73,ticket80] facts.1.2.2.2.2.2.2.1
private def ticket83 : Ticket true := giveRows box83 [] facts.1.2.2.2.2.2.2.2
private def ticket84 : Ticket true := giveRows box84 [] facts.2.1.1.1.1.1.1
private def ticket85 : Ticket true := giveRows box85 [] facts.2.1.1.1.1.1.2
private def ticket86 : Ticket true := giveRows box86 [] facts.2.1.1.1.1.2.1
private def ticket87 : Ticket true := giveRows box87 [] facts.2.1.1.1.1.2.2.1
private def ticket88 : Ticket true := giveRows box88 [] facts.2.1.1.1.1.2.2.2
private def ticket89 : Ticket true := giveRows box89 [ticket87] facts.2.1.1.1.2.1.1
private def ticket90 : Ticket true := giveRows box90 [] facts.2.1.1.1.2.1.2
private def ticket91 : Ticket true := giveRows box91 [ticket90] facts.2.1.1.1.2.2.1
private def ticket92 : Ticket true := giveRows box92 [] facts.2.1.1.1.2.2.2.1
private def ticket93 : Ticket true := giveRows box93 [ticket89,ticket88] facts.2.1.1.1.2.2.2.2
private def ticket94 : Ticket true := giveRows box94 [ticket84,ticket85] facts.2.1.1.2.1.1.1
private def ticket95 : Ticket true := giveRows box95 [ticket91,ticket92] facts.2.1.1.2.1.1.2
private def ticket96 : Ticket true := giveRows box96 [] facts.2.1.1.2.1.2.1
private def ticket97 : Ticket true := giveRows box97 [ticket96,ticket94,ticket86,ticket93,ticket95] facts.2.1.1.2.1.2.2.1
private def ticket98 : Ticket true := giveRows box98 [] facts.2.1.1.2.1.2.2.2
private def ticket99 : Ticket true := giveRows box99 [] facts.2.1.1.2.2.1.1
private def ticket100 : Ticket true := giveRows box100 [ticket99] facts.2.1.1.2.2.1.2.1
private def ticket101 : Ticket true := giveRows box101 [ticket100] facts.2.1.1.2.2.1.2.2
private def ticket102 : Ticket true := giveRows box102 [] facts.2.1.1.2.2.2.1
private def ticket103 : Ticket true := giveRows box103 [ticket101] facts.2.1.1.2.2.2.2.1
private def ticket104 : Ticket true := giveRows box104 [ticket102] facts.2.1.1.2.2.2.2.2
private def ticket105 : Ticket true := giveRows box105 [ticket98,ticket103,ticket104] facts.2.1.2.1.1.1.1
private def ticket106 : Ticket true := giveRows box106 [ticket69,ticket66,ticket67,ticket70,ticket68] facts.2.1.2.1.1.1.2
private def ticket107 : Ticket true := giveRows box107 [ticket12,ticket13] facts.2.1.2.1.1.2.1
private def ticket108 : Ticket true := giveRows box108 [ticket45,ticket47,ticket46,ticket44] facts.2.1.2.1.1.2.2.1
private def ticket109 : Ticket true := giveRows box109 [ticket97] facts.2.1.2.1.1.2.2.2
private def ticket110 : Ticket true := giveRows box110 [] facts.2.1.2.1.2.1.1
private def ticket111 : Ticket true := giveRows box111 [ticket107,ticket108,ticket106,ticket82,ticket83,ticket109,ticket105] facts.2.1.2.1.2.1.2
private def ticket112 : Ticket true := giveRows box112 [] facts.2.1.2.1.2.2.1
private def ticket113 : Ticket true := giveRows box113 [] facts.2.1.2.1.2.2.2.1
private def ticket114 : Ticket true := giveRows box114 [ticket113] facts.2.1.2.1.2.2.2.2
private def ticket115 : Ticket true := giveRows box115 [] facts.2.1.2.2.1.1.1
private def ticket116 : Ticket true := giveRows box116 [] facts.2.1.2.2.1.1.2
private def ticket117 : Ticket true := giveRows box117 [] facts.2.1.2.2.1.2.1
private def ticket118 : Ticket true := giveRows box118 [] facts.2.1.2.2.1.2.2.1
private def ticket119 : Ticket true := giveRows box119 [ticket112] facts.2.1.2.2.1.2.2.2
private def ticket120 : Ticket true := giveRows box120 [ticket117,ticket118] facts.2.1.2.2.2.1.1
private def ticket121 : Ticket true := giveRows box121 [] facts.2.1.2.2.2.1.2.1
private def ticket122 : Ticket true := giveRows box122 [] facts.2.1.2.2.2.1.2.2
private def ticket123 : Ticket true := giveRows box123 [] facts.2.1.2.2.2.2.1
private def ticket124 : Ticket true := giveRows box124 [] facts.2.1.2.2.2.2.2.1
private def ticket125 : Ticket true := giveRows box125 [ticket124,ticket121,ticket122,ticket123] facts.2.1.2.2.2.2.2.2
private def ticket126 : Ticket true := giveRows box126 [ticket111,ticket110] facts.2.2.1.1.1.1.1
private def ticket127 : Ticket true := giveRows box127 [ticket119,ticket115,ticket114,ticket116,ticket120,ticket125] facts.2.2.1.1.1.1.2
private def ticket128 : Ticket true := giveRows box128 [] facts.2.2.1.1.1.2.1
private def ticket129 : Ticket true := giveRows box129 [ticket128] facts.2.2.1.1.1.2.2.1
private def ticket130 : Ticket true := giveRows box130 [] facts.2.2.1.1.1.2.2.2
private def ticket131 : Ticket true := giveRows box131 [] facts.2.2.1.1.2.1.1
private def ticket132 : Ticket true := giveRows box132 [ticket130] facts.2.2.1.1.2.1.2
private def ticket133 : Ticket true := giveRows box133 [] facts.2.2.1.1.2.2.1
private def ticket134 : Ticket true := giveRows box134 [ticket133] facts.2.2.1.1.2.2.2.1
private def ticket135 : Ticket true := giveRows box135 [] facts.2.2.1.1.2.2.2.2
private def ticket136 : Ticket true := giveRows box136 [] facts.2.2.1.2.1.1.1
private def ticket137 : Ticket true := giveRows box137 [ticket134,ticket135,ticket136] facts.2.2.1.2.1.1.2
private def ticket138 : Ticket true := giveRows box138 [ticket129] facts.2.2.1.2.1.2.1
private def ticket139 : Ticket true := giveRows box139 [] facts.2.2.1.2.1.2.2.1
private def ticket140 : Ticket true := giveRows box140 [] facts.2.2.1.2.1.2.2.2
private def ticket141 : Ticket true := giveRows box141 [ticket132,ticket131,ticket137] facts.2.2.1.2.2.1.1
private def ticket142 : Ticket true := giveRows box142 [] facts.2.2.1.2.2.1.2.1
private def ticket143 : Ticket true := giveRows box143 [ticket138,ticket140,ticket141,ticket139] facts.2.2.1.2.2.1.2.2
private def ticket144 : Ticket true := giveRows box144 [ticket143,ticket142] facts.2.2.1.2.2.2.1
private def ticket145 : Ticket true := giveRows box145 [] facts.2.2.1.2.2.2.2.1
private def ticket146 : Ticket true := giveRows box146 [ticket145] facts.2.2.1.2.2.2.2.2
private def ticket147 : Ticket true := giveRows box147 [] facts.2.2.2.1.1.1.1
private def ticket148 : Ticket true := giveRows box148 [ticket147] facts.2.2.2.1.1.1.2
private def ticket149 : Ticket true := giveRows box149 [] facts.2.2.2.1.1.2.1
private def ticket150 : Ticket true := giveRows box150 [ticket146,ticket148,ticket149] facts.2.2.2.1.1.2.2.1
private def ticket151 : Ticket true := giveRows box151 [] facts.2.2.2.1.1.2.2.2
private def ticket152 : Ticket true := giveRows box152 [] facts.2.2.2.1.2.1.1
private def ticket153 : Ticket true := giveRows box153 [] facts.2.2.2.1.2.1.2
private def ticket154 : Ticket true := giveRows box154 [ticket153] facts.2.2.2.1.2.2.1
private def ticket155 : Ticket true := giveRows box155 [ticket154] facts.2.2.2.1.2.2.2.1
private def ticket156 : Ticket true := giveRows box156 [ticket155] facts.2.2.2.1.2.2.2.2
private def ticket157 : Ticket true := giveRows box157 [] facts.2.2.2.2.1.1.1
private def ticket158 : Ticket true := giveRows box158 [] facts.2.2.2.2.1.1.2
private def ticket159 : Ticket true := giveRows box159 [ticket158] facts.2.2.2.2.1.2.1
private def ticket160 : Ticket true := giveRows box160 [] facts.2.2.2.2.1.2.2.1
private def ticket161 : Ticket true := giveRows box161 [] facts.2.2.2.2.1.2.2.2
private def ticket162 : Ticket true := giveRows box162 [ticket160,ticket161] facts.2.2.2.2.2.1.1
private def ticket163 : Ticket true := giveRows box163 [ticket159,ticket162] facts.2.2.2.2.2.1.2.1
private def ticket164 : Ticket true := giveRows box164 [ticket151,ticket152,ticket156,ticket157] facts.2.2.2.2.2.1.2.2
private def ticket165 : Ticket true := giveRows box165 [ticket9,ticket8,ticket7,ticket126,ticket127] facts.2.2.2.2.2.2.1
private def ticket166 : Ticket true := giveRows box166 [ticket164,ticket163] facts.2.2.2.2.2.2.2.1
private def ticket167 : Ticket true := giveRows box167 [ticket165,ticket144,ticket150,ticket166] facts.2.2.2.2.2.2.2.2

theorem checked0 : Closed true (81,(⟨[31, 73, 127, 1471],[1, 1, 2],8800737953607,44,1472⟩ : Node)) := ticket167.property
end PP77TwoOneOne

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H3_R1_H4_R1.H3 :=
  PP77TwoOneOne.uniform1471 PP77TwoOneOne.checked0
