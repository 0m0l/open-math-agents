import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H3_R1_H4_R1

/-! Uniform bound in the two-one-one profile of Erdős 1052 after removing 73, 127 and 991.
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
private def block64 : Memo := (.branch 196583 8 8 (.branch 190271 23 23 (.branch 149503 23 9 (.branch 131071 16 16 .nil .nil) .nil) (.branch 195071 23 23 .nil .nil)) (.branch 364687 1 1 (.branch 294911 23 23 (.branch 262111 1 1 .nil .nil) .nil) (.branch 429823 4 4 .nil .nil)))
private def block65 : Memo := (.branch 565247 23 23 (.branch 565183 23 23 (.branch 560827 23 3 (.branch 524287 1 1 .nil .nil) .nil) (.branch 565241 23 23 .nil .nil)) (.branch 589751 23 23 (.branch 570743 2 2 .nil .nil) (.branch 672767 2 2 .nil .nil)))
private def block32 : Memo := (.branch 524221 23 9 block64 block65)
private def block66 : Memo := (.branch 884591 23 23 (.branch 786431 23 6 (.branch 780287 23 6 (.branch 761087 2 2 .nil .nil) .nil) (.branch 847871 23 9 .nil .nil)) (.branch 1048447 1 1 (.branch 896927 2 2 (.branch 890003 8 3 .nil .nil) .nil) (.branch 1048573 23 3 .nil .nil)))
private def block67 : Memo := (.branch 1334947 16 6 (.branch 1289423 8 3 (.branch 1289401 1 1 (.branch 1157341 23 12 .nil .nil) .nil) (.branch 1302173 23 3 .nil .nil)) (.branch 1345471 23 23 (.branch 1335023 23 3 .nil .nil) (.branch 1521983 2 2 .nil .nil)))
private def block33 : Memo := (.branch 1141631 23 12 block66 block67)
private def block16 : Memo := (.branch 729373 23 3 block32 block33)
private def block68 : Memo := (.branch 2013457 23 23 (.branch 1780007 23 6 (.branch 1780003 23 23 (.branch 1769167 16 16 .nil .nil) .nil) (.branch 1793983 4 4 .nil .nil)) (.branch 2188127 2 2 (.branch 2096893 23 3 (.branch 2029567 16 3 .nil .nil) .nil) (.branch 2243281 23 23 .nil .nil)))
private def block69 : Memo := (.branch 2604347 23 3 (.branch 2578847 8 8 (.branch 2373247 1 1 (.branch 2358911 23 6 .nil .nil) .nil) (.branch 2578943 8 8 .nil .nil)) (.branch 2633321 23 23 (.branch 2633303 8 8 .nil .nil) (.branch 2669903 23 3 .nil .nil)))
private def block34 : Memo := (.branch 2260967 23 12 block68 block69)
private def block70 : Memo := (.branch 3121087 23 12 (.branch 3044347 16 3 (.branch 2991103 4 4 (.branch 2691067 16 3 .nil .nil) .nil) (.branch 3120643 23 23 .nil .nil)) (.branch 3391441 16 16 (.branch 3145721 23 6 (.branch 3145327 23 23 .nil .nil) .nil) (.branch 3424703 23 3 .nil .nil)))
private def block71 : Memo := (.branch 4036601 23 23 (.branch 3511223 23 23 (.branch 3511103 2 2 (.branch 3472463 23 9 .nil .nil) .nil) (.branch 3587657 23 12 .nil .nil)) (.branch 4376237 8 8 (.branch 4194271 4 4 .nil .nil) (.branch 4376243 23 12 .nil .nil)))
private def block35 : Memo := (.branch 3438583 23 9 block70 block71)
private def block17 : Memo := (.branch 2691053 2 2 block34 block35)
private def block8 : Memo := (.branch 1572607 23 3 block16 block17)
private def block72 : Memo := (.branch 4746493 23 23 (.branch 4681727 8 8 (.branch 4681631 2 2 (.branch 4681471 23 23 .nil .nil) .nil) (.branch 4717997 23 18 .nil .nil)) (.branch 5382107 23 12 (.branch 5339791 23 6 (.branch 5087183 23 23 .nil .nil) .nil) (.branch 5835007 23 18 .nil .nil)))
private def block73 : Memo := (.branch 6849407 2 2 (.branch 6782903 23 23 (.branch 6291437 23 23 (.branch 6290681 23 23 .nil .nil) .nil) (.branch 6782911 23 23 .nil .nil)) (.branch 7119743 2 2 (.branch 7022143 23 12 .nil .nil) (.branch 7120031 23 23 .nil .nil)))
private def block36 : Memo := (.branch 6087931 23 23 block72 block73)
private def block74 : Memo := (.branch 9043871 23 23 (.branch 8752511 23 23 (.branch 8752507 1 1 (.branch 8073203 2 2 .nil .nil) .nil) (.branch 8973311 23 23 .nil .nil)) (.branch 9435977 2 2 (.branch 9363443 23 9 (.branch 9043967 23 6 .nil .nil) .nil) (.branch 9437171 23 6 .nil .nil)))
private def block75 : Memo := (.branch 12058531 23 12 (.branch 10417391 23 6 (.branch 10315751 23 23 (.branch 10174343 23 12 .nil .nil) .nil) (.branch 10764211 16 12 .nil .nil)) (.branch 12177401 23 23 (.branch 12177343 23 23 .nil .nil) (.branch 12482321 23 6 .nil .nil)))
private def block37 : Memo := (.branch 9492991 23 9 block74 block75)
private def block18 : Memo := (.branch 7736831 23 6 block36 block37)
private def block76 : Memo := (.branch 14153311 23 9 (.branch 13565807 2 2 (.branch 13565767 23 3 (.branch 12581357 23 23 .nil .nil) .nil) (.branch 14044411 23 9 .nil .nil)) (.branch 14240047 23 3 (.branch 14239747 23 6 (.branch 14155727 23 3 .nil .nil) .nil) (.branch 14350631 23 6 .nil .nil)))
private def block77 : Memo := (.branch 17946623 8 8 (.branch 16019411 23 23 (.branch 16019363 23 23 (.branch 15473663 23 18 .nil .nil) .nil) (.branch 16777183 23 3 .nil .nil)) (.branch 18266081 2 2 (.branch 18087743 23 23 .nil .nil) (.branch 18871967 8 8 .nil .nil)))
private def block38 : Memo := (.branch 14351863 23 23 block76 block77)
private def block78 : Memo := (.branch 20348351 23 12 (.branch 18874367 2 2 (.branch 18874343 23 3 (.branch 18874313 2 2 .nil .nil) .nil) (.branch 19692047 23 23 .nil .nil)) (.branch 23928577 1 1 (.branch 20631503 23 18 .nil .nil) (.branch 23928823 23 3 .nil .nil)))
private def block79 : Memo := (.branch 26919797 23 3 (.branch 26257397 8 3 (.branch 25161727 23 23 (.branch 24966167 8 6 .nil .nil) .nil) (.branch 26622223 23 3 .nil .nil)) (.branch 27397627 16 16 (.branch 27131903 23 3 .nil .nil) (.branch 27397631 23 23 .nil .nil)))
private def block39 : Memo := (.branch 24351727 16 16 block78 block79)
private def block19 : Memo := (.branch 18874111 16 12 block38 block39)
private def block9 : Memo := (.branch 12484543 23 9 block18 block19)
private def block4 : Memo := (.branch 4566271 4 4 block8 block9)
private def block80 : Memo := (.branch 28703743 23 23 (.branch 28478971 1 1 (.branch 27399143 23 23 (.branch 27399131 23 23 .nil .nil) .nil) (.branch 28480063 23 3 .nil .nil)) (.branch 33292033 23 23 (.branch 32291711 23 12 (.branch 31250423 23 23 .nil .nil) .nil) (.branch 33548287 23 23 .nil .nil)))
private def block81 : Memo := (.branch 36529663 23 18 (.branch 36171271 16 16 (.branch 36169247 23 23 (.branch 35892991 23 23 .nil .nil) .nil) (.branch 36175871 23 9 .nil .nil)) (.branch 36532163 23 23 (.branch 36530167 23 6 .nil .nil) (.branch 37453631 23 9 .nil .nil)))
private def block40 : Memo := (.branch 33554167 16 3 block80 block81)
private def block82 : Memo := (.branch 38273023 23 18 (.branch 37748651 2 2 (.branch 37744073 23 3 (.branch 37743983 23 23 .nil .nil) .nil) (.branch 37748663 23 23 .nil .nil)) (.branch 41263087 1 1 (.branch 41262827 2 2 (.branch 40697567 23 23 .nil .nil) .nil) (.branch 42718303 23 23 .nil .nil)))
private def block83 : Memo := (.branch 48709567 23 3 (.branch 48228331 23 6 (.branch 47857153 23 3 (.branch 43057151 23 9 .nil .nil) .nil) (.branch 48329087 23 3 .nil .nil)) (.branch 49930303 23 18 (.branch 49929287 23 23 .nil .nil) (.branch 49938431 23 9 .nil .nil)))
private def block41 : Memo := (.branch 43049267 23 23 block82 block83)
private def block20 : Memo := (.branch 37743907 23 3 block40 block41)
private def block84 : Memo := (.branch 55015423 23 3 (.branch 54263227 23 6 (.branch 54263207 23 18 (.branch 54263071 23 12 .nil .nil) .nil) (.branch 54798047 8 8 .nil .nil)) (.branch 56613343 23 23 (.branch 56177663 23 23 (.branch 55016887 23 23 .nil .nil) .nil) (.branch 56623031 23 23 .nil .nil)))
private def block85 : Memo := (.branch 67108351 4 4 (.branch 64946143 23 18 (.branch 56960191 23 23 (.branch 56958991 1 1 .nil .nil) .nil) (.branch 66572383 23 3 .nil .nil)) (.branch 71785733 2 2 (.branch 70019791 4 4 .nil .nil) (.branch 72349183 23 23 .nil .nil)))
private def block42 : Memo := (.branch 56957941 1 1 block84 block85)
private def block86 : Memo := (.branch 75483647 23 23 (.branch 74903551 23 23 (.branch 73500487 23 6 (.branch 73064323 23 12 .nil .nil) .nil) (.branch 74907631 16 16 .nil .nil)) (.branch 75487967 23 3 (.branch 75487823 23 23 .nil .nil) (.branch 75497251 23 9 .nil .nil)))
private def block87 : Memo := (.branch 83334463 23 23 (.branch 81394751 23 9 (.branch 80755391 23 12 (.branch 75497467 23 3 .nil .nil) .nil) (.branch 82521727 23 23 .nil .nil)) (.branch 86114143 23 9 (.branch 85436891 2 2 .nil .nil) (.branch 97419103 23 23 .nil .nil)))
private def block43 : Memo := (.branch 75497327 2 2 block86 block87)
private def block21 : Memo := (.branch 72488551 23 23 block42 block43)
private def block10 : Memo := (.branch 53836927 23 3 block20 block21)
private def block88 : Memo := (.branch 108526463 8 3 (.branch 106488457 23 18 (.branch 100663097 23 23 (.branch 100650623 8 8 .nil .nil) .nil) (.branch 108526111 16 9 .nil .nil)) (.branch 112354303 4 4 (.branch 108527477 23 3 (.branch 108526591 16 16 .nil .nil) .nil) (.branch 112359131 2 2 .nil .nil)))
private def block89 : Memo := (.branch 143570047 1 1 (.branch 114818303 8 8 (.branch 113920511 2 2 (.branch 113915881 23 6 .nil .nil) .nil) (.branch 140039807 23 6 .nil .nil)) (.branch 143572991 23 23 (.branch 143572943 8 3 .nil .nil) (.branch 144702463 23 23 .nil .nil)))
private def block44 : Memo := (.branch 113225183 8 8 block88 block89)
private def block90 : Memo := (.branch 149814787 23 3 (.branch 146993047 1 1 (.branch 146128127 8 8 (.branch 146120671 23 23 .nil .nil) .nil) (.branch 148158463 23 18 .nil .nil)) (.branch 150976367 23 3 (.branch 150975743 23 3 (.branch 150975647 2 2 .nil .nil) .nil) (.branch 150994603 23 23 .nil .nil)))
private def block91 : Memo := (.branch 170873837 23 12 (.branch 165050371 23 9 (.branch 153064063 4 4 (.branch 151895047 23 3 .nil .nil) .nil) (.branch 165051247 23 12 .nil .nil)) (.branch 193312387 23 23 (.branch 172197071 2 2 .nil .nil) (.branch 193316351 2 2 .nil .nil)))
private def block45 : Memo := (.branch 151887871 1 1 block90 block91)
private def block22 : Memo := (.branch 144703073 23 18 block44 block45)
private def block92 : Memo := (.branch 217052911 1 1 (.branch 201325001 2 2 (.branch 199753471 23 23 (.branch 194814743 23 23 .nil .nil) .nil) (.branch 201326143 23 23 .nil .nil)) (.branch 220489571 23 9 (.branch 219177983 23 23 (.branch 217055231 23 12 .nil .nil) .nil) (.branch 222236527 23 6 .nil .nil)))
private def block93 : Memo := (.branch 229637851 1 1 (.branch 229610047 23 6 (.branch 229600621 1 1 (.branch 226492127 23 23 .nil .nil) .nil) (.branch 229636607 23 6 .nil .nil)) (.branch 280079231 23 23 (.branch 258342431 23 9 .nil .nil) (.branch 289404743 2 2 .nil .nil)))
private def block46 : Memo := (.branch 222237403 4 4 block92 block93)
private def block94 : Memo := (.branch 301989503 23 23 (.branch 292253827 1 1 (.branch 289958671 23 6 (.branch 289954207 23 3 .nil .nil) .nil) (.branch 301989307 23 3 .nil .nil)) (.branch 303792127 23 3 (.branch 303775741 4 4 .nil .nil) (.branch 306151423 23 23 .nil .nil)))
private def block95 : Memo := (.branch 402651967 23 3 (.branch 402603647 23 3 (.branch 399434297 2 2 (.branch 344454911 2 2 .nil .nil) .nil) (.branch 402650111 23 23 .nil .nil)) (.branch 434110463 2 2 (.branch 434105807 8 3 .nil .nil) (.branch 436701037 1 1 .nil .nil)))
private def block47 : Memo := (.branch 330101327 8 3 block94 block95)
private def block23 : Memo := (.branch 289404767 23 23 block46 block47)
private def block11 : Memo := (.branch 194802851 23 23 block22 block23)
private def block5 : Memo := (.branch 100646911 23 9 block10 block11)
private def block2 : Memo := (.branch 27399023 23 9 block4 block5)
private def block96 : Memo := (.branch 455663423 23 23 (.branch 452978663 23 23 (.branch 438386303 23 23 (.branch 438380741 23 23 .nil .nil) .nil) (.branch 452984801 23 9 .nil .nil)) (.branch 536866807 23 23 (.branch 532610821 16 6 (.branch 459259903 23 23 .nil .nil) .nil) (.branch 560160031 4 4 .nil .nil)))
private def block97 : Memo := (.branch 579916543 4 4 (.branch 578809397 23 23 (.branch 578807743 23 23 (.branch 574285871 23 6 .nil .nil) .nil) (.branch 578813951 23 23 .nil .nil)) (.branch 584515247 23 12 (.branch 584482687 16 3 .nil .nil) (.branch 599261183 23 23 .nil .nil)))
private def block48 : Memo := (.branch 560160767 23 18 block96 block97)
private def block98 : Memo := (.branch 607551487 23 3 (.branch 603978587 23 6 (.branch 603971551 23 6 (.branch 603906047 2 2 .nil .nil) .nil) (.branch 607551103 23 9 .nil .nil)) (.branch 651161087 23 3 (.branch 612366631 23 23 (.branch 607576063 4 4 .nil .nil) .nil) (.branch 660202363 23 3 .nil .nil)))
private def block99 : Memo := (.branch 799014911 23 6 (.branch 779353727 23 23 (.branch 779353087 23 6 (.branch 773265407 23 18 .nil .nil) .nil) (.branch 799013387 23 6 .nil .nil)) (.branch 805300003 23 23 (.branch 805203967 23 23 .nil .nil) (.branch 805300007 23 3 .nil .nil)))
private def block49 : Memo := (.branch 773264137 23 3 block98 block99)
private def block24 : Memo := (.branch 603905023 23 9 block48 block49)
private def block100 : Memo := (.branch 880273663 4 4 (.branch 876724223 23 9 (.branch 868211711 23 23 (.branch 805304831 23 23 .nil .nil) .nil) (.branch 876768751 23 23 .nil .nil)) (.branch 918545567 23 23 (.branch 911376383 2 2 (.branch 898842431 23 23 .nil .nil) .nil) (.branch 918550531 1 1 .nil .nil)))
private def block101 : Memo := (.branch 1148575807 1 1 (.branch 1120316927 8 8 (.branch 1120316671 1 1 (.branch 1073733343 23 23 .nil .nil) .nil) (.branch 1148569711 4 4 .nil .nil)) (.branch 1207956031 23 6 (.branch 1169027203 23 23 .nil .nil) (.branch 1224512503 23 23 .nil .nil)))
private def block50 : Memo := (.branch 918550823 23 23 block100 block101)
private def block102 : Memo := (.branch 1377828827 2 2 (.branch 1302319103 2 2 (.branch 1302317447 23 6 (.branch 1302315263 23 9 .nil .nil) .nil) (.branch 1377819647 2 2 .nil .nil)) (.branch 1531428991 1 1 (.branch 1493762047 1 1 .nil .nil) (.branch 1543221247 1 1 .nil .nil)))
private def block103 : Memo := (.branch 1610600063 23 23 (.branch 1610409967 23 23 (.branch 1610407423 23 23 (.branch 1558705663 23 23 .nil .nil) .nil) (.branch 1610416127 2 2 .nil .nil)) (.branch 1736423407 23 3 (.branch 1722781327 16 16 .nil .nil) (.branch 1760559103 23 23 .nil .nil)))
private def block51 : Memo := (.branch 1546528783 4 4 block102 block103)
private def block25 : Memo := (.branch 1224734431 23 23 block50 block51)
private def block12 : Memo := (.branch 805300211 23 23 block24 block25)
private def block104 : Memo := (.branch 2147483647 23 23 (.branch 2147205121 23 23 (.branch 2130434143 23 23 (.branch 1837092847 23 23 .nil .nil) .nil) (.branch 2147477503 23 18 .nil .nil)) (.branch 2315230207 16 16 (.branch 2297143391 23 23 (.branch 2240615323 23 23 .nil .nil) .nil) (.branch 2315231231 2 2 .nil .nil)))
private def block105 : Memo := (.branch 2396913151 23 23 (.branch 2338061147 23 23 (.branch 2338059263 2 2 (.branch 2338050031 23 23 .nil .nil) .nil) (.branch 2370535423 23 23 .nil .nil)) (.branch 2415916031 23 12 (.branch 2415913727 8 8 .nil .nil) (.branch 2430205927 23 23 .nil .nil)))
private def block52 : Memo := (.branch 2315251711 4 4 block104 block105)
private def block106 : Memo := (.branch 3086442493 23 12 (.branch 2987524093 23 23 (.branch 2987522623 23 23 (.branch 2449165183 23 23 .nil .nil) .nil) (.branch 3062857981 23 23 .nil .nil)) (.branch 3195474367 16 16 (.branch 3086984191 23 23 (.branch 3086983363 23 23 .nil .nil) .nil) (.branch 3195474431 23 6 .nil .nil)))
private def block107 : Memo := (.branch 3472850911 23 6 (.branch 3221200127 23 23 (.branch 3220827647 8 8 (.branch 3196050503 23 3 .nil .nil) .nil) (.branch 3221219327 2 2 .nil .nil)) (.branch 3555779351 23 23 (.branch 3521080831 23 23 .nil .nil) (.branch 3595369727 23 6 .nil .nil)))
private def block53 : Memo := (.branch 3196035263 8 8 block106 block107)
private def block26 : Memo := (.branch 2430205951 1 1 block52 block53)
private def block108 : Memo := (.branch 3674205607 23 23 (.branch 3645308921 23 23 (.branch 3623878463 23 23 (.branch 3623867711 23 23 .nil .nil) .nil) (.branch 3645500863 4 4 .nil .nil)) (.branch 4294148101 16 16 (.branch 4261412863 23 9 (.branch 4260888607 23 18 .nil .nil) .nil) (.branch 4481286143 23 9 .nil .nil)))
private def block109 : Memo := (.branch 4898342047 23 3 (.branch 4860411901 23 6 (.branch 4831800047 2 2 (.branch 4793827327 1 1 .nil .nil) .nil) (.branch 4898049901 1 1 .nil .nil)) (.branch 4898937727 23 23 (.branch 4898908381 16 16 .nil .nil) (.branch 5209288703 23 18 .nil .nil)))
private def block54 : Memo := (.branch 4630476287 23 3 block108 block109)
private def block110 : Memo := (.branch 6234829823 2 2 (.branch 5511315307 23 23 (.branch 5511053311 23 23 (.branch 5467961087 23 23 .nil .nil) .nil) (.branch 6125778943 23 9 .nil .nil)) (.branch 6441271103 23 9 (.branch 6392101007 2 2 .nil .nil) (.branch 6441639871 1 1 .nil .nil)))
private def block111 : Memo := (.branch 6945692911 4 4 (.branch 6945673087 23 23 (.branch 6442432511 2 2 (.branch 6442431487 1 1 .nil .nil) .nil) (.branch 6945692671 23 6 .nil .nil)) (.branch 6945693631 23 23 (.branch 6945693311 23 9 .nil .nil) (.branch 6945766963 23 23 .nil .nil)))
private def block55 : Memo := (.branch 6441664507 16 3 block110 block111)
private def block27 : Memo := (.branch 5467889227 23 12 block54 block55)
private def block13 : Memo := (.branch 3623829311 23 23 block26 block27)
private def block6 : Memo := (.branch 1822743277 23 3 block12 block13)
private def block112 : Memo := (.branch 8522760703 23 18 (.branch 7247658611 23 23 (.branch 7042189303 23 23 (.branch 7040946943 4 4 .nil .nil) .nil) (.branch 8522758417 23 23 .nil .nil)) (.branch 9259794443 23 23 (.branch 8962477151 23 23 (.branch 8588877823 23 23 .nil .nil) .nil) (.branch 9260908543 23 23 .nil .nil)))
private def block113 : Memo := (.branch 9586484287 23 3 (.branch 9261022207 23 23 (.branch 9260924927 8 8 (.branch 9260924923 23 23 .nil .nil) .nil) (.branch 9352244591 23 23 .nil .nil)) (.branch 9662441471 2 2 (.branch 9587654653 23 23 .nil .nil) (.branch 9663663103 23 23 .nil .nil)))
private def block56 : Memo := (.branch 9260920831 23 23 block112 block113)
private def block114 : Memo := (.branch 12346452991 16 9 (.branch 11022610303 4 4 (.branch 10935926783 23 23 (.branch 10563241327 1 1 .nil .nil) .nil) (.branch 11022630623 23 23 .nil .nil)) (.branch 12469642007 23 23 (.branch 12468131723 23 23 (.branch 12468125777 8 8 .nil .nil) .nil) (.branch 12469645183 23 23 .nil .nil)))
private def block115 : Memo := (.branch 13974437887 23 23 (.branch 12884877307 23 23 (.branch 12883310591 23 23 (.branch 12882804607 16 12 .nil .nil) .nil) (.branch 13891346431 23 23 .nil .nil)) (.branch 14028300031 23 6 (.branch 14027583487 23 6 .nil .nil) (.branch 14495464447 23 23 .nil .nil)))
private def block57 : Memo := (.branch 12882796543 23 3 block114 block115)
private def block28 : Memo := (.branch 10418539583 23 23 block56 block57)
private def block116 : Memo := (.branch 16496328703 23 3 (.branch 14696822431 16 9 (.branch 14581235567 23 12 (.branch 14581232767 23 23 .nil .nil) .nil) (.branch 14696822527 1 1 .nil .nil)) (.branch 18557355007 23 3 (.branch 17042530303 23 23 (.branch 16624123903 23 23 .nil .nil) .nil) (.branch 18703445983 23 9 .nil .nil)))
private def block117 : Memo := (.branch 19592200063 23 23 (.branch 19327296511 23 9 (.branch 19323748363 23 9 (.branch 18704445173 23 23 .nil .nil) .nil) (.branch 19327351807 23 12 .nil .nil)) (.branch 21871851263 23 12 (.branch 20837154671 23 6 .nil .nil) (.branch 21871853351 23 6 .nil .nil)))
private def block58 : Memo := (.branch 18704244991 23 23 block116 block117)
private def block118 : Memo := (.branch 25766559743 2 2 (.branch 24939319291 23 9 (.branch 24939298303 23 9 (.branch 24939256267 23 23 .nil .nil) .nil) (.branch 24939331583 8 8 .nil .nil)) (.branch 25769730047 2 2 (.branch 25769730043 23 23 .nil .nil) (.branch 25769752831 16 9 .nil .nil)))
private def block119 : Memo := (.branch 29393485567 23 23 (.branch 28762963583 23 23 (.branch 27782774783 23 23 (.branch 27782772607 23 23 .nil .nil) .nil) (.branch 29162459071 23 23 .nil .nil)) (.branch 35849892751 23 9 (.branch 33252180487 23 23 .nil .nil) (.branch 37043830783 23 23 .nil .nil)))
private def block59 : Memo := (.branch 27782771711 23 23 block118 block119)
private def block29 : Memo := (.branch 22045220863 23 9 block58 block59)
private def block14 : Memo := (.branch 14495513663 23 3 block28 block29)
private def block120 : Memo := (.branch 38883294847 16 16 (.branch 38654656511 23 6 (.branch 37928547511 23 23 (.branch 37408978367 8 8 .nil .nil) .nil) (.branch 38878532353 23 9 .nil .nil)) (.branch 49878638591 23 23 (.branch 49872503111 2 2 (.branch 39186755071 23 23 .nil .nil) .nil) (.branch 51136954367 23 23 .nil .nil)))
private def block121 : Memo := (.branch 55565606911 23 23 (.branch 51539607551 23 23 (.branch 51539509183 23 23 (.branch 51539200463 23 18 .nil .nil) .nil) (.branch 55565484031 23 23 .nil .nil)) (.branch 58324942271 23 12 (.branch 58324918271 2 2 .nil .nil) (.branch 58324942811 23 23 .nil .nil)))
private def block60 : Memo := (.branch 51533242351 1 1 block120 block121)
private def block122 : Memo := (.branch 77766541183 23 23 (.branch 77299863551 23 9 (.branch 75260440063 23 3 (.branch 74087366623 23 23 .nil .nil) .nil) (.branch 77309190107 23 23 .nil .nil)) (.branch 103078428671 23 23 (.branch 99757275647 23 3 (.branch 98783492671 23 23 .nil .nil) .nil) (.branch 103078920187 1 1 .nil .nil)))
private def block123 : Memo := (.branch 148174798831 23 23 (.branch 137422045183 4 4 (.branch 133009506823 4 4 (.branch 116649884927 23 23 .nil .nil) .nil) (.branch 137437872127 23 3 .nil .nil)) (.branch 154617118723 23 3 (.branch 153402441727 23 12 .nil .nil) (.branch 155533180927 23 3 .nil .nil)))
private def block61 : Memo := (.branch 116649873407 23 12 block122 block123)
private def block30 : Memo := (.branch 68718952447 23 23 block60 block61)
private def block124 : Memo := (.branch 222262458367 23 23 (.branch 206158036927 23 23 (.branch 206157807103 23 23 (.branch 206156857343 8 8 .nil .nil) .nil) (.branch 206158430111 23 23 .nil .nil)) (.branch 311066329087 23 23 (.branch 274842779647 23 6 (.branch 272729643007 23 3 .nil .nil) .nil) (.branch 313475201023 23 23 .nil .nil)))
private def block125 : Memo := (.branch 622127715073 23 9 (.branch 412266135503 23 23 (.branch 395083997701 23 23 (.branch 382398836737 1 1 .nil .nil) .nil) (.branch 549686607871 23 23 .nil .nil)) (.branch 798057562111 23 23 (.branch 622132717567 23 23 .nil .nil) (.branch 798058217471 23 23 .nil .nil)))
private def block62 : Memo := (.branch 313532612461 1 1 block124 block125)
private def block126 : Memo := (.branch 1099500093463 23 12 (.branch 933197898943 4 4 (.branch 824633720831 23 23 (.branch 824532271103 23 23 .nil .nil) .nil) (.branch 1099376361463 4 4 .nil .nil)) (.branch 1185396883471 23 12 (.branch 1099503239167 23 23 .nil .nil) (.branch 1185398390783 23 23 .nil .nil)))
private def block127 : Memo := (.branch 3298534881791 23 23 (.branch 2199006445567 23 12 (.branch 2128155213823 23 23 (.branch 1244265435103 23 18 .nil .nil) .nil) (.branch 2488530894847 23 23 .nil .nil)) (.branch 9954123579391 23 6 (.branch 8796067856383 23 23 .nil .nil) (.branch 26388279066623 23 3 .nil .nil)))
private def block63 : Memo := (.branch 1236933804031 23 23 block126 block127)
private def block31 : Memo := (.branch 818187075583 23 23 block62 block63)
private def block15 : Memo := (.branch 206156853887 23 23 block30 block31)
private def block7 : Memo := (.branch 37044092927 23 23 block14 block15)
private def block3 : Memo := (.branch 6987202687 23 23 block6 block7)
private def block1 : Memo := (.branch 438362003 23 18 block2 block3)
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

private def block64 : Cache := (row 127 44 [25] (row 23 46 [4, 6, 12, 46] (row 3 50 [1, 2, 3, 4, 6, 7, 11, 18, 34, 38, 43] (row 1 59 [1, 2, 3, 5, 7, 13, 17, 19, 31] .nil .nil) (row 9 42 [1, 3, 7, 13, 15, 21] .nil .nil)) (row 73 44 [7, 11, 19] (row 69 36 [1, 4, 5, 7, 9, 11, 13, 17, 19, 23, 29] .nil .nil) .nil)) (row 657 32 [5, 10, 16, 29, 30] (row 219 33 [7] (row 207 32 [2, 9, 12, 17, 20, 21] .nil .nil) (row 381 34 [1, 2, 7, 9, 11, 17, 21, 27] .nil .nil)) (row 1143 29 [4, 12, 19] (row 991 41 [3, 11] .nil .nil) .nil)))
private def block65 : Cache := (row 8763 29 [2, 4, 10, 11, 14, 22] (row 6143 33 [2, 8, 12, 14] (row 2973 35 [6, 8, 23] (row 2921 39 [10] .nil .nil) (row 5037 28 [2, 9, 26] .nil .nil)) (row 8191 44 [1, 5, 7, 37, 41] (row 7927 32 [21, 25] .nil .nil) .nil)) (row 9271 29 [1, 3, 15] (row 8919 30 [1, 7, 28] (row 8831 24 [2, 6, 18] .nil .nil) .nil) (row 15111 22 [2, 5, 9, 10] (row 9343 28 [15] .nil .nil) .nil)))
private def block32 : Cache := (row 1679 35 [4, 8, 20, 28, 32] block64 block65)
private def block66 : Cache := (row 22793 28 [4, 8, 16] (row 18541 43 [7, 9, 13, 15, 17, 23, 27, 29, 37] (row 18287 31 [8, 12, 18] (row 17837 32 [2, 8] .nil .nil) (row 18429 14 [1, 7] .nil .nil)) (row 21023 28 [6, 18] (row 20147 26 [4] .nil .nil) .nil)) (row 26863 21 [11] (row 24573 30 [3, 16, 24] (row 23781 25 [6] .nil .nil) (row 26289 21 [11, 12] .nil .nil)) (row 28029 26 [5, 7, 25] (row 27813 24 [15] .nil .nil) .nil)))
private def block67 : Cache := (row 53511 26 [1, 2, 6, 7, 9, 14, 21] (row 36857 24 [4, 10, 12, 18] (row 35323 30 [7] (row 35051 26 [22] .nil .nil) (row 35327 26 [2] .nil .nil)) (row 49143 27 [3, 23, 24] (row 48767 26 [6, 26] .nil .nil) .nil)) (row 55623 34 [7, 26, 31, 32] (row 55287 23 [1, 4] (row 54861 25 [1, 3, 6, 10] .nil .nil) .nil) (row 68379 24 [5, 7, 13, 16, 19, 21] (row 63069 18 [16] .nil .nil) .nil)))
private def block33 : Cache := (row 28031 32 [6, 10, 14, 30] block66 block67)
private def block16 : Cache := (row 16381 34 [11] block32 block33)
private def block68 : Cache := (row 83439 17 [4] (row 73727 30 [8, 24] (row 72343 34 [11, 15] (row 71347 23 [9] .nil .nil) (row 73719 27 [3, 13] .nil .nil)) (row 80589 13 [4, 5, 7, 8] (row 74167 27 [13, 21] .nil .nil) .nil)) (row 107021 21 [2, 14] (row 94207 34 [] (row 84093 20 [3, 6, 7, 10] .nil .nil) (row 105983 30 [2, 6, 10] .nil .nil)) (row 110573 21 [2, 4, 14] (row 109721 30 [6, 10] .nil .nil) .nil)))
private def block69 : Cache := (row 147429 27 [9] (row 141307 21 [9, 17] (row 140207 25 [2, 8] (row 131071 35 [5, 9, 19, 23] .nil .nil) (row 141289 19 [1, 13] .nil .nil)) (row 146301 16 [1, 5, 11] (row 141311 34 [10, 18] .nil .nil) .nil)) (row 182321 18 [] (row 166869 27 [1, 4, 16] (row 149503 29 [23] .nil .nil) .nil) (row 190271 28 [6, 26] (row 188393 21 [] .nil .nil) .nil)))
private def block34 : Cache := (row 125857 26 [17] block68 block69)
private def block70 : Cache := (row 221181 27 [19, 27] (row 214041 19 [10, 13] (row 205137 18 [10] (row 196583 25 [4, 12, 24] .nil .nil) (row 213233 23 [16, 20] .nil .nil)) (row 217029 22 [4] (row 214043 16 [] .nil .nil) .nil)) (row 252279 22 [7, 9] (row 241767 14 [5] (row 222501 20 [1, 2, 3, 5, 9, 13] .nil .nil) .nil) (row 282577 20 [] (row 262111 27 [1, 21] .nil .nil) .nil)))
private def block71 : Cache := (row 322351 19 [1] (row 317943 15 [4, 6, 8, 10] (row 294911 33 [] (row 292601 13 [] .nil .nil) (row 315459 23 [3, 5, 15] .nil .nil)) (row 321063 17 [] (row 317949 22 [4, 12] .nil .nil) .nil)) (row 364687 26 [1] (row 333737 20 [2, 4] (row 329163 16 [3] .nil .nil) .nil) (row 377571 19 [7, 9, 11, 15] (row 376763 29 [12, 24] .nil .nil) .nil)))
private def block35 : Cache := (row 282621 32 [1, 3, 5, 6, 13, 15, 22, 31] block70 block71)
private def block17 : Cache := (row 195071 34 [6, 22] block34 block35)
private def block8 : Cache := (row 71343 21 [3, 19] block16 block17)
private def block72 : Cache := (row 426443 20 [20] (row 420621 21 [1, 5, 11, 14, 15, 21] (row 410251 27 [] (row 393213 30 [10, 18, 19, 30] .nil .nil) (row 420601 23 [7, 19] .nil .nil)) (row 423933 22 [] (row 423931 27 [17, 21] .nil .nil) .nil)) (row 438903 21 [3, 10, 15, 19] (row 429823 24 [3] (row 428083 18 [] .nil .nil) (row 438887 20 [] .nil .nil)) (row 445001 21 [2, 6] (row 442291 15 [5, 9] .nil .nil) .nil)))
private def block73 : Cache := (row 565179 18 [7, 8] (row 524221 32 [19, 27] (row 483529 13 [] (row 448509 26 [8, 9, 23] .nil .nil) (row 483551 19 [14] .nil .nil)) (row 560827 17 [17] (row 524287 35 [1, 5, 29] .nil .nil) .nil)) (row 570813 23 [8, 23] (row 565247 26 [12, 18] (row 565241 27 [14] .nil .nil) .nil) (row 585213 24 [6, 23] (row 578671 19 [1, 7] .nil .nil) .nil)))
private def block36 : Cache := (row 448439 20 [12, 16] block72 block73)
private def block74 : Cache := (row 672767 17 [2] (row 644701 19 [1, 7, 11, 17] (row 597943 22 [] (row 589751 25 [10] .nil .nil) (row 639699 19 [15] .nil .nil)) (row 667503 24 [2, 18, 23] (row 651087 19 [1, 2, 4, 8, 10, 16, 18] .nil .nil) .nil)) (row 780161 15 [2, 6] (row 761087 29 [2, 6, 10, 20, 22] (row 729373 30 [] .nil .nil) .nil) (row 786333 22 [7, 15, 22] (row 780287 29 [8, 18] .nil .nil) .nil)))
private def block75 : Cache := (row 1040257 21 [17] (row 890003 17 [4, 6, 10] (row 847871 23 [22] (row 847863 26 [3, 4, 7, 10, 15] .nil .nil) (row 884733 32 [4, 19, 20] .nil .nil)) (row 1006729 21 [1, 7, 9, 17, 21] (row 1001211 13 [] .nil .nil) .nil)) (row 1094061 23 [2, 7] (row 1048573 36 [11, 23] (row 1048447 33 [1, 13, 17] .nil .nil) .nil) (row 1130289 22 [5] (row 1121641 15 [1, 7, 9, 15] .nil .nil) .nil)))
private def block37 : Cache := (row 786431 38 [] block74 block75)
private def block18 : Cache := (row 589749 22 [5, 8] block36 block37)
private def block76 : Cache := (row 1261803 14 [6, 11, 12] (row 1186561 17 [13, 17] (row 1179429 20 [13] (row 1141631 29 [] .nil .nil) (row 1179639 24 [24] .nil .nil)) (row 1230753 22 [4, 7, 8, 15] (row 1195813 28 [7, 23] .nil .nil) .nil)) (row 1279329 19 [12] (row 1271793 20 [3, 6] (row 1271763 14 [2, 3, 7] .nil .nil) (row 1271799 22 [5, 9, 12] .nil .nil)) (row 1289469 20 [3, 4, 9, 11, 12, 13, 20] (row 1289401 19 [1] .nil .nil) .nil)))
private def block77 : Cache := (row 1345527 17 [1, 2, 8, 10, 14, 17] (row 1334951 23 [] (row 1316661 12 [1] (row 1302173 18 [14] .nil .nil) (row 1334947 18 [5] .nil .nil)) (row 1345471 21 [17, 19] (row 1335023 20 [20] .nil .nil) .nil)) (row 1572663 24 [20, 22] (row 1572607 24 [13] (row 1521983 19 [2, 4, 14, 16] .nil .nil) .nil) (row 1663889 19 [4] (row 1572861 31 [1, 9, 11, 19, 25, 31] .nil .nil) .nil)))
private def block38 : Cache := (row 1302101 21 [6] block76 block77)
private def block78 : Cache := (row 1769247 22 [12] (row 1712439 18 [4, 5] (row 1695741 17 [] (row 1695723 19 [19] .nil .nil) (row 1705841 19 [14] .nil .nil)) (row 1769167 17 [5, 13] (row 1755639 21 [9] .nil .nil) .nil)) (row 1780007 18 [12] (row 1780003 19 [7] (row 1769253 22 [20] .nil .nil) .nil) (row 1793983 24 [3] (row 1793829 17 [1, 3, 16] .nil .nil) .nil)))
private def block79 : Cache := (row 2265299 20 [8] (row 2188119 21 [1, 7, 9, 12] (row 2080387 25 [5, 13] (row 2029567 35 [5] .nil .nil) (row 2096893 30 [] .nil .nil)) (row 2260967 24 [10, 12] (row 2188127 18 [2, 8, 18] .nil .nil) .nil)) (row 2358999 20 [1, 4, 5, 12, 13, 17] (row 2340861 15 [2, 9] (row 2283261 24 [10] .nil .nil) .nil) (row 2373247 29 [1] (row 2359293 23 [2, 3, 7, 10, 14] .nil .nil) .nil)))
private def block39 : Cache := (row 2018301 13 [1, 2] block78 block79)
private def block19 : Cache := (row 1695721 24 [1, 3, 5, 13] block38 block39)
private def block9 : Cache := (row 1132713 18 [11, 16] block18 block19)
private def block4 : Cache := (row 393143 29 [28] block8 block9)
private def block80 : Cache := (row 2691053 18 [2] (row 2578943 19 [4] (row 2558669 20 [] (row 2523583 15 [15] .nil .nil) (row 2578801 17 [11] .nil .nil)) (row 2669921 18 [] (row 2669903 24 [] .nil .nil) .nil)) (row 3014633 29 [2, 10] (row 2894711 18 [] (row 2691067 25 [5, 13] .nil .nil) (row 2991103 25 [3, 11] .nil .nil)) (row 3120643 17 [] (row 3044347 29 [5, 9, 29] .nil .nil) .nil)))
private def block81 : Cache := (row 3390867 14 [12, 14] (row 3145719 23 [1, 11, 13] (row 3145327 26 [9] (row 3121087 18 [] .nil .nil) (row 3145341 29 [1, 7, 18, 21] .nil .nil)) (row 3282183 20 [] (row 3145721 24 [6] .nil .nil) .nil)) (row 3424893 27 [3, 7, 12, 16, 23] (row 3424703 18 [12, 18] (row 3391441 20 [5, 11] .nil .nil) .nil) (row 3438583 21 [] (row 3438569 23 [8] .nil .nil) .nil)))
private def block40 : Cache := (row 3120771 17 [3, 11, 13, 14] block80 block81)
private def block82 : Cache := (row 3868407 14 [9] (row 3559991 13 [10] (row 3538287 20 [5, 12] (row 3511103 17 [2, 16] .nil .nil) (row 3559937 15 [2, 4] .nil .nil)) (row 3587657 17 [6, 12] (row 3587439 19 [15] .nil .nil) .nil)) (row 4036413 11 [] (row 4004841 9 [2, 5] (row 3906303 18 [3, 10, 12] .nil .nil) (row 4004853 19 [2, 7, 8, 19] .nil .nil)) (row 4376233 18 [] (row 4194271 28 [3, 15] .nil .nil) .nil)))
private def block83 : Cache := (row 4681471 26 [9, 15, 17] (row 4521343 17 [11] (row 4486529 16 [8] (row 4376243 16 [] .nil .nil) (row 4486633 21 [] .nil .nil)) (row 4566271 23 [3, 5, 7] (row 4521409 15 [3] .nil .nil) .nil)) (row 4717989 18 [1, 4, 5, 11, 17] (row 4717821 20 [1, 9, 13] (row 4681727 22 [4, 14, 16] .nil .nil) .nil) (row 4718583 21 [3, 4, 19] (row 4717997 16 [12] .nil .nil) .nil)))
private def block41 : Cache := (row 4376237 24 [4, 8] block82 block83)
private def block20 : Cache := (row 3472463 14 [] block40 block41)
private def block84 : Cache := (row 5382071 19 [18] (row 5087183 10 [] (row 5087163 19 [] (row 4991667 15 [12] .nil .nil) (row 5087169 16 [8, 12] .nil .nil)) (row 5339791 13 [] (row 5117523 13 [3, 12] .nil .nil) .nil)) (row 6087713 23 [12] (row 5835007 29 [] (row 5382107 20 [] .nil .nil) (row 6028553 16 [] .nil .nil)) (row 6241161 20 [1, 3, 9, 18] (row 6088701 22 [1, 7, 10, 13, 17] .nil .nil) .nil)))
private def block85 : Cache := (row 6795897 12 [9] (row 6782903 28 [10, 28] (row 6291437 24 [6, 10, 18] (row 6290681 24 [] .nil .nil) (row 6782901 21 [3, 13] .nil .nil)) (row 6782953 27 [] (row 6782911 22 [13] .nil .nil) .nil)) (row 6877111 22 [3, 9, 19] (row 6849783 17 [2, 16] (row 6849407 20 [2, 16] .nil .nil) .nil) (row 7022583 13 [] (row 7022143 13 [] .nil .nil) .nil)))
private def block42 : Cache := (row 6290679 27 [1, 9, 11, 24] block84 block85)
private def block86 : Cache := (row 8073201 19 [1, 2, 5, 11, 14, 17] (row 7812533 12 [] (row 7119743 23 [2, 16] (row 7119741 22 [6, 13] .nil .nil) (row 7120031 14 [] .nil .nil)) (row 8009709 18 [1, 5] (row 8009633 15 [10] .nil .nil) .nil)) (row 8752511 22 [6] (row 8752507 18 [1] (row 8117281 23 [17] .nil .nil) .nil) (row 8973311 15 [14] (row 8973309 23 [4, 16] .nil .nil) .nil)))
private def block87 : Cache := (row 9363329 15 [] (row 9061069 16 [3, 5, 7] (row 9043899 17 [5, 9, 12] (row 9043871 28 [6] .nil .nil) (row 9043967 26 [10] .nil .nil)) (row 9187561 17 [3] (row 9133041 20 [1, 2] .nil .nil) .nil)) (row 9436023 21 [4, 16, 19] (row 9435981 19 [10] (row 9435977 27 [2, 8] .nil .nil) .nil) (row 9437163 20 [2, 8, 20] (row 9437157 21 [1, 16] .nil .nil) .nil)))
private def block43 : Cache := (row 9042289 19 [] block86 block87)
private def block21 : Cache := (row 7077879 20 [3, 5] block42 block43)
private def block10 : Cache := (row 4746493 26 [7] block20 block21)
private def block88 : Cache := (row 10315707 17 [2, 13] (row 10174343 15 [] (row 9568183 25 [] (row 9492991 29 [15, 23] .nil .nil) (row 10174323 15 [4, 10, 14] .nil .nil)) (row 10315703 18 [4, 18] (row 10235111 15 [2, 6] .nil .nil) .nil)) (row 12057083 22 [2, 10] (row 10762317 17 [2, 4, 12, 17] (row 10315749 17 [12, 17] .nil .nil) (row 11964289 18 [1, 7, 17] .nil .nil)) (row 12058601 19 [] (row 12058531 22 [15] .nil .nil) .nil)))
private def block89 : Cache := (row 13459899 18 [1, 7, 8, 12, 13, 16] (row 12581357 26 [20] (row 12482321 12 [] (row 12177401 25 [] .nil .nil) (row 12484543 23 [] .nil .nil)) (row 13128699 12 [1, 7, 12] (row 12582813 26 [7, 8, 18] .nil .nil) .nil)) (row 13591667 14 [2, 4] (row 13565807 28 [2, 4, 16, 28] (row 13565767 16 [] .nil .nil) .nil) (row 13889783 20 [4, 12] (row 13698813 21 [] .nil .nil) .nil)))
private def block44 : Cache := (row 12177343 28 [] block88 block89)
private def block90 : Cache := (row 14351863 23 [] (row 14239479 20 [] (row 14153463 19 [12, 19] (row 14044413 18 [6, 8] .nil .nil) (row 14155727 19 [10] .nil .nil)) (row 14350631 13 [] (row 14240183 17 [] .nil .nil) .nil)) (row 16777183 26 [] (row 16646017 24 [1, 9] (row 16233571 18 [] .nil .nil) .nil) (row 17505013 18 [] (row 17505001 17 [5, 15] .nil .nil) .nil)))
private def block91 : Cache := (row 18266081 14 [2, 10] (row 18087743 24 [] (row 17946601 14 [] (row 17946497 15 [6] .nil .nil) (row 18085659 14 [9] .nil .nil)) (row 18122417 19 [4, 10] (row 18087913 26 [] .nil .nil) .nil)) (row 18723483 14 [7] (row 18374131 19 [3, 15] (row 18266103 19 [16, 19] .nil .nil) .nil) (row 18872043 14 [14] (row 18872037 19 [1, 12] .nil .nil) .nil)))
private def block45 : Cache := (row 17505021 19 [19] block90 block91)
private def block22 : Cache := (row 14044411 19 [17] block44 block45)
private def block92 : Cache := (row 20348703 17 [11] (row 18874367 33 [2, 10] (row 18874313 25 [2, 6, 10, 16, 24] (row 18874311 16 [11, 14] .nil .nil) (row 18874343 31 [24] .nil .nil)) (row 19134103 19 [7] (row 18986881 18 [3] .nil .nil) .nil)) (row 20631333 16 [4] (row 20348733 13 [8] (row 20348709 20 [] .nil .nil) (row 20348859 15 [13] .nil .nil)) (row 21359223 18 [2, 8, 14] (row 20631503 28 [8] .nil .nil) .nil)))
private def block93 : Cache := (row 24351727 21 [5] (row 24114281 20 [] (row 23928577 18 [1, 13] (row 21528503 17 [] .nil .nil) (row 23928823 17 [] .nil .nil)) (row 24164417 21 [18] (row 24117179 21 [] .nil .nil) .nil)) (row 25161727 18 [] (row 24966167 19 [4, 10] (row 24351843 17 [3] .nil .nil) .nil) (row 27131613 19 [4, 10, 15, 16] (row 26622151 17 [7] .nil .nil) .nil)))
private def block46 : Cache := (row 21359229 12 [4, 5] block92 block93)
private def block94 : Cache := (row 27503699 18 [8] (row 27399123 13 [12] (row 27397631 16 [] (row 27131903 15 [] .nil .nil) (row 27399023 19 [] .nil .nil)) (row 27399143 14 [12] (row 27399131 14 [] .nil .nil) .nil)) (row 28089987 9 [] (row 28089783 8 [2] (row 27778721 12 [] .nil .nil) .nil) (row 28478971 17 [1] (row 28311489 15 [9] .nil .nil) .nil)))
private def block95 : Cache := (row 33554167 28 [5] (row 33288097 15 [] (row 28703743 17 [11] (row 28699439 18 [] .nil .nil) (row 28704549 15 [5, 15] .nil .nil)) (row 33548287 22 [] (row 33292033 19 [] .nil .nil) .nil)) (row 36171249 17 [12, 15] (row 35892991 14 [11] (row 35892867 16 [1, 4, 8, 9, 10] .nil .nil) .nil) (row 36175803 17 [10, 16] (row 36175593 19 [3, 10] .nil .nil) .nil)))
private def block47 : Cache := (row 28478973 24 [12, 14] block94 block95)
private def block23 : Cache := (row 27131697 11 [1, 4] block46 block47)
private def block11 : Cache := (row 18874111 23 [5] block22 block23)
private def block5 : Cache := (row 9437171 23 [10] block10 block11)
private def block2 : Cache := (row 2461483 17 [3] block4 block5)
private def block96 : Cache := (row 37743983 18 [8, 14] (row 36532203 19 [4] (row 36530167 17 [] (row 36529663 18 [] .nil .nil) (row 36532163 17 [12, 16] .nil .nil)) (row 37453697 25 [2] (row 37453629 19 [] .nil .nil) .nil)) (row 37748651 21 [2, 14] (row 37744073 17 [14] (row 37744071 15 [11, 14] .nil .nil) (row 37748439 18 [16] .nil .nil)) (row 38268133 15 [] (row 37748663 26 [16, 26] .nil .nil) .nil)))
private def block97 : Cache := (row 42718437 16 [10] (row 40697567 20 [] (row 40697301 13 [1, 2, 7] (row 38273023 30 [19, 23] .nil .nil) (row 40697421 21 [13] .nil .nil)) (row 41263031 15 [14] (row 41262593 15 [2, 10] .nil .nil) .nil)) (row 46315249 16 [] (row 43057151 17 [] (row 42720549 10 [8] .nil .nil) .nil) (row 47848901 21 [18] (row 46680041 25 [6, 22] .nil .nil) .nil)))
private def block48 : Cache := (row 38272951 18 [5, 7, 15] block96 block97)
private def block98 : Cache := (row 49929287 15 [6] (row 48700713 13 [2] (row 48228539 18 [] (row 48228331 16 [11] .nil .nil) (row 48328097 10 [2] .nil .nil)) (row 49929161 16 [] (row 48709567 26 [9, 21] .nil .nil) .nil)) (row 52515063 16 [2, 10, 11] (row 49938431 17 [] (row 49938051 16 [6] .nil .nil) (row 50331549 24 [1, 16, 24] .nil .nil)) (row 54263071 15 [7] (row 53836927 16 [] .nil .nil) .nil)))
private def block99 : Cache := (row 55122393 16 [2, 11] (row 54587521 16 [7] (row 54263229 15 [7] (row 54263227 20 [] .nil .nil) (row 54367251 14 [5, 11] .nil .nil)) (row 55016887 17 [] (row 54798047 20 [4, 8] .nil .nil) .nil)) (row 56616129 14 [] (row 56177663 13 [] (row 55559351 16 [2, 14] .nil .nil) .nil) (row 56622933 15 [6] (row 56622333 16 [3, 6, 10] .nil .nil) .nil)))
private def block49 : Cache := (row 54263207 16 [12] block98 block99)
private def block24 : Cache := (row 47857153 20 [] block48 block49)
private def block100 : Cache := (row 57409463 22 [2, 8, 12] (row 56960643 14 [] (row 56623101 17 [6] (row 56623031 20 [] .nil .nil) (row 56957941 14 [1] .nil .nil)) (row 57402309 15 [3, 11] (row 56960951 13 [6] .nil .nil) .nil)) (row 66576067 13 [5] (row 64946143 30 [15] (row 64585509 13 [] .nil .nil) (row 66572383 15 [] .nil .nil)) (row 67108351 24 [3, 15] (row 66584449 16 [] .nil .nil) .nil)))
private def block101 : Cache := (row 72349183 14 [] (row 71786469 13 [1, 7, 8] (row 71785731 12 [5, 9] (row 71785607 15 [4] .nil .nil) (row 71786369 19 [8] .nil .nil)) (row 72342843 13 [2] (row 72342521 14 [2] .nil .nil) .nil)) (row 72493251 16 [7, 15] (row 72351583 13 [] (row 72351537 16 [1] .nil .nil) .nil) (row 73499497 12 [5] (row 73063457 17 [2, 8, 14] .nil .nil) .nil)))
private def block50 : Cache := (row 70019981 16 [] block100 block101)
private def block102 : Cache := (row 76536631 16 [9] (row 75497327 17 [2] (row 75487967 14 [] (row 75483647 17 [10] .nil .nil) (row 75497251 14 [] .nil .nil)) (row 75938761 15 [9] (row 75497467 24 [] .nil .nil) .nil)) (row 85436891 19 [2, 14] (row 81394839 18 [] (row 76545829 19 [3, 15, 19] .nil .nil) .nil) (row 86113647 14 [5] (row 85436919 16 [1, 8] .nil .nil) .nil)))
private def block103 : Cache := (row 99876737 24 [] (row 96658049 14 [4] (row 93359137 19 [] (row 92630371 14 [1, 5] .nil .nil) (row 96468233 17 [14, 16] .nil .nil)) (row 99876099 12 [11] (row 97419103 23 [7] .nil .nil) .nil)) (row 100650623 19 [4, 6, 18] (row 100646911 16 [7] (row 100644861 18 [6] .nil .nil) .nil) (row 100663097 17 [8, 12] (row 100662501 24 [1, 3, 15, 18, 21] .nil .nil) .nil)))
private def block51 : Cache := (row 86114143 19 [7, 11] block102 block103)
private def block25 : Cache := (row 74903551 25 [] block50 block51)
private def block12 : Cache := (row 56622939 17 [9] block24 block25)
private def block104 : Cache := (row 112361091 12 [11] (row 109596087 12 [5, 10] (row 108526591 17 [5, 11] (row 108526463 20 [4, 6] .nil .nil) (row 109590501 11 [2, 7] .nil .nil)) (row 112360887 13 [1] (row 109596609 15 [8] .nil .nil) .nil)) (row 114818303 15 [4, 8] (row 113915881 14 [7] (row 113232219 12 [1] .nil .nil) (row 114800311 15 [1] .nil .nil)) (row 114819069 17 [13, 17] (row 114818853 14 [3, 6] .nil .nil) .nil)))
private def block105 : Cache := (row 143572937 14 [] (row 140039807 14 [6, 14] (row 133168771 18 [11] (row 133152769 14 [5, 11] .nil .nil) (row 140039201 17 [10] .nil .nil)) (row 143571459 16 [1] (row 140040123 14 [8, 14] .nil .nil) .nil)) (row 144703073 12 [6] (row 144703051 16 [9, 11] (row 144702463 17 [15] .nil .nil) .nil) (row 146128127 14 [4, 14] (row 146120671 17 [11] .nil .nil) .nil)))
private def block52 : Cache := (row 129891361 19 [13, 17] block104 block105)
private def block106 : Cache := (row 150975647 14 [2] (row 148158463 19 [] (row 148157473 17 [] (row 146993047 17 [1, 9, 13] .nil .nil) (row 148158391 21 [11] .nil .nil)) (row 149814787 21 [] (row 149788817 13 [6] .nil .nil) .nil)) (row 151868251 13 [] (row 150994647 18 [2] (row 150976367 14 [] .nil .nil) .nil) (row 151887871 18 [1] (row 151869331 30 [] .nil .nil) .nil)))
private def block107 : Cache := (row 165050661 13 [6, 9, 10, 13] (row 162789681 16 [2, 3, 6] (row 153073189 16 [5] (row 153064063 22 [3, 7, 11, 15] .nil .nil) (row 162789213 13 [3] .nil .nil)) (row 165050591 14 [2] (row 162789687 15 [] .nil .nil) .nil)) (row 194838429 24 [9, 12, 15] (row 193315361 18 [] (row 165367179 15 [9] .nil .nil) .nil) (row 199721089 12 [5] (row 199717149 11 [1] .nil .nil) .nil)))
private def block53 : Cache := (row 151895047 12 [] block106 block107)
private def block26 : Cache := (row 146128701 17 [1, 3, 7, 13, 15] block52 block53)
private def block108 : Cache := (row 220068209 15 [] (row 201326143 19 [] (row 201325001 20 [2] (row 199753471 18 [13] .nil .nil) (row 201325053 21 [2, 12] .nil .nil)) (row 218350519 10 [1] (row 217052911 22 [1, 7, 11] .nil .nil) .nil)) (row 226492401 15 [1, 6] (row 222237331 12 [] (row 222236527 15 [9] .nil .nil) (row 224710653 14 [7, 12] .nil .nil)) (row 229636607 14 [6, 8, 14] (row 229609893 11 [] .nil .nil) .nil)))
private def block109 : Cache := (row 280078889 16 [8] (row 259752001 15 [15] (row 229637851 16 [1] (row 229637633 13 [2] .nil .nil) (row 257755009 22 [] .nil .nil)) (row 280077411 15 [5, 13] (row 266305411 10 [1] .nil .nil) .nil)) (row 289958671 21 [] (row 289404699 10 [1] (row 287144489 18 [] .nil .nil) .nil) (row 292256801 14 [2] (row 292253827 19 [1] .nil .nil) .nil)))
private def block54 : Cache := (row 229637487 12 [] block108 block109)
private def block110 : Cache := (row 303792127 13 [] (row 301989307 21 [] (row 301934583 10 [] (row 293986093 15 [7] .nil .nil) (row 301987503 15 [4, 14] .nil .nil)) (row 303775741 21 [3, 7, 11, 17] (row 301989503 14 [8] .nil .nil) .nil)) (row 325579773 12 [7, 10] (row 325579389 16 [1, 7, 13] (row 306181783 21 [] .nil .nil) .nil) (row 341747383 16 [] (row 333337783 12 [] .nil .nil) .nil)))
private def block111 : Cache := (row 399434297 13 [2] (row 385875209 17 [] (row 344457207 11 [2, 5] (row 341765509 14 [] .nil .nil) (row 382858391 20 [6, 14] .nil .nil)) (row 389674083 15 [8] (row 389604713 14 [] .nil .nil) .nil)) (row 402603647 17 [12] (row 399506567 13 [10] (row 399506313 14 [3, 4, 10] .nil .nil) .nil) (row 402651967 24 [9, 21] (row 402650111 15 [10] .nil .nil) .nil)))
private def block55 : Cache := (row 341747563 23 [15] block110 block111)
private def block27 : Cache := (row 292257309 22 [17] block54 block55)
private def block13 : Cache := (row 199753347 12 [2] block26 block27)
private def block6 : Cache := (row 107673833 15 [4, 10] block12 block13)
private def block112 : Cache := (row 452984801 15 [14] (row 434107389 13 [7] (row 434105807 15 [4] (row 434104553 16 [] .nil .nil) (row 434105821 21 [13] .nil .nil)) (row 444472419 12 [3, 4, 8] (row 436700041 14 [] .nil .nil) .nil)) (row 459275701 17 [3, 5] (row 455663613 14 [8, 10] (row 455663423 18 [6, 16] .nil .nil) (row 459259903 15 [] .nil .nil)) (row 519503011 14 [7] (row 495155569 12 [9, 11] .nil .nil) .nil)))
private def block113 : Cache := (row 584482687 11 [5] (row 578807743 17 [] (row 536866807 27 [17] (row 532672417 13 [] .nil .nil) (row 560153831 15 [2] .nil .nil)) (row 584443241 14 [] (row 578813951 15 [] .nil .nil) .nil)) (row 603905023 15 [] (row 584515287 14 [2, 4, 6, 12] (row 584507653 17 [] .nil .nil) .nil) (row 603975003 13 [10] (row 603971551 26 [25] .nil .nil) .nil)))
private def block56 : Cache := (row 519568417 17 [] block112 block113)
private def block114 : Cache := (row 651158733 13 [] (row 607551487 21 [] (row 603978587 22 [] (row 603978429 15 [] .nil .nil) (row 607551103 20 [7] .nil .nil)) (row 612366631 22 [] (row 607576063 13 [3] .nil .nil) .nil)) (row 771610601 17 [] (row 660202583 13 [4] (row 651161087 22 [10, 14] .nil .nil) .nil) (row 771745841 13 [2] (row 771649537 21 [17] .nil .nil) .nil)))
private def block115 : Cache := (row 805300007 16 [10] (row 799014911 13 [10] (row 779353727 13 [12] (row 779353121 15 [] .nil .nil) (row 799012499 15 [] .nil .nil)) (row 805300003 17 [15] (row 805203967 13 [] .nil .nil) .nil)) (row 861435031 20 [13] (row 805304831 20 [6, 18] (row 805300211 21 [] .nil .nil) .nil) (row 876768751 16 [] (row 868211711 13 [] .nil .nil) .nil)))
private def block57 : Cache := (row 779353087 15 [] block114 block115)
private def block28 : Cache := (row 603975159 14 [] block56 block57)
private def block116 : Cache := (row 1073602561 21 [1, 21] (row 918550531 13 [1] (row 911327223 12 [4, 6] (row 880279529 14 [] .nil .nil) (row 911371639 13 [1] .nil .nil)) (row 1039135843 16 [] (row 1039010977 13 [] .nil .nil) .nil)) (row 1207956031 21 [] (row 1157478401 12 [6] (row 1073733343 21 [15] .nil .nil) (row 1169027203 21 [] .nil .nil)) (row 1224734359 20 [] (row 1224512503 12 [] .nil .nil) .nil)))
private def block117 : Cache := (row 1493762047 13 [1] (row 1366990839 13 [9] (row 1302317463 13 [] (row 1260355081 13 [] .nil .nil) (row 1302322167 11 [4, 6] .nil .nil)) (row 1493761289 13 [] (row 1377828827 10 [2, 6] .nil .nil) .nil)) (row 1543492073 16 [6] (row 1543221247 15 [1] (row 1531428991 10 [1] .nil .nil) .nil) (row 1558705663 21 [] (row 1558705251 16 [3, 11] .nil .nil) .nil)))
private def block58 : Cache := (row 1224734431 29 [] block116 block117)
private def block118 : Cache := (row 1746691987 20 [] (row 1610600421 16 [7] (row 1610416127 18 [2, 16] (row 1610409967 13 [] .nil .nil) (row 1610600063 14 [] .nil .nil)) (row 1736423407 17 [] (row 1722763409 10 [] .nil .nil) .nil)) (row 1822653309 12 [] (row 1760559103 18 [] (row 1760554067 15 [10] .nil .nil) .nil) (row 1822743277 13 [9] (row 1822654461 12 [1, 9] .nil .nil) .nil)))
private def block119 : Cache := (row 2240639369 11 [] (row 2147477503 26 [15] (row 2147074051 17 [1] (row 2130702241 11 [] .nil .nil) (row 2147205121 20 [7] .nil .nil)) (row 2240618297 11 [4] (row 2147483647 25 [] .nil .nil) .nil)) (row 2315230207 14 [5] (row 2314948611 13 [2, 11, 13] (row 2314831803 9 [6] .nil .nil) .nil) (row 2351887777 15 [13] (row 2315231231 20 [2] .nil .nil) .nil)))
private def block59 : Cache := (row 2078020963 15 [] block118 block119)
private def block29 : Cache := (row 1610407423 14 [7] block58 block59)
private def block14 : Cache := (row 880273663 16 [3] block28 block29)
private def block120 : Cache := (row 2449454191 12 [1] (row 2430205927 20 [] (row 2415916031 11 [6] (row 2397012097 11 [] .nil .nil) (row 2430187411 18 [] .nil .nil)) (row 2449024951 14 [1] (row 2430205951 20 [1] .nil .nil) .nil)) (row 3116829251 14 [] (row 2733981669 12 [1, 3, 12] (row 2620047251 11 [] .nil .nil) (row 3062881733 13 [] .nil .nil)) (row 3117407529 13 [7, 12] (row 3117032931 10 [2] .nil .nil) .nil)))
private def block121 : Cache := (row 4156522561 14 [3] (row 3221200127 15 [12] (row 3220827647 12 [4] (row 3195458051 16 [] .nil .nil) (row 3221200029 15 [4, 11] .nil .nil)) (row 3472850911 16 [11] (row 3221219327 19 [2, 6] .nil .nil) .nil)) (row 4261412863 21 [] (row 4261379209 10 [1] (row 4260632449 14 [] .nil .nil) .nil) (row 4639337761 11 [] (row 4294434817 18 [] .nil .nil) .nil)))
private def block60 : Cache := (row 3117409511 11 [] block120 block121)
private def block122 : Cache := (row 4898049901 16 [1] (row 4831801263 10 [6] (row 4793827327 19 [1] (row 4741068439 12 [3] .nil .nil) (row 4830937091 16 [2] .nil .nil)) (row 4860673921 19 [9, 11] (row 4860411901 18 [] .nil .nil) .nil)) (row 6234062889 12 [1, 3] (row 5467959223 13 [] (row 4898909623 11 [] .nil .nil) .nil) (row 6234814067 9 [2] (row 6234063617 12 [12] .nil .nil) .nil)))
private def block123 : Cache := (row 6721856873 14 [8] (row 6442432509 12 [9] (row 6441656321 25 [] (row 6441271103 9 [] .nil .nil) (row 6442431487 18 [1] .nil .nil)) (row 6442450941 19 [5, 9, 17] (row 6442432511 10 [2] .nil .nil) .nil)) (row 7290617781 13 [7] (row 6945692671 24 [] (row 6945599489 10 [] .nil .nil) .nil) (row 8248160161 18 [11] (row 7290617853 11 [7] .nil .nil) .nil)))
private def block61 : Cache := (row 6234829823 13 [2] block122 block123)
private def block30 : Cache := (row 4703774563 14 [7] block60 block61)
private def block124 : Cache := (row 9720805267 21 [5, 21] (row 8962476161 11 [] (row 8588861443 23 [] (row 8588345347 10 [] .nil .nil) (row 8588877823 23 [] .nil .nil)) (row 9260924927 18 [4] (row 9260920831 11 [] .nil .nil) .nil)) (row 12469645183 20 [15] (row 12347936561 11 [] (row 12347805697 17 [] .nil .nil) (row 12469567683 11 [] .nil .nil)) (row 12883310591 15 [] (row 12882526211 14 [] .nil .nil) .nil)))
private def block125 : Cache := (row 19327351807 17 [] (row 17176674313 11 [11] (row 16624183297 18 [17] (row 14581217171 24 [6] .nil .nil) (row 16626188353 16 [3, 7] .nil .nil)) (row 19327297527 9 [2, 6, 8] (row 18704497697 9 [] .nil .nil) .nil)) (row 19441591993 22 [19] (row 19439255827 14 [] (row 19327352823 10 [] .nil .nil) .nil) (row 25769730047 16 [2] (row 25766633469 12 [4] .nil .nil) .nil)))
private def block62 : Cache := (row 12884862973 18 [15] block124 block125)
private def block126 : Cache := (row 49878638591 13 [6] (row 38883294847 12 [5] (row 37630201747 14 [] (row 34355273761 11 [] .nil .nil) (row 38654279681 15 [2] .nil .nil)) (row 49392123881 15 [] (row 49391505409 15 [11] .nil .nil) .nil)) (row 74087305217 15 [4, 12] (row 68718952447 21 [] (row 51539607551 22 [] .nil .nil) .nil) (row 98771046529 10 [] (row 77766541183 15 [] .nil .nil) .nil)))
private def block127 : Cache := (row 191199418369 14 [1] (row 137437511683 11 [3] (row 137420996737 7 [] (row 103078297601 14 [6] .nil .nil) (row 137422045183 13 [3] .nil .nil)) (row 156766306231 11 [1] (row 137437872127 19 [13] .nil .nil) .nil)) (row 311066329087 13 [] (row 272730423169 12 [] (row 266017376257 13 [] .nil .nil) .nil) (row 1596114405377 10 [] (row 1099376361463 12 [3] .nil .nil) .nil)))
private def block63 : Cache := (row 98782916611 9 [] block126 block127)
private def block31 : Cache := (row 33252179497 11 [] block62 block63)
private def block15 : Cache := (row 8522760577 12 [] block30 block31)
private def block7 : Cache := (row 2396913151 14 [] block14 block15)
private def block3 : Cache := (row 420115621 11 [] block6 block7)
private def block1 : Cache := (row 36175871 21 [] block2 block3)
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
private theorem verified64 : validate block64 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified65 : validate block65 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified32 : validate block32 = true :=
  checked_row (by decide +kernel) verified64 verified65
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified66 : validate block66 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified67 : validate block67 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
private theorem verified68 : validate block68 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified69 : validate block69 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified34 : validate block34 = true :=
  checked_row (by decide +kernel) verified68 verified69
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified70 : validate block70 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified71 : validate block71 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
private theorem verified72 : validate block72 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified73 : validate block73 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified36 : validate block36 = true :=
  checked_row (by decide +kernel) verified72 verified73
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified74 : validate block74 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified75 : validate block75 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
private theorem verified76 : validate block76 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified77 : validate block77 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified38 : validate block38 = true :=
  checked_row (by decide +kernel) verified76 verified77
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified78 : validate block78 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified79 : validate block79 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
private theorem verified80 : validate block80 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified81 : validate block81 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified40 : validate block40 = true :=
  checked_row (by decide +kernel) verified80 verified81
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified82 : validate block82 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified83 : validate block83 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
private theorem verified84 : validate block84 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified85 : validate block85 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified42 : validate block42 = true :=
  checked_row (by decide +kernel) verified84 verified85
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified86 : validate block86 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified87 : validate block87 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
private theorem verified88 : validate block88 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified89 : validate block89 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified44 : validate block44 = true :=
  checked_row (by decide +kernel) verified88 verified89
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified90 : validate block90 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified91 : validate block91 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
private theorem verified92 : validate block92 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified93 : validate block93 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified46 : validate block46 = true :=
  checked_row (by decide +kernel) verified92 verified93
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified94 : validate block94 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified95 : validate block95 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
private theorem verified96 : validate block96 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified97 : validate block97 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified48 : validate block48 = true :=
  checked_row (by decide +kernel) verified96 verified97
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified98 : validate block98 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified99 : validate block99 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
private theorem verified100 : validate block100 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified101 : validate block101 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified50 : validate block50 = true :=
  checked_row (by decide +kernel) verified100 verified101
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified102 : validate block102 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified103 : validate block103 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
private theorem verified104 : validate block104 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified105 : validate block105 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified52 : validate block52 = true :=
  checked_row (by decide +kernel) verified104 verified105
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified106 : validate block106 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified107 : validate block107 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
private theorem verified108 : validate block108 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified109 : validate block109 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified54 : validate block54 = true :=
  checked_row (by decide +kernel) verified108 verified109
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified110 : validate block110 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified111 : validate block111 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
private theorem verified112 : validate block112 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified113 : validate block113 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified56 : validate block56 = true :=
  checked_row (by decide +kernel) verified112 verified113
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified114 : validate block114 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified115 : validate block115 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
private theorem verified116 : validate block116 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified117 : validate block117 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified58 : validate block58 = true :=
  checked_row (by decide +kernel) verified116 verified117
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified118 : validate block118 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified119 : validate block119 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
private theorem verified120 : validate block120 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified121 : validate block121 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified60 : validate block60 = true :=
  checked_row (by decide +kernel) verified120 verified121
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified122 : validate block122 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified123 : validate block123 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
private theorem verified124 : validate block124 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified125 : validate block125 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified62 : validate block62 = true :=
  checked_row (by decide +kernel) verified124 verified125
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified126 : validate block126 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified127 : validate block127 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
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

private def readScale (b : ℕ) : ℕ × ℕ :=
  if b%2=0 then (2,b/2) else if b%4=1 then (8,b/4) else (32,b/4)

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

def residual991 : Node := ⟨[23,73,127,991],[1,1,2],4398921518751,43,992⟩

theorem uniform991 (closed : Closed true (81,residual991)) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
  refine ⟨0,?_⟩
  intro a S ha pr bal no total small two
  apply False.elim
  apply close closed a S ha
  apply realize_profile residual991 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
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

private def box0 : Box := ((75,⟨[73, 127, 991, 6143, 73727, 94207, 131071, 1048573],[1],41538436821799845095505142482353871,116,1048574⟩),PP77Packing.unpack 189 0x31f47c4e9ba35aa459810d4d4a52a111f0fe3ea449cc1486b00c0349cc8282f17a300348881a91220bc3e9fad0097880011f303020654c15651902bab210ccec3e6060a4d0f90900129eacc0a90990240407c8890)
private def box1 : Box := ((78,⟨[73, 127, 991, 6143, 73727, 94207],[1],302235076240381623495237,79,94208⟩),PP77Packing.unpack 222 0x2f17a6e1f0fa3e1213c7045547d1f22248a8d4255495099855560f9ad61f28f8181e5987c0598115490a555152359e3fa49ae29425666103285524e2a48aa4938a58b8fa3445541f52b45e0689ca1449ac924581d003fd48009ba24c9d4c0938924a90a94006)
private def box2 : Box := ((78,⟨[23, 73, 127, 991, 6143, 73727, 131071],[1],9671551313509297342897203,84,131072⟩),PP77Packing.unpack 187 0x9fa92612132ab4aa4a393738fec91270c347c988865144a98184807d61f04a12a8993064a903e1f34a6a41f49c33090a5a49090952124a9283e8f921289c1b0f87cd49d28aa30f813521302a96aa09288f8028b492)
private def box3 : Box := ((75,⟨[991, 6143, 74167, 94207, 131071, 1048573],[1, 2],40564882972860973898681409176889,106,1048574⟩),PP77Packing.unpack 152 0x6e2f3105124a9082fd0fa051cccd290851994f262747c207c210a0271552b081f0464503e6125484c8542660ab0a0f92600180a1081342a28487c00f9243244482)
private def box4 : Box := ((78,⟨[991, 6143, 74167, 94207],[1, 2],295151465390496798483,69,94208⟩),PP77Packing.unpack 254 0x6e4758606093a81f482182004fc5eb1380007c03e0009c4e97807ca0f81905408490909260570f990330951142727909d48007c47c41824bc47c4e0a8c95809c1f0fa92692c41145249c93924e35a02490d0270f8bf515464a25002513e4e85a9091528948007f87c3e80178f10534325240fa0f8004)
private def box5 : Box := ((79,⟨[23, 991, 6143, 74167],[1, 2],72059228125101387,57,74168⟩),PP77Packing.unpack 294 0x4700ff47c6e4905eb411cc9c9544669404e63e4c2449109308680021f33ca428d426aa4249e0935309c938924249248702507ea3924906e5282f28599a909003e08252c8405f86e4aaa922921993009229990a24c58fa903e27082ad2024d4000987ca288482f24940800900f9a24086201b928c9392cd1801f32290228092)
private def box6 : Box := ((79,⟨[23, 73, 991, 6143, 48767],[2],1152939553495525017,61,48768⟩),PP77Packing.unpack 232 0x23a87f15229aa82d07cc3e043e015107d0292a40f990c911921254287e4708690dd6610860b0590a251497acc9451ca493749a928c85486b4010c64933187c30932d01f2421f52122254c28d6b3419090c50f99e9a31e981c1804c22207cc8b548498884)
private def box7 : Box := ((79,⟨[73, 127, 991, 6143, 94207],[1, 2],36894430617866380179,66,94208⟩),PP77Packing.unpack 184 0x2f13e6e9baad2717861b301415610d6691129241124a8a4d6822e3249318492ba69184ce87cc8528892a5566040f89c0004e000bcc81928347c003e000271399350a948c99c578e312c4e002c08441f480)
private def box8 : Box := ((79,⟨[23, 73, 127, 991, 6143, 73727],[1],73788643662666015693,67,73728⟩),PP77Packing.unpack 147 0x26e9fa8ea49524934903e4c2612723e6150c514392752417e4bc0868f92214587d6208094485492130524a0a924861240f922c00f932128c3e920807c000ff01ff484eb40)
private def box9 : Box := ((79,⟨[23, 73, 127, 991, 36857],[2],18014561157400623,55,36858⟩),PP77Packing.unpack 143 0x7e37171261448648411f49cc3e6624483e942a1448272128801f32674a34886426109a925290d62730590d1f21c04c22c649c890f995a661f29208838ac90)
private def box10 : Box := ((78,⟨[23, 7927, 18541, 131071],[1, 1, 2],9223475599769700627,64,131072⟩),PP77Packing.unpack 144 0x9c5e61924a88d124984138bc26940924c4ba4a0f89cd492b07d1f32103e20a265089a916243e6ba481228187c4eb26108a8086660112264c85402640a914a)
private def box11 : Box := ((79,⟨[23, 73, 7927, 18287],[1, 1],562960147739823,50,18288⟩),PP77Packing.unpack 258 0xbc3e6438d6441940bd272a499032513041532612103eb0024224e1f2449c87c00f921a8103ea1524390275952849c989270ca95204c0c4e835811f13e6e8fa99c152132502215212a40f87d3749cc145810d443711f003084d0bb1f0c0a0f98133012002618116181228a06488a8ab219084a)
private def box12 : Box := ((79,⟨[23, 7927, 18541],[1, 1, 2],70370071181037,47,18542⟩),PP77Packing.unpack 162 0x6eb0fa3e19142961f35810e5245889389d6104e1520453501392498fa930814760fa3e1fd889123f8fa11f5801026504161f13a0807d6a22048459aa9900e59e3e4138b09c20955902400ff3c8)
private def box13 : Box := ((79,⟨[23, 127, 7927, 28031],[1, 2],4503766788738603,53,28032⟩),PP77Packing.unpack 93 0x1faccc5848247f43e660180249c986aa064e2492890d247d6979241799aa16c4a914000f801320430)
private def box14 : Box := ((77,⟨[23, 73, 127, 991, 16381, 73727, 524287],[1, 1],309485115315822259559826891,89,524288⟩),PP77Packing.unpack 248 0x29e93af2f4a1800272041649809c908a14a6424d7f566040f99984440559903202f0f9090842024e65249cc90304447d1f03e0290d44a488e12c52a06149b8bcf4240f9a42f139088f90806108493225158111f2665094221518f99b00599094a6674d007c921212729291e44)
private def box15 : Box := ((76,⟨[73, 127, 991, 16381, 524287, 565241],[1, 2],309485480334731992732040433,89,565242⟩),PP77Packing.unpack 239 0x51d627010654e0c48f9938324e9b8bcc251903522a90f08f87c3e4212a1912903e002f32484a860b522921a392f178bc8422c935407e18248207c5e403360280bc0f80002742ac3602807ca6e6282730348a41f35982941fd944804a9119032045302572c2246820824)
private def box16 : Box := ((76,⟨[127, 991, 16381, 94207, 524287, 672767],[1, 1],158456610736203885266333735163,98,672768⟩),PP77Packing.unpack 203 0x2f1ba99b8b6112fc60413e813a213a46a411248bd1487c9926fb0491f4614b30024800dd11272890a524006e272246a2227e94931a8489395a07d6986024a003e8f89c1124c809cd1f20491610208fa2501f1f87b494a492880a8aa4)
private def box17 : Box := ((77,⟨[73, 127, 991, 16381, 94207, 294911],[1, 1],9671424023179594296415341,84,294912⟩),PP77Packing.unpack 150 0x13a5e375941990d01861174058006b141b9a24099288153320fe3e1f50a21587c32a00023e9be3e8f987c0105431f1f85110281f3005218430864c08b59c1952124a0)
private def box18 : Box := ((76,⟨[23, 127, 991, 16381, 131071, 149503, 786431],[1, 2],5070603526001917921110888820647,103,786432⟩),PP77Packing.unpack 178 0x33a4e803399124e4100124266015a840fad745532002f00007e1f0892f2293375503e0259088fac3e40d091486221461362c905d588991115669d0922ac55c8f9a3e4802ca2520f90a84c08422)
private def box19 : Box := ((74,⟨[23, 73, 127, 131071, 190271, 1048573, 33548287],[1, 2],1298074261072525779945281838050817,111,33548288⟩),PP77Packing.unpack 209 0x51d66b24fd4cb209b87c00fa4198131924804081f0145ea014644b49ccc502430351040fa8e371381081f300f980112f0f94093a3e00088a146651209662311241390c09409cf0692991213a59209c30026a44e42805148804ea49014)
private def box20 : Box := ((74,⟨[23, 127, 16381, 131071, 190271, 1048573, 38273023],[1, 2],332307012057362357247604872270182421,119,38273024⟩),PP77Packing.unpack 122 0x470f9900f861212435e522a904fa4138b0524891f511fd3594c9048521f08150c3fb08feca91554a0d49d662824e09c0148a42a6072c3e8c8)
private def box21 : Box := ((74,⟨[23, 73, 16381, 190271, 1048573, 33292033],[1, 2],1267650645287794827244678709379,101,33292034⟩),PP77Packing.unpack 70 0x27e93accd08d403e66105210f2a9120f87cc09026072d23e2ccd04294a51424)
private def box22 : Box := ((74,⟨[73, 127, 16381, 131071, 1048573, 26257397],[2],1267650635086643066659929596013,101,26257398⟩),PP77Packing.unpack 59 0x12f139823e42115692267054a17a6270cc24248ba44a640926a2)
private def box23 : Box := ((75,⟨[23, 73, 127, 16381, 131071, 190271, 1048573],[1, 2],633825341682245796969712992771,100,1048574⟩),PP77Packing.unpack 249 0x35e2f49d2f030480ac225e0187c22160009c264c09815165e4d04cd48b23e490e0c01f9320a52ee9cbcb4000ff4bd62902548b107cc854843e88195221fa90ce12731193016640a412a4503e4c149329981800ff817f87c0accdba0dc034b336e84cd618254501ffaa47d6260620f84a49128)
private def box24 : Box := ((74,⟨[23, 73, 991, 16381, 131071, 1048573, 12484543],[1, 2],324518590915195461944648310443619,109,12484544⟩),PP77Packing.unpack 185 0x1372417992a247c348a4e37210c9322092e308610924a4bcc952104e8c463f4bc47d2c14522908472103e091f0fa81f00c0d64530229ee0c81930c5484d3486604d5a94522951851856a87ca2608249d22e)
private def box25 : Box := ((74,⟨[73, 991, 16381, 195071, 1048573, 12058531],[1, 2],20282411874804679164003794136801,105,12058532⟩),PP77Packing.unpack 74 0x47d2f1782708610320403e64209d4302830f87d250c85129489417b41361f520484)
private def box26 : Box := ((75,⟨[23, 73, 991, 16381, 131071, 195071, 1048573],[1, 2],5070603389200397159672123406243,103,1048574⟩),PP77Packing.unpack 229 0xbe2721ac9c4a11fc9c3fa190807d1081f2122d223e1f302441f086350e137d1c2a4e226e43249a0520950007d2400bd4a91203310274dd6422402d492124922d4849db91fd11f352012447ccee02664049f189d1f03e69120a449c521924860a12801fe03fe23e9288f9c94)
private def box27 : Box := ((75,⟨[23, 73, 16381, 131071, 195071, 524287, 2029567],[1, 2],5192300263987421973895591943764929,113,2029568⟩),PP77Packing.unpack 158 0x3e1f49c0d20d4d61f00922aa888271ba4eb587c05213887c841662032131f30f84c56c5e14a4a2255acc45290ce252cd55489492132a1d3490243049d493b4c924807c3e101184)
private def box28 : Box := ((76,⟨[23, 73, 991, 16381, 131071, 195071, 524287],[1, 2],2535304112459226611454823426017,102,524288⟩),PP77Packing.unpack 193 0x51c03fc5e374bd2f0840fac0144027e9b807d3f0041101f0cc4229823e270cc45a421e991290926555928a60974a9e0d5610855247d0dd18488fa4e42292290c5e4c6832070b017a81fd003e0004849200ff926b32a4811056)
private def box29 : Box := ((73,⟨[23, 73, 127, 16381, 131071, 294911, 1048573, 3044347],[1],332307094649344688703504699051009513,119,3044348⟩),PP77Packing.unpack 256 0x4ff470f89c904dcd446a20f90a4b5211520137c7d2f224e27000f8060447c3e18114852d485235845ca93732649b87c2027c2a87c011f3511941127138246610914852cc88c821789c91155047cc0f622cd2229921f0145cb47c3022a9224a1ad1f03e019002258a2893856a936004c921a24a0300)
private def box30 : Box := ((73,⟨[23, 73, 127, 16381, 131071, 294911, 786431, 1048573, 2029567],[1],174224600802338648036083788011592431819883,138,2029568⟩),PP77Packing.unpack 221 0xab89c5e8fa03e088a89a87c0811275a4e2f0004620c94610d6c1f340fd1f42d4a42f2150c7c21801f12d4503e06a28662089905994495228939303341aa90a582924a904eb38d84a8b31567a4d8a5497993504923e62095303334d43e0524b21c2ca992a)
private def box31 : Box := ((75,⟨[23, 73, 127, 991, 16381, 131071, 294911, 524287, 786431],[1],42535364453041959187434824607334714521,126,786432⟩),PP77Packing.unpack 188 0x25e4700ff3b178939a0d01415a4a7a1212887d2a990292720bc5ac3e105223e27414194455207d6660a1f0a0cbc3e602f0082c4e040a914e35ac3e01815222512ab31108ab0fa5e00018166e27524920000100f869004)
private def box32 : Box := ((75,⟨[23, 73, 127, 16381, 131071, 294911, 524287, 761087],[1],41538440089819497357331052961706887,116,761088⟩),PP77Packing.unpack 140 0x12f21f110a4e6939082207f1f5868a4462dece5240fad6a4d91524224e2c5e2f04e2d24bc48505212232ab81398bd9988a294843e1f090d851c60042aaa803fd1f0024)
private def box33 : Box := ((76,⟨[23, 73, 127, 991, 16381, 131071, 294911, 524287],[1, 1],162259744795316915994288721861173,108,524288⟩),PP77Packing.unpack 198 0x1787c3e6aa1f3c713828538c87d66b30a5d8a222d51a9e2895d5328007f8bf43e1f54bc7c3e68840a294843e604210928f98144cbc5e1f332184c46668668622495320b34aa450c9095d2124a90950995581251124eb520018000ffa)
private def box34 : Box := ((76,⟨[127, 991, 16381, 131071, 294911, 429823],[1, 1],79228357801920465611218608123,97,429824⟩),PP77Packing.unpack 163 0x2713a4eb47c89288fa4e9782c51693ac00509801a807c089ba0211622a4594a2f49c4e01086286448f8094209c7e938100e4bc95120000d89d04081f5889892a1321f51221358bf48841b0)
private def box35 : Box := ((74,⟨[127, 16381, 131071, 524287, 672767, 729373],[1, 1],162259386418585416800504142575217,108,729374⟩),PP77Packing.unpack 249 0x64e1f1789c003e5608f9084522c4e4012f300034dc87c380f87cd0281f9084284e83e40840825e60604320488c0ac11f31390440d1f04187d1f0c26850b2f05e421f20610c9a2d4d4842847c84c84849099294a330252713987d4584b09c120427178900d51ab47cc921245a8b02493c2)
private def box36 : Box := ((77,⟨[23, 127, 991, 16381, 131071, 149503],[1, 1, 2],19342842001403497272275211,85,149504⟩),PP77Packing.unpack 282 0x474fd1f309084ac3e201787c860a447c092184521f3090d14282705e270fac9058249424e01f01273283400158126d9204999348a593aad1c1f46007e6b2651450b47d23e444229e25152153440f90a814007f90fa6e80c0151f333052687c8705298fa12913930521840faad10d183e7a1f50c8620fa8b5a103e974242510c92422)
private def box37 : Box := ((77,⟨[73, 127, 16381, 131071, 364687],[1, 1, 2],151116549551449254652059,78,364688⟩),PP77Packing.unpack 281 0x49c5e2717916370f82522d40123e692914a2289cd2d40aab599084333470b61f22038a0f98400f921f05e42420068f916a4862c674a26741092713807f89c3e83ea94c0c909a800417a4e85e612885608f984474010602d54c323e6131f47ca210946414d490f94648421ca45e06ba4285ea28bd852129264905530f802cd522190)
private def box38 : Box := ((77,⟨[23, 73, 127, 991, 131071, 393143],[1, 2],75558289772018794838301,77,393144⟩),PP77Packing.unpack 270 0x8e274dd270fa90921162928d0c81aa823e1f322a0139aad45a98312440f820f999864c1155488163e939944931644a04fc5ea4a17856b02114d4cc0025e66049b4a66415523e494b326a99488f89c3e8f86422cc092a25e4904007c5946a440424a524464981a0c94b049c905e49856604c48a00b6183e002)
private def box39 : Box := ((77,⟨[23, 73, 127, 16381, 131071, 190271],[1, 2],604464678837091739888127,80,190272⟩),PP77Packing.unpack 260 0x28e938bd060926e0dc088f992004040482c4e9b9908620faad424ea548b2481d521300848a411f5a8b456a07280dc03fd27138dc08909b860601f358208491019142494492133d87c0c5a4c52125633938dd1a6b41521401f47d148cac8668c7125481f30d0f87c82107c80492a44aa2252d4521468)
private def box40 : Box := ((77,⟨[23, 73, 127, 991, 16381, 131071, 294911],[1, 1],309486492694491597148677579,89,294912⟩),PP77Packing.unpack 244 0x4fc4e8f9a2b370f9448a1e207d61f1380221888fa4a68047d52d1f03eb11aa12a2447c9090e24c090905ea787c558455526d27207c123e8f89658497e8bd1f516822c5cab24302653c2ba3f8f9a09289b9284c00c824e1f04a500501a292708008528903e251498008249e904a400ff01ff0f80604)
private def box41 : Box := ((77,⟨[127, 991, 16381, 131071, 429823],[1, 1, 2],2417865797536491316027437,82,429824⟩),PP77Packing.unpack 150 0x361f0fa87d61f50f8060fa87c20247cd6544490d65444941a462749d78a95845e24d611611542b270f984d305240f985198929292921a4124461f3303022d2484f49829544)
private def box42 : Box := ((78,⟨[73, 127, 991, 16381, 94207],[1, 1, 2],295149439012503259179,69,94208⟩),PP77Packing.unpack 271 0x13c4e453407c8411f50003fd474bc8e1f2a298c32064d1208f928cac523212520c9024509939008a628448f8204dc07fc0bfc4e4c151f401f3026b09a9290a1127313aacd12844017a3ea4cb602f35309294c256529000824978ff37da99845600524e80580fcf554d55160002804ca6083e084e1f21080b00f98141810)
private def box43 : Box := ((78,⟨[23, 127, 991, 16381, 149503],[1, 1, 2],147575298894518980341,68,149504⟩),PP77Packing.unpack 271 0x9b8dd4d542282f1386b10283e8d542405aa99388810fcc6e1493ad12811030380f809ba90c94435aa32049c49209cc8968f9959980b38e228a421955001112f17a26298190c080bd1f34968520009c4e24964229094b0207d1f1389c9218180430d46007ccc921905d981090c2749c908a68023e1f00c0a)
private def box44 : Box := ((78,⟨[23, 73, 127, 991, 16381, 131071],[1, 1, 2],9444810245295782030301,74,131072⟩),PP77Packing.unpack 268 0x2df8f9143e01392f44c2a1099332624920007f80ffa9e6275314916404e4d2a0259283e0449d1f4938804e12128d25127322a4180627358a232409530099d2504a02ff59381390c849092048a551f0280ffc13fc17fc1bfcc3e649449092220bd2747caaa3e4309d090a932892a42a4ca24a9322b00f9a2aa42725a5148a2cc024)
private def box45 : Box := ((78,⟨[23, 991, 16381, 74167],[1, 1, 2],576462094701588387,60,74168⟩),PP77Packing.unpack 134 0x1fa3e1f210866040fa324eb04dd2f334bc2281f207c510a4496249a4769c490c014d259946946a61f0c03e0019261389d0056290d1f00243c43e121ca4)
private def box46 : Box := ((78,⟨[73, 127, 991, 16381, 141311],[1, 2],147575241670986402489,68,141312⟩),PP77Packing.unpack 106 0x4dd2747d608fa8e023e835126e923e882a041807d1f003130326694a245148664e032a19a42c34666008f903e08245ac0)
private def box47 : Box := ((78,⟨[73, 991, 16381, 140207],[1, 2],1152931511311872759,61,140208⟩),PP77Packing.unpack 102 0x4dd2fc9c5990d4880fe4e6610a9452a42430864c05207d689251980449d4c7d1f059a40180a6661c847c3e620300e)
private def box48 : Box := ((75,⟨[73, 127, 8191, 17837, 94207, 524287, 4194271],[1, 1],649037369803028421512033473564899,110,4194272⟩),PP77Packing.unpack 219 0x8fa5e97a353053081f5a4e5158f8294a4559210a935210c8aa5492964521291f49c86111f14a8181229a8a6027c7c3e551213081f320b450b961f5ac807cc04e2d21b51f164cc0305a3e4308844a5587c3e226c854c2042a6422924952923e4914924316)
private def box49 : Box := ((76,⟨[73, 127, 8191, 17837, 94207, 131071, 524287],[1, 1],20282422642087919029553345364099,105,524288⟩),PP77Packing.unpack 291 0x4bc3eb28f87f181d148a701826e8f9454c80a511c3da2a683741ec342204e5254c092431f35ad53890d201faca41f09a813242488f87d150cc2116a29905589c335030aa94d1321a243244b5272309398a27eb445266e484809d2840c024c869342a8803e938270d02c0d209d66121241387c107c3e6020f87f07c4a4248b2851841200ff)
private def box50 : Box := ((77,⟨[73, 127, 8191, 17837, 94207, 131071],[1, 1],38685724883676152621662077,86,131072⟩),PP77Packing.unpack 149 0x5e01feb0929637309284e94594c4008f8fd1f006fa664340a1f14a92b0bc9407c3e042b04849202730005e1f455512498449d134383eb503e5180bb0f8710c325c9002934a4)
private def box51 : Box := ((77,⟨[23, 73, 127, 8191, 107021, 131071],[1],18889538110986412704183,75,131072⟩),PP77Packing.unpack 255 0x7e3f5a05e09c587c014081f50048f86051004e02f49d0a430c14c25498048a20f807d4a8a48417e095944905ea7999020dc3e7007c28a0f990f99187c3041a3e50a01f0a0d422a908a6490533849cc0c1662212433260d4a1213ad1f08498233154854c088fa2490920654a911b348444)
private def box52 : Box := ((77,⟨[23, 127, 8191, 17837, 131071, 149503],[1, 1],19342938383216066229571683,85,149504⟩),PP77Packing.unpack 279 0x4fcc179886e20f88c0013947c8a1028f8602820f9085413a810cc904e08385fb5944c902b013a4e6b39066447c4e650892204b5ad10d3517a00c709c1ba940023e0051f48c34d12488a48f87ccca2551c6648492a14a1f49c0f843e43210905d93024901486a689271558b502ab47d272a09c4e2a5095800a02d40c5c604)
private def box53 : Box := ((77,⟨[23, 73, 8191, 17837, 131071, 195071],[1],4835742151554028483302423,83,195072⟩),PP77Packing.unpack 242 0x97987c3e704a90c84851ac0e324d5308939332150a0fa6f8d01f4610f90229337c6617a4e3f1413893814090007d00a2948d14979c89058804fa4922c9a4e07c03000fe0a589c922c3e10840f87c888a1f02055498247c0a5255127b01f243e507d0b1325498829950f8642a144a30)
private def box54 : Box := ((77,⟨[73, 8191, 17837, 131071, 140207],[1],151116639101735236993617,78,140208⟩),PP77Packing.unpack 189 0x3725149389cae47d60a29321164914809cae905e270f8414c2120b0503eb0f908504261395850fc3e414893a8480a940f9272201a84ac49207c09808f87cd08f8dc03ea28606a4324881651282124935300924a28)
private def box55 : Box := ((78,⟨[23, 73, 127, 8191, 17837, 131071],[1, 1],9444857307042486336453,74,131072⟩),PP77Packing.unpack 282 0xa3807fa6e552209f6882f5938981f2222a5a4e61fd581a00893e3f8fe81f2945524350903e8c08938808601021f33428b0f8654cc4901500b24926660b0c0849274c3e1f16181262b5324815aaab0800ff817f87cd130260608f8bc4ea07c479009f694003e4c22240359249092486c03e7a67a68da55a924a810fa55aa329156604526)
private def box56 : Box := ((78,⟨[73, 127, 8191, 17837, 94207],[1, 1],295150909687697145987,69,94208⟩),PP77Packing.unpack 236 0x11c801fe93a4e2f0d6722003705e2747d4a408c8c87c808538144bd2f32693091509c3e802681668d505841388f9207d4c0a21015153661081f0268315515542f00f993912529ec90004e481f2448127301390909106c3e8f90d272130e00d2f48f90d2330e38406040f9a44354)
private def box57 : Box := ((78,⟨[23, 73, 127, 8191, 71347],[1, 1],288232329949983333,59,71348⟩),PP77Packing.unpack 175 0x4fd272610f921407c02428c3d950a0d2920dc15664a2954a90201f0f987c030349d48627207cc0c2600166370c85181ac500f8002987c6e0bd4098213088f92184512555484a03e1f2111922294)
private def box58 : Box := ((78,⟨[23, 8191, 17837, 74167],[1, 1],576464967105838011,60,74168⟩),PP77Packing.unpack 174 0x13f599813240138bc58dc3ea2c84c4e0faad0254000200dc50212817a349f29011f0d063e3711f4bd24ea40908700000bc41f091024e1f00c09086083e1f346aa531387c0082cc0b0f921242432884)
private def box59 : Box := ((78,⟨[23, 73, 127, 8191, 107021],[1],144116838286016073,58,107022⟩),PP77Packing.unpack 146 0xae01fe8f9b2061261240f9a1386e0bc3e42402109284ea1295515528047c4e0064848490cc4413a4e274660009d1f00f9205001f003587c106061f00303334858122)
private def box60 : Box := ((73,⟨[73, 18287, 94207, 131071, 524287, 2029567, 2096893],[1, 1],85070600147907782017531723942260461667,127,2096894⟩),PP77Packing.unpack 188 0x12f327a0f940bd44d9a08484587c849048f8025e1829005e2703202912725192019790906e6a2290520581225e4c92213a900590a59144e64924142a4902ab1394510823e1f32459389c3ea010a21313450930)
private def box61 : Box := ((74,⟨[73, 991, 18287, 94207, 131071, 524287, 2096893],[1, 1],41538399445091791490191719921924291,116,2096894⟩),PP77Packing.unpack 242 0x9787d498aa13a4e9f89c0894712f2450084503e10227001387c0c05e0600024e509c8270f80007f008fa4e45120303848c448bc0f9200045a0f9242a2013941f05161208f87d61f48806411b47ca5e64986e28270f8201600803e4750f812417860102b34438922c30e00347c423594)
private def box62 : Box := ((74,⟨[73, 18287, 94207, 131071, 524287, 1048447, 2029567],[1, 1],42535320358870705530961800803422565793,126,2029568⟩),PP77Packing.unpack 224 0x4dc03fc3e484589cc947134d5190bc4e270903e72429885e49c6b0034411f47c9c1f5b02139854868f80979327423e545c080ca8551d50049d61f1799088013a98080915642424a884e271560b41f347c8a4322516a545980ab024893ac50ac32ae86851764c264852)
private def box63 : Box := ((75,⟨[73, 8191, 18287, 94207, 131071, 524287, 761087],[1],41538404295853699809276084048166923,116,761088⟩),PP77Packing.unpack 138 0x3735993121541b9aa92604921982c248493937589d1f021466c99238893ea81f28224e447c5a3e8c88c45ad5058ae49c924926592432140424aa842b38)
private def box64 : Box := ((75,⟨[73, 991, 8191, 18287, 94207, 131071, 524287, 786431],[1],42535327800019430506310606873586338709,126,786432⟩),PP77Packing.unpack 137 0x4fc8e2f4fc24248488fa10651d648610a0050138dc844940003e637ca4429127e11c02413a30008000691dc900433309581242a1090a24547c0)
private def box65 : Box := ((75,⟨[73, 991, 8191, 18287, 94207, 131071, 1048573],[1, 1],324518900463682608510342931093443,109,1048574⟩),PP77Packing.unpack 134 0x97a5e1f2404bcd313ac3e0290088f9934a0a2a492007d607c0f99053512303d29411f138a604ad04e49d54008ab049c84aa4ea182d644a8a2150d12284e)
private def box66 : Box := ((76,⟨[73, 991, 8191, 18287, 94207, 131071, 524287],[1, 1],162259604974954308157908094442817,108,524288⟩),PP77Packing.unpack 193 0x26e62753c905aa3e8c90520bd28866b041398188161415007f80ffa7e1f4fc3eb2442724c640a04e0702748a9407cccc2a70892826924e61526434ec814c98124c00bfc0ffc4ea4952292135c7c8b46421443d00f922243449813fcd604)
private def box67 : Box := ((77,⟨[991, 8191, 18287, 94207, 149503],[1, 1],4835726829936775004037831,83,149504⟩),PP77Packing.unpack 174 0x1ba99082f0faca0021174c3270f9994504ea25e8f87c30104138a481f0c0003f83e4990860023e978dc981200449c03023e2f2400429b47c5e1f28a58aa4223e906b05307f6848a199a084d925151484)
private def box68 : Box := ((77,⟨[73, 991, 8191, 18287, 94207, 131071],[1, 1],309486226007805473257792191,89,131072⟩),PP77Packing.unpack 162 0x4dc3e9b87c3e6849228a5288272240ab218927328f81124bd61f3026142148c003fc3e4924240f87cccf48189d2721801080624591064d648506648a043e1f47f4cc9555302112c4e0002c0)
private def box69 : Box := ((77,⟨[23, 73, 991, 8191, 109721, 131071],[1],151116548100822388204539,78,131072⟩),PP77Packing.unpack 268 0x279909c1f55a5e09d00640c8252284893ae98495468e8a0271392490a289b5207c112909f2747d6049218507d40827330e590a3090ad45ea250c804991587ca80a15984308491273355931128aa2549c4d74c26a65055484930e55ad1d09e87cc90a0924849207d270f89d485792d180027380024500)
private def box70 : Box := ((74,⟨[23, 18287, 131071, 149503, 196583, 524287, 2029567],[1],1329228486002957774458239738497627661,121,2029568⟩),PP77Packing.unpack 176 0x4dc6e60b119a4e430302821266048ab59303320083eb44a9149842487c583e8505ea19493f3251215c3e8030f84309c4e1908aa4401124e93acc351552000b0058aa021649d189ce404a8413a00)
private def box71 : Box := ((75,⟨[23, 991, 18287, 131071, 149503, 262111, 524287],[1, 1],2596153967484798519849409228002303,112,524288⟩),PP77Packing.unpack 234 0x24e8fa3084a3e2c047c4e1207d270f8aaa4902481110c44910bc7eb52424e903e8506ea181513f52453c86aa193a3e4880125e37587c921429154000047c0012241544603748d2700440fa0011944c9211484928aa8b5989c9222298066b0f95509440a22c930530)
private def box72 : Box := ((76,⟨[23, 991, 18287, 131071, 149503, 196583],[1],1237943466979296053697012819,91,196584⟩),PP77Packing.unpack 167 0xdd2703e61f0903b01f00d2a65e01fe1f24289930909c8fe922c52a45ea3e5708270081fc7c021ac013852127c7cc0892f13948c309047c02013047c4e0007a64119154880a944a8a4249ca6142)
private def box73 : Box := ((76,⟨[8191, 18287, 131071, 149503, 364687],[1, 1],2475892739482579718703452151,92,364688⟩),PP77Packing.unpack 155 0x9c4e60623e50a42403e1f49cd2296540f843e01927179a360aab0c09550941f28c419aa412486ab892434bd2711f2b32540801f0017809c8560048a214308a6b3310aa444950)
private def box74 : Box := ((77,⟨[23, 991, 8191, 18287, 131071, 149503],[1, 1],154743720535764750398033889,88,149504⟩),PP77Packing.unpack 249 0x4fc5e4e0f992a4c084cc3135449804ce2200ff1f949cc7f4c28a9423e00b2b09f2734dc4e00a52948f9aa44852a914a3044c242b154320b5a31787f2a9900a8109031f49cf093a81f01515264e954280ca249807fcd1251002ff1389f5515297745deaa5000f87c9530a24cccce52150f8228a294e294)
private def box75 : Box := ((77,⟨[73, 991, 8191, 18287, 131071, 141311],[1],154743660532617884840588181,88,141312⟩),PP77Packing.unpack 173 0x137d0fa0fa5e2d290c9412a451128333587146aaa518913082f16604a49cc987d5408481291f138b179492749c99419086a4242226a4989b347c303047cc0c08403e5486155214a504a580938d2)
private def box76 : Box := ((78,⟨[23, 73, 991, 8191, 18287, 131071],[1, 1],75558962690453213507799,77,131072⟩),PP77Packing.unpack 237 0xa3807f80ff8bcc127138b62752289c280a58309283fb33d921fd0942c38a90cce456247cd490a2aaa19a84e00d06493a4a244a09cc92194190c0505e1f5ac3e1f02a49550210d4829aee3e481f46210481f30f87cce24309245326030264aa91121987c00c099824a491490e)
private def box77 : Box := ((78,⟨[73, 991, 8191, 18287, 94207],[1, 1],2361210534807893990721,72,94208⟩),PP77Packing.unpack 141 0x11c5e3732a13b50ca092449224849814b3301400ff01ff1782f0d08f9080124592490a03e40f8023f8f89d272411f5a9c028007d00b0f87c44864a4548a2cc08ab024)
private def box78 : Box := ((75,⟨[23, 18541, 73727, 131071, 1048447, 2029567],[1, 1],20282415357622544972453609667747,105,2029568⟩),PP77Packing.unpack 256 0x197a3e1f13a3e09cc0047c8060a027c9c0f89c4dc3e001003e280683e600284851f212124589cf0a49111563031387d5113a40145051261f0fa251095941b903e625912cc984a4922a990924849254997924868f9249248064218b021f17a0f84206405ac2821359c19ec936464996a8ccd0124)
private def box79 : Box := ((75,⟨[23, 991, 18541, 73727, 131071, 2096893],[1, 1],19807046561023186798515127689,95,2096894⟩),PP77Packing.unpack 195 0x13f598187c3e0205e4e8f89c004e00b30263e93827240fa3003e0116040fa3e002c8a09d1086847c0d8bc32247c864224a83e61f08966414a30fac082cca4a4908681b90861283e2350aa990254c2a42a493053129921cb22a)
private def box80 : Box := ((76,⟨[23, 8191, 18541, 73727, 131071, 761087],[1],19807048874046034525658098017,95,761088⟩),PP77Packing.unpack 159 0x13a5fa1f0f806084f8f866051c648a1acc085482cc3e604052482f26043e084e499a089387cc829224bc864496140424cc829112572a09990a49387cc8441924ecb218b47c3412)
private def box81 : Box := ((76,⟨[23, 991, 18541, 73727, 524221],[1, 1],37779069259984751140023,76,524222⟩),PP77Packing.unpack 255 0x13a5f93a4e275981466131981464e2a3949164a3047c218bf48707c2674842184db139905840f914d4041aa555303451a3a9168a5542702103eaa15092018fa4f93924866a424c932aa94924e1a0f80743e6102a421f24c09990c143b4917507cc2887c0a24138b0262a6284a5a868254c332)
private def box82 : Box := ((77,⟨[23, 991, 8191, 18541, 73727, 131071],[1, 1],77371386323165236884589443,87,131072⟩),PP77Packing.unpack 241 0x12f00ffcdcc9483e8a4e4a16901f2803e4099f92a83e1b09a45245a2648481f21f00c0fa0d9671281b80ff817f89c3e04a309810f81454178275a32a111f13a03e1a840021f22cc20425275842744924909e3e1f218146a114cc8a1f15192490c82969298495987ce3224182d4cc34650e928a)
private def box83 : Box := ((77,⟨[23, 991, 18541, 73727, 196583],[1],4722386660292498986343,73,196584⟩),PP77Packing.unpack 135 0xbd661a0f9004bd6a01f326a619481f303e195521521218b449524889207d5492a45a88d645407d62747cd2a243e4044d900cd015325660421524280)
private def box84 : Box := ((77,⟨[23, 991, 18541, 73727, 262111],[1, 1],18889570663525236696093,75,262112⟩),PP77Packing.unpack 99 0x5e2724866112a3e1303322000ff47c4e648490d40d61f24910222cd4ad316892424d51161f30fac04e801149186)
private def box85 : Box := ((73,⟨[18541, 262111, 2029567, 4194271, 13565807],[1, 1],1298074290924537491999099770289637,111,13565808⟩),PP77Packing.unpack 125 0x2c4e1f0f91618247cc3e1f016094d416a23472d790275ecc28c24526c916aa10ac3e64098224466a645ca69387d04308664e215248448e24a)
private def box86 : Box := ((74,⟨[18541, 94207, 262111, 2029567, 4194271],[1, 1, 2],81129649163234530137339616326333,107,4194272⟩),PP77Packing.unpack 258 0x3747d507d6a1009d3209389cc2507d6482cc0243468f87c841102962f139807441f522f0124528d3104589c4ea2c8a701a4fb00f8634a42a48a93e0f946a3e403106b13869799600424a105001fe61f28c3e424461f503e1f400408b3531632a827a66b17868f82f4180007d6010c92713c42515204a24)
private def box87 : Box := ((72,⟨[94207, 131071, 524287, 1048447, 3044347, 9492991],[1, 2],1361129562859440109617142797171504449799,131,9492992⟩),PP77Packing.unpack 124 0x3f1b89d78f85604e8f980145104e273000842203e13500d481a407d4802f4a001f179aa5e20c0249c640c81980413a9148a4140f946004)
private def box88 : Box := ((73,⟨[18541, 94207, 131071, 524287, 1048447, 3044347],[1, 2],2658456457503949921833007595009503749,122,3044348⟩),PP77Packing.unpack 293 0x57c9c3e1892a90240f90d2f207cc2a1f52007cc0cc11244666a114812492124921a4e620f87f4245219921222292949d89223e07c9521ac0275987c529121c64a2bc51249908400ff349d499248447d693a9090d0a5234b5924250507c3e696130c8487b32a892693224d61a93824994e3325624aa903ea4c819448b552455528a28)
private def box89 : Box := ((73,⟨[18541, 94207, 524287, 761087, 1048447, 4194271],[1, 2],21267653575336557410236161978531492129,125,4194272⟩),PP77Packing.unpack 217 0xa38dc81fda866116a90a0f9219d8438a53550ae34315627c7c8886a148497ac3212413823e48601f464882a287c442488f87cc0c3e24111207c4e19358120494459950fa8622292204e7bd87ca206248270f840cd1f321348a0544481f2aa0923204)
private def box90 : Box := ((73,⟨[18541, 94207, 131071, 524287, 761087, 2096893],[1, 2],1329228031470157661251784906863506051,121,2096894⟩),PP77Packing.unpack 189 0x372515309c8f9a845394351d2f0c2103e42120938bc8008f9040a50bd247d620f8282c3ea94240c0d498d498cd20893e7e1f2805e2f483e080a5a908228e1389c2088602c047c3e453058ad42ad1f347d1f032128642124)
private def box91 : Box := ((72,⟨[8191, 18541, 131071, 1048573, 3044347, 6782903],[1],332307008234223491974853610685543503,119,6782904⟩),PP77Packing.unpack 100 0x3e2700921a4e2f520486608cd42a01f3053887a498c9028f89c4e1320b207ca206103ea2842122cc8115484)
private def box92 : Box := ((73,⟨[8191, 18541, 94207, 131071, 1048573, 3044347],[1, 2],41538382153259958542275380750200463,116,3044348⟩),PP77Packing.unpack 212 0x15c4e8fa30f82584e296b312980a1f14d15549003fca930330f87c329225c7c0fac2420640c3eb344245244b8f81f3021a50bca0f8b1486d2f03e007c3e180523209548b1bec03e023e60aa42290a11f5981161f3020a4c8999254842493529188d20)
private def box93 : Box := ((74,⟨[18541, 94207, 131071, 524287, 761087, 1048447],[1, 2],664614332686881204461291124652675329,120,1048448⟩),PP77Packing.unpack 262 0x2ae01fe37139081f24866246a252153348909353690f4992484cc87b14113f0fe4e4207cc4e1f000213884a017a4e1f26120434bd1f3061d5150a1909218249c4e0601992141992231e26a42f25064401f0f8045e4c509840f80008f411f266884845007fc4e67a64c80963e64848b40005fe1f24861044)
private def box94 : Box := ((74,⟨[8191, 18541, 94207, 131071, 761087, 1048573],[1, 2],10384598949422704464065608391233923,114,1048574⟩),PP77Packing.unpack 260 0x28e273b30320761f034a24c5224bcd1f505e1f30218290c90850b0f818584c0cc08bd409a0b30237584a0c03e6400c0164d618130003fc8e93903e2732486c46645110cc81c4924d3d9848a515984580417ac30fa28553050f888a1f310922a9283e60027252c932710aacce3882140c204)
private def box95 : Box := ((73,⟨[18541, 94207, 131071, 524287, 786431, 1048447, 2029567],[1, 2],1393796649294434208424754650964597304117759,141,2029568⟩),PP77Packing.unpack 170 0x7e09c987d485144941249288b589c0f9c79002c5e44bc3e724e001099429403347d548b3288944523e27c7c3e455047d494548540d1f50f8a882f33813e916066881004132487a067049119240)
private def box96 : Box := ((73,⟨[991, 18541, 94207, 131071, 524287, 786431, 2096893],[1, 2],1361129561859489902808272029327485243933,131,2096894⟩),PP77Packing.unpack 131 0x238fcc9251824e09c81f000d023e751981948a51107ccc4531f58488d0938ff142f08374412f00000a207c012f34180bc49c0002943300d10a46)
private def box97 : Box := ((73,⟨[8191, 18541, 94207, 131071, 786431, 1048573, 2029567],[1, 2],21778072647721533586942467814179028926333,135,2029568⟩),PP77Packing.unpack 190 0x6e371390cc30204907eb08a5121f0087f28aa2ace248aa048523e1f1120027251e245204f0fa9884938490a8aaa25e1242a2aa5212148f89f0891001aad61f521492894caf51f031f179807ccc2121240d54214092)
private def box98 : Box := ((74,⟨[991, 18541, 94207, 131071, 524287, 786431, 1048447],[1, 2],680565105488404324936763289463179056607,130,1048448⟩),PP77Packing.unpack 218 0xb3807f80ff999324251e10fc3e42404e7b21040525ea07c0580413aa0c8faa0825e1445a07c340a78bd49c270f8002aca90a93b54127128709cc9a61a0d545990c20494540f87cd6a420450809c4e9761a81223880bccc5500fa909110863c85a22840e)
private def box99 : Box := ((74,⟨[8191, 18541, 94207, 131071, 524287, 786431, 2029567],[1, 2],10889046708484749921748228900508100569727,134,2029568⟩),PP77Packing.unpack 175 0x1787cd4cd488927015224e2747c0f8100fa249242404fd470f8404ea6019004e2c003e8f82708907190c884e62c8290c8640caa320b22d06642430983e4888a4584310a92f5a128403207c02a6a)
private def box100 : Box := ((71,⟨[18541, 1048447, 1048573, 2029567, 4194271, 13565807],[1, 1],5444518192638523862038369221513257932977,133,13565808⟩),PP77Packing.unpack 237 0x287c3e978bd2f42f13a030f808e28acb30218104e907c003e8f92290866601f00c107d66601f003e01e2122907e181809c503e00a4280facc0848a45a5522139a982903e548b01207d1f2649047cac64144e09d6c022a84547f1f03e04284e6403e1466180504ca1554d1942924)
private def box101 : Box := ((72,⟨[18541, 94207, 1048447, 1048573, 2029567, 4194271],[1, 1, 2],340282412123737036597928736805697988393,129,4194272⟩),PP77Packing.unpack 199 0x7e1f49c8b341ece0559a88a455618230fa3e620f981222b82821f0fa4ea41f809c98428a504eb2458281fc485428d4a855142aa9101ace0f952085401fe1f35317130fa219802d56230f8bd1807c4e440602d1f002018924921525554)
private def box102 : Box := ((72,⟨[18541, 94207, 131071, 1048447, 2029567, 6291437],[1, 2],21267652447964007092825645979461419539,125,6291438⟩),PP77Packing.unpack 175 0xfc35922a0f89c9a0c9090992238cae90213d3587cc5a4994958904eb0f9a86a6d22807c347c8647507e2c50c0c16103e272110aa114908e25e944a07c86000012a24e000044512452543404)
private def box103 : Box := ((71,⟨[991, 18541, 1048573, 2096893, 4194271, 6782903],[1, 1],2658455994838293588665536325424831771,122,6782904⟩),PP77Packing.unpack 146 0x49d2730c7c013e13840011f2640f8404e27030a86c03e426c22207c5e2f0162a3e4004e00979a81924a04e284086403e2f4b160a00190c0c4a07c3f8c86019904e002)
private def box104 : Box := ((72,⟨[991, 18541, 94207, 1048573, 2096893, 4194271],[1, 1, 2],332307048346641565855611915058150491,119,4194272⟩),PP77Packing.unpack 235 0x13c03fc34bc5e07c5e40f80812f503e029200691525104e2c581280f87c5244a2944cc8604e8f81f302803e648481f3222488035acf2911587cc3e006010c7cc41f587c860200f8bc3e084e601f58007c031c80edaa3e1f552048b0fa3e8080951f0f89d48004d4bd1f4097aa88047c0042)
private def box105 : Box := ((73,⟨[991, 94207, 131071, 1048447, 1048573, 2373247],[1, 1, 2],664614292058496154133236104130401363,120,2373248⟩),PP77Packing.unpack 228 0x24e9f95ac3e28068f8604344e93998bd427116302aa1e04e4861818009c3e1502b088facc9464211019514119341300c0cdc3e4cc34866a66600a9199352884546a1f0e28c4e1f0925158f87c4e48b28920203e1f24939008a94447c9092948180a64e681414)
private def box106 : Box := ((73,⟨[18541, 94207, 131071, 1048447, 1048573, 2029567],[1, 1, 2],10633827914188267072854166424119862793,124,2029568⟩),PP77Packing.unpack 199 0x14700ff27ac8aa54cc905201f59962587d12a421f303821ea9aa941a9ee9a94842f530f80961532091283e80d001ff33d294cf48424437590faa330889210faa90d4c5540f935149981812512507b02c3e6a49229c0447c3e180134)
private def box107 : Box := ((71,⟨[94207, 524287, 2029567, 2096893, 2373247, 4194271],[1, 1, 2],43556151165593644138560770047001747521491,136,4194272⟩),PP77Packing.unpack 233 0x2392a24e1fc9d719409f23e449416181ef07c401a504eb93e2518a3f8ca81370f80a2f089422d1f0f88f845202ca9022d40958282f5a4e190021f08a2c4f8f89c2142d1c4358a2282722c021321142a8fad2700f87c00cb0332235921143280f87cd117b30a094152abc10f10)
private def box108 : Box := ((72,⟨[94207, 131071, 524287, 2029567, 2096893, 2373247],[1, 1, 2],1361130048445969402283566963324631634291,131,2373248⟩),PP77Packing.unpack 219 0x27f9b87c584c407cc0c90809cc466420bc099199090a2523e4509cb592144950801fe47264e60b030fa3e8248978688b288b2250255545256617ed22481f2b321d09166b8300c8027559143344a0f82914c218d4cd43e642124c8a086324296a04)
private def box109 : Box := ((72,⟨[18541, 131071, 524287, 2029567, 2096893, 2260967],[1, 2],85070626247771913490743516101330752971,127,2260968⟩),PP77Packing.unpack 210 0x1bac21f0f90908601ec3e54a2b311119a5e5c926e8f8037138bc827086018014805e1f218852121e92609090911f15645d2281f249248b4a29cb47d270cd1307d1f207c12911f49387c16c809c4e88103e1f000d02aa8822a944a534446416a428)
private def box110 : Box := ((74,⟨[18541, 94207, 131071, 524287, 1048447, 2029567],[1, 1, 2],5316919027712924115751113515227390467,123,2029568⟩),PP77Packing.unpack 300 0x178bc03fc07fd693a012713a229212a07c84a85192121285e47138661044941f50fa9245da1f201330f88e21ca71af49212817ad4871ac0aa242918104a028275511f4421295482713905e561f00c7d01f0c9201a81280f9921f144a4d220c33844587d2f4bce92434430f9308689b32b22815249149229175507c808263e6002ac5ea43285a21825424)
private def box111 : Box := ((74,⟨[18541, 94207, 131071, 524287, 1048447, 1141631],[1, 1],332307311884036418232671712926537259,119,1141632⟩),PP77Packing.unpack 195 0x93a5eb161f0f9808c04482fc4a321005e2f02422913a82223e1468c883e611604332b212211809cc3e491272884c007c92491490900f986c3e43e62741f587c33210484e42430a11352a69082102b522c383e2c05308ab0)
private def box112 : Box := ((75,⟨[991, 18541, 94207, 131071, 524287, 1048447],[1, 1, 2],2596153148165844142474406360366691,112,1048448⟩),PP77Packing.unpack 271 0x4dd3700ff51d00ff8fc9930a41f471a854a9a8432813a4a48180455265eb2554c212aa61807c99224830161f348088f87c5008a0dc4e2f582a00d622488fe3e6000a106e1ec64d4a4b6a280aa22017f9acc46622f1f5a5128b4403ff04ff47d1f0f904e8fa3e11540f9094aa064e086a90c263349d37521a149294aa5254383287635292)
private def box113 : Box := ((75,⟨[991, 18541, 94207, 131071, 524287, 589751],[1, 1],162259451390056462226557059624867,108,589752⟩),PP77Packing.unpack 225 0x939a3e2752198181302b30209c3e1f581881981813205045e51f0916103e64844a07cc11f002849c4e1986109a9894307c3347d51844224904eb0d51f245a465940fa3e65548a4ac84524e526a0a689ca4ad93090866a94854949c35294922c3e10864cba4)
private def box114 : Box := ((75,⟨[8191, 18541, 94207, 131071, 524287, 761087],[1, 2],5192304426488171501031941149175937,113,761088⟩),PP77Packing.unpack 174 0x3f17aaaa9241f933b489398924e1164880c046102b594a54c8428a003fc07fc3e6b0f990248507d1f46a722126511135987c87910024a46b30f8064942c6e6a7aa5411924aa905283e420881260484)
private def box115 : Box := ((75,⟨[991, 8191, 18541, 94207, 131071, 524287, 786431],[1, 2],5316919957857211500015764367672280671,123,786432⟩),PP77Packing.unpack 171 0x1f807faae03fe690fcd43e001f47d2721819029004a5a926a2b9550938013c4ea5490f1f2a6400423e2548f9d30ca9024a24a5ac8411f0fa2424049c8608810d110392724a47d2d082700e02ff524c8292a2)
private def box116 : Box := ((76,⟨[991, 8191, 18541, 94207, 131071, 524287],[1, 1, 2],20282465815273856829203443281123,105,524288⟩),PP77Packing.unpack 244 0x8e3fdea4e498187d018138a94a649092232a892b2747c0f9ac84546272604223324410cc3e48a0b02b058424cca0911f0fad43515644ab34914c90903eb090aaca300ca0cc8135359108e003fc07fc0bfc0ffd1f5ac8623330ac58a8c09361f5a4e18492a4301675528498aad1f48814a52)
private def box117 : Box := ((76,⟨[991, 18541, 94207, 131071, 262111],[1, 1, 2],1237941108399700711386846909,91,262112⟩),PP77Packing.unpack 185 0x4bf3700ff13989c21803722904e09004926209243321ad66029b0bcc87d71a454864922326a293084941c299542d61047c81f30330991191049240f8bf2a99008121f47c3f8c0582914ccc02610ea47c2052a)
private def box118 : Box := ((76,⟨[991, 8191, 18541, 94207, 131071, 294911],[1, 1],1267652232894542363959098878091,101,294912⟩),PP77Packing.unpack 128 0x5e271f8373210300547c8062207ca2249540f921441273262293ac516669421908813810324a0903eb0f856665521285a3e918481f0c44ec552)
private def box119 : Box := ((77,⟨[991, 8191, 18541, 94207, 131071],[1, 1, 2],38685807230150388678726429,86,131072⟩),PP77Packing.unpack 283 0xd1c03fc07ff270fa9a630f8060275a921f140a8b0864092492295ac0c405fe27d532886939a3e2204921474ca2520f89d49a922521982c48ab666109219a9a3e64d48821527a45420c3e61249c492066484a88c89c4e2f5504f94c024e00903e8f87d199223299990289ca04308661f016504c10baa510f87cc94551f00819a924296)
private def box120 : Box := ((77,⟨[991, 18541, 94207, 262111],[1, 1, 2],9444813180640269101379,74,262112⟩),PP77Packing.unpack 283 0x49d27138bcc914ade3e08d01f0f928511f322c7c586aa84517441f2226a84a13a4ea10c0a98fa81fd0d1f40a2883e1f4dd180011560688146041389c5e1f41912c0f82358513489c032c842448f89c843090a598698b03331b84c000212181161f0f987c3e43e1f0941920a400c201f0f87c3d8580513729330fa4e0006013288a2cc44)
private def box121 : Box := ((77,⟨[8191, 18541, 94207, 190271],[1, 2],18889599151216696657473,75,190272⟩),PP77Packing.unpack 225 0x1b913800bd40f89c0149017a7e00013cca327c041381f32400c05504e1f264824007c3e600404e1f0c008281990d4885344011f139209c6e4c0a90903e1f32030049c49c1600062f1f05009902707c4e8904e8f842481f106480742492111f324a2485128)
private def box122 : Box := ((75,⟨[991, 8191, 18541, 131071, 423931, 524287],[1, 1],10141220946703490303812107514551,104,524288⟩),PP77Packing.unpack 219 0x1ba3e6693a4e421844651492191126a124244bd4c162730869084944bc5e2700d54a54ca988851f24252809cd78804d488a3e1f2a8848614696ccd290a9047d4a42c3e6a121a4124911f47c3e8148a493a1f08199902548299243b4cd7b181d30922)
private def box123 : Box := ((73,⟨[991, 18541, 105983, 131071, 786431, 1048447, 1048573],[1],170141314782952072112213964728741571573,128,1048574⟩),PP77Packing.unpack 257 0x9b91cc5e4717a401268979a3e0104e93a9002108413a5e48008f8bc490091807c3e40f89c00c4e24088542a4e32a2d7b38a0990dc3e101ba5e20c0291f47c1424a21f011f24a30f80088a608200a4f1028a47cc928a99984810c841220fcd07c3e64990c654d4890209c2710064bcc0a12138960)
private def box124 : Box := ((75,⟨[8191, 18541, 105983, 131071, 524287, 761087],[1],649038818809755680096747020229817,110,761088⟩),PP77Packing.unpack 228 0x1f0fac87caa348a322861911248271b8dccc3e1f52298102144f51826133210a90a9290bc9d580150aea4bd2f2aa435984242435d30251c62c2a548108a91f120d87d27327407cc4e71840d3100f81f2aa184a93902a924944d292194610cc93898089254)
private def box125 : Box := ((76,⟨[991, 8191, 18541, 105983, 131071, 524287],[1, 1],2535311217142591631347833941643,102,524288⟩),PP77Packing.unpack 202 0x1f00ff589c07fc3e2f1fed027451a3e480b8a49cc9150493949409ca89202a54c58a449c1388c00307d549283e8f856c9280300d6a52ac5a022930f87c294050ccf568f89c268fa8270f989c030c05a42911c64804944930f8436a53032150e22)
private def box126 : Box := ((76,⟨[991, 18541, 105983, 131071, 262111],[1, 1],154742821058974717017858069,88,262112⟩),PP77Packing.unpack 135 0x1939daabb5a00fac931403e8f87d0658661c0a940f8dc3e2f30c06e06b00c8b3021243927207cc804401e84a409cc928aa92193084c800888f9814184)
private def box127 : Box := ((77,⟨[991, 8191, 18541, 105983, 131071],[1, 1],4835731607197187096662389,83,131072⟩),PP77Packing.unpack 217 0x3f594b2195082717ac4e1f2287c8a049324e61f3001545a5218cc820cc840223e510d0fa44ca4803fc4e03fe6a6126d61f5143532c4eb83e180335ad1f11f30aa81264242402250f87d2f328cc9c4003e008f89c9909248901f40181ad1f24a407c02124280bfc90)
private def box128 : Box := ((73,⟨[18541, 131071, 141311, 524221, 524287, 2029567],[1, 2],1329228121088148046720162321709439171,121,2029568⟩),PP77Packing.unpack 279 0x9787c289226e62cd4861ba4e2730916b3c08c852328a328a2560f9ae81ac2628d6a6608a35210ad6188e42f5c1f3325096486625b8d1fda3e64219822b52d6484894589cacd4407d04891443e9387c109c14802924496614490d4a931283fb347c3e1f2600a525a42ccc0851ad2587c548d347ca916690a2d27291f0320904a0)
private def box129 : Box := ((75,⟨[991, 18541, 131071, 141311, 262111, 524287],[1, 2],324519363195006242662825235682753,109,524288⟩),PP77Packing.unpack 242 0xbc4e270f944cc9690187cd40952690c9521f08429142f13a5e27d807cc03e14068f802801f12532604c030098549c1f13a8ea8c07e0484903e89244000a1248374bd062347c8a450a2548aaa40009c42501f30fa8490f981240207c3e8f9209cc3ea4322307ca29010925111492)
private def box130 : Box := ((76,⟨[991, 18541, 131071, 141311, 262111],[1, 2],618972744307995892827449919,90,262112⟩),PP77Packing.unpack 190 0x6e6661a4b4a12447c0911f1b807f87cc4e09c0c84e085124249041f1bad61b2518152707cc848b2c952155244892881f0f9aca903348a33a4850492688a422cccc084891f240f87c4e602f24248b480155550912401ff0)
private def box131 : Box := ((76,⟨[991, 8191, 18541, 131071, 141311, 294911],[1],633828359118963827859303525081,100,294912⟩),PP77Packing.unpack 184 0x7c4fb0f92713a64c4a9920649998290a9081f0f92a446513086294523e8fa5e6a6bd59e0c0a50f8489190d249c93024912801f3407c9332481050359021987cd424954b13e2424a90952490204242444)
private def box132 : Box := ((76,⟨[991, 18541, 131071, 141311, 196583],[2],154742989286089680325890669,88,196584⟩),PP77Packing.unpack 178 0x60bd6627584c7c3e0400f900d10d0c9921468a92662207cd2f2490c90138486498438059843e6b0468a1554864909443e2f5a81922c7d04a0553dad61354a2491490f9080aa68f87d48ab21115022)
private def box133 : Box := ((76,⟨[23, 991, 18541, 131071, 262111, 294911],[1, 1],9903600410730359904139639779,94,294912⟩),PP77Packing.unpack 221 0x23e1f0f89c3e52f220f9120087c3e661892193b243752894a542194411f41f321296a894568494561f58060a06b13a4e23e422807c4446029999ed2cc052b33822242455334a04587d1f3093649a5924a552899494aeac0d4cc92884924c31339182cc44)
private def box134 : Box := ((77,⟨[23, 8191, 18541, 131071, 190271],[1, 2],604468977443606567395287,80,190272⟩),PP77Packing.unpack 272 0x2f0f909229530a49c4e4d6b0acc219088c4b0fe1387c50245423e9484452139a283e07d61a3e008f930d60911915007c4e1f17934864810219248aa40f8dd0fcc0c0245011f0f84cc892047f4c930851992a14803313950cf01008189ca87c5291848492652769264209648a49296b2a6a2254a0d64921407c0)
private def box135 : Box := ((77,⟨[991, 8191, 18541, 131071, 141311],[1, 2],19342972056215856481222239,85,141312⟩),PP77Packing.unpack 246 0x26e1f138dd270f99328a5a144a309c4a138aa7199914210f492a22549260009c3e2747ca866408481f0cc44522c2694543e61f2018130112a49212a4aac0243eb24ca944909140c803fc07fc0bfc3e8f987c2a61219a112a61d845e3e12ab52e5ac3e1f034a21987c9093821ca5492841f3044a)
private def box136 : Box := ((78,⟨[23, 991, 8191, 18541, 131071],[1, 1, 2],9444877411375576545381,74,131072⟩),PP77Packing.unpack 296 0x1f807f80ff89d1f0f89c4e2f059140d247d23e54c0d42452088a610c3e1f0f81886881204a03e800f987c4e1f0809cc9904188d41992b0810aaa840f8013383017817fa3eb0fa3e1f3252924324a24e283e43150a5493893500cc3e1f0807c0f920402490924587c3eaa4350944a5274cc2a14528b3021932a1f5accc032092090acc088ce9295432a5122)
private def box137 : Box := ((78,⟨[23, 991, 8191, 18541, 73727],[1, 1],590301335330967467133,70,73728⟩),PP77Packing.unpack 217 0x67e01fe27528cc92049d16714b35090a1387d6618b2a535309c85447c5e68342cc31654aa07d2fc25e071321a44a89086424944a248500ff817f9accc4e97acd228d4c220acf285431389c87803024483e270fa0c08902c02453266a4c0c1532610207cd628)
private def box138 : Box := ((78,⟨[127, 991, 8191, 20147, 73727],[1],1180607746224740624313,71,73728⟩),PP77Packing.unpack 277 0x6ea3849242a0bc9a3021f58b5b0516024370f8bd2748f88a80a002f302499a85484a9003082f5955842158aa30fa503e2249204c2484c09821392aa49509544aa406b08aab2612121ac908661f0f91108828926a1240fa3f8f89d2f3d9807c8421d21082d1f0225b07c842847d27320644644502c09823587c104)
private def box139 : Box := ((76,⟨[127, 991, 21023, 94207, 131071, 262111],[1, 1],19807183851282367144566586281,95,262112⟩),PP77Packing.unpack 152 0x4e938bd2f344a2b12a298a487c9042752549a6a2a8b5a4e45161314823e8e1288f9852f43e70192945342d61f32750280c9d9920728a68c1f00c082747c92124248692a4604)
private def box140 : Box := ((78,⟨[127, 991, 8191, 21023, 94207],[1, 1],4722454676092850697591,73,94208⟩),PP77Packing.unpack 249 0xbd2f1f84a9225eb0d514939330a42cc0cc820013998494529909ca6512a644a74c9801bac86a14375207f4522245464251292730f922c212791229ad10aad30f90944a55219ac3e8fa4e4170088a89092002749d54c2124944927124938000ff0f87c05081f264032b022c3558282)
private def box141 : Box := ((77,⟨[991, 8191, 28031, 48767, 94207],[2],2417875966987570426500567,82,94208⟩),PP77Packing.unpack 164 0x7c4e274bd4809d1f20434a400fac80027c4a9c5040fe12c284e1f02a09d1f0facc214b0f94060847c854a8507c3e969023e6215050f87d400c120f9a92432a4c4c3e4349c5e648281f0f80000200a)
private def box142 : Box := ((72,⟨[127, 991, 28031, 73727, 94207, 131071, 524221, 1048573],[1],1361130543605851871753287673826298122939,131,1048574⟩),PP77Packing.unpack 219 0x13a3e1f30fe9288a45213358455952a35b3751caa912f55474ce12f2603fc7cc0c0a5207cc815225521a908484c06a143ea4280f8249c513acc348a601f0f9a8281419407c5a3e642190229000d4d430c107c990911f587955484e0ec942648612b494)
private def box143 : Box := ((75,⟨[127, 991, 28031, 73727, 94207, 131071, 262111],[1],649040715376108241079538141886013,110,262112⟩),PP77Packing.unpack 145 0x6e374fd4349f24e82293013a254894d253047d54347c3ea4411495914a5550a950a2b4a49003fcc3ea10fac52130920a0a2004bd4c92148927124aa909276b087400)
private def box144 : Box := ((78,⟨[23, 991, 8191, 28031, 48767],[2],590308015760125254063,70,48768⟩),PP77Packing.unpack 219 0x4bc3e1f143e6a8081f35407cd402286b0f9218c909521000ff30fac90c283e2750ca24c843314c4a81f22944a8554c9228199308103e1f0fac9243093026b13a3e826420a89461d3064cc4e1f13a5d52054a048f8a282cc4e6066281012210924924a0a)
private def box145 : Box := ((78,⟨[23, 127, 991, 8191, 28031, 73727],[1],37779975276308691225627,76,73728⟩),PP77Packing.unpack 207 0xdc5e473313848422866627093021f04e884284e884288a287d1f0f843e294a421a251466913632490c3e4921a89f042428f9244a893598184e2a548490fe09095d35e35845321b5843a007f8bc0000a2832b0c9b9242252486a9c02)
private def box146 : Box := ((78,⟨[127, 991, 8191, 28031, 35327],[2],2361213642903798092247,72,35328⟩),PP77Packing.unpack 197 0x4e1f0f9b13ed1f512c98880060545d924c1fd3423e272a07d1f47c4ea28b0023e8f89ca22400430f8bc529600042438924503e2759207d0a54239263e1f33011148507d0a49127522914028a32010c9924c4864a559251260aa490)
private def box147 : Box := ((78,⟨[73, 991, 8191, 35327, 48767],[2],2361249459699633750321,72,48768⟩),PP77Packing.unpack 179 0x23e8f87c3249ac64a9272aec88590c24532907c3e1f31b89b81f145249409c2700103e1f000513707ea0bd4c9c8601f0f990050350524a004e15248500288f89c0005157a75450c2625a94506490219942)
private def box148 : Box := ((79,⟨[23, 73, 127, 991, 16381],[1, 1, 2],72058733398660131,57,16382⟩),PP77Packing.unpack 296 0x5bc5e01fe40f85247d66691242492024e9bad62d0449c3e8cb42c3e40924e3532519212121511f24a000100ff817fe5e09387c013e242515011f1392187cca9095200b49c3e964c092452500230207cc45007fe09fe0bfe0dfe371395908487d6601804511f5248a692c15148c06e9387ca8668d72494aa3328928582ca914c807d08acb123e6ab3011958685292481f494)
private def box149 : Box := ((79,⟨[23, 991, 8191, 18541],[1, 1, 2],72059245839091611,57,18542⟩),PP77Packing.unpack 272 0x13c03fc7e03fe05fe2713a6e45819088fe5e8c05e400050d60a1924244009c5e611601f024587d270008642424003f8401ff987d6514522287cd2204d02f04ff139950c909240f87c3e009c024a851af4244aa48a654c4886a6226ccd66484922e9587c011902a42817fd27d87cc251871128b326043260907c86a484a0c843210)
private def box150 : Box := ((79,⟨[127, 991, 8191, 26863],[1, 1, 2],576483598426731777,60,26864⟩),PP77Packing.unpack 271 0x1f4dc7e288f98963123e54d253449245ad554ce0c3e4935110001b87cf1f13842816909c4e4da3e11544a024ea1219020a252b0c9213441387f1d89c84c140261427138bc98a507c2a1c23e804492412733184922cc283e42a100587c84d294a830524aa33012948c872d1387d4c9587d109464c1a545864c1094a)
private def box151 : Box := ((79,⟨[23, 127, 991, 8191, 21023],[1, 1],1152955274556408399,61,21024⟩),PP77Packing.unpack 262 0x13f311a813d275a41f2a07c80a91f0ec44248a1f202ad5232189c3449115a609ba139807c084209d27300f95848111f4aa08911c2732115610d614715c061f081254587d66482c4e07c0201f47c8040aa85141f0000ff1b87d4c90920656601209ca9251f305210e95347064c107ca0941f4b52487042134)
private def box152 : Box := ((79,⟨[23, 73, 991, 8191, 18287],[1, 1],576473534881500969,60,18288⟩),PP77Packing.unpack 253 0x4700ff51c07fccc487e480bf6b300c4271387d007631424e39007c4e6007cc85010c852c7c950a38161f09a84c2829482733335a22690ccca248182ec1428805fe938bc994424827300f99e21f0240164840860490532713a0fe90cc28d120f99090c8feccccc504a42a51aac084909461a8114)
private def box153 : Box := ((79,⟨[127, 991, 8191, 20147],[1, 2],144119111262124671,58,20148⟩),PP77Packing.unpack 243 0x1f89ccc33003e859900c3491f49c0f9081810a0f89c32853045424ca1007fa5eb3559a0a324ce3e93a27141243e004911249cb35599508a51921f0f9240f9807c90c00a8549092b24c243204aa249272921e87d68f89d4a914aaa8a555612902c161f0021aaac09092604a2504)
private def box154 : Box := ((79,⟨[23, 73, 127, 8191, 17837],[1, 1],72059092454032443,57,17838⟩),PP77Packing.unpack 182 0x2ce93903e285604a003fc07fc0bfc0ffc13fc4e2f22c04e43209c3448041664849110532929520bd2f288a23e601f00f801a4549330415294a1389c861245acc827396001a143210c3e8fe3e0803e01a695503e155248a88554a)
private def box155 : Box := ((79,⟨[73, 127, 991, 8191, 35327],[1, 2],18447639677354778003,65,35328⟩),PP77Packing.unpack 158 0x13807fa3e8fa5e3f254825e610cac0911f515606551a00aac3e10924c092549209c85110152403e898211f2a4161505a3e93aa914c921f514854035586496929a46b13a94954114a6b48)
private def box156 : Box := ((79,⟨[991, 8831, 18541],[1, 2],1125935677024479,51,18542⟩),PP77Packing.unpack 138 0x138dcc3713eaa941f3220201f47c320190493a4e1f3021f0f8602210107ca030324219844b332109990440c867020f9324c3004e49265610a41204868)
private def box157 : Box := ((79,⟨[23, 127, 9343, 17837],[1, 1],1125940266543843,51,17838⟩),PP77Packing.unpack 299 0x7e64209cc084a301b87d00bc31f2124248049c27550ac086008f87c4e93a3e647c845531f26484e35504bc9207cd012665041394606664883e80910491272b8934b51f209c9207c248523eab21318048b0fad718132605ac88facc44932005661407c11810d6020fa998064c9348604819a3e612568f87cc51810f48447c4e001b01486b014)
private def box158 : Box := ((80,⟨[23, 73, 127, 7927],[1, 1, 2],35186933278647,46,7928⟩),PP77Packing.unpack 277 0x57c03fc07fc5e6647c3eaa39302708b0fc84388520008a187f1f521909215c0601f32a4a2a4c9c494554c0a921047c4e23e60a954c00d1f139024807c3e4a5548d627285191507c4e1f011f314e313a0faa524a40190207005fe482747c3e4cc551361f349c911f0f8619420c6054aa89114866b1381f33890800455dc49484e8c94100a)
private def box159 : Box := ((80,⟨[23, 73, 127, 991, 6143],[1, 2],9007524963229131,54,6144⟩),PP77Packing.unpack 271 0xfe274aa7884284f9794426ca90e427081f2007105e375223e4848a74cc0a0ad62800fd20fe0139ec314a555581205e18f92803e18014400ff01ff0fa4e4c81f14c3e2cb89099ec1f476221f0924248b0f87d2401f00480bfc0ffc13fcd68f9212120413a5e4c924d22542a492b0a17a532125193d0d0a8a040301792213aa3492102)
private def box160 : Box := ((80,⟨[73, 127, 991, 8831],[1, 2],562998201914349,50,8832⟩),PP77Packing.unpack 204 0x11c8e60619224bd1f380905e64d87121cb7413925209017a524179090212012a712640c3e0041389c47c3e40f823e1a8d1944871c049c5298007f89c4e939947c92214866308610842111a64c3f9610990843e1249c4a207d4a5208)
private def box161 : Box := ((81,⟨[23, 73, 127, 991],[1, 1, 2],4398921518751,43,992⟩),PP77Packing.unpack 251 0x4fc03fc07fcee05fe07fe09fe0bfe0dfe0ffe11fea387c3e27207c3e1d50210c92484143e803e612aa482749c82747c3d535411f2180422d1f00924c09092199984840851a2455254027fc2bfc2ffc3e939212054a02602701064aa033fc5e519ad1fc2865092101548837fc5e1dfe271787ccc3e7103061c1f210921050c9a304482328209d0182)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts :
  (((((((rowGood true box0 [] ∧ rowGood true box1 [box0]) ∧ (rowGood true box2 [] ∧ (rowGood true box3 [] ∧ rowGood true box4 [box3]))) ∧ ((rowGood true box5 [box4] ∧ rowGood true box6 []) ∧ (rowGood true box7 [] ∧ (rowGood true box8 [box1,box2] ∧ rowGood true box9 [])))) ∧ (((rowGood true box10 [] ∧ rowGood true box11 []) ∧ (rowGood true box12 [box10] ∧ (rowGood true box13 [] ∧ rowGood true box14 []))) ∧ ((rowGood true box15 [] ∧ rowGood true box16 []) ∧ (rowGood true box17 [] ∧ (rowGood true box18 [] ∧ rowGood true box19 []))))) ∧ ((((rowGood true box20 [] ∧ rowGood true box21 []) ∧ (rowGood true box22 [] ∧ (rowGood true box23 [box22,box21,box19,box20] ∧ rowGood true box24 []))) ∧ ((rowGood true box25 [] ∧ rowGood true box26 [box25,box24]) ∧ (rowGood true box27 [] ∧ (rowGood true box28 [box26,box27] ∧ rowGood true box29 [])))) ∧ (((rowGood true box30 [] ∧ rowGood true box31 [box30]) ∧ (rowGood true box32 [box29] ∧ (rowGood true box33 [box32,box31] ∧ rowGood true box34 []))) ∧ ((rowGood true box35 [] ∧ rowGood true box36 [box18]) ∧ (rowGood true box37 [box35] ∧ (rowGood true box38 [] ∧ rowGood true box39 [box23])))))) ∧ (((((rowGood true box40 [box34,box33] ∧ rowGood true box41 []) ∧ (rowGood true box42 [box17,box15,box16] ∧ (rowGood true box43 [] ∧ rowGood true box44 [box36,box39,box28,box40,box37,box38,box41]))) ∧ ((rowGood true box45 [] ∧ rowGood true box46 []) ∧ (rowGood true box47 [] ∧ (rowGood true box48 [] ∧ rowGood true box49 [box48])))) ∧ (((rowGood true box50 [box49] ∧ rowGood true box51 []) ∧ (rowGood true box52 [] ∧ (rowGood true box53 [] ∧ rowGood true box54 []))) ∧ ((rowGood true box55 [box54,box52,box53] ∧ rowGood true box56 [box50]) ∧ (rowGood true box57 [] ∧ (rowGood true box58 [] ∧ rowGood true box59 [box51]))))) ∧ ((((rowGood true box60 [] ∧ rowGood true box61 []) ∧ (rowGood true box62 [box60] ∧ (rowGood true box63 [] ∧ rowGood true box64 []))) ∧ ((rowGood true box65 [] ∧ rowGood true box66 [box63,box64,box62,box61,box65]) ∧ (rowGood true box67 [] ∧ (rowGood true box68 [box66] ∧ rowGood true box69 [])))) ∧ (((rowGood true box70 [] ∧ rowGood true box71 []) ∧ (rowGood true box72 [box70] ∧ (rowGood true box73 [] ∧ rowGood true box74 [box72,box71,box73]))) ∧ ((rowGood true box75 [] ∧ (rowGood true box76 [box75,box74] ∧ rowGood true box77 [box68,box67])) ∧ (rowGood true box78 [] ∧ (rowGood true box79 [] ∧ rowGood true box80 []))))))) ∧ ((((((rowGood true box81 [] ∧ rowGood true box82 [box80,box78,box79]) ∧ (rowGood true box83 [] ∧ (rowGood true box84 [box81] ∧ rowGood true box85 []))) ∧ ((rowGood true box86 [box85] ∧ rowGood true box87 []) ∧ (rowGood true box88 [box87] ∧ (rowGood true box89 [] ∧ rowGood true box90 [])))) ∧ (((rowGood true box91 [] ∧ rowGood true box92 [box91]) ∧ (rowGood true box93 [box90,box88,box89] ∧ (rowGood true box94 [box92] ∧ rowGood true box95 []))) ∧ ((rowGood true box96 [] ∧ rowGood true box97 []) ∧ (rowGood true box98 [box95,box96] ∧ (rowGood true box99 [] ∧ rowGood true box100 []))))) ∧ ((((rowGood true box101 [box100] ∧ rowGood true box102 []) ∧ (rowGood true box103 [] ∧ (rowGood true box104 [box103] ∧ rowGood true box105 []))) ∧ ((rowGood true box106 [box101,box102] ∧ rowGood true box107 []) ∧ (rowGood true box108 [box107] ∧ (rowGood true box109 [] ∧ rowGood true box110 [box109,box108])))) ∧ (((rowGood true box111 [] ∧ rowGood true box112 [box106,box104,box105,box111,box110]) ∧ (rowGood true box113 [] ∧ (rowGood true box114 [box93,box94] ∧ rowGood true box115 [box98,box97,box99]))) ∧ ((rowGood true box116 [box113,box114,box115,box112] ∧ rowGood true box117 [box86]) ∧ (rowGood true box118 [] ∧ (rowGood true box119 [box117,box118,box116] ∧ rowGood true box120 [])))))) ∧ (((((rowGood true box121 [] ∧ rowGood true box122 []) ∧ (rowGood true box123 [] ∧ (rowGood true box124 [] ∧ rowGood true box125 [box124,box123]))) ∧ ((rowGood true box126 [] ∧ rowGood true box127 [box126,box122,box125]) ∧ (rowGood true box128 [] ∧ (rowGood true box129 [] ∧ rowGood true box130 [box128,box129])))) ∧ (((rowGood true box131 [] ∧ rowGood true box132 []) ∧ (rowGood true box133 [] ∧ (rowGood true box134 [] ∧ rowGood true box135 [box132,box130,box131]))) ∧ ((rowGood true box136 [box135,box134,box133] ∧ rowGood true box137 [box82,box83,box84]) ∧ (rowGood true box138 [] ∧ (rowGood true box139 [] ∧ rowGood true box140 [box139]))))) ∧ ((((rowGood true box141 [] ∧ rowGood true box142 []) ∧ (rowGood true box143 [box142] ∧ (rowGood true box144 [box141] ∧ rowGood true box145 [box143]))) ∧ ((rowGood true box146 [] ∧ rowGood true box147 []) ∧ (rowGood true box148 [box14,box45,box42,box44,box47,box46,box43] ∧ (rowGood true box149 [box137,box119,box121,box120,box127,box136] ∧ rowGood true box150 [])))) ∧ (((rowGood true box151 [box140] ∧ rowGood true box152 [box77,box69,box76]) ∧ (rowGood true box153 [box138] ∧ (rowGood true box154 [box57,box58,box56,box59,box55] ∧ rowGood true box155 [box147]))) ∧ ((rowGood true box156 [] ∧ (rowGood true box157 [] ∧ rowGood true box158 [box11,box12,box13])) ∧ (rowGood true box159 [box9,box6,box8,box5,box7] ∧ (rowGood true box160 [box156] ∧ rowGood true box161 [box159,box158,box148,box154,box152,box149,box153,box151,box150,box146,box144,box145,box155,box160,box157])))))))) :=
  ⟨⟨⟨⟨⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩⟩⟩⟩

private def ticket0 : Ticket true := giveRows box0 [] facts.1.1.1.1.1.1.1
private def ticket1 : Ticket true := giveRows box1 [ticket0] facts.1.1.1.1.1.1.2
private def ticket2 : Ticket true := giveRows box2 [] facts.1.1.1.1.1.2.1
private def ticket3 : Ticket true := giveRows box3 [] facts.1.1.1.1.1.2.2.1
private def ticket4 : Ticket true := giveRows box4 [ticket3] facts.1.1.1.1.1.2.2.2
private def ticket5 : Ticket true := giveRows box5 [ticket4] facts.1.1.1.1.2.1.1
private def ticket6 : Ticket true := giveRows box6 [] facts.1.1.1.1.2.1.2
private def ticket7 : Ticket true := giveRows box7 [] facts.1.1.1.1.2.2.1
private def ticket8 : Ticket true := giveRows box8 [ticket1,ticket2] facts.1.1.1.1.2.2.2.1
private def ticket9 : Ticket true := giveRows box9 [] facts.1.1.1.1.2.2.2.2
private def ticket10 : Ticket true := giveRows box10 [] facts.1.1.1.2.1.1.1
private def ticket11 : Ticket true := giveRows box11 [] facts.1.1.1.2.1.1.2
private def ticket12 : Ticket true := giveRows box12 [ticket10] facts.1.1.1.2.1.2.1
private def ticket13 : Ticket true := giveRows box13 [] facts.1.1.1.2.1.2.2.1
private def ticket14 : Ticket true := giveRows box14 [] facts.1.1.1.2.1.2.2.2
private def ticket15 : Ticket true := giveRows box15 [] facts.1.1.1.2.2.1.1
private def ticket16 : Ticket true := giveRows box16 [] facts.1.1.1.2.2.1.2
private def ticket17 : Ticket true := giveRows box17 [] facts.1.1.1.2.2.2.1
private def ticket18 : Ticket true := giveRows box18 [] facts.1.1.1.2.2.2.2.1
private def ticket19 : Ticket true := giveRows box19 [] facts.1.1.1.2.2.2.2.2
private def ticket20 : Ticket true := giveRows box20 [] facts.1.1.2.1.1.1.1
private def ticket21 : Ticket true := giveRows box21 [] facts.1.1.2.1.1.1.2
private def ticket22 : Ticket true := giveRows box22 [] facts.1.1.2.1.1.2.1
private def ticket23 : Ticket true := giveRows box23 [ticket22,ticket21,ticket19,ticket20] facts.1.1.2.1.1.2.2.1
private def ticket24 : Ticket true := giveRows box24 [] facts.1.1.2.1.1.2.2.2
private def ticket25 : Ticket true := giveRows box25 [] facts.1.1.2.1.2.1.1
private def ticket26 : Ticket true := giveRows box26 [ticket25,ticket24] facts.1.1.2.1.2.1.2
private def ticket27 : Ticket true := giveRows box27 [] facts.1.1.2.1.2.2.1
private def ticket28 : Ticket true := giveRows box28 [ticket26,ticket27] facts.1.1.2.1.2.2.2.1
private def ticket29 : Ticket true := giveRows box29 [] facts.1.1.2.1.2.2.2.2
private def ticket30 : Ticket true := giveRows box30 [] facts.1.1.2.2.1.1.1
private def ticket31 : Ticket true := giveRows box31 [ticket30] facts.1.1.2.2.1.1.2
private def ticket32 : Ticket true := giveRows box32 [ticket29] facts.1.1.2.2.1.2.1
private def ticket33 : Ticket true := giveRows box33 [ticket32,ticket31] facts.1.1.2.2.1.2.2.1
private def ticket34 : Ticket true := giveRows box34 [] facts.1.1.2.2.1.2.2.2
private def ticket35 : Ticket true := giveRows box35 [] facts.1.1.2.2.2.1.1
private def ticket36 : Ticket true := giveRows box36 [ticket18] facts.1.1.2.2.2.1.2
private def ticket37 : Ticket true := giveRows box37 [ticket35] facts.1.1.2.2.2.2.1
private def ticket38 : Ticket true := giveRows box38 [] facts.1.1.2.2.2.2.2.1
private def ticket39 : Ticket true := giveRows box39 [ticket23] facts.1.1.2.2.2.2.2.2
private def ticket40 : Ticket true := giveRows box40 [ticket34,ticket33] facts.1.2.1.1.1.1.1
private def ticket41 : Ticket true := giveRows box41 [] facts.1.2.1.1.1.1.2
private def ticket42 : Ticket true := giveRows box42 [ticket17,ticket15,ticket16] facts.1.2.1.1.1.2.1
private def ticket43 : Ticket true := giveRows box43 [] facts.1.2.1.1.1.2.2.1
private def ticket44 : Ticket true := giveRows box44 [ticket36,ticket39,ticket28,ticket40,ticket37,ticket38,ticket41] facts.1.2.1.1.1.2.2.2
private def ticket45 : Ticket true := giveRows box45 [] facts.1.2.1.1.2.1.1
private def ticket46 : Ticket true := giveRows box46 [] facts.1.2.1.1.2.1.2
private def ticket47 : Ticket true := giveRows box47 [] facts.1.2.1.1.2.2.1
private def ticket48 : Ticket true := giveRows box48 [] facts.1.2.1.1.2.2.2.1
private def ticket49 : Ticket true := giveRows box49 [ticket48] facts.1.2.1.1.2.2.2.2
private def ticket50 : Ticket true := giveRows box50 [ticket49] facts.1.2.1.2.1.1.1
private def ticket51 : Ticket true := giveRows box51 [] facts.1.2.1.2.1.1.2
private def ticket52 : Ticket true := giveRows box52 [] facts.1.2.1.2.1.2.1
private def ticket53 : Ticket true := giveRows box53 [] facts.1.2.1.2.1.2.2.1
private def ticket54 : Ticket true := giveRows box54 [] facts.1.2.1.2.1.2.2.2
private def ticket55 : Ticket true := giveRows box55 [ticket54,ticket52,ticket53] facts.1.2.1.2.2.1.1
private def ticket56 : Ticket true := giveRows box56 [ticket50] facts.1.2.1.2.2.1.2
private def ticket57 : Ticket true := giveRows box57 [] facts.1.2.1.2.2.2.1
private def ticket58 : Ticket true := giveRows box58 [] facts.1.2.1.2.2.2.2.1
private def ticket59 : Ticket true := giveRows box59 [ticket51] facts.1.2.1.2.2.2.2.2
private def ticket60 : Ticket true := giveRows box60 [] facts.1.2.2.1.1.1.1
private def ticket61 : Ticket true := giveRows box61 [] facts.1.2.2.1.1.1.2
private def ticket62 : Ticket true := giveRows box62 [ticket60] facts.1.2.2.1.1.2.1
private def ticket63 : Ticket true := giveRows box63 [] facts.1.2.2.1.1.2.2.1
private def ticket64 : Ticket true := giveRows box64 [] facts.1.2.2.1.1.2.2.2
private def ticket65 : Ticket true := giveRows box65 [] facts.1.2.2.1.2.1.1
private def ticket66 : Ticket true := giveRows box66 [ticket63,ticket64,ticket62,ticket61,ticket65] facts.1.2.2.1.2.1.2
private def ticket67 : Ticket true := giveRows box67 [] facts.1.2.2.1.2.2.1
private def ticket68 : Ticket true := giveRows box68 [ticket66] facts.1.2.2.1.2.2.2.1
private def ticket69 : Ticket true := giveRows box69 [] facts.1.2.2.1.2.2.2.2
private def ticket70 : Ticket true := giveRows box70 [] facts.1.2.2.2.1.1.1
private def ticket71 : Ticket true := giveRows box71 [] facts.1.2.2.2.1.1.2
private def ticket72 : Ticket true := giveRows box72 [ticket70] facts.1.2.2.2.1.2.1
private def ticket73 : Ticket true := giveRows box73 [] facts.1.2.2.2.1.2.2.1
private def ticket74 : Ticket true := giveRows box74 [ticket72,ticket71,ticket73] facts.1.2.2.2.1.2.2.2
private def ticket75 : Ticket true := giveRows box75 [] facts.1.2.2.2.2.1.1
private def ticket76 : Ticket true := giveRows box76 [ticket75,ticket74] facts.1.2.2.2.2.1.2.1
private def ticket77 : Ticket true := giveRows box77 [ticket68,ticket67] facts.1.2.2.2.2.1.2.2
private def ticket78 : Ticket true := giveRows box78 [] facts.1.2.2.2.2.2.1
private def ticket79 : Ticket true := giveRows box79 [] facts.1.2.2.2.2.2.2.1
private def ticket80 : Ticket true := giveRows box80 [] facts.1.2.2.2.2.2.2.2
private def ticket81 : Ticket true := giveRows box81 [] facts.2.1.1.1.1.1.1
private def ticket82 : Ticket true := giveRows box82 [ticket80,ticket78,ticket79] facts.2.1.1.1.1.1.2
private def ticket83 : Ticket true := giveRows box83 [] facts.2.1.1.1.1.2.1
private def ticket84 : Ticket true := giveRows box84 [ticket81] facts.2.1.1.1.1.2.2.1
private def ticket85 : Ticket true := giveRows box85 [] facts.2.1.1.1.1.2.2.2
private def ticket86 : Ticket true := giveRows box86 [ticket85] facts.2.1.1.1.2.1.1
private def ticket87 : Ticket true := giveRows box87 [] facts.2.1.1.1.2.1.2
private def ticket88 : Ticket true := giveRows box88 [ticket87] facts.2.1.1.1.2.2.1
private def ticket89 : Ticket true := giveRows box89 [] facts.2.1.1.1.2.2.2.1
private def ticket90 : Ticket true := giveRows box90 [] facts.2.1.1.1.2.2.2.2
private def ticket91 : Ticket true := giveRows box91 [] facts.2.1.1.2.1.1.1
private def ticket92 : Ticket true := giveRows box92 [ticket91] facts.2.1.1.2.1.1.2
private def ticket93 : Ticket true := giveRows box93 [ticket90,ticket88,ticket89] facts.2.1.1.2.1.2.1
private def ticket94 : Ticket true := giveRows box94 [ticket92] facts.2.1.1.2.1.2.2.1
private def ticket95 : Ticket true := giveRows box95 [] facts.2.1.1.2.1.2.2.2
private def ticket96 : Ticket true := giveRows box96 [] facts.2.1.1.2.2.1.1
private def ticket97 : Ticket true := giveRows box97 [] facts.2.1.1.2.2.1.2
private def ticket98 : Ticket true := giveRows box98 [ticket95,ticket96] facts.2.1.1.2.2.2.1
private def ticket99 : Ticket true := giveRows box99 [] facts.2.1.1.2.2.2.2.1
private def ticket100 : Ticket true := giveRows box100 [] facts.2.1.1.2.2.2.2.2
private def ticket101 : Ticket true := giveRows box101 [ticket100] facts.2.1.2.1.1.1.1
private def ticket102 : Ticket true := giveRows box102 [] facts.2.1.2.1.1.1.2
private def ticket103 : Ticket true := giveRows box103 [] facts.2.1.2.1.1.2.1
private def ticket104 : Ticket true := giveRows box104 [ticket103] facts.2.1.2.1.1.2.2.1
private def ticket105 : Ticket true := giveRows box105 [] facts.2.1.2.1.1.2.2.2
private def ticket106 : Ticket true := giveRows box106 [ticket101,ticket102] facts.2.1.2.1.2.1.1
private def ticket107 : Ticket true := giveRows box107 [] facts.2.1.2.1.2.1.2
private def ticket108 : Ticket true := giveRows box108 [ticket107] facts.2.1.2.1.2.2.1
private def ticket109 : Ticket true := giveRows box109 [] facts.2.1.2.1.2.2.2.1
private def ticket110 : Ticket true := giveRows box110 [ticket109,ticket108] facts.2.1.2.1.2.2.2.2
private def ticket111 : Ticket true := giveRows box111 [] facts.2.1.2.2.1.1.1
private def ticket112 : Ticket true := giveRows box112 [ticket106,ticket104,ticket105,ticket111,ticket110] facts.2.1.2.2.1.1.2
private def ticket113 : Ticket true := giveRows box113 [] facts.2.1.2.2.1.2.1
private def ticket114 : Ticket true := giveRows box114 [ticket93,ticket94] facts.2.1.2.2.1.2.2.1
private def ticket115 : Ticket true := giveRows box115 [ticket98,ticket97,ticket99] facts.2.1.2.2.1.2.2.2
private def ticket116 : Ticket true := giveRows box116 [ticket113,ticket114,ticket115,ticket112] facts.2.1.2.2.2.1.1
private def ticket117 : Ticket true := giveRows box117 [ticket86] facts.2.1.2.2.2.1.2
private def ticket118 : Ticket true := giveRows box118 [] facts.2.1.2.2.2.2.1
private def ticket119 : Ticket true := giveRows box119 [ticket117,ticket118,ticket116] facts.2.1.2.2.2.2.2.1
private def ticket120 : Ticket true := giveRows box120 [] facts.2.1.2.2.2.2.2.2
private def ticket121 : Ticket true := giveRows box121 [] facts.2.2.1.1.1.1.1
private def ticket122 : Ticket true := giveRows box122 [] facts.2.2.1.1.1.1.2
private def ticket123 : Ticket true := giveRows box123 [] facts.2.2.1.1.1.2.1
private def ticket124 : Ticket true := giveRows box124 [] facts.2.2.1.1.1.2.2.1
private def ticket125 : Ticket true := giveRows box125 [ticket124,ticket123] facts.2.2.1.1.1.2.2.2
private def ticket126 : Ticket true := giveRows box126 [] facts.2.2.1.1.2.1.1
private def ticket127 : Ticket true := giveRows box127 [ticket126,ticket122,ticket125] facts.2.2.1.1.2.1.2
private def ticket128 : Ticket true := giveRows box128 [] facts.2.2.1.1.2.2.1
private def ticket129 : Ticket true := giveRows box129 [] facts.2.2.1.1.2.2.2.1
private def ticket130 : Ticket true := giveRows box130 [ticket128,ticket129] facts.2.2.1.1.2.2.2.2
private def ticket131 : Ticket true := giveRows box131 [] facts.2.2.1.2.1.1.1
private def ticket132 : Ticket true := giveRows box132 [] facts.2.2.1.2.1.1.2
private def ticket133 : Ticket true := giveRows box133 [] facts.2.2.1.2.1.2.1
private def ticket134 : Ticket true := giveRows box134 [] facts.2.2.1.2.1.2.2.1
private def ticket135 : Ticket true := giveRows box135 [ticket132,ticket130,ticket131] facts.2.2.1.2.1.2.2.2
private def ticket136 : Ticket true := giveRows box136 [ticket135,ticket134,ticket133] facts.2.2.1.2.2.1.1
private def ticket137 : Ticket true := giveRows box137 [ticket82,ticket83,ticket84] facts.2.2.1.2.2.1.2
private def ticket138 : Ticket true := giveRows box138 [] facts.2.2.1.2.2.2.1
private def ticket139 : Ticket true := giveRows box139 [] facts.2.2.1.2.2.2.2.1
private def ticket140 : Ticket true := giveRows box140 [ticket139] facts.2.2.1.2.2.2.2.2
private def ticket141 : Ticket true := giveRows box141 [] facts.2.2.2.1.1.1.1
private def ticket142 : Ticket true := giveRows box142 [] facts.2.2.2.1.1.1.2
private def ticket143 : Ticket true := giveRows box143 [ticket142] facts.2.2.2.1.1.2.1
private def ticket144 : Ticket true := giveRows box144 [ticket141] facts.2.2.2.1.1.2.2.1
private def ticket145 : Ticket true := giveRows box145 [ticket143] facts.2.2.2.1.1.2.2.2
private def ticket146 : Ticket true := giveRows box146 [] facts.2.2.2.1.2.1.1
private def ticket147 : Ticket true := giveRows box147 [] facts.2.2.2.1.2.1.2
private def ticket148 : Ticket true := giveRows box148 [ticket14,ticket45,ticket42,ticket44,ticket47,ticket46,ticket43] facts.2.2.2.1.2.2.1
private def ticket149 : Ticket true := giveRows box149 [ticket137,ticket119,ticket121,ticket120,ticket127,ticket136] facts.2.2.2.1.2.2.2.1
private def ticket150 : Ticket true := giveRows box150 [] facts.2.2.2.1.2.2.2.2
private def ticket151 : Ticket true := giveRows box151 [ticket140] facts.2.2.2.2.1.1.1
private def ticket152 : Ticket true := giveRows box152 [ticket77,ticket69,ticket76] facts.2.2.2.2.1.1.2
private def ticket153 : Ticket true := giveRows box153 [ticket138] facts.2.2.2.2.1.2.1
private def ticket154 : Ticket true := giveRows box154 [ticket57,ticket58,ticket56,ticket59,ticket55] facts.2.2.2.2.1.2.2.1
private def ticket155 : Ticket true := giveRows box155 [ticket147] facts.2.2.2.2.1.2.2.2
private def ticket156 : Ticket true := giveRows box156 [] facts.2.2.2.2.2.1.1
private def ticket157 : Ticket true := giveRows box157 [] facts.2.2.2.2.2.1.2.1
private def ticket158 : Ticket true := giveRows box158 [ticket11,ticket12,ticket13] facts.2.2.2.2.2.1.2.2
private def ticket159 : Ticket true := giveRows box159 [ticket9,ticket6,ticket8,ticket5,ticket7] facts.2.2.2.2.2.2.1
private def ticket160 : Ticket true := giveRows box160 [ticket156] facts.2.2.2.2.2.2.2.1
private def ticket161 : Ticket true := giveRows box161 [ticket159,ticket158,ticket148,ticket154,ticket152,ticket149,ticket153,ticket151,ticket150,ticket146,ticket144,ticket145,ticket155,ticket160,ticket157] facts.2.2.2.2.2.2.2.2

theorem checked0 : Closed true (81,(⟨[23, 73, 127, 991],[1, 1, 2],4398921518751,43,992⟩ : Node)) := ticket161.property
end PP77TwoOneOne

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H3_R1_H4_R1.H2 :=
  PP77TwoOneOne.uniform991 PP77TwoOneOne.checked0
