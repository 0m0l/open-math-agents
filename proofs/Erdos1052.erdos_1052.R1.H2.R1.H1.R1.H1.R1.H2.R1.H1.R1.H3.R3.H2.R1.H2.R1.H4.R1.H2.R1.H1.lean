import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H4_R1_H2_R1

/-! Verify the least-prime classification after cancelling 47 in the four-unit reduction of PR 91924. -/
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

private theorem parent_possible {a s S p} (r : Realizes side a s S) (hp : p∈S) :
    parentReject p=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rcases Bool.or_eq_true_iff.mp h with fixed|bad
  · have incl : (excluded true).toFinset ⊆ (excluded side).toFinset := by cases side <;> decide
    exact Finset.disjoint_left.mp r.fixed (incl (List.mem_toFinset.mpr (List.contains_iff_mem.mp fixed))) hp
  · exact excludesComposite_sound bad (r.state.future _ hp).1

theorem edge_mult {a s S r p} (st : Realizes side a s S) (en : enabled s=true)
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

/-! Fast kernel evaluators for the candidate catalogue. Each recurses directly on `Nat`/`List`, branches
with `Bool.rec` and uses the raw `Nat` operations; `pool_eq` proves the result equal to `choicesWith hints`,
so `useExact` keeps the soundness bridge unchanged. -/
namespace OMA.FastPool
open ElevenCensusReplay ElevenParentRapid.GuidedFull

theorem brec_eq {α : Sort _} (c : Bool) (x y : α) :
    @Bool.rec (fun _ => α) y x c = if c = true then x else y := by cases c <;> rfl

def appF (xs ys : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) ys (fun x _ ih => x :: ih) xs
theorem appF_eq (xs ys : List Nat) : appF xs ys = xs ++ ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (x :: ·) ih

def flatF (f : Nat → List Nat) (xs : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun x _ ih => appF (f x) ih) xs

def dblF (Q : Nat → Bool) (H : Nat) (fuel : Nat) : Nat → List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun _ ih z => @Bool.rec (fun _ => List Nat) []
       (@Bool.rec (fun _ => List Nat) (ih (Nat.mul 2 z)) (Nat.sub z 1 :: ih (Nat.mul 2 z)) (Q (Nat.sub z 1)))
       (Nat.ble z H)) fuel

theorem dblF_eq (Q : Nat → Bool) (H fuel z : Nat) :
    dblF Q H fuel z = ((Core243Event.doubles H fuel z).map (fun z => z-1)).filter Q := by
  induction fuel generalizing z with
  | zero => rfl
  | succ k ih =>
    have e : dblF Q H (k+1) z = @Bool.rec (fun _ => List Nat) []
       (@Bool.rec (fun _ => List Nat) (dblF Q H k (2*z)) ((z-1) :: dblF Q H k (2*z)) (Q (z-1)))
       (Nat.ble z H) := rfl
    rw [e, Core243Event.doubles, brec_eq, brec_eq, ih]
    by_cases h : z ≤ H
    · simp only [Nat.ble_eq, h, if_true, List.map_cons, List.filter_cons]
    · simp [Nat.ble_eq, h]

def mapMulF (H c : Nat) (xs : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) []
    (fun d _ ih => @Bool.rec (fun _ => List Nat) ih (Nat.mul c d :: ih) (Nat.ble (Nat.mul c d) H)) xs
theorem mapMulF_eq (H c : Nat) (xs : List Nat) :
    mapMulF H c xs = (xs.map (fun d => c*d)).filter (fun d => decide (d ≤ H)) := by
  induction xs with
  | nil => rfl
  | cons d ds ih =>
    have e : mapMulF H c (d::ds) = @Bool.rec (fun _ => List Nat) (mapMulF H c ds)
        (c*d :: mapMulF H c ds) (Nat.ble (c*d) H) := rfl
    rw [e, brec_eq, ih]
    by_cases h : c*d ≤ H <;> simp [Nat.ble_eq, h, List.filter_cons]

def productsF (H : Nat) (xs : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) (@Bool.rec (fun _ => List Nat) [] [1] (Nat.ble 1 H))
    (fun c _ rest => appF rest (mapMulF H c rest)) xs
theorem productsF_eq (H : Nat) (xs : List Nat) : productsF H xs = Core243Event.products H xs := by
  induction xs with
  | nil =>
    have e : productsF H [] = @Bool.rec (fun _ => List Nat) [] [1] (Nat.ble 1 H) := rfl
    rw [e, brec_eq, Core243Event.products]
    by_cases h : 1 ≤ H <;> simp [Nat.ble_eq, h]
  | cons c cs ih =>
    have e : productsF H (c::cs) = appF (productsF H cs) (mapMulF H c (productsF H cs)) := rfl
    rw [e, appF_eq, mapMulF_eq, ih, Core243Event.products]

def divRF (p a : Nat) : Bool :=
  Nat.ble 2 a && Nat.ble (Nat.add a 1) p && Nat.beq (Nat.mod p a) 0
def trialF (p : Nat) : Bool :=
  divRF p 2 || divRF p 3 || divRF p 5 || divRF p 7 || divRF p 11 || divRF p 13 || divRF p 17 ||
  divRF p 19 || divRF p 23 || divRF p 29 || divRF p 31 || divRF p 37 || divRF p 41 || divRF p 43 ||
  divRF p 47 || divRF p 53
theorem divRF_eq (p a : Nat) : divRF p a = Core243Event.divisorReject p a := by
  unfold divRF Core243Event.divisorReject
  rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, decide_eq_true_eq]
  show (2 ≤ a ∧ a+1 ≤ p) ∧ p % a = 0 ↔ _
  omega
theorem trialF_eq (p : Nat) : trialF p = Core243Event.trialReject p := by
  simp only [trialF, divRF_eq, Core243Event.trialReject, Core243Event.trialBases, List.any_cons,
    List.any_nil, Bool.or_false, Bool.or_assoc]

def modPowF (m a fuel : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => Nat.mod 1 m)
    (fun _ ih e => @Bool.rec (fun _ => Nat)
      ((fun r => Nat.mod (Nat.mul (Nat.mul r r) (Nat.pow a (Nat.mod e 2))) m) (ih (Nat.div e 2)))
      (Nat.mod 1 m) (Nat.beq e 0)) fuel
theorem modPowF_eq (m a fuel e : Nat) : modPowF m a fuel e = Core243Event.modPow m a fuel e := by
  induction fuel generalizing e with
  | zero => rfl
  | succ k ih =>
    have h : modPowF m a (k+1) e = @Bool.rec (fun _ => Nat)
      ((modPowF m a k (e/2) * modPowF m a k (e/2) * a^(e%2)) % m) (1 % m) (Nat.beq e 0) := rfl
    rw [h, brec_eq, ih, Core243Event.modPow]
    by_cases he : e = 0 <;> simp [he, Nat.beq_eq]

def fermatF (fuel p a : Nat) : Bool :=
  (Nat.ble 2 a && Nat.ble (Nat.add a 1) p && Nat.ble p (Nat.pow 2 fuel)) &&
    !(Nat.beq (modPowF p a fuel (Nat.sub p 1)) 1)
theorem fermatF_eq (fuel p a : Nat) : fermatF fuel p a = Core243Event.fermatReject fuel p a := by
  unfold fermatF Core243Event.fermatReject
  rw [modPowF_eq]
  congr 1
  · rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq]
    show (2 ≤ a ∧ a+1 ≤ p) ∧ p ≤ 2^fuel ↔ _
    omega
  · congr 1
    rw [Bool.eq_iff_iff]; simp [Nat.beq_eq]

def compF (p : Nat) : Bool := trialF p || fermatF 128 p 2 || fermatF 128 p 3
theorem compF_eq (p : Nat) : compF p = excludesComposite p := by
  simp only [compF, excludesComposite, trialF_eq, fermatF_eq]

def valF (p fuel : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ ih n => @Bool.rec (fun _ => Nat) 0 (Nat.add 1 (ih (Nat.div n p))) (Nat.beq (Nat.mod n p) 0)) fuel
theorem valF_eq (p fuel n : Nat) : valF p fuel n = valuation p fuel n := by
  induction fuel generalizing n with
  | zero => rfl
  | succ k ih =>
    have h : valF p (k+1) n = @Bool.rec (fun _ => Nat) 0 (1 + valF p k (n/p)) (Nat.beq (n%p) 0) := rfl
    rw [h, brec_eq, ih, valuation]
    by_cases hn : n % p = 0 <;> simp [hn, Nat.beq_eq]

def memF (x : Nat) (xs : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a _ ih => Nat.beq x a || ih) xs
theorem memF_eq (x : Nat) (xs : List Nat) : memF x xs = xs.contains x := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have h : memF x (a::as) = (Nat.beq x a || memF x as) := rfl
    rw [h, ih, List.contains_cons]
    congr 1
    rw [Bool.eq_iff_iff]; simp [Nat.beq_eq]

def acceptF (side : Bool) (parts : List Nat) (p : Nat) : Bool :=
  !memF p (excluded side) &&
    (Nat.beq (valF 3 128 (Nat.add p 1)) 0 || memF (valF 3 128 (Nat.add p 1)) parts) && !compF p
theorem acceptF_eq (side : Bool) (parts : List Nat) (p : Nat) :
    acceptF side parts p = (!(excluded side).contains p && validShape parts p && !hintedReject hints p) := by
  have v : validShape parts p = (Nat.beq (valF 3 128 (p+1)) 0 || memF (valF 3 128 (p+1)) parts) := by
    unfold validShape
    rw [valF_eq, memF_eq]
    congr 1
    rw [Bool.eq_iff_iff]; simp [Nat.beq_eq]
  have r : hintedReject hints p = compF p := by rw [compF_eq]; rfl
  rw [v, r, ← memF_eq]; rfl

def keepF (side : Bool) (parts : List Nat) (lo hi : Nat) (p : Nat) : Bool :=
  Nat.ble (Nat.add lo 1) p && Nat.ble p hi && acceptF side parts p

def insF (e : Nat) (xs : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [e]
    (fun b bs ih => @Bool.rec (fun _ => List Nat) (b :: ih) (e :: b :: bs) (Nat.ble e b)) xs
def sortF (xs : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun a _ ih => insF a ih) xs
theorem insF_eq (e : Nat) (xs : List Nat) : insF e xs = xs.orderedInsert (· ≤ ·) e := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    have h : insF e (b::bs) = @Bool.rec (fun _ => List Nat) (b :: insF e bs) (e :: b :: bs) (Nat.ble e b) := rfl
    rw [h, brec_eq, ih, List.orderedInsert_cons]
    by_cases hb : e ≤ b <;> simp [hb, Nat.ble_eq]
theorem sortF_eq (xs : List Nat) : sortF xs = xs.insertionSort (· ≤ ·) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have h : sortF (a::as) = insF a (sortF as) := rfl
    rw [h, ih, insF_eq, List.insertionSort_cons]

def poolF (side : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  sortF (flatF (fun d => flatF (fun j => dblF (keepF side s.parts (lo - 1) hi) (hi + 1) 128
      (2*(3^j*d))) (List.range (s.parts.sum + 1)))
    (productsF (hi + 1) s.openPrimes))

private theorem flat_filter (f : Nat → List Nat) (Q : Nat → Bool) (g : Nat → List Nat)
    (hg : ∀ x, g x = ((f x).map (fun z => z-1)).filter Q) (xs : List Nat) :
    flatF g xs = ((xs.flatMap f).map (fun z => z-1)).filter Q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h : flatF g (x::xs) = appF (g x) (flatF g xs) := rfl
    rw [h, appF_eq, ih, hg, List.flatMap_cons, List.map_append, List.filter_append]

theorem pool_eq (side : Bool) (s : Node) (lo hi : Nat) :
    poolF side s lo hi = choicesWith hints side s lo hi := by
  unfold poolF choicesWith Core243Event.candidates Core243Event.shifts
  simp only []
  rw [sortF_eq, productsF_eq, List.filter_filter]
  congr 1
  rw [flat_filter _ (keepF side s.parts (lo-1) hi) _
    (fun d => flat_filter _ _ _ (fun j => dblF_eq _ _ _ _) _)]
  congr 1
  funext p
  unfold keepF
  rw [acceptF_eq, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq]
  show ((lo - 1 + 1 ≤ p ∧ p ≤ hi) ∧ _) ↔ (_ ∧ (lo - 1 < p ∧ p ≤ hi))
  constructor
  · rintro ⟨⟨a, b⟩, c⟩; exact ⟨c, by omega, b⟩
  · rintro ⟨c, a, b⟩; exact ⟨⟨by omega, b⟩, c⟩

end OMA.FastPool

/-! After cancelling 47 in the split of PR 91924, the next minimum is one of
751, 887 and 991. We check a finite prefix at the new state and exclude the
other roots by the certified prime-forest method of PR 67114. -/
namespace OMA.ElevenAfter47
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenGuidedFullChunks
def origin : Node := ⟨[23,31,37,47],[1,1,1],8603714673,34,48⟩

private theorem counts111 {S : Finset ℕ} (total : ∑ r ∈ S,cost r = 3)
    (small : ∀r∈S,cost r≤1) (j : ℕ) (hj : 0<j) :
    ([1,1,1] : List ℕ).count j = count S j := by
  have large (k : ℕ) (hk : 1<k) : count S k=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r hr
    obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hr
    exact (Nat.not_lt_of_ge (small r mem)) (by simpa only [eq] using hk)
  have h := (partition_value S (fun r hr => (small r hr).trans (by decide))).trans total
  change count S 1 + 2*count S 2 + 3*count S 3 + 4*count S 4 + 5*count S 5=3 at h
  rw [large 2 (by decide),large 3 (by decide),large 4 (by decide),large 5 (by decide)] at h
  by_cases one : j=1
  · subst j
    have ones : count S 1=3 := by omega
    rw [ones]; decide
  rw [large j (by omega)]
  simp [Ne.symm one]

private theorem realize {a : ℕ} {S : Finset ℕ}
    (pr : ∀r∈S,47<r ∧ r.Prime ∧ r≠2 ∧ r∉({3,5,7,11,17,19,37,43,67,83,257,331,661}:Finset ℕ))
    (bal : (2^a+1)*2^34*(∏r∈S,(r+1))=2^(a+1)*8603714673*(∏r∈S,r))
    (no : ∀r∈S,¬257∣r+1) (sum : ∑r∈S,cost r=3)
    (small : ∀r∈S,cost r≤1) : Realizes true a origin S := by
  have disj : Disjoint ([23,31,37,47]:List ℕ).toFinset S := by
    apply Finset.disjoint_left.mpr
    intro q old mem
    have sub : q=23 ∨ q=31 ∨ q=37 ∨ q=47 := by simpa using old
    have := (pr q mem).1
    omega
  have den : denominator 3 ([23,31,37,47]:List ℕ).toFinset=8603714673 := by decide
  have state : State a 34 3 ([23,31,37,47]:List ℕ).toFinset S :=
    ⟨by decide,fun q h=>⟨(pr q h).2.1, by have := (pr q h).1; omega⟩,
      disj,no,sum,by simpa only [den] using bal⟩
  refine ⟨state,den.symm,by decide,by decide,counts111 sum small,by decide,
    fun q h=>by have := (pr q h).1; change 48 ≤ q; omega,?_,by decide⟩
  exact Finset.disjoint_left.mpr (fun {q} old h=>(pr q h).2.2.2
    ((show (excluded true).toFinset⊆({3,5,7,11,17,19,37,43,67,83,257,331,661}:Finset ℕ) by decide) old))

private def ex743_16_w : Tree := unpack 31 0x4083041430a104042001420b085042001610b0840020414208005042001c00c0050820410208085802c210108005002c0160
private def ex743_16_p : Point := (77,⟨[47,743,8191,14207,35327],[],36894859407601044503,66,35328⟩)
private def ex743_17_w : Tree := unpack 36 0x3284042821410c001940861010a001802801600a0010c10410008000000000a00218504002101000010c0c414003084002000410000100280140
private def ex743_17_p : Point := (71,⟨[34591,56827,190207,262111,524287,4194271],[1],166153519448082642866710925962676463,118,4194272⟩)
private def ex743_18_w : Tree := unpack 41 0x6502101102021410a001082820010a00108082041080020028010002184001c0100022858003e0440a0000c084160020840020010000084002001000500400200100
private def ex743_18_p : Point := (73,⟨[34591,56827,131071,190207,262111],[1],9903542755594761378308446449,94,262112⟩)
private def ex743_19_w : Tree := unpack 61 0x4402200080001010b0001008a14000f82902821010a085043800440020500280100020040020010002104002001000a00104200140021000808614003084002000000508400082100021010000404102104000c004108000002821600210500080100
private def ex743_19_p : Point := (77,⟨[743,8191,14207,34591],[1],2305927324170099051,62,34592⟩)
private def ex743_20_w : Tree := unpack 33 0x102022040420210108105843021010000000006140081040030014108085000c4102000058000214008085002c21410a08584202160
private def ex743_20_p : Point := (77,⟨[743,8191,14207,25943],[],576476275822659841,60,25944⟩)
private def ex743_21_w : Tree := unpack 34 0x28a10308105842001800808600280142080000428014308004082801410a0040828216008084042821a00b104082001000808600202160
private def ex743_21_p : Point := (77,⟨[23,743,8191,14207,18047],[],9223464867006339647,64,18048⟩)
private def ex743_22_w : Tree := unpack 23 0x11c0cc0420000000202180080000020010000184002001000a0010c0000000000000000000
private def ex743_22_p : Point := (75,⟨[23,47,743,16381,524287,909247],[1],4835710156376607173390937,83,909248⟩)
private def ex743_23_w : Tree := unpack 9 0x1e30a085043c01410a005042c2100
private def ex743_23_p : Point := (75,⟨[23,47,743,14207,16381,524287,786431],[],19807065398535847052841656269,95,786432⟩)
private def ex743_24_w : Tree := unpack 35 0x11c00004408001942000630a0040020000000000002800a0032850028010108081040c20010a0850428410000004000801000800184200100
private def ex743_24_p : Point := (75,⟨[23,743,14207,16381,524287,770047],[1],1237941553916445098211905097,91,770048⟩)
private def ex743_25_w : Tree := unpack 33 0x8b05105800021000c084000be03f0b1040030200000f819814206108005000c40000800108200041080040008200003004000c0060
private def ex743_25_p : Point := (76,⟨[23,47,743,14207,16381,524287],[1],75558054292884615635097,77,524288⟩)
private def ex743_26_w : Tree := unpack 23 0x12820014300005000001410d0840820000000f80082c00000c0000c2801400200500200060
private def ex743_26_p : Point := (77,⟨[23,47,743,14207,16381],[1],144115826432630631,58,16382⟩)
private def ex743_27_w : Tree := unpack 40 0x26027c0fe05f01f807c0cc1610a085800860820b00108200061080040008004002201040801400a001800801000a0010808410008004000800620200400000100
private def ex743_27_p : Point := (78,⟨[23,47,743,8191,14207],[1],72062312087764941,57,14208⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ex743_27 : Closed true ex743_27_p := by
  have ex743_16 : Closed true ex743_16_p := join _ [] ex743_16_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_16_p.1 ex743_16_p.2 ex743_16_w = true))
  have ex743_17 : Closed true ex743_17_p := join _ [] ex743_17_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_17_p.1 ex743_17_p.2 ex743_17_w = true))
  have ex743_18 : Closed true ex743_18_p := join _ [⟨_,ex743_17⟩] ex743_18_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_17_p] ex743_18_p.1 ex743_18_p.2 ex743_18_w = true))
  have ex743_19 : Closed true ex743_19_p := join _ [⟨_,ex743_18⟩] ex743_19_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_18_p] ex743_19_p.1 ex743_19_p.2 ex743_19_w = true))
  have ex743_20 : Closed true ex743_20_p := join _ [] ex743_20_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_20_p.1 ex743_20_p.2 ex743_20_w = true))
  have ex743_21 : Closed true ex743_21_p := join _ [] ex743_21_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_21_p.1 ex743_21_p.2 ex743_21_w = true))
  have ex743_22 : Closed true ex743_22_p := join _ [] ex743_22_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_22_p.1 ex743_22_p.2 ex743_22_w = true))
  have ex743_23 : Closed true ex743_23_p := join _ [] ex743_23_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_23_p.1 ex743_23_p.2 ex743_23_w = true))
  have ex743_24 : Closed true ex743_24_p := join _ [] ex743_24_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_24_p.1 ex743_24_p.2 ex743_24_w = true))
  have ex743_25 : Closed true ex743_25_p := join _ [⟨_,ex743_22⟩,⟨_,ex743_23⟩,⟨_,ex743_24⟩] ex743_25_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_22_p,ex743_23_p,ex743_24_p] ex743_25_p.1 ex743_25_p.2 ex743_25_w = true))
  have ex743_26 : Closed true ex743_26_p := join _ [⟨_,ex743_25⟩] ex743_26_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_25_p] ex743_26_p.1 ex743_26_p.2 ex743_26_w = true))
  have ex743_27 : Closed true ex743_27_p := join _ [⟨_,ex743_16⟩,⟨_,ex743_19⟩,⟨_,ex743_20⟩,⟨_,ex743_21⟩,⟨_,ex743_26⟩] ex743_27_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_16_p,ex743_19_p,ex743_20_p,ex743_21_p,ex743_26_p] ex743_27_p.1 ex743_27_p.2 ex743_27_w = true))
  exact ex743_27

private def ex743_39_w : Tree := unpack 36 0x2304082820000b001942021820b005842c0004002000028006200001080c20000000400280140020010c20010008004002001000a001040c0040
private def ex743_39_p : Point := (72,⟨[37,11887,131071,141307,262111,524287,770047],[1],664615130025618563033734659547308987,120,770048⟩)
private def ex743_40_w : Tree := unpack 41 0xa403185002801000330118108060022800020010008004002001000d00000000000000010c2821620a00404200041080000028010008001000c81000a00000080000
private def ex743_40_p : Point := (70,⟨[37,131071,141307,524221,1048573,8939023],[1],2596148504369234740891757762592621,112,8939024⟩)
private def ex743_41_w : Tree := unpack 22 0x88046031807c2800400a085802801410c0010408204003002082c21010000400280100
private def ex743_41_p : Point := (73,⟨[37,47,11887,131071,141307,524221],[1],154742969421173967313590111,88,524222⟩)
private def ex743_42_w : Tree := unpack 28 0x52019c28614100007002c200100004082821000a0018c0020000008000082001000078020004008005802c0080
private def ex743_42_p : Point := (68,⟨[37,47,141307,262111,16777183,33554167,48689023],[1],1361129501402100672330343433338087404339,131,48689024⟩)
private def ex743_43_w : Tree := unpack 28 0x2281101ca04100000102001000000000002000022000000000008001000c000102004000821e00208600200100
private def ex743_43_p : Point := (68,⟨[47,262111,380383,16777183,33554167,41826871],[1],85070593550980364914993453792382236611,127,41826872⟩)
private def ex743_44_w : Tree := unpack 19 0x11807e01f031810c20014008004002000440a085002821400400100280140
private def ex743_44_p : Point := (69,⟨[37,47,141307,262111,380383,16777183,33554167],[1],10633824448106819889218829184628364819,124,33554168⟩)
private def ex743_45_w : Tree := unpack 14 0x1080e0000800820010002084082821420800400280100
private def ex743_45_p : Point := (69,⟨[47,141307,380383,4194271,16777183,19396213],[1],2658456054194924496940196647209668373,122,19396214⟩)
private def ex743_46_w : Tree := unpack 25 0x6601f807c0c60620010400000000021018400000002080000c404208004002000610208000082040
private def ex743_46_p : Point := (70,⟨[37,47,141307,262111,380383,4194271,16777183],[1],1329228095627748397496315372783368347,121,16777184⟩)
private def ex743_47_w : Tree := unpack 27 0x2902861020a005802001810a0810438001f031010c102041080010408200003001800860420400180100040
private def ex743_47_p : Point := (71,⟨[37,47,141307,262111,380383,524287,4194271],[1],41538380464252271914668314570477883,116,4194272⟩)
private def ex743_48_w : Tree := unpack 27 0x6103401430a0040828210100005042821410b004040021800b085843041010a001042021000a10680282140
private def ex743_48_p : Point := (71,⟨[37,47,131071,141307,262111,380383,3145721],[],2596148572695498405080389821444863,112,3145722⟩)
private def ex743_49_w : Tree := unpack 15 0x19010a16002205800c204000000002801000a00500080100
private def ex743_49_p : Point := (70,⟨[37,47,141307,262111,524287,3043063,67108351],[1],5316912140632425135998224282864702803,123,67108352⟩)
private def ex743_50_w : Tree := unpack 29 0x8404201900c81410a085000c41400a004002000430e00500000000000017c08a140020000000010008000fc03e100
private def ex743_50_p : Point := (72,⟨[37,47,131071,141307,262111,380383,524287],[1],1298074698995370001634966042744283,111,524288⟩)
private def ex743_51_w : Tree := unpack 39 0x38c08a0440a084082c00010b005042c008000001902c01010a0050000000000000000c804502185801c0000080040020010002004000800840200000000000
private def ex743_51_p : Point := (71,⟨[37,47,131071,141307,524221,3043063],[1],39614083011332204634911707239,96,3043064⟩)
private def ex743_52_w : Tree := unpack 41 0x46031810420000202181082820010000180280001020040000210002100fc0c41410c084040820010000108082040020007c08400202104002001000008400280100
private def ex743_52_p : Point := (73,⟨[37,47,131071,141307,262111,380383],[1],2475885724794568626792131109,92,380384⟩)
private def ex743_53_w : Tree := unpack 33 0x480a0858028005f021800c3c004108000000881010a08580280042080040020010001f811003e1410a086001021800800004200100
private def ex743_53_p : Point := (74,⟨[37,47,11887,131071,141307,262111],[1],77371632303843855447478101,87,262112⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ex743_53 : Closed true ex743_53_p := by
  have ex743_39 : Closed true ex743_39_p := join _ [] ex743_39_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_39_p.1 ex743_39_p.2 ex743_39_w = true))
  have ex743_40 : Closed true ex743_40_p := join _ [] ex743_40_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_40_p.1 ex743_40_p.2 ex743_40_w = true))
  have ex743_41 : Closed true ex743_41_p := join _ [⟨_,ex743_40⟩] ex743_41_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_40_p] ex743_41_p.1 ex743_41_p.2 ex743_41_w = true))
  have ex743_42 : Closed true ex743_42_p := join _ [] ex743_42_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_42_p.1 ex743_42_p.2 ex743_42_w = true))
  have ex743_43 : Closed true ex743_43_p := join _ [] ex743_43_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_43_p.1 ex743_43_p.2 ex743_43_w = true))
  have ex743_44 : Closed true ex743_44_p := join _ [⟨_,ex743_42⟩,⟨_,ex743_43⟩] ex743_44_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_42_p,ex743_43_p] ex743_44_p.1 ex743_44_p.2 ex743_44_w = true))
  have ex743_45 : Closed true ex743_45_p := join _ [] ex743_45_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_45_p.1 ex743_45_p.2 ex743_45_w = true))
  have ex743_46 : Closed true ex743_46_p := join _ [⟨_,ex743_44⟩,⟨_,ex743_45⟩] ex743_46_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_44_p,ex743_45_p] ex743_46_p.1 ex743_46_p.2 ex743_46_w = true))
  have ex743_47 : Closed true ex743_47_p := join _ [⟨_,ex743_46⟩] ex743_47_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_46_p] ex743_47_p.1 ex743_47_p.2 ex743_47_w = true))
  have ex743_48 : Closed true ex743_48_p := join _ [] ex743_48_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_48_p.1 ex743_48_p.2 ex743_48_w = true))
  have ex743_49 : Closed true ex743_49_p := join _ [] ex743_49_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_49_p.1 ex743_49_p.2 ex743_49_w = true))
  have ex743_50 : Closed true ex743_50_p := join _ [⟨_,ex743_47⟩,⟨_,ex743_48⟩,⟨_,ex743_49⟩] ex743_50_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_47_p,ex743_48_p,ex743_49_p] ex743_50_p.1 ex743_50_p.2 ex743_50_w = true))
  have ex743_51 : Closed true ex743_51_p := join _ [] ex743_51_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_51_p.1 ex743_51_p.2 ex743_51_w = true))
  have ex743_52 : Closed true ex743_52_p := join _ [⟨_,ex743_50⟩,⟨_,ex743_51⟩] ex743_52_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_50_p,ex743_51_p] ex743_52_p.1 ex743_52_p.2 ex743_52_w = true))
  have ex743_53 : Closed true ex743_53_p := join _ [⟨_,ex743_39⟩,⟨_,ex743_41⟩,⟨_,ex743_52⟩] ex743_53_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_39_p,ex743_41_p,ex743_52_p] ex743_53_p.1 ex743_53_p.2 ex743_53_w = true))
  exact ex743_53

private def ex743_29_w : Tree := unpack 34 0x60430818400202180080840420400008000082c21420a104042800410a004002801010a081042001610a085042821410008404280160
private def ex743_29_p : Point := (75,⟨[37,8191,11887,141307,144383],[],18889644022383808609993,75,144384⟩)
private def ex743_30_w : Tree := unpack 32 0x3285842820010a005042c21010b0010c004041060858008210003081880c21400800108082100080010400204108001040c2060
private def ex743_30_p : Point := (75,⟨[37,47,11887,35327,131071,262111],[1],19343044961664262077554961,85,262112⟩)
private def ex743_31_w : Tree := unpack 31 0x58c20614108005842c01410d0040828210208081082001000c085842001410a085042021400a085082c21800a08584202140
private def ex743_31_p : Point := (74,⟨[37,11887,35327,131071,144383,262111],[],19807140856028164195344808043,95,262112⟩)
private def ex743_32_w : Tree := unpack 37 0x44022050c20210108005882021400a085042021410a005043020000b004002800440b1050c2820000a0860028014108005842821400800400200100
private def ex743_32_p : Point := (69,⟨[37,131071,141307,380383,770047,1048573,2096893],[1],340282538873802422025904621290279749091,129,2096894⟩)
private def ex743_33_w : Tree := unpack 25 0x44032007c0080630800400200000000000008410000000000c40620a001042001000210400080100
private def ex743_33_p : Point := (71,⟨[37,131071,141307,380383,524287,770047,1048447],[1],85070756418250937544061755958319572491,127,1048448⟩)
private def ex743_34_w : Tree := unpack 23 0x10c2041420b00404284182080850420214000085802821000a08004282141080007c082080
private def ex743_34_p : Point := (72,⟨[37,8191,131071,141307,380383,524287,770047],[1],664615918422098045417088172367888523,120,770048⟩)
private def ex743_35_w : Tree := unpack 31 0xc0840440a00404282101080010828010008000000820640b085080001c002105043021010a001840020400a00104280040
private def ex743_35_p : Point := (70,⟨[131071,141307,380383,445183,1048447,1048573],[1],2658456083489433896912823965175417933,122,1048574⟩)
private def ex743_36_w : Tree := unpack 47 0x1080881410808504282101000011403e0a40420404282101000800030014002084002000630a00400200100031860008610008004002001400208400084042021040020000002080001001e0
private def ex743_36_p : Point := (73,⟨[8191,131071,141307,380383,445183],[1],19807116873827150559889194513,95,445184⟩)
private def ex743_37_w : Tree := unpack 20 0x2200fc0c801f0a0850428214108001880841410d002802000010800104280140
private def ex743_37_p : Point := (74,⟨[37,47,8191,131071,141307,380383],[1],77371724085567990744586629,87,380384⟩)
private def ex743_38_w : Tree := unpack 23 0x5082c21420b004002041610a105802041010b105082821010a005002841a10800400280180
private def ex743_38_p : Point := (74,⟨[37,47,8191,131071,141307,285287],[],19342914070992863662458527,85,285288⟩)
private def ex743_54_w : Tree := unpack 33 0x1430a085043801000a107082821c10a084042821810a086002821400a1040820214108085042c408200000040001610808400380180
private def ex743_54_p : Point := (74,⟨[37,47,11887,131071,141307,196583],[],19342883477084818563422351,85,196584⟩)
private def ex743_55_w : Tree := unpack 34 0x1101020a085802041020a007002c007f02f80fc0041c10a084043001410e0007c0c20420d001040820a002181082c00410200500082060
private def ex743_55_p : Point := (75,⟨[37,47,8191,11887,131071,141307],[1],2417872734073674969651381,82,141308⟩)
private def ex743_56_w : Tree := unpack 23 0x19c0be04301f86042821a10a1060420018108085842c2000080858030001f0a005000c2060
private def ex743_56_p : Point := (76,⟨[37,47,8191,11887,35327,131071],[1],604472461212966913549041,80,131072⟩)
private def ex743_57_w : Tree := unpack 54 0x10c1430a1800020210108005042c2100001800020210100004042021800b0858420210108000fc08c01f0b001143001410d0030810204102085000820420208400200041030020028014005005043801000218400280060
private def ex743_57_p : Point := (77,⟨[37,47,8191,11887,35327],[1],4611794075065933071,63,35328⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ex743_57 : Closed true ex743_57_p := by
  have ex743_29 : Closed true ex743_29_p := join _ [] ex743_29_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_29_p.1 ex743_29_p.2 ex743_29_w = true))
  have ex743_30 : Closed true ex743_30_p := join _ [] ex743_30_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_30_p.1 ex743_30_p.2 ex743_30_w = true))
  have ex743_31 : Closed true ex743_31_p := join _ [] ex743_31_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_31_p.1 ex743_31_p.2 ex743_31_w = true))
  have ex743_32 : Closed true ex743_32_p := join _ [] ex743_32_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_32_p.1 ex743_32_p.2 ex743_32_w = true))
  have ex743_33 : Closed true ex743_33_p := join _ [⟨_,ex743_32⟩] ex743_33_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_32_p] ex743_33_p.1 ex743_33_p.2 ex743_33_w = true))
  have ex743_34 : Closed true ex743_34_p := join _ [⟨_,ex743_33⟩] ex743_34_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_33_p] ex743_34_p.1 ex743_34_p.2 ex743_34_w = true))
  have ex743_35 : Closed true ex743_35_p := join _ [] ex743_35_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_35_p.1 ex743_35_p.2 ex743_35_w = true))
  have ex743_36 : Closed true ex743_36_p := join _ [⟨_,ex743_35⟩] ex743_36_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_35_p] ex743_36_p.1 ex743_36_p.2 ex743_36_w = true))
  have ex743_37 : Closed true ex743_37_p := join _ [⟨_,ex743_34⟩,⟨_,ex743_36⟩] ex743_37_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_34_p,ex743_36_p] ex743_37_p.1 ex743_37_p.2 ex743_37_w = true))
  have ex743_38 : Closed true ex743_38_p := join _ [] ex743_38_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_38_p.1 ex743_38_p.2 ex743_38_w = true))
  have ex743_54 : Closed true ex743_54_p := join _ [] ex743_54_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_54_p.1 ex743_54_p.2 ex743_54_w = true))
  have ex743_55 : Closed true ex743_55_p := join _ [⟨_,ex743_37⟩,⟨_,ex743_38⟩,⟨_,ex743_53⟩,⟨_,ex743_54⟩] ex743_55_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_37_p,ex743_38_p,ex743_53_p,ex743_54_p] ex743_55_p.1 ex743_55_p.2 ex743_55_w = true))
  have ex743_56 : Closed true ex743_56_p := join _ [⟨_,ex743_30⟩,⟨_,ex743_31⟩,⟨_,ex743_55⟩] ex743_56_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_30_p,ex743_31_p,ex743_55_p] ex743_56_p.1 ex743_56_p.2 ex743_56_w = true))
  have ex743_57 : Closed true ex743_57_p := join _ [⟨_,ex743_29⟩,⟨_,ex743_56⟩] ex743_57_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_29_p,ex743_56_p] ex743_57_p.1 ex743_57_p.2 ex743_57_w = true))
  exact ex743_57

private def ex743_60_w : Tree := unpack 28 0x21818c0860430010384200000031010c20004008001800c0001020028008404107001040c004003081040c0080
private def ex743_60_p : Point := (73,⟨[23,27823,131071,380383,524287,1048447],[1,1],40564927799531461888211391165729,106,1048448⟩)
private def ex743_61_w : Tree := unpack 35 0x3141101410c00404202141080021820016002185000041000800400200100030840020010002084002000800a005000881000800100200100
private def ex743_61_p : Point := (71,⟨[23,27823,131071,380383,524287,786431,2096893],[1],21267667680408730058688062190247186527,125,2096894⟩)
private def ex743_62_w : Tree := unpack 21 0x470a086802821010a086042021800a005042000420a085042021800008100280100
private def ex743_62_p : Point := (70,⟨[23,27823,380383,786431,1048447,1048573,4194271],[1],680564879032172122555453762148234569407,130,4194272⟩)
private def ex743_63_w : Tree := unpack 40 0x2301240ce0000008504280043021850028010005100000000000a08400000100080040007e1400a00400280000080007c088140080010820010008004002000a0
private def ex743_63_p : Point := (72,⟨[23,27823,131071,380383,524287,786431,1048447],[1],10633838911437775701402657521951807733,124,1048448⟩)
private def ex743_64_w : Tree := unpack 43 0x1102821010000110088004000060008200108005002000430a085082001000808504002160040040008600108001882801000800500082100021010808410008000000c0080
private def ex743_64_p : Point := (73,⟨[8191,27823,131071,380383,524287,565247],[1],2596153262407717624656393808085331,112,565248⟩)
private def ex743_65_w : Tree := unpack 21 0x43022017c0c603f021810c2000810800400200060020840003e0400208404280060
private def ex743_65_p : Point := (75,⟨[23,8191,27823,131071,380383],[1,1],604466257418722794355551,80,380384⟩)
private def ex743_66_w : Tree := unpack 32 0x53840010800003081082800600a084002800460a0020c0021000210108280100080018008200102005800001000a00000080100
private def ex743_66_p : Point := (71,⟨[23,27823,131071,285287,1048573,2096893],[1],40564834221110443785173724702027,106,2096894⟩)
private def ex743_67_w : Tree := unpack 37 0x84032807c2c210108085842c004303205042021410000504202141080050000400008004002000a30a0050020010002185802800010208400200100
private def ex743_67_p : Point := (73,⟨[23,27823,131071,285287,524287,1048447],[1],10141223063022385479636895051827,104,1048448⟩)
private def ex743_68_w : Tree := unpack 29 0x4302205082801400a1040c2801410a0840028216108085042821010a084042001020a0850030001f03084002c0140
private def ex743_68_p : Point := (75,⟨[23,8191,27823,131071,285287],[1],151116431929761293076813,78,285288⟩)
private def ex743_69_w : Tree := unpack 30 0x8e00a08004040820010800400284181081040028000002084002c214000080002000c008005002801000800184200100
private def ex743_69_p : Point := (73,⟨[23,11887,27823,131071,262111,524287,786431],[1],83076847184122005853316286446291781,117,786432⟩)
private def ex743_70_w : Tree := unpack 32 0x23020c0040c20a005000000620b0010408210008000082821610a0010000204003185800c4061020820008410003001000c0060
private def ex743_70_p : Point := (72,⟨[23,11887,27823,524221,524287,4194271],[1,1],20282415658707436742369321641683,105,4194272⟩)
private def ex743_71_w : Tree := unpack 21 0x8503100042000410800000080161000018c00004202181043000400200000002100
private def ex743_71_p : Point := (72,⟨[23,27823,131071,524221,524287,2282303],[1],40564823215264213266942239902209,106,2282304⟩)
private def ex743_72_w : Tree := unpack 38 0xc60a701f82142000800b0850008010003085000c40020220500280100080010030001f02204000c0160020018014400002084000c81400800400082100
private def ex743_72_p : Point := (74,⟨[23,11887,27823,131071,524221],[1,1],1208928774605452593178509,81,524222⟩)
private def ex743_73_w : Tree := unpack 45 0x42023821c0000010a08504202101080010c0860010b004002000430a000000000000a0800000200008004002000450a00504200042080840420004104005002000000800000200080
private def ex743_73_p : Point := (74,⟨[23,27823,131071,262111,380383],[1,1],19342846441005841820452671,85,380384⟩)
private def ex743_74_w : Tree := unpack 40 0x3000c08210108085842800410210500004000080010820004002f80fc08a04408005800c2100080007c088042080010420006002081801c00a00300104200040
private def ex743_74_p : Point := (75,⟨[23,11887,27823,131071,262111],[1,1],604465540374402751226319,80,262112⟩)
private def ex743_75_w : Tree := unpack 32 0x3381a02c01610b0800420010000084002c214003004000c01410808504202140022858028014004084002001000800400082100
private def ex743_75_p : Point := (74,⟨[23,11887,27823,131071,196583,524287],[1],79228255434820284912664504803,97,524288⟩)
private def ex743_76_w : Tree := unpack 25 0xa40c085800c4002001000000006100000041c0142080840c20014108005002021610a08000002000
private def ex743_76_p : Point := (73,⟨[23,27823,131071,380383,3145327],[1],77371262770034554616935749,87,3145328⟩)
private def ex743_77_w : Tree := unpack 38 0x8804702304000060420b00400084000080000028406100084002000000a0040007e100022040008410108084000020400a00400000000080007c200100
private def ex743_77_p : Point := (75,⟨[23,11887,27823,131071,196583],[1],151116192914987945367069,78,196584⟩)
private def ex743_78_w : Tree := unpack 25 0x4702180042821010a0050008007f02f80fc03e06202104042c004102082000820610208184200060
private def ex743_78_p : Point := (76,⟨[23,8191,11887,27823,131071],[1,1],18889620203679864390639,75,131072⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ex743_78 : Closed true ex743_78_p := by
  have ex743_60 : Closed true ex743_60_p := join _ [] ex743_60_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_60_p.1 ex743_60_p.2 ex743_60_w = true))
  have ex743_61 : Closed true ex743_61_p := join _ [] ex743_61_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_61_p.1 ex743_61_p.2 ex743_61_w = true))
  have ex743_62 : Closed true ex743_62_p := join _ [] ex743_62_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_62_p.1 ex743_62_p.2 ex743_62_w = true))
  have ex743_63 : Closed true ex743_63_p := join _ [⟨_,ex743_61⟩,⟨_,ex743_62⟩] ex743_63_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_61_p,ex743_62_p] ex743_63_p.1 ex743_63_p.2 ex743_63_w = true))
  have ex743_64 : Closed true ex743_64_p := join _ [] ex743_64_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_64_p.1 ex743_64_p.2 ex743_64_w = true))
  have ex743_65 : Closed true ex743_65_p := join _ [⟨_,ex743_60⟩,⟨_,ex743_63⟩,⟨_,ex743_64⟩] ex743_65_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_60_p,ex743_63_p,ex743_64_p] ex743_65_p.1 ex743_65_p.2 ex743_65_w = true))
  have ex743_66 : Closed true ex743_66_p := join _ [] ex743_66_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_66_p.1 ex743_66_p.2 ex743_66_w = true))
  have ex743_67 : Closed true ex743_67_p := join _ [⟨_,ex743_66⟩] ex743_67_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_66_p] ex743_67_p.1 ex743_67_p.2 ex743_67_w = true))
  have ex743_68 : Closed true ex743_68_p := join _ [⟨_,ex743_67⟩] ex743_68_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_67_p] ex743_68_p.1 ex743_68_p.2 ex743_68_w = true))
  have ex743_69 : Closed true ex743_69_p := join _ [] ex743_69_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_69_p.1 ex743_69_p.2 ex743_69_w = true))
  have ex743_70 : Closed true ex743_70_p := join _ [] ex743_70_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_70_p.1 ex743_70_p.2 ex743_70_w = true))
  have ex743_71 : Closed true ex743_71_p := join _ [] ex743_71_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_71_p.1 ex743_71_p.2 ex743_71_w = true))
  have ex743_72 : Closed true ex743_72_p := join _ [⟨_,ex743_70⟩,⟨_,ex743_71⟩] ex743_72_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_70_p,ex743_71_p] ex743_72_p.1 ex743_72_p.2 ex743_72_w = true))
  have ex743_73 : Closed true ex743_73_p := join _ [] ex743_73_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_73_p.1 ex743_73_p.2 ex743_73_w = true))
  have ex743_74 : Closed true ex743_74_p := join _ [⟨_,ex743_69⟩,⟨_,ex743_72⟩,⟨_,ex743_73⟩] ex743_74_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_69_p,ex743_72_p,ex743_73_p] ex743_74_p.1 ex743_74_p.2 ex743_74_w = true))
  have ex743_75 : Closed true ex743_75_p := join _ [] ex743_75_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_75_p.1 ex743_75_p.2 ex743_75_w = true))
  have ex743_76 : Closed true ex743_76_p := join _ [] ex743_76_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_76_p.1 ex743_76_p.2 ex743_76_w = true))
  have ex743_77 : Closed true ex743_77_p := join _ [⟨_,ex743_75⟩,⟨_,ex743_76⟩] ex743_77_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_75_p,ex743_76_p] ex743_77_p.1 ex743_77_p.2 ex743_77_w = true))
  have ex743_78 : Closed true ex743_78_p := join _ [⟨_,ex743_65⟩,⟨_,ex743_68⟩,⟨_,ex743_74⟩,⟨_,ex743_77⟩] ex743_78_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_65_p,ex743_68_p,ex743_74_p,ex743_77_p] ex743_78_p.1 ex743_78_p.2 ex743_78_w = true))
  exact ex743_78

private def ex743_96_w : Tree := unpack 37 0x460258194006000000000028006300000000001000200508000140080060400004200000000c2100080040020000000005002000420800400200100
private def ex743_96_p : Point := (73,⟨[23,37,23773,262111,524287,770047,786431],[1],1298076007253671558464206138829717,111,786432⟩)
private def ex743_97_w : Tree := unpack 15 0x18c03e063031810c20000008004000000410800200082100
private def ex743_97_p : Point := (74,⟨[23,37,23773,262111,524287,770047],[1,1],4951773291949344157837901121,93,770048⟩)
private def ex743_98_w : Tree := unpack 21 0x450228504282100080000820010008004002800630b005082001410800400200100
private def ex743_98_p : Point := (74,⟨[37,47,23773,262111,524287,565247],[1],2475885481032299760955938723,92,565248⟩)
private def ex743_99_w : Tree := unpack 16 0x21818c2000810800400144042021010828000000004001000c0
private def ex743_99_p : Point := (74,⟨[37,23773,262111,524287,553471],[1,1],154742836739806873469931111,88,553472⟩)
private def ex743_100_w : Tree := unpack 23 0x21c0be03f00f81903800840800500200060080040000406108004000840410800300002100
private def ex743_100_p : Point := (75,⟨[23,37,47,23773,262111,524287],[1,1],302232649074172323791121,79,524288⟩)
private def ex743_101_w : Tree := unpack 14 0x10410208100002021410b004082001010808404200100
private def ex743_101_p : Point := (73,⟨[23,37,47,524221,524287,1141103],[1],9671417845734636938575947,84,1141104⟩)
private def ex743_102_w : Tree := unpack 24 0x25039c2021600a0018c08004002005002001400a0058028008100000042001000a00400280000
private def ex743_102_p : Point := (72,⟨[23,37,23773,524221,1048573,1155071],[1],9903522534222093031120499619,94,1155072⟩)
private def ex743_103_w : Tree := unpack 20 0x4301142001420a08500202140080000000001f02184002001000508200080080
private def ex743_103_p : Point := (73,⟨[23,37,47,23773,524221,1048573],[1,1],1208927137228200792321849,81,1048574⟩)
private def ex743_104_w : Tree := unpack 18 0x11214003285002c0100080040028010002184002001000800180080100
private def ex743_104_p : Point := (73,⟨[23,37,47,23773,524221,524287,786431],[1],158456447359050876005286583887,98,786432⟩)
private def ex743_105_w : Tree := unpack 14 0x1060c3021800028010008005001060000b00004080080
private def ex743_105_p : Point := (72,⟨[23,37,524221,524287,770047,3042943],[1,1],1267651127989361148466894104321,101,3042944⟩)
private def ex743_106_w : Tree := unpack 34 0xca0450d0800028216008087000840410510400000042080010008001f0238604200100000800000010008000001081000400000200040
private def ex743_106_p : Point := (73,⟨[23,37,23773,524221,524287,770047],[1,1],9903527692004445230325863331,94,770048⟩)
private def ex743_107_w : Tree := unpack 12 0x32028408206002080040000410008000082060
private def ex743_107_p : Point := (73,⟨[37,23773,524221,524287,553471],[1,1],309485083108218651705883221,89,553472⟩)
private def ex743_108_w : Tree := unpack 30 0x11209f0328104200001020050020010003f817c0ca00100005002800a10b0040007e01f022040008414004004000c0060
private def ex743_108_p : Point := (74,⟨[23,37,47,23773,524221,524287],[1,1],604464145077130260653331,80,524288⟩)
private def ex743_109_w : Tree := unpack 27 0x31803e0610210400080044031850428210108004000c014008004001420830a004001800430800400200040
private def ex743_109_p : Point := (75,⟨[23,37,47,23773,524221],[1,1],1152926059728984813,61,524222⟩)
private def ex743_110_w : Tree := unpack 38 0x8a04703184000c6000000000000010103001082001000800400200100031818c2c01400008000084002000000008004200000000841400300004200040
private def ex743_110_p : Point := (74,⟨[23,23773,262111,445183,524287],[1,1],77371384366180136643072237,87,524288⟩)
private def ex743_111_w : Tree := unpack 19 0x11008408502104002800810000000000000000810003e0420a00400002100
private def ex743_111_p : Point := (75,⟨[23,23773,262111,445183],[1,1],147574485665637592851,68,445184⟩)
private def ex743_112_w : Tree := unpack 30 0x9414002204001020830000000000062031800008200000004000820000c1060020204008001042000400800400200000
private def ex743_112_p : Point := (74,⟨[23,37,23773,262111,288767,524287],[1],618970321809939854072274027,90,524288⟩)
private def ex743_113_w : Tree := unpack 25 0x480420394280042080010000004000001fc28010002f80fc03e04102001880c210008001040c00c0
private def ex743_113_p : Point := (76,⟨[23,37,47,23773,262111],[1,1],576464129520991983,60,262112⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ex743_113 : Closed true ex743_113_p := by
  have ex743_96 : Closed true ex743_96_p := join _ [] ex743_96_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_96_p.1 ex743_96_p.2 ex743_96_w = true))
  have ex743_97 : Closed true ex743_97_p := join _ [⟨_,ex743_96⟩] ex743_97_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_96_p] ex743_97_p.1 ex743_97_p.2 ex743_97_w = true))
  have ex743_98 : Closed true ex743_98_p := join _ [] ex743_98_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_98_p.1 ex743_98_p.2 ex743_98_w = true))
  have ex743_99 : Closed true ex743_99_p := join _ [] ex743_99_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_99_p.1 ex743_99_p.2 ex743_99_w = true))
  have ex743_100 : Closed true ex743_100_p := join _ [⟨_,ex743_97⟩,⟨_,ex743_98⟩,⟨_,ex743_99⟩] ex743_100_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_97_p,ex743_98_p,ex743_99_p] ex743_100_p.1 ex743_100_p.2 ex743_100_w = true))
  have ex743_101 : Closed true ex743_101_p := join _ [] ex743_101_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_101_p.1 ex743_101_p.2 ex743_101_w = true))
  have ex743_102 : Closed true ex743_102_p := join _ [] ex743_102_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_102_p.1 ex743_102_p.2 ex743_102_w = true))
  have ex743_103 : Closed true ex743_103_p := join _ [⟨_,ex743_102⟩] ex743_103_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_102_p] ex743_103_p.1 ex743_103_p.2 ex743_103_w = true))
  have ex743_104 : Closed true ex743_104_p := join _ [] ex743_104_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_104_p.1 ex743_104_p.2 ex743_104_w = true))
  have ex743_105 : Closed true ex743_105_p := join _ [] ex743_105_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_105_p.1 ex743_105_p.2 ex743_105_w = true))
  have ex743_106 : Closed true ex743_106_p := join _ [⟨_,ex743_105⟩] ex743_106_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_105_p] ex743_106_p.1 ex743_106_p.2 ex743_106_w = true))
  have ex743_107 : Closed true ex743_107_p := join _ [] ex743_107_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_107_p.1 ex743_107_p.2 ex743_107_w = true))
  have ex743_108 : Closed true ex743_108_p := join _ [⟨_,ex743_101⟩,⟨_,ex743_103⟩,⟨_,ex743_104⟩,⟨_,ex743_106⟩,⟨_,ex743_107⟩] ex743_108_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_101_p,ex743_103_p,ex743_104_p,ex743_106_p,ex743_107_p] ex743_108_p.1 ex743_108_p.2 ex743_108_w = true))
  have ex743_109 : Closed true ex743_109_p := join _ [⟨_,ex743_108⟩] ex743_109_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_108_p] ex743_109_p.1 ex743_109_p.2 ex743_109_w = true))
  have ex743_110 : Closed true ex743_110_p := join _ [] ex743_110_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_110_p.1 ex743_110_p.2 ex743_110_w = true))
  have ex743_111 : Closed true ex743_111_p := join _ [⟨_,ex743_110⟩] ex743_111_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_110_p] ex743_111_p.1 ex743_111_p.2 ex743_111_w = true))
  have ex743_112 : Closed true ex743_112_p := join _ [] ex743_112_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_112_p.1 ex743_112_p.2 ex743_112_w = true))
  have ex743_113 : Closed true ex743_113_p := join _ [⟨_,ex743_100⟩,⟨_,ex743_109⟩,⟨_,ex743_111⟩,⟨_,ex743_112⟩] ex743_113_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_100_p,ex743_109_p,ex743_111_p,ex743_112_p] ex743_113_p.1 ex743_113_p.2 ex743_113_w = true))
  exact ex743_113

private def ex743_125_w : Tree := unpack 12 0x61020408210108084041420000210004200060
private def ex743_125_p : Point := (74,⟨[23,37,47,131071,1048447,3042943],[1,1],38685655700234446574879451,86,3042944⟩)
private def ex743_126_w : Tree := unpack 28 0x320208000085020800400016008004000800040008400340041080000000404100180040001000800180082080
private def ex743_126_p : Point := (72,⟨[23,37,2096893,4194271,4469323],[1,1],77371264170349581187584747,87,4469324⟩)
private def ex743_127_w : Tree := unpack 25 0xe900f818c2801000800288082160030840010008308004002000610a001842000630800400000040
private def ex743_127_p : Point := (73,⟨[23,37,47,23773,2096893,4194271],[1,1],19342820370494785876497459,85,4194272⟩)
private def ex743_128_w : Tree := unpack 44 0x20839008a00108006002c0042080040000004503280042c0001000010c00000000000000000430008000004000000000000404100000000c204100001000861400a001040000e0
private def ex743_128_p : Point := (71,⟨[37,2096893,3042943,4194271,35422207],[1,1],81129639899315363657399327510343,107,35422208⟩)
private def ex743_129_w : Tree := unpack 28 0x3201942000420b084002c00830208600086160030810400006002001800c214005101000c20a10a00184080040
private def ex743_129_p : Point := (70,⟨[37,2096893,3042943,33554167,141688831],[1,1],2596148454374890331775252865711263,112,141688832⟩)
private def ex743_130_w : Tree := unpack 31 0x18c0cc043032018400004100001880020000208000080081080018007e08508004002001000800104200040000007c082040
private def ex743_130_p : Point := (72,⟨[23,37,47,2096893,3042943,4194271],[1,1],2475880193776743163226635569,92,4194272⟩)
private def ex743_131_w : Tree := unpack 11 0x11800204000f800800010000084001000a0
private def ex743_131_p : Point := (73,⟨[23,37,47,131071,2096893,3042943],[1,1],77371274502413292595370769,87,3042944⟩)
private def ex743_132_w : Tree := unpack 40 0x22040828014108085000860450a1040420014108084000881810c001080840010a00180280042020010000014002082000c204108004002000430800400200000
private def ex743_132_p : Point := (71,⟨[37,131071,2096893,9128827,35422207],[1],2535301295871760022415898443009,102,35422208⟩)
private def ex743_133_w : Tree := unpack 23 0x1982000c502101100801410008000080060000007c2c016003084000021600b08580200040
private def ex743_133_p : Point := (73,⟨[23,37,47,131071,2096893,2282207],[1],19342816506731491328647227,85,2282208⟩)
private def ex743_134_w : Tree := unpack 30 0x15205f01f800c0c60000b084000840420800104200041080040020001f022010420000108001800800810000180000060
private def ex743_134_p : Point := (74,⟨[23,37,47,23773,131071,2096893],[1,1],604463280694338081544659,80,2096894⟩)
private def ex743_135_w : Tree := unpack 29 0x8b03504000000000a004000000600800000000141080050008400008001042c01000c085002800020a004002c0040
private def ex743_135_p : Point := (74,⟨[23,37,23773,131071,1048447,1155071],[1],2475880634974342831454001291,92,1155072⟩)
private def ex743_136_w : Tree := unpack 13 0x6608084082c01400a105002c21000800000200040
private def ex743_136_p : Point := (74,⟨[23,37,47,131071,1048447,1141103],[1],4835704313938252944592857,83,1141104⟩)
private def ex743_137_w : Tree := unpack 28 0x4401fc0be03f022040428214002205002c0140030040020001f0208104200043021000420004000080000c0080
private def ex743_137_p : Point := (75,⟨[23,37,47,23773,131071,1048447],[1,1],302231784480246096763761,79,1048448⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ex743_137 : Closed true ex743_137_p := by
  have ex743_125 : Closed true ex743_125_p := join _ [] ex743_125_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_125_p.1 ex743_125_p.2 ex743_125_w = true))
  have ex743_126 : Closed true ex743_126_p := join _ [] ex743_126_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_126_p.1 ex743_126_p.2 ex743_126_w = true))
  have ex743_127 : Closed true ex743_127_p := join _ [⟨_,ex743_126⟩] ex743_127_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_126_p] ex743_127_p.1 ex743_127_p.2 ex743_127_w = true))
  have ex743_128 : Closed true ex743_128_p := join _ [] ex743_128_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_128_p.1 ex743_128_p.2 ex743_128_w = true))
  have ex743_129 : Closed true ex743_129_p := join _ [] ex743_129_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_129_p.1 ex743_129_p.2 ex743_129_w = true))
  have ex743_130 : Closed true ex743_130_p := join _ [⟨_,ex743_128⟩,⟨_,ex743_129⟩] ex743_130_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_128_p,ex743_129_p] ex743_130_p.1 ex743_130_p.2 ex743_130_w = true))
  have ex743_131 : Closed true ex743_131_p := join _ [⟨_,ex743_130⟩] ex743_131_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_130_p] ex743_131_p.1 ex743_131_p.2 ex743_131_w = true))
  have ex743_132 : Closed true ex743_132_p := join _ [] ex743_132_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_132_p.1 ex743_132_p.2 ex743_132_w = true))
  have ex743_133 : Closed true ex743_133_p := join _ [⟨_,ex743_132⟩] ex743_133_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_132_p] ex743_133_p.1 ex743_133_p.2 ex743_133_w = true))
  have ex743_134 : Closed true ex743_134_p := join _ [⟨_,ex743_127⟩,⟨_,ex743_131⟩,⟨_,ex743_133⟩] ex743_134_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_127_p,ex743_131_p,ex743_133_p] ex743_134_p.1 ex743_134_p.2 ex743_134_w = true))
  have ex743_135 : Closed true ex743_135_p := join _ [] ex743_135_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_135_p.1 ex743_135_p.2 ex743_135_w = true))
  have ex743_136 : Closed true ex743_136_p := join _ [] ex743_136_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_136_p.1 ex743_136_p.2 ex743_136_w = true))
  have ex743_137 : Closed true ex743_137_p := join _ [⟨_,ex743_125⟩,⟨_,ex743_134⟩,⟨_,ex743_135⟩,⟨_,ex743_136⟩] ex743_137_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_125_p,ex743_134_p,ex743_135_p,ex743_136_p] ex743_137_p.1 ex743_137_p.2 ex743_137_w = true))
  exact ex743_137

private def ex743_155_w : Tree := unpack 39 0x1080c604602202880860420a0010400004300085000840010b002000001000b080000c410008084002801400b0050014206100002840000000300100082000
private def ex743_155_p : Point := (72,⟨[37,8191,23773,16777183,35422207,67108351],[1,1],664614020609430102705001868612363673,120,67108352⟩)
private def ex743_156_w : Tree := unpack 31 0x1180c614108005000821000a104082c0101080040428210108085802841010a004043001010a0010808410003004000c2100
private def ex743_156_p : Point := (69,⟨[37,8191,131071,70844413,100663097,389496823],[1],85070591894052842010348155990756971341,127,389496824⟩)
private def ex743_157_w : Tree := unpack 28 0x2405042821420a0040430001f0a0840028200208085042801000a0840828014108087801061800c00500080140
private def ex743_157_p : Point := (70,⟨[37,8191,131071,48687103,70844413,100663097],[1],10633824014058044849317160506292632101,124,100663098⟩)
private def ex743_158_w : Tree := unpack 28 0x23007c0040420210404282140040050008004200101040c2002080000008006002101842801000408204280060
private def ex743_158_p : Point := (71,⟨[37,8191,131071,16777183,48687103,70844413],[1,1],5316912059847902088464497377458319417,123,70844414⟩)
private def ex743_159_w : Tree := unpack 32 0x33819428014008105802021010b0010820000208004000000400320508280141080050420210000084002021400a00500080040
private def ex743_159_p : Point := (70,⟨[37,8191,35422207,48687103,67108351,100663097],[1],2722258945459610525798623500696978495159,132,100663098⟩)
private def ex743_160_w : Tree := unpack 30 0x14808401f838410404103101083000800a001042c00610310104280000031018408006000f811020004104004000c0000
private def ex743_160_p : Point := (72,⟨[37,8191,131071,16777183,35422207,48687103],[1,1],2658456067449225336842324295287558163,122,48687104⟩)
private def ex743_161_w : Tree := unpack 8 0x2200fc03e0610310400080040
private def ex743_161_p : Point := (73,⟨[37,8191,23773,131071,16777183,35422207],[1,1],1298074278345754807649010775438233,111,35422208⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ex743_161 : Closed true ex743_161_p := by
  have ex743_155 : Closed true ex743_155_p := join _ [] ex743_155_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_155_p.1 ex743_155_p.2 ex743_155_w = true))
  have ex743_156 : Closed true ex743_156_p := join _ [] ex743_156_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_156_p.1 ex743_156_p.2 ex743_156_w = true))
  have ex743_157 : Closed true ex743_157_p := join _ [⟨_,ex743_156⟩] ex743_157_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_156_p] ex743_157_p.1 ex743_157_p.2 ex743_157_w = true))
  have ex743_158 : Closed true ex743_158_p := join _ [⟨_,ex743_157⟩] ex743_158_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_157_p] ex743_158_p.1 ex743_158_p.2 ex743_158_w = true))
  have ex743_159 : Closed true ex743_159_p := join _ [] ex743_159_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_159_p.1 ex743_159_p.2 ex743_159_w = true))
  have ex743_160 : Closed true ex743_160_p := join _ [⟨_,ex743_158⟩,⟨_,ex743_159⟩] ex743_160_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_158_p,ex743_159_p] ex743_160_p.1 ex743_160_p.2 ex743_160_w = true))
  have ex743_161 : Closed true ex743_161_p := join _ [⟨_,ex743_155⟩,⟨_,ex743_160⟩] ex743_161_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_155_p,ex743_160_p] ex743_161_p.1 ex743_161_p.2 ex743_161_w = true))
  exact ex743_161

private def ex743_149_w : Tree := unpack 12 0x23010408004205001801400600308104200060
private def ex743_149_p : Point := (73,⟨[23,37,47,8191,23773,16777183,67108351],[1,1],20282410869508891442707311262959,105,67108352⟩)
private def ex743_150_w : Tree := unpack 36 0x3301080840430a085042821010a0010c28006008004002000a002105800800010800108084042080020020006003201042000410200400080060
private def ex743_150_p : Point := (72,⟨[23,37,47,8191,16777183,48687103,67108351],[1,1],41538376607584190345640409805777349,116,67108352⟩)
private def ex743_151_w : Tree := unpack 17 0x8600f8384004100020018420004004082042000640200400080100
private def ex743_151_p : Point := (73,⟨[23,37,47,8191,131071,16777183,48687103],[1,1],81129643020622983461379257458629,107,48687104⟩)
private def ex743_152_w : Tree := unpack 25 0x6502305803021000b086842800430d0010414204003005000c01410c003082021400808500280140
private def ex743_152_p : Point := (70,⟨[37,16777183,36175871,48687103,67108351,98554111],[1],5575186322395100592542424957257855907208113,143,98554112⟩)
private def ex743_153_w : Tree := unpack 39 0x124082041000850003e18108104043401400220114106141000058000400000006002c01400a0020408000000001840840410a004000820800a00500142100
private def ex743_153_p : Point := (71,⟨[37,47,8191,16777183,36175871,48687103,67108351],[1],21778071792831641907004824311897629451391,135,67108352⟩)
private def ex743_154_w : Tree := unpack 34 0x8e06700f84000c814108084042801800310500082000080050008010008005800c80a10c0040008414003005000821000000204200100
private def ex743_154_p : Point := (73,⟨[37,47,8191,23773,131071,16777183,36175871],[1],20769188465747335732069622061508701,115,36175872⟩)
private def ex743_162_w : Tree := unpack 28 0x3282940020000210000002000022020820216008085002801400a0018420000008081042821600208180200100
private def ex743_162_p : Point := (72,⟨[23,47,131071,16777183,29094431,48687103],[1],2596148487428134119222526120144299,112,48687104⟩)
private def ex743_163_w : Tree := unpack 27 0x21c1840c202181103000410c0000000014008004000000020d0018003e16004181042801400800004000100
private def ex743_163_p : Point := (73,⟨[23,47,23773,131071,16777183,29094431],[1],1267650654663700824760041965409,101,29094432⟩)
private def ex743_164_w : Tree := unpack 28 0x420288102042050810800200004001040c004208084042800600010100000002000810800204108005800800a0
private def ex743_164_p : Point := (73,⟨[47,23773,131071,16777183,27882163],[1,1],158456331596167948754869180977,98,27882164⟩)
private def ex743_165_w : Tree := unpack 24 0x3381000ca10003205001481400a004000c01000800580140040000010c2001000300400000000
private def ex743_165_p : Point := (73,⟨[37,47,8191,131071,16777183,26245391],[1],633825324966991672068108120177,100,26245392⟩)
private def ex743_166_w : Tree := unpack 17 0xc502181883801010a0000000010108184002821000a00100000000
private def ex743_166_p : Point := (72,⟨[23,47,8191,131071,16777183,84441691],[1],1267650623173209167817792904983,101,84441692⟩)
private def ex743_167_w : Tree := unpack 33 0x66032810808200100000040001420a0050420014100001080040410000000000041000040828200108005002c21010a00180280140
private def ex743_167_p : Point := (71,⟨[23,47,8191,16777183,67108351,84441691],[1],649037109393202574408788750470423,110,84441692⟩)
private def ex743_168_w : Tree := unpack 45 0x6a021840c2021a008085842001010b004042000600b101002c0048000800020216001f800c0821010a00500200140050040020000300086000000600c0007c0841400300500000000
private def ex743_168_p : Point := (73,⟨[23,47,8191,131071,16777183,21110423],[1],316912659546337694730812474499,99,21110424⟩)
private def ex743_169_w : Tree := unpack 19 0xc004041060850008004102201102801010e005800020400b00500280040
private def ex743_169_p : Point := (73,⟨[8191,23773,131071,16777183,20478463],[1,1],20282410181316285599025327988581,105,20478464⟩)
private def ex743_170_w : Tree := unpack 21 0x4702100001021000010400080003030850028014004101842c004003085000c0040
private def ex743_170_p : Point := (72,⟨[37,23773,16777183,17708941,67108351],[1,1],40564819448377170983371977323589,106,67108352⟩)
private def ex743_171_w : Tree := unpack 28 0x3281100c40410800000086160020840020004102185000c0040000800003e0640a0000000000000080000c2000
private def ex743_171_p : Point := (73,⟨[37,23773,131071,16777183,17708941],[1,1],79228164165712314670964697669,97,17708942⟩)
private def ex743_172_w : Tree := unpack 23 0x3c027e11f07f837c17e09f03f817c07e0c2021000020000000f82000c206003001000820a0
private def ex743_172_p : Point := (74,⟨[23,37,47,8191,23773,131071,16777183],[1,1],39614084319809913229533683439,96,16777184⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ex743_172 : Closed true ex743_172_p := by
  have ex743_149 : Closed true ex743_149_p := join _ [] ex743_149_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_149_p.1 ex743_149_p.2 ex743_149_w = true))
  have ex743_150 : Closed true ex743_150_p := join _ [] ex743_150_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_150_p.1 ex743_150_p.2 ex743_150_w = true))
  have ex743_151 : Closed true ex743_151_p := join _ [⟨_,ex743_150⟩] ex743_151_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_150_p] ex743_151_p.1 ex743_151_p.2 ex743_151_w = true))
  have ex743_152 : Closed true ex743_152_p := join _ [] ex743_152_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_152_p.1 ex743_152_p.2 ex743_152_w = true))
  have ex743_153 : Closed true ex743_153_p := join _ [⟨_,ex743_152⟩] ex743_153_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_152_p] ex743_153_p.1 ex743_153_p.2 ex743_153_w = true))
  have ex743_154 : Closed true ex743_154_p := join _ [⟨_,ex743_153⟩] ex743_154_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_153_p] ex743_154_p.1 ex743_154_p.2 ex743_154_w = true))
  have ex743_162 : Closed true ex743_162_p := join _ [] ex743_162_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_162_p.1 ex743_162_p.2 ex743_162_w = true))
  have ex743_163 : Closed true ex743_163_p := join _ [⟨_,ex743_162⟩] ex743_163_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_162_p] ex743_163_p.1 ex743_163_p.2 ex743_163_w = true))
  have ex743_164 : Closed true ex743_164_p := join _ [] ex743_164_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_164_p.1 ex743_164_p.2 ex743_164_w = true))
  have ex743_165 : Closed true ex743_165_p := join _ [] ex743_165_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_165_p.1 ex743_165_p.2 ex743_165_w = true))
  have ex743_166 : Closed true ex743_166_p := join _ [] ex743_166_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_166_p.1 ex743_166_p.2 ex743_166_w = true))
  have ex743_167 : Closed true ex743_167_p := join _ [] ex743_167_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_167_p.1 ex743_167_p.2 ex743_167_w = true))
  have ex743_168 : Closed true ex743_168_p := join _ [⟨_,ex743_166⟩,⟨_,ex743_167⟩] ex743_168_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_166_p,ex743_167_p] ex743_168_p.1 ex743_168_p.2 ex743_168_w = true))
  have ex743_169 : Closed true ex743_169_p := join _ [] ex743_169_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_169_p.1 ex743_169_p.2 ex743_169_w = true))
  have ex743_170 : Closed true ex743_170_p := join _ [] ex743_170_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_170_p.1 ex743_170_p.2 ex743_170_w = true))
  have ex743_171 : Closed true ex743_171_p := join _ [⟨_,ex743_170⟩] ex743_171_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_170_p] ex743_171_p.1 ex743_171_p.2 ex743_171_w = true))
  have ex743_172 : Closed true ex743_172_p := join _ [⟨_,ex743_149⟩,⟨_,ex743_151⟩,⟨_,ex743_154⟩,⟨_,ex743_161⟩,⟨_,ex743_163⟩,⟨_,ex743_164⟩,⟨_,ex743_165⟩,⟨_,ex743_168⟩,⟨_,ex743_169⟩,⟨_,ex743_171⟩] ex743_172_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_149_p,ex743_151_p,ex743_154_p,ex743_161_p,ex743_163_p,ex743_164_p,ex743_165_p,ex743_168_p,ex743_169_p,ex743_171_p] ex743_172_p.1 ex743_172_p.2 ex743_172_w = true))
  exact ex743_172

private def ex743_186_w : Tree := unpack 18 0xce0830a084000881000c0010400000008004042001800b00580080140
private def ex743_186_p : Point := (72,⟨[8191,23773,524287,9043967,67108351,113967103],[1],5444517885276967069790067220730569491561,133,113967104⟩)
private def ex743_187_w : Tree := unpack 28 0x3405003001010800500282140042011c2841400a0840020014003004000c01000a000002000430800000200100
private def ex743_187_p : Point := (72,⟨[37,23773,524287,9043967,67108351,98554111],[1],21267647960178659250397280866516498899,125,98554112⟩)
private def ex743_188_w : Tree := unpack 46 0xa003f0b0850420001f0a08408200100042850420210003185802800400a000000000830310500080000000018c0c40000000000000140080040020004408004000001000800400000100
private def ex743_188_p : Point := (73,⟨[37,47,8191,23773,524287,9043967,67108351],[1],83076750687403589914581990356028093,117,67108352⟩)
private def ex743_189_w : Tree := unpack 9 0x450d005801841000208280200060
private def ex743_189_p : Point := (71,⟨[37,8191,524287,9043967,389496823,1577046271],[1],680564735615319496626714115856371764249,130,1577046272⟩)
private def ex743_190_w : Tree := unpack 16 0x82040428216108080002041010a084040001410800504300160
private def ex743_190_p : Point := (71,⟨[47,8191,131071,524287,9043967,389496823,465567743],[],11150372611441756222633820854827956114819239,144,465567744⟩)
private def ex743_191_w : Tree := unpack 14 0x20610100080040001020d104003001410a08004000160
private def ex743_191_p : Point := (71,⟨[47,8191,524287,9043967,389496823,465564191],[],85070591823132122015596754983746136633,127,465564192⟩)
private def ex743_192_w : Tree := unpack 7 0x50c2021400a08400202180
private def ex743_192_p : Point := (71,⟨[37,47,8191,524287,9043967,389496823,402650111],[],2722258937426598876884168167567406078941,132,402650112⟩)
private def ex743_193_w : Tree := unpack 38 0x9c07f02f80fc28016308085002821a00c0058c3001410b005802c21410e085842021a108005883001010b00188280081080007c2801400308284200080
private def ex743_193_p : Point := (72,⟨[37,47,8191,131071,524287,9043967,389496823],[1],2658456000183060235580698542695006103,122,389496824⟩)
private def ex743_194_w : Tree := unpack 25 0x6c02185000000800b184042801410a08504280101080050420001f0a005002c00000a00500080140
private def ex743_194_p : Point := (73,⟨[37,47,8191,131071,524287,9043967,48687103],[1],332307000876052518007115387331777183,119,48687104⟩)
private def ex743_195_w : Tree := unpack 35 0x23407e0010b0007c0cc1400000400084000000000000000002306002c0160032800000000000000000000000a001040000000000500080000
private def ex743_195_p : Point := (74,⟨[37,47,8191,23773,131071,524287,9043967],[1],162259281104205286368818331685053,108,9043968⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ex743_195 : Closed true ex743_195_p := by
  have ex743_186 : Closed true ex743_186_p := join _ [] ex743_186_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_186_p.1 ex743_186_p.2 ex743_186_w = true))
  have ex743_187 : Closed true ex743_187_p := join _ [] ex743_187_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_187_p.1 ex743_187_p.2 ex743_187_w = true))
  have ex743_188 : Closed true ex743_188_p := join _ [⟨_,ex743_186⟩,⟨_,ex743_187⟩] ex743_188_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_186_p,ex743_187_p] ex743_188_p.1 ex743_188_p.2 ex743_188_w = true))
  have ex743_189 : Closed true ex743_189_p := join _ [] ex743_189_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_189_p.1 ex743_189_p.2 ex743_189_w = true))
  have ex743_190 : Closed true ex743_190_p := join _ [] ex743_190_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_190_p.1 ex743_190_p.2 ex743_190_w = true))
  have ex743_191 : Closed true ex743_191_p := join _ [] ex743_191_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_191_p.1 ex743_191_p.2 ex743_191_w = true))
  have ex743_192 : Closed true ex743_192_p := join _ [] ex743_192_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_192_p.1 ex743_192_p.2 ex743_192_w = true))
  have ex743_193 : Closed true ex743_193_p := join _ [⟨_,ex743_189⟩,⟨_,ex743_190⟩,⟨_,ex743_191⟩,⟨_,ex743_192⟩] ex743_193_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_189_p,ex743_190_p,ex743_191_p,ex743_192_p] ex743_193_p.1 ex743_193_p.2 ex743_193_w = true))
  have ex743_194 : Closed true ex743_194_p := join _ [⟨_,ex743_193⟩] ex743_194_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_193_p] ex743_194_p.1 ex743_194_p.2 ex743_194_w = true))
  have ex743_195 : Closed true ex743_195_p := join _ [⟨_,ex743_188⟩,⟨_,ex743_194⟩] ex743_195_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_188_p,ex743_194_p] ex743_195_p.1 ex743_195_p.2 ex743_195_w = true))
  exact ex743_195

private def ex743_147_w : Tree := unpack 10 0xc604202080040000400b00188080100
private def ex743_147_p : Point := (74,⟨[23,47,8191,131071,524287,21110423],[1],9903521201120042080803045411,94,21110424⟩)
private def ex743_148_w : Tree := unpack 10 0x84002030810c2c00a00000100082040
private def ex743_148_p : Point := (74,⟨[37,23773,131071,524287,17708941],[1,1],2475880277752755770852357541,92,17708942⟩)
private def ex743_173_w : Tree := unpack 26 0x84002020818c08800100180002001000010100200060030028810216008001000820410400104002040
private def ex743_173_p : Point := (73,⟨[47,8191,131071,524287,13942783,48687103],[1,1],41538376723241359190593670043914073,116,48687104⟩)
private def ex743_174_w : Tree := unpack 32 0x32811008a00100006040020000b080040000400a001042c00630a101002c0040020850010204000f81040021000210180080040
private def ex743_174_p : Point := (74,⟨[47,8191,23773,131071,524287,13942783],[1,1],20282410925982119577703839104043,105,13942784⟩)
private def ex743_175_w : Tree := unpack 35 0x1940d4100000800c00010000005882801000b10400280002080858020010200084002801410b005842021400a002000020600a00580082000
private def ex743_175_p : Point := (74,⟨[23,37,8191,131071,524287,13407971],[1],4951760465810071685575792437,93,13407972⟩)
private def ex743_176_w : Tree := unpack 30 0x8a0660a0000800010002080042801e1000840030000102004042801810a0850008604308000040c00410800400200040
private def ex743_176_p : Point := (74,⟨[37,8191,23773,131071,524287,13283327],[1],5070602713440881084372896491219,103,13283328⟩)
private def ex743_177_w : Tree := unpack 32 0x53010428216102085800c40a002101040820010008500000064020018c0840810c0040008404108003000c00400200100080000
private def ex743_177_p : Point := (74,⟨[37,47,8191,23773,524287,12058531],[1,1],4951760424480994780170568197,93,12058532⟩)
private def ex743_178_w : Tree := unpack 16 0x23010000210003180040c40410a004002000010300100000040
private def ex743_178_p : Point := (74,⟨[23,47,8191,131071,524287,10555211],[1],4951760365995294385704881127,93,10555212⟩)
private def ex743_179_w : Tree := unpack 9 0xa50b005801060000000000000000
private def ex743_179_p : Point := (73,⟨[23,37,131071,524287,9128831,98554111],[1],40564819906148280841737627224697,106,98554112⟩)
private def ex743_180_w : Tree := unpack 29 0x4808105802001610b0840828014003285042021400a085043801410d0010c2c014007005002801400200100082100
private def ex743_180_p : Point := (72,⟨[37,8191,524287,9128831,67108351,141688831],[1],10633824023867582973834084141315903249,124,141688832⟩)
private def ex743_181_w : Tree := unpack 16 0x32811400210008004042021010a004042000400a00500280140
private def ex743_181_p : Point := (72,⟨[23,8191,524287,9128831,67108351,113967103],[1],5316912002806022468752631748257688123,123,113967104⟩)
private def ex743_182_w : Tree := unpack 24 0x328210200000032819420010000004002000000a0040000004300004002001410a00000200100
private def ex743_182_p : Point := (71,⟨[23,37,524287,9128831,98554111,536866807],[1],166153499550196971138107989256810049,118,536866808⟩)
private def ex743_183_w : Tree := unpack 26 0x921010a0858400001f081040420210100005802841a108006802821010b004042800010200580082060
private def ex743_183_p : Point := (72,⟨[23,37,524287,9128831,67108351,98554111],[1],20769187482460543436564183821761657,115,98554112⟩)
private def ex743_184_w : Tree := unpack 28 0x3785042021610a0017c07e18000f85000881600408500000000080010808200000005002001000800104200100
private def ex743_184_p : Point := (73,⟨[23,37,47,8191,524287,9128831,67108351],[1],81129639426560426592231853170999,107,67108352⟩)
private def ex743_185_w : Tree := unpack 27 0x1b407e0a400000000ca14108084002801000a00400000160000007c1020000a005001c204000004000c0000
private def ex743_185_p : Point := (74,⟨[23,37,47,8191,131071,524287,9128831],[1],158456329366202153795589780279,98,9128832⟩)
private def ex743_196_w : Tree := unpack 18 0x8a0450a000080c2181020040020214002104002000000b00580080140
private def ex743_196_p : Point := (72,⟨[47,8191,524287,8748463,67108351,232783871],[1],21267648005181742879516970392105517667,125,232783872⟩)
private def ex743_197_w : Tree := unpack 22 0x1080420a000000060450b0000c000100080010400000008005000000420200184200000
private def ex743_197_p : Point := (72,⟨[47,524287,8748463,67108351,155170303],[1,1],5192296865108376185163756289720023,113,155170304⟩)
private def ex743_198_w : Tree := unpack 34 0x11203f02181080021000300184002000020007c0860420200500000000041020428010005181040c0060021000028006105002800c2100
private def ex743_198_p : Point := (73,⟨[37,47,8191,524287,8748463,67108351],[1,1],10141204880020117285644690192147,104,67108352⟩)
private def ex743_199_w : Tree := unpack 31 0x1a003e04002280042800020d0050010804208085002800630200104080000030010008200003001800000410000184000040
private def ex743_199_p : Point := (74,⟨[37,47,8191,131071,524287,8748463],[1,1],19807041076439455243755507987,95,8748464⟩)
private def ex743_200_w : Tree := unpack 29 0x530af84fc23e0ff06f82fc13e07f02f80fc0c001f020840008006203081040020000a001041000420300400100040
private def ex743_200_p : Point := (75,⟨[23,37,47,8191,23773,131071,524287],[1,1],1237940208781186923774541071,91,524288⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ex743_200 : Closed true ex743_200_p := by
  have ex743_147 : Closed true ex743_147_p := join _ [] ex743_147_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_147_p.1 ex743_147_p.2 ex743_147_w = true))
  have ex743_148 : Closed true ex743_148_p := join _ [] ex743_148_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_148_p.1 ex743_148_p.2 ex743_148_w = true))
  have ex743_173 : Closed true ex743_173_p := join _ [] ex743_173_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_173_p.1 ex743_173_p.2 ex743_173_w = true))
  have ex743_174 : Closed true ex743_174_p := join _ [⟨_,ex743_173⟩] ex743_174_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_173_p] ex743_174_p.1 ex743_174_p.2 ex743_174_w = true))
  have ex743_175 : Closed true ex743_175_p := join _ [] ex743_175_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_175_p.1 ex743_175_p.2 ex743_175_w = true))
  have ex743_176 : Closed true ex743_176_p := join _ [] ex743_176_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_176_p.1 ex743_176_p.2 ex743_176_w = true))
  have ex743_177 : Closed true ex743_177_p := join _ [] ex743_177_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_177_p.1 ex743_177_p.2 ex743_177_w = true))
  have ex743_178 : Closed true ex743_178_p := join _ [] ex743_178_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_178_p.1 ex743_178_p.2 ex743_178_w = true))
  have ex743_179 : Closed true ex743_179_p := join _ [] ex743_179_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_179_p.1 ex743_179_p.2 ex743_179_w = true))
  have ex743_180 : Closed true ex743_180_p := join _ [] ex743_180_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_180_p.1 ex743_180_p.2 ex743_180_w = true))
  have ex743_181 : Closed true ex743_181_p := join _ [] ex743_181_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_181_p.1 ex743_181_p.2 ex743_181_w = true))
  have ex743_182 : Closed true ex743_182_p := join _ [] ex743_182_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_182_p.1 ex743_182_p.2 ex743_182_w = true))
  have ex743_183 : Closed true ex743_183_p := join _ [⟨_,ex743_182⟩] ex743_183_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_182_p] ex743_183_p.1 ex743_183_p.2 ex743_183_w = true))
  have ex743_184 : Closed true ex743_184_p := join _ [⟨_,ex743_180⟩,⟨_,ex743_181⟩,⟨_,ex743_183⟩] ex743_184_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_180_p,ex743_181_p,ex743_183_p] ex743_184_p.1 ex743_184_p.2 ex743_184_w = true))
  have ex743_185 : Closed true ex743_185_p := join _ [⟨_,ex743_179⟩,⟨_,ex743_184⟩] ex743_185_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_179_p,ex743_184_p] ex743_185_p.1 ex743_185_p.2 ex743_185_w = true))
  have ex743_196 : Closed true ex743_196_p := join _ [] ex743_196_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_196_p.1 ex743_196_p.2 ex743_196_w = true))
  have ex743_197 : Closed true ex743_197_p := join _ [] ex743_197_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_197_p.1 ex743_197_p.2 ex743_197_w = true))
  have ex743_198 : Closed true ex743_198_p := join _ [⟨_,ex743_196⟩,⟨_,ex743_197⟩] ex743_198_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_196_p,ex743_197_p] ex743_198_p.1 ex743_198_p.2 ex743_198_w = true))
  have ex743_199 : Closed true ex743_199_p := join _ [⟨_,ex743_198⟩] ex743_199_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_198_p] ex743_199_p.1 ex743_199_p.2 ex743_199_w = true))
  have ex743_200 : Closed true ex743_200_p := join _ [⟨_,ex743_147⟩,⟨_,ex743_148⟩,⟨_,ex743_172⟩,⟨_,ex743_174⟩,⟨_,ex743_175⟩,⟨_,ex743_176⟩,⟨_,ex743_177⟩,⟨_,ex743_178⟩,⟨_,ex743_185⟩,⟨_,ex743_195⟩,⟨_,ex743_199⟩] ex743_200_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_147_p,ex743_148_p,ex743_172_p,ex743_174_p,ex743_175_p,ex743_176_p,ex743_177_p,ex743_178_p,ex743_185_p,ex743_195_p,ex743_199_p] ex743_200_p.1 ex743_200_p.2 ex743_200_w = true))
  exact ex743_200

private def ex743_123_w : Tree := unpack 14 0x8818002101080c410008000000c00420508000000060
private def ex743_123_p : Point := (75,⟨[23,37,8191,23773,131071,1155071],[1],19342835909754944343814923,85,1155072⟩)
private def ex743_124_w : Tree := unpack 13 0x4308185042001420a000002841400800400082040
private def ex743_124_p : Point := (75,⟨[23,37,47,8191,131071,1141103],[1],37778975985880287576921,76,1141104⟩)
private def ex743_138_w : Tree := unpack 25 0x650a001280021000a005940c01600a005002c2140080018428004108005000800000a00000000100
private def ex743_138_p : Point := (74,⟨[23,37,47,8191,131071,786431,3042943],[1],79228197697306875140408946231,97,3042944⟩)
private def ex743_139_w : Tree := unpack 38 0xd21610b282002c01400a0058428001f0a001a80ca100080050008210008004000c41000800180200100080040020010002180000001000000100000000
private def ex743_139_p : Point := (75,⟨[23,37,47,8191,23773,131071,786431],[1],618970497921938183762542341,90,786432⟩)
private def ex743_140_w : Tree := unpack 21 0x63042018c380043020840020010002001040c004002081800c80000800100000000
private def ex743_140_p : Point := (74,⟨[23,37,8191,131071,770047,3042943],[1,1],4951762222113606369971927403,93,3042944⟩)
private def ex743_141_w : Tree := unpack 34 0x10a066001018c30210002005800001a002285000c410000000002000000a001000001420d000042801010a005000880410000180000100
private def ex743_141_p : Point := (74,⟨[23,37,8191,131071,770047,2282207],[1],1237940419920586446826260249,91,2282208⟩)
private def ex743_142_w : Tree := unpack 26 0xca03f00f82980d014003085800801000a0040000010000084000c000006001000c80000200000000040
private def ex743_142_p : Point := (75,⟨[23,37,8191,23773,131071,770047],[1,1],38685655073495219671660833,86,770048⟩)
private def ex743_143_w : Tree := unpack 43 0x21008a180080010c09000200004002801800a00400200100020000000006208001002801010a0019420418108105043c20000b0840800010108005802c01400800104140100
private def ex743_143_p : Point := (72,⟨[37,565247,4194271,48687103,98554111],[1],324518555613676755356207220581967,109,98554112⟩)
private def ex743_144_w : Tree := unpack 12 0xd1850c2801e00a081040021400808500202160
private def ex743_144_p : Point := (72,⟨[37,47,8191,23773,565247,201325001],[],9903520333510322503499761783,94,201325002⟩)
private def ex743_145_w : Tree := unpack 46 0xa20440008400200100080000c280000000007c0c6141000040428006102081802c4161080800034214108085042821010008400280140080050028014008005000841000800400200100
private def ex743_145_p : Point := (73,⟨[37,47,8191,23773,565247,33554167],[1],4951760191351014435206024283,93,33554168⟩)
private def ex743_146_w : Tree := unpack 33 0xa5023860007e06808084042c001f05081082801000010500080040080040020010002000000c00430a000042820000200000200100
private def ex743_146_p : Point := (75,⟨[37,47,8191,23773,131071,565247],[1],19342818435652681022803779,85,565248⟩)
private def ex743_201_w : Tree := unpack 33 0xa906f8190002040030840008000005f827c0fe0450408004084042021050008010005004002821010800104002000040017c07e01f
private def ex743_201_p : Point := (76,⟨[23,37,47,8191,23773,131071],[1,1],2361188068331251630833,72,131072⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ex743_201 : Closed true ex743_201_p := by
  have ex743_123 : Closed true ex743_123_p := join _ [] ex743_123_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_123_p.1 ex743_123_p.2 ex743_123_w = true))
  have ex743_124 : Closed true ex743_124_p := join _ [] ex743_124_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_124_p.1 ex743_124_p.2 ex743_124_w = true))
  have ex743_138 : Closed true ex743_138_p := join _ [] ex743_138_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_138_p.1 ex743_138_p.2 ex743_138_w = true))
  have ex743_139 : Closed true ex743_139_p := join _ [⟨_,ex743_138⟩] ex743_139_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_138_p] ex743_139_p.1 ex743_139_p.2 ex743_139_w = true))
  have ex743_140 : Closed true ex743_140_p := join _ [] ex743_140_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_140_p.1 ex743_140_p.2 ex743_140_w = true))
  have ex743_141 : Closed true ex743_141_p := join _ [] ex743_141_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_141_p.1 ex743_141_p.2 ex743_141_w = true))
  have ex743_142 : Closed true ex743_142_p := join _ [⟨_,ex743_140⟩,⟨_,ex743_141⟩] ex743_142_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_140_p,ex743_141_p] ex743_142_p.1 ex743_142_p.2 ex743_142_w = true))
  have ex743_143 : Closed true ex743_143_p := join _ [] ex743_143_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_143_p.1 ex743_143_p.2 ex743_143_w = true))
  have ex743_144 : Closed true ex743_144_p := join _ [] ex743_144_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_144_p.1 ex743_144_p.2 ex743_144_w = true))
  have ex743_145 : Closed true ex743_145_p := join _ [⟨_,ex743_144⟩] ex743_145_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_144_p] ex743_145_p.1 ex743_145_p.2 ex743_145_w = true))
  have ex743_146 : Closed true ex743_146_p := join _ [⟨_,ex743_143⟩,⟨_,ex743_145⟩] ex743_146_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_143_p,ex743_145_p] ex743_146_p.1 ex743_146_p.2 ex743_146_w = true))
  have ex743_201 : Closed true ex743_201_p := join _ [⟨_,ex743_123⟩,⟨_,ex743_124⟩,⟨_,ex743_137⟩,⟨_,ex743_139⟩,⟨_,ex743_142⟩,⟨_,ex743_146⟩,⟨_,ex743_200⟩] ex743_201_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_123_p,ex743_124_p,ex743_137_p,ex743_139_p,ex743_142_p,ex743_146_p,ex743_200_p] ex743_201_p.1 ex743_201_p.2 ex743_201_w = true))
  exact ex743_201

private def ex743_93_w : Tree := unpack 12 0x41818834004204084002001400210204200100
private def ex743_93_p : Point := (75,⟨[37,47,8191,23773,524287,565247],[1],77371716467968026301796163,87,565248⟩)
private def ex743_94_w : Tree := unpack 20 0x6282040c2081030840003e0c1030810810210008001882000420508400200040
private def ex743_94_p : Point := (76,⟨[23,37,47,8191,23773,524287],[1,1],9444806317043334710001,74,524288⟩)
private def ex743_95_w : Tree := unpack 26 0xc4043021850428214108002080c41400408400200040021010808410002084002000400208200082140
private def ex743_95_p : Point := (76,⟨[23,8191,23773,445183],[1,1],4611720271515646131,63,445184⟩)
private def ex743_114_w : Tree := unpack 24 0x2182042000630b085042c008303204000c60010a0010400010008002002800a10800104200140
private def ex743_114_p : Point := (76,⟨[37,8191,23773,207551],[1],1152927102758091411,61,207552⟩)
private def ex743_115_w : Tree := unpack 38 0xd40c50210400200140020800008010003284000c40420a0850c34014100005040001010e000002001000a0050828010008006800820000000400200100
private def ex743_115_p : Point := (73,⟨[23,37,23773,196583,770047,1048573],[1],2475881136134626136720766009,92,1048574⟩)
private def ex743_116_w : Tree := unpack 26 0x10e1620b006080001810b10508200140000800003e1410b0040008604208004002001000210400200100
private def ex743_116_p : Point := (74,⟨[23,37,23773,196583,524287,770047],[1],1237941748662815782346980371,91,770048⟩)
private def ex743_117_w : Tree := unpack 34 0xd2004080850428000203004000c2140080050003e1410a106002c214008085842c2100022850030214108004000820600400400200100
private def ex743_117_p : Point := (75,⟨[23,37,47,23773,196583,524287],[1],75558066179275215370371,77,524288⟩)
private def ex743_118_w : Tree := unpack 43 0x11008e04308001100021000800000000000033010c0841a0000018828000008004003001010c080042800430000700082100000040414004108004002001000a08000280100
private def ex743_118_p : Point := (75,⟨[23,23773,196583,445183],[1],36893574497837474601,66,445184⟩)
private def ex743_119_w : Tree := unpack 41 0x4503286002801810b0040420206000080002800ab0218100008000080840034004002001080801400808580202000080058400004102084002000000200400200040
private def ex743_119_p : Point := (75,⟨[23,37,8191,23773,577531],[1],73787051276113416393,67,577532⟩)
private def ex743_120_w : Tree := unpack 23 0x1940c8140031050020014008004042c2101080858003e1010b085080000000310580102100
private def ex743_120_p : Point := (76,⟨[23,37,8191,23773,144383],[1],18446794759760226549,65,144384⟩)
private def ex743_121_w : Tree := unpack 20 0x42070428000602285000c004003100000000000a004042000000800000280100
private def ex743_121_p : Point := (75,⟨[37,8191,23773,141311,770047],[1],604463694706307864232237,80,770048⟩)
private def ex743_122_w : Tree := unpack 33 0x702101800000840a0850820214100104002001c00210580080180000007c2021810a0018c2021010b005042821800308400200100
private def ex743_122_p : Point := (76,⟨[37,47,8191,23773,141311],[1],36893583964610562237,66,141312⟩)
private def ex743_202_w : Tree := unpack 40 0x45847c1fe0df054050017e09f03084002800a1080040000007f02f810c1061410a0850420200008086000c404208001802001400a000fc03e0400210104000000
private def ex743_202_p : Point := (77,⟨[23,37,47,8191,23773],[1,1],18014572776062223,55,23774⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ex743_202 : Closed true ex743_202_p := by
  have ex743_93 : Closed true ex743_93_p := join _ [] ex743_93_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_93_p.1 ex743_93_p.2 ex743_93_w = true))
  have ex743_94 : Closed true ex743_94_p := join _ [⟨_,ex743_93⟩] ex743_94_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_93_p] ex743_94_p.1 ex743_94_p.2 ex743_94_w = true))
  have ex743_95 : Closed true ex743_95_p := join _ [] ex743_95_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_95_p.1 ex743_95_p.2 ex743_95_w = true))
  have ex743_114 : Closed true ex743_114_p := join _ [] ex743_114_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_114_p.1 ex743_114_p.2 ex743_114_w = true))
  have ex743_115 : Closed true ex743_115_p := join _ [] ex743_115_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_115_p.1 ex743_115_p.2 ex743_115_w = true))
  have ex743_116 : Closed true ex743_116_p := join _ [⟨_,ex743_115⟩] ex743_116_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_115_p] ex743_116_p.1 ex743_116_p.2 ex743_116_w = true))
  have ex743_117 : Closed true ex743_117_p := join _ [⟨_,ex743_116⟩] ex743_117_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_116_p] ex743_117_p.1 ex743_117_p.2 ex743_117_w = true))
  have ex743_118 : Closed true ex743_118_p := join _ [] ex743_118_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_118_p.1 ex743_118_p.2 ex743_118_w = true))
  have ex743_119 : Closed true ex743_119_p := join _ [] ex743_119_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_119_p.1 ex743_119_p.2 ex743_119_w = true))
  have ex743_120 : Closed true ex743_120_p := join _ [⟨_,ex743_119⟩] ex743_120_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_119_p] ex743_120_p.1 ex743_120_p.2 ex743_120_w = true))
  have ex743_121 : Closed true ex743_121_p := join _ [] ex743_121_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_121_p.1 ex743_121_p.2 ex743_121_w = true))
  have ex743_122 : Closed true ex743_122_p := join _ [⟨_,ex743_121⟩] ex743_122_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_121_p] ex743_122_p.1 ex743_122_p.2 ex743_122_w = true))
  have ex743_202 : Closed true ex743_202_p := join _ [⟨_,ex743_94⟩,⟨_,ex743_95⟩,⟨_,ex743_113⟩,⟨_,ex743_114⟩,⟨_,ex743_117⟩,⟨_,ex743_118⟩,⟨_,ex743_120⟩,⟨_,ex743_122⟩,⟨_,ex743_201⟩] ex743_202_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_94_p,ex743_95_p,ex743_113_p,ex743_114_p,ex743_117_p,ex743_118_p,ex743_120_p,ex743_122_p,ex743_201_p] ex743_202_p.1 ex743_202_p.2 ex743_202_w = true))
  exact ex743_202

private def ex743_28_w : Tree := unpack 31 0x11008a0420b105083021410f004043400410c006002800440a005000c2041021010420010002004002801400800008200100
private def ex743_28_p : Point := (77,⟨[47,8191,11887,40847],[1],144119116137506163,58,40848⟩)
private def ex743_58_w : Tree := unpack 26 0x1440440310500082041080010c004041070850008210000101040c206102084000820400400100080040
private def ex743_58_p : Point := (77,⟨[37,8191,11887,34591],[1,1],288236956093384707,59,34592⟩)
private def ex743_59_w : Tree := unpack 36 0x284082801400220000006041000000c0821000a0040020000202180042801000000000084140020000420214002081082021800208180082140
private def ex743_59_p : Point := (76,⟨[8191,11887,27823,141311],[1],295150478858975019171,69,141312⟩)
private def ex743_79_w : Tree := unpack 27 0x20c088044031800000000004180000000000308000080062000000010200003001880040000000180082000
private def ex743_79_p : Point := (74,⟨[11887,27823,94207,524287,1048447],[1,1],39614173181114037076083208599,96,1048448⟩)
private def ex743_80_w : Tree := unpack 42 0x88064080011400204100005000001000800208000000000011008e0030c000000000670a00500000100080040020010008000002001000318000000000000000003e0a0
private def ex743_80_p : Point := (75,⟨[8191,11887,27823,94207,524287],[1,1],309486023162358304893044247,89,524288⟩)
private def ex743_81_w : Tree := unpack 36 0x22018c1421010c0010c0841400400108004100080040010004208004000020400018110200100080040020004002100080020610800100002040
private def ex743_81_p : Point := (75,⟨[8191,27823,94207,380383],[1,1],18889514150692843303929,75,380384⟩)
private def ex743_82_w : Tree := unpack 35 0x11c00606000000001040030300000000041000018800216000201100000000800000002000021840020004000000fc03e0610400004082040
private def ex743_82_p : Point := (76,⟨[8191,11887,27823,94207],[1,1],590298869059042671081,70,94208⟩)
private def ex743_83_w : Tree := unpack 36 0x23817c07e01f001850008200208004000821000318108004042080040000004108001080c2042020850008004103001040820600008004200080
private def ex743_83_p : Point := (77,⟨[23,8191,11887,27823],[1,1],144117464608341009,58,27824⟩)
private def ex743_84_w : Tree := unpack 25 0x3021800c0840420a000040001000800100086101080010808214005001002000410308580082100
private def ex743_84_p : Point := (75,⟨[37,25943,262111,380383],[1],73787474206426815993,67,380384⟩)
private def ex743_85_w : Tree := unpack 26 0xa041080020c00006500100000000820d10000204101000040020004108001042001400000400200100
private def ex743_85_p : Point := (73,⟨[37,8191,11887,131071,415087,1048573],[1],158456371369459394211093835539,98,1048574⟩)
private def ex743_86_w : Tree := unpack 29 0x45031000000008203384000881620b0040428014008004000c4100080000028004000000002820010008000280100
private def ex743_86_p : Point := (73,⟨[37,11887,131071,415087,524287,1048447],[1],10141207766483110806905508251697,104,1048448⟩)
private def ex743_87_w : Tree := unpack 28 0x2381942000010a08204002100001010818010000001902c410008004000800400a000fc03e1000c001040c0040
private def ex743_87_p : Point := (74,⟨[37,8191,11887,131071,415087,524287],[1],79228261242831693561394155441,97,524288⟩)
private def ex743_88_w : Tree := unpack 31 0x1003e1020a084042020000c08504202160020819000810003081040000020b0040000014003081042000410000104082100
private def ex743_88_p : Point := (75,⟨[37,8191,11887,131071,415087],[1],151116203992911694475343,78,415088⟩)
private def ex743_89_w : Tree := unpack 36 0x3501042801620a0858c2821010a0058028216100084040001010a0019408014002105002021000a0050028214108085002801400800500280060
private def ex743_89_p : Point := (72,⟨[37,25943,131071,380383,1048447,16777183],[1],649037115713947631467129495050873,110,16777184⟩)
private def ex743_90_w : Tree := unpack 36 0x201080841000800004200044021807c1c206203004000800620a08404284002000000014200100001040c00020b001002801010c08400082060
private def ex743_90_p : Point := (75,⟨[37,8191,25943,131071,380383],[1],302232341556597290114343,79,380384⟩)
private def ex743_91_w : Tree := unpack 33 0x470a104002c00610a085802041400a081042021010b000fc03e0820b085082821600e0018814404308001040821000400400140140
private def ex743_91_p : Point := (76,⟨[37,8191,11887,25943,131071],[1],9444785503251386070327,74,131072⟩)
private def ex743_92_w : Tree := unpack 57 0x4701f86080061000a005042800010a085042000420b08404282100080850008804208100040020010b006042021610b0000428001f02101081041610c001841020000800108280040050010420214002081040841600300004082100
private def ex743_92_p : Point := (77,⟨[37,8191,11887,25943],[1],72058544630401737,57,25944⟩)
private def ex743_203_w : Tree := unpack 27 0x3a417e09f03f817c07e01f031018408414002104001400410a0038410404208001082800600300204082140
private def ex743_203_p : Point := (78,⟨[23,37,47,8191,11887],[1,1],9007665275272437,54,11888⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ex743_203 : Closed true ex743_203_p := by
  have ex743_28 : Closed true ex743_28_p := join _ [] ex743_28_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_28_p.1 ex743_28_p.2 ex743_28_w = true))
  have ex743_58 : Closed true ex743_58_p := join _ [] ex743_58_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_58_p.1 ex743_58_p.2 ex743_58_w = true))
  have ex743_59 : Closed true ex743_59_p := join _ [] ex743_59_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_59_p.1 ex743_59_p.2 ex743_59_w = true))
  have ex743_79 : Closed true ex743_79_p := join _ [] ex743_79_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_79_p.1 ex743_79_p.2 ex743_79_w = true))
  have ex743_80 : Closed true ex743_80_p := join _ [⟨_,ex743_79⟩] ex743_80_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_79_p] ex743_80_p.1 ex743_80_p.2 ex743_80_w = true))
  have ex743_81 : Closed true ex743_81_p := join _ [] ex743_81_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_81_p.1 ex743_81_p.2 ex743_81_w = true))
  have ex743_82 : Closed true ex743_82_p := join _ [⟨_,ex743_80⟩,⟨_,ex743_81⟩] ex743_82_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_80_p,ex743_81_p] ex743_82_p.1 ex743_82_p.2 ex743_82_w = true))
  have ex743_83 : Closed true ex743_83_p := join _ [⟨_,ex743_59⟩,⟨_,ex743_78⟩,⟨_,ex743_82⟩] ex743_83_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_59_p,ex743_78_p,ex743_82_p] ex743_83_p.1 ex743_83_p.2 ex743_83_w = true))
  have ex743_84 : Closed true ex743_84_p := join _ [] ex743_84_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_84_p.1 ex743_84_p.2 ex743_84_w = true))
  have ex743_85 : Closed true ex743_85_p := join _ [] ex743_85_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_85_p.1 ex743_85_p.2 ex743_85_w = true))
  have ex743_86 : Closed true ex743_86_p := join _ [] ex743_86_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_86_p.1 ex743_86_p.2 ex743_86_w = true))
  have ex743_87 : Closed true ex743_87_p := join _ [⟨_,ex743_85⟩,⟨_,ex743_86⟩] ex743_87_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_85_p,ex743_86_p] ex743_87_p.1 ex743_87_p.2 ex743_87_w = true))
  have ex743_88 : Closed true ex743_88_p := join _ [⟨_,ex743_87⟩] ex743_88_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_87_p] ex743_88_p.1 ex743_88_p.2 ex743_88_w = true))
  have ex743_89 : Closed true ex743_89_p := join _ [] ex743_89_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_89_p.1 ex743_89_p.2 ex743_89_w = true))
  have ex743_90 : Closed true ex743_90_p := join _ [⟨_,ex743_89⟩] ex743_90_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_89_p] ex743_90_p.1 ex743_90_p.2 ex743_90_w = true))
  have ex743_91 : Closed true ex743_91_p := join _ [⟨_,ex743_88⟩,⟨_,ex743_90⟩] ex743_91_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_88_p,ex743_90_p] ex743_91_p.1 ex743_91_p.2 ex743_91_w = true))
  have ex743_92 : Closed true ex743_92_p := join _ [⟨_,ex743_84⟩,⟨_,ex743_91⟩] ex743_92_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_84_p,ex743_91_p] ex743_92_p.1 ex743_92_p.2 ex743_92_w = true))
  have ex743_203 : Closed true ex743_203_p := join _ [⟨_,ex743_28⟩,⟨_,ex743_57⟩,⟨_,ex743_58⟩,⟨_,ex743_83⟩,⟨_,ex743_92⟩,⟨_,ex743_202⟩] ex743_203_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_28_p,ex743_57_p,ex743_58_p,ex743_83_p,ex743_92_p,ex743_202_p] ex743_203_p.1 ex743_203_p.2 ex743_203_w = true))
  exact ex743_203

private def ex743_207_w : Tree := unpack 16 0x21819008814002105000c014003004000c21000800204200100
private def ex743_207_p : Point := (75,⟨[37,47,743,8831,131071,524221],[1],604468516878633085816107,80,524222⟩)
private def ex743_208_w : Tree := unpack 37 0x480b084042c0161080850428210108085042820000b006800840020210184280100020010408210000f811008610002084002001000208400200080
private def ex743_208_p : Point := (76,⟨[37,47,743,8831,131071,262111],[1],302234834979093544051737,79,262112⟩)
private def ex743_209_w : Tree := unpack 22 0xc80a30510680084061080040028004203084002000620a001840821000a00204082100
private def ex743_209_p : Point := (75,⟨[37,47,8191,8831,131071,190207,524287],[1],1267660531133847061005697172511,101,524288⟩)
private def ex743_210_w : Tree := unpack 20 0x41018c0861410a08584200062021058008204008002002800a10008400082140
private def ex743_210_p : Point := (75,⟨[8191,8831,131071,190207,445183],[1],618974658938305708234594941,90,445184⟩)
private def ex743_211_w : Tree := unpack 13 0x1410c1050800400000005042c21010a00508380160
private def ex743_211_p : Point := (72,⟨[37,47,131071,190207,262111,524287,565183,786431],[],680565399433710549121810058172232493291,130,786432⟩)
private def ex743_212_w : Tree := unpack 25 0x450220608286100080850030016208000002c00610a0040003e0a20b005082821400808500200100
private def ex743_212_p : Point := (73,⟨[37,47,131071,190207,262111,524287,565183],[1],2596154269479625863382076971173183,112,565184⟩)
private def ex743_213_w : Tree := unpack 19 0x11803e06408085042021a0051850020010008004002800420800400200100
private def ex743_213_p : Point := (74,⟨[37,47,8831,131071,190207,262111,524287],[1],40564982233674006471403283064831,106,524288⟩)
private def ex743_214_w : Tree := unpack 22 0x10a1010a1000030216208004042001420a085042021e100104002001400a00500102100
private def ex743_214_p : Point := (72,⟨[37,47,8831,131071,190207,524221,1048573],[1],162259464666351057160712745802839,108,1048574⟩)
private def ex743_215_w : Tree := unpack 33 0xa808085040001c108005842821010a085842820000d084082c01600418504380142000058428210004081040040000000500300160
private def ex743_215_p : Point := (68,⟨[37,47,524221,565183,16777183,33554167,97385983],[1],21778071567409242570246295988399241790821,135,97385984⟩)
private def ex743_216_w : Tree := unpack 30 0x10c1000c00114086140080860020004400004002001000a00108000000000018808810008004000000000210000000100
private def ex743_216_p : Point := (67,⟨[37,190207,524221,33554167,72343423,3154110403],[1],21778071483093587179776391546977265629087,135,3154110404⟩)
private def ex743_217_w : Tree := unpack 35 0x1b80d003f0f000000001000a000002001c000f860014a0000e005002800000808184002000022058028010008005002001000800400200100
private def ex743_217_p : Point := (69,⟨[37,47,190207,524221,565183,16777183,33554167],[1],42535296466866384678366261611442116709,126,33554168⟩)
private def ex743_218_w : Tree := unpack 23 0x18814a01f04280000c81010c001800000000a00100000000031050000010004081880000c0
private def ex743_218_p : Point := (71,⟨[37,47,190207,524221,524287,565183,4194271],[1],166153516679036379090867729018527613,118,4194272⟩)
private def ex743_219_w : Tree := unpack 17 0x430a1850c0001800b085042021600c08180382001080007c002080
private def ex743_219_p : Point := (72,⟨[37,47,131071,190207,524221,524287,565183],[1],5192298634169794284589413538178013,113,565184⟩)
private def ex743_220_w : Tree := unpack 34 0xca0a701f81142c214100005042c01410808700004140020040028001f080050020000403105800821000a004002000420800400200100
private def ex743_220_p : Point := (74,⟨[37,47,8831,131071,190207,524221],[1],154743126769763342333545443,88,524222⟩)
private def ex743_221_w : Tree := unpack 34 0x8806302200040000600200500340100042811400200002001000801400a084043400430c0010808210008002002001000010500200100
private def ex743_221_p : Point := (74,⟨[8831,131071,190207,262111,445183],[1],19807113518371169270062008861,95,445184⟩)
private def ex743_222_w : Tree := unpack 32 0x3406082c0101080870028610008085042801610c08508384001030050420014108085000be03f00f82881421000800104200000
private def ex743_222_p : Point := (75,⟨[37,47,8831,131071,190207,262111],[1],77371710978288621444749313,87,262112⟩)
private def ex743_223_w : Tree := unpack 33 0x1420b0850c2c600208004002c206300000080000000e00504082001000058820018100005842801010a104042820030800400200180
private def ex743_223_p : Point := (74,⟨[37,47,8831,131071,190207,196583,524287],[],10141232661534409994452568561581,104,524288⟩)
private def ex743_224_w : Tree := unpack 45 0x690a1040820410100085042c21410a004043801410a084000fe14308005842801020b085042821800b0017c2821410a085042821e008100042021400b000fc03e0420208500000060
private def ex743_224_p : Point := (76,⟨[37,47,8191,8831,131071,190207],[1],2417875192659453812521953,82,190208⟩)
private def ex743_225_w : Tree := unpack 30 0x2c61630a0040428010208006003061030b005002801420a005002021400a105042c21420a080042821400a084042c0180
private def ex743_225_p : Point := (76,⟨[37,743,8191,8831,131071,144383],[],9671484632950290045008611,84,144384⟩)
private def ex743_226_w : Tree := unpack 24 0x35817c07e1600b085883821010c004042c21c000f85002801400a001040820400210204200100
private def ex743_226_p : Point := (77,⟨[37,47,743,8191,8831,131071],[1],9444874626832735823097,74,131072⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ex743_226 : Closed true ex743_226_p := by
  have ex743_207 : Closed true ex743_207_p := join _ [] ex743_207_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_207_p.1 ex743_207_p.2 ex743_207_w = true))
  have ex743_208 : Closed true ex743_208_p := join _ [⟨_,ex743_207⟩] ex743_208_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_207_p] ex743_208_p.1 ex743_208_p.2 ex743_208_w = true))
  have ex743_209 : Closed true ex743_209_p := join _ [] ex743_209_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_209_p.1 ex743_209_p.2 ex743_209_w = true))
  have ex743_210 : Closed true ex743_210_p := join _ [] ex743_210_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_210_p.1 ex743_210_p.2 ex743_210_w = true))
  have ex743_211 : Closed true ex743_211_p := join _ [] ex743_211_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_211_p.1 ex743_211_p.2 ex743_211_w = true))
  have ex743_212 : Closed true ex743_212_p := join _ [⟨_,ex743_211⟩] ex743_212_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_211_p] ex743_212_p.1 ex743_212_p.2 ex743_212_w = true))
  have ex743_213 : Closed true ex743_213_p := join _ [⟨_,ex743_212⟩] ex743_213_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_212_p] ex743_213_p.1 ex743_213_p.2 ex743_213_w = true))
  have ex743_214 : Closed true ex743_214_p := join _ [] ex743_214_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_214_p.1 ex743_214_p.2 ex743_214_w = true))
  have ex743_215 : Closed true ex743_215_p := join _ [] ex743_215_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_215_p.1 ex743_215_p.2 ex743_215_w = true))
  have ex743_216 : Closed true ex743_216_p := join _ [] ex743_216_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_216_p.1 ex743_216_p.2 ex743_216_w = true))
  have ex743_217 : Closed true ex743_217_p := join _ [⟨_,ex743_215⟩,⟨_,ex743_216⟩] ex743_217_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_215_p,ex743_216_p] ex743_217_p.1 ex743_217_p.2 ex743_217_w = true))
  have ex743_218 : Closed true ex743_218_p := join _ [⟨_,ex743_217⟩] ex743_218_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_217_p] ex743_218_p.1 ex743_218_p.2 ex743_218_w = true))
  have ex743_219 : Closed true ex743_219_p := join _ [⟨_,ex743_218⟩] ex743_219_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_218_p] ex743_219_p.1 ex743_219_p.2 ex743_219_w = true))
  have ex743_220 : Closed true ex743_220_p := join _ [⟨_,ex743_214⟩,⟨_,ex743_219⟩] ex743_220_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_214_p,ex743_219_p] ex743_220_p.1 ex743_220_p.2 ex743_220_w = true))
  have ex743_221 : Closed true ex743_221_p := join _ [] ex743_221_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_221_p.1 ex743_221_p.2 ex743_221_w = true))
  have ex743_222 : Closed true ex743_222_p := join _ [⟨_,ex743_213⟩,⟨_,ex743_220⟩,⟨_,ex743_221⟩] ex743_222_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_213_p,ex743_220_p,ex743_221_p] ex743_222_p.1 ex743_222_p.2 ex743_222_w = true))
  have ex743_223 : Closed true ex743_223_p := join _ [] ex743_223_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_223_p.1 ex743_223_p.2 ex743_223_w = true))
  have ex743_224 : Closed true ex743_224_p := join _ [⟨_,ex743_209⟩,⟨_,ex743_210⟩,⟨_,ex743_222⟩,⟨_,ex743_223⟩] ex743_224_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_209_p,ex743_210_p,ex743_222_p,ex743_223_p] ex743_224_p.1 ex743_224_p.2 ex743_224_w = true))
  have ex743_225 : Closed true ex743_225_p := join _ [] ex743_225_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_225_p.1 ex743_225_p.2 ex743_225_w = true))
  have ex743_226 : Closed true ex743_226_p := join _ [⟨_,ex743_208⟩,⟨_,ex743_224⟩,⟨_,ex743_225⟩] ex743_226_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_208_p,ex743_224_p,ex743_225_p] ex743_226_p.1 ex743_226_p.2 ex743_226_w = true))
  exact ex743_226

private def ex743_231_w : Tree := unpack 34 0x146082021010c34010003081041001000210500200043022028828014002185000c210008001040c006002080000c008206084000c2100
private def ex743_231_p : Point := (76,⟨[37,743,8647,131071,262111],[1,1],18889631675149836350781,75,262112⟩)
private def ex743_232_w : Tree := unpack 27 0x28c0881410e0020c0c61400800104082040080040008210008001080840610a004000c00420308184200060
private def ex743_232_p : Point := (75,⟨[37,8191,8647,131071,190207,524287],[1,1],79228592309352996358449057243,97,524288⟩)
private def ex743_233_w : Tree := unpack 37 0x43021010428004002281a0084000000050420214108004080021000a006842c016002080040c0061000818008408002004000841000a00400200060
private def ex743_233_p : Point := (71,⟨[37,190207,262111,1048573,4194271,4427263],[1,1],83076765655852679418237805413405273,117,4427264⟩)
private def ex743_234_w : Tree := unpack 24 0x41807c18404302185000881410c080082001000a005000c01000a001082000000200108080040
private def ex743_234_p : Point := (72,⟨[37,8647,190207,262111,1048573,4194271],[1,1],162259344571614136980229614416337,108,4194272⟩)
private def ex743_235_w : Tree := unpack 14 0x8a04000f800808204102081042000400208104000040
private def ex743_235_p : Point := (73,⟨[37,8647,131071,190207,262111,1048573],[1,1],5070605726798777796698323925937,103,1048574⟩)
private def ex743_236_w : Tree := unpack 35 0x1140ce14000085000c0080030010008200002201102c0044000018820010000000002000600b0010c20000003004000841400008400200060
private def ex743_236_p : Point := (72,⟨[37,190207,262111,524287,830111,4194271],[1],2596148861562079621100590498936113,112,4194272⟩)
private def ex743_237_w : Tree := unpack 30 0xca1020c000042c0043032020800004100004000000000c0010008a101000018c2c014002080002001000800500082100
private def ex743_237_p : Point := (72,⟨[37,8647,131071,262111,524287,786431,6086623],[1],21267651627396829361910361586493111159,125,6086624⟩)
private def ex743_238_w : Tree := unpack 33 0x450b0011c1020010800114200043080040020010008004000000430000400200000080040028200003101080c21000000104000060
private def ex743_238_p : Point := (72,⟨[37,131071,190207,262111,524287,786431,4427263],[1],340282405084282925365051842584193221199,129,4427264⟩)
private def ex743_239_w : Tree := unpack 17 0x64000800008c0640b0068028010008004002001000000500082000
private def ex743_239_p : Point := (71,⟨[8647,190207,524287,786431,4194271,19396213],[1],42535297908864434467580920005511611129,126,19396214⟩)
private def ex743_240_w : Tree := unpack 33 0x4c0a0850c2c0000080840028004508087802021400c0050008016102084042001410b082040001000b005800841400800400200100
private def ex743_240_p : Point := (70,⟨[37,8647,190207,262111,786431,16777183,33554167],[1],5444517926254941644369441331657561031983,133,33554168⟩)
private def ex743_241_w : Tree := unpack 37 0x480628000002100030018800000000001a028003f0a005000000830a0050000010008004042821610a0007c28004508004000000410800400200100
private def ex743_241_p : Point := (72,⟨[37,8647,190207,262111,524287,786431,4194271],[1],21267650050916822472566567162976205431,125,4194272⟩)
private def ex743_242_w : Tree := unpack 18 0x901420f105000821400d080000be03f00f85800820010800184200100
private def ex743_242_p : Point := (73,⟨[37,8647,131071,190207,262111,524287,786431],[1],664614222548738228479221424800270231,120,786432⟩)
private def ex743_243_w : Tree := unpack 29 0x6602f818c2021010b000fc0840c1030840008001f002040028216002101080c204108001000800400308500082080
private def ex743_243_p : Point := (74,⟨[37,8647,131071,190207,262111,524287],[1,1],2535305281259531586925826009403,102,524288⟩)
private def ex743_244_w : Tree := unpack 26 0x8a044021820008400000000002021410a0870028006208004000841400a0010c2000410b00400280040
private def ex743_244_p : Point := (73,⟨[37,8647,131071,190207,524221,786431],[1],2535302056843336375801489391643,102,786432⟩)
private def ex743_245_w : Tree := unpack 25 0x63023011008606003001000c000000001902000c2080040020010000001880000000000000280060
private def ex743_245_p : Point := (73,⟨[37,131071,190207,196583,524287,4427263],[1],324518590001875525014179223920937,109,4427264⟩)
private def ex743_246_w : Tree := unpack 48 0x2485042021000220004000040020000011614208004040020000a08504202100051840400018108104002800420b001802821410e0058028014008004002001000a005000000620a00400200100
private def ex743_246_p : Point := (72,⟨[37,8647,190207,196583,4194271,16777183],[1],649037133174405210618094232046177,110,16777184⟩)
private def ex743_247_w : Tree := unpack 35 0x21808c10000200042000000800000002100030020400000000f84042821420c00504082001080050420008102105001000440800400000060
private def ex743_247_p : Point := (73,⟨[37,8647,190207,196583,524287,4194271],[1],20282411620628408515263186354753,105,4194272⟩)
private def ex743_248_w : Tree := unpack 44 0x2604002041410b005002841000008400282102080040028200208004000ce161080840008600002080042000400a084042001600b001000c20400d001882801400a00500280140
private def ex743_248_p : Point := (72,⟨[37,8647,190207,524287,3145327,67108351],[1],5192296884661744192392335563203417,113,67108352⟩)
private def ex743_249_w : Tree := unpack 36 0x2606042021420a1058028014300005003c014000f840010e1a1080060420006208105002001400a0040020010000000001020000800000200100
private def ex743_249_p : Point := (73,⟨[37,8647,131071,190207,524287,3145327],[1],10141205003971852520129064333657,104,3145328⟩)
private def ex743_250_w : Tree := unpack 47 0x11408e05f0a1058c2820000b086802c2041000060428003f00f8190084044001800000004008004000001010b0020c200140020840020010002080042000600a085042821010000500200100
private def ex743_250_p : Point := (75,⟨[37,8647,131071,190207,196583],[1],1208928533916670078321119,81,196584⟩)
private def ex743_251_w : Tree := unpack 33 0x6403f82900c805f0010108088004000040000000000080001000600800100084000020800008003f0410400200001080007c0c2140
private def ex743_251_p : Point := (76,⟨[37,8191,8647,131071,190207],[1,1],151116835453392886641189,78,190208⟩)
private def ex743_252_w : Tree := unpack 20 0x2280fc0880010800010200100080010000000000f81040c21000210104200060
private def ex743_252_p : Point := (77,⟨[37,743,8191,8647,131071],[1,1],590303241951510274461,70,131072⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ex743_252 : Closed true ex743_252_p := by
  have ex743_231 : Closed true ex743_231_p := join _ [] ex743_231_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_231_p.1 ex743_231_p.2 ex743_231_w = true))
  have ex743_232 : Closed true ex743_232_p := join _ [] ex743_232_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_232_p.1 ex743_232_p.2 ex743_232_w = true))
  have ex743_233 : Closed true ex743_233_p := join _ [] ex743_233_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_233_p.1 ex743_233_p.2 ex743_233_w = true))
  have ex743_234 : Closed true ex743_234_p := join _ [⟨_,ex743_233⟩] ex743_234_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_233_p] ex743_234_p.1 ex743_234_p.2 ex743_234_w = true))
  have ex743_235 : Closed true ex743_235_p := join _ [⟨_,ex743_234⟩] ex743_235_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_234_p] ex743_235_p.1 ex743_235_p.2 ex743_235_w = true))
  have ex743_236 : Closed true ex743_236_p := join _ [] ex743_236_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_236_p.1 ex743_236_p.2 ex743_236_w = true))
  have ex743_237 : Closed true ex743_237_p := join _ [] ex743_237_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_237_p.1 ex743_237_p.2 ex743_237_w = true))
  have ex743_238 : Closed true ex743_238_p := join _ [] ex743_238_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_238_p.1 ex743_238_p.2 ex743_238_w = true))
  have ex743_239 : Closed true ex743_239_p := join _ [] ex743_239_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_239_p.1 ex743_239_p.2 ex743_239_w = true))
  have ex743_240 : Closed true ex743_240_p := join _ [] ex743_240_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_240_p.1 ex743_240_p.2 ex743_240_w = true))
  have ex743_241 : Closed true ex743_241_p := join _ [⟨_,ex743_239⟩,⟨_,ex743_240⟩] ex743_241_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_239_p,ex743_240_p] ex743_241_p.1 ex743_241_p.2 ex743_241_w = true))
  have ex743_242 : Closed true ex743_242_p := join _ [⟨_,ex743_237⟩,⟨_,ex743_238⟩,⟨_,ex743_241⟩] ex743_242_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_237_p,ex743_238_p,ex743_241_p] ex743_242_p.1 ex743_242_p.2 ex743_242_w = true))
  have ex743_243 : Closed true ex743_243_p := join _ [⟨_,ex743_235⟩,⟨_,ex743_236⟩,⟨_,ex743_242⟩] ex743_243_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_235_p,ex743_236_p,ex743_242_p] ex743_243_p.1 ex743_243_p.2 ex743_243_w = true))
  have ex743_244 : Closed true ex743_244_p := join _ [] ex743_244_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_244_p.1 ex743_244_p.2 ex743_244_w = true))
  have ex743_245 : Closed true ex743_245_p := join _ [] ex743_245_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_245_p.1 ex743_245_p.2 ex743_245_w = true))
  have ex743_246 : Closed true ex743_246_p := join _ [] ex743_246_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_246_p.1 ex743_246_p.2 ex743_246_w = true))
  have ex743_247 : Closed true ex743_247_p := join _ [⟨_,ex743_246⟩] ex743_247_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_246_p] ex743_247_p.1 ex743_247_p.2 ex743_247_w = true))
  have ex743_248 : Closed true ex743_248_p := join _ [] ex743_248_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_248_p.1 ex743_248_p.2 ex743_248_w = true))
  have ex743_249 : Closed true ex743_249_p := join _ [⟨_,ex743_248⟩] ex743_249_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_248_p] ex743_249_p.1 ex743_249_p.2 ex743_249_w = true))
  have ex743_250 : Closed true ex743_250_p := join _ [⟨_,ex743_245⟩,⟨_,ex743_247⟩,⟨_,ex743_249⟩] ex743_250_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_245_p,ex743_247_p,ex743_249_p] ex743_250_p.1 ex743_250_p.2 ex743_250_w = true))
  have ex743_251 : Closed true ex743_251_p := join _ [⟨_,ex743_232⟩,⟨_,ex743_243⟩,⟨_,ex743_244⟩,⟨_,ex743_250⟩] ex743_251_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_232_p,ex743_243_p,ex743_244_p,ex743_250_p] ex743_251_p.1 ex743_251_p.2 ex743_251_w = true))
  have ex743_252 : Closed true ex743_252_p := join _ [⟨_,ex743_231⟩,⟨_,ex743_251⟩] ex743_252_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_231_p,ex743_251_p] ex743_252_p.1 ex743_252_p.2 ex743_252_w = true))
  exact ex743_252

private def ex743_4_w : Tree := unpack 48 0x42811000616002181040c01400008400200062000018820004208000000c40010800108280080020000c0c408300085000861000800400000000021010000000003081040820800400108000080
private def ex743_4_p : Point := (77,⟨[23,743,16381,27823],[1,1],18015098814796491,55,27824⟩)
private def ex743_5_w : Tree := unpack 15 0x50c2841420a084003801600b0810800000104004042c21e0
private def ex743_5_p : Point := (71,⟨[23,37,16381,131071,190207,288751,6291437],[],162259282590217759583645820339413,108,6291438⟩)
private def ex743_6_w : Tree := unpack 29 0x4b0230580000000080000000000004084002821000a0840420218008001080c414002100002001000800000000000
private def ex743_6_p : Point := (70,⟨[23,37,131071,288751,1048573,6086623,33548287],[1],5316911984993315477155749944518444293,123,33548288⟩)
private def ex743_7_w : Tree := unpack 18 0x9201f0a00500300041080019c2801000a004001400800800000000000
private def ex743_7_p : Point := (71,⟨[23,37,16381,131071,288751,1048573,6086623],[1],2596148507557941805830155794278159,112,6086624⟩)
private def ex743_8_w : Tree := unpack 22 0x11214001f807c2841610a085042801800a0028420214008105042821400c001040c0060
private def ex743_8_p : Point := (72,⟨[23,37,16381,131071,190207,288751,1048573],[1],81129654190357023436729438173231,107,1048574⟩)
private def ex743_9_w : Tree := unpack 33 0x840a0840438006500f850828616108104002801820c10400280142030850400016000081040001000a001082000410800400200100
private def ex743_9_p : Point := (74,⟨[23,37,16381,131071,190207,288751],[1],77371488861869439168021147,87,288752⟩)
private def ex743_10_w : Tree := unpack 19 0x100c41010800500202100021840420214108105803000420800400200100
private def ex743_10_p : Point := (75,⟨[37,16381,18047,131071,136711],[1],151116401641987016420709,78,136712⟩)
private def ex743_11_w : Tree := unpack 25 0x4701f860420004400f80042800430a004000c000003205802c0063080040020000002001000c2100
private def ex743_11_p : Point := (76,⟨[23,37,743,16381,18047,131071],[1],18889688376647937061491,75,131072⟩)
private def ex743_12_w : Tree := unpack 23 0x194084160021000008010005205842c2160071840428210004105002801000800400200100
private def ex743_12_p : Point := (75,⟨[37,16381,18047,94207,190207],[1],151116261378055713107661,78,190208⟩)
private def ex743_13_w : Tree := unpack 28 0x23820c300140021040020001f062800420000108003102801400a0010400000000001000800430800400200000
private def ex743_13_p : Point := (76,⟨[37,743,16381,18047,94207],[1],590300999457934749189,70,94208⟩)
private def ex743_14_w : Tree := unpack 29 0x690b0840428003f0b084043021810b0007c084061020010028204100085000c404202001042000400210000000000
private def ex743_14_p : Point := (77,⟨[23,37,743,16381,18047],[1],144117984730779021,58,18048⟩)
private def ex743_15_w : Tree := unpack 24 0x4400fc0c4001020018420001f03081800881600c002040c2140030000808004003105000c0060
private def ex743_15_p : Point := (78,⟨[23,37,47,743,16381],[1,1],1125984144015063,51,16382⟩)
private def ex743_204_w : Tree := unpack 27 0x508304103080858028410100004080001000b0840430014108104042001600a105043421010b085002821e0
private def ex743_204_p : Point := (77,⟨[23,743,8191,62597],[],2251853945616571,52,62598⟩)
private def ex743_205_w : Tree := unpack 43 0x1203861420a080002821410a080000041000808580302002080040003e00202085840041010a085042801600200108102042020020408204108001000c00820200500000100
private def ex743_205_p : Point := (78,⟨[23,743,8191,10433],[1],1125944959724157,51,10434⟩)
private def ex743_206_w : Tree := unpack 26 0x8c1400a0860008a1400a000080820610208400082060030818808404108004000c00410300400200040
private def ex743_206_p : Point := (77,⟨[37,47,8191,8831,190207],[1],18447064512054182943,65,190208⟩)
private def ex743_227_w : Tree := unpack 21 0x1c3080850020610108084042c21430b080000020000a081040020000d00700202160
private def ex743_227_p : Point := (75,⟨[37,47,743,8191,131071,423883],[],151116211506652344351407,78,423884⟩)
private def ex743_228_w : Tree := unpack 45 0x1430a285042021610a0840038001f0a086042c01420a085042801410a086802c61040b004002821600a084002841410b084002c214108084000021400b085880c20010008580202140
private def ex743_228_p : Point := (77,⟨[37,47,743,8191,105971],[],288234178443718729,59,105972⟩)
private def ex743_229_w : Tree := unpack 49 0x1040b0858c2061410808408202141080850420210108005042001020b105002801400a104042001010e000042001800a185880801400a105042c2160000070428210008085042021010208004200180
private def ex743_229_p : Point := (77,⟨[37,47,8191,8831,71327],[],2305862858975201941,62,71328⟩)
private def ex743_230_w : Tree := unpack 51 0x12c0fe1430a1040828010008080042c014208005842821800b0840430005f01f85082041620b10408202100081040020210000085803821010d0858030018000f840028004608004002001000200180200100
private def ex743_230_p : Point := (78,⟨[37,47,743,8191,8831],[1],72059224594553607,57,8832⟩)
private def ex743_253_w : Tree := unpack 33 0x45021010414006102080000c814002181080001000a00100086043020018c084000000000000004100003000820400200500000100
private def ex743_253_p : Point := (76,⟨[37,8647,71327,262111],[1],4611697012441550793,63,262112⟩)
private def ex743_254_w : Tree := unpack 34 0x8a0450a000fc08810108085042c20010a004042c01010a001840c2100000000003e042000810420008102081840821000208000102060
private def ex743_254_p : Point := (78,⟨[37,743,8191,8647],[1,1],4503690686357091,53,8648⟩)
private def ex743_255_w : Tree := unpack 27 0x2b017e09f02180042c00620b0010820004108004000fe05f01f807c0861400a005000800410208400080060
private def ex743_255_p : Point := (79,⟨[23,37,47,743,8191],[1,1],563026440609693,50,8192⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ex743_255 : Closed true ex743_255_p := by
  have ex743_4 : Closed true ex743_4_p := join _ [] ex743_4_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_4_p.1 ex743_4_p.2 ex743_4_w = true))
  have ex743_5 : Closed true ex743_5_p := join _ [] ex743_5_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_5_p.1 ex743_5_p.2 ex743_5_w = true))
  have ex743_6 : Closed true ex743_6_p := join _ [] ex743_6_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_6_p.1 ex743_6_p.2 ex743_6_w = true))
  have ex743_7 : Closed true ex743_7_p := join _ [⟨_,ex743_6⟩] ex743_7_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_6_p] ex743_7_p.1 ex743_7_p.2 ex743_7_w = true))
  have ex743_8 : Closed true ex743_8_p := join _ [⟨_,ex743_5⟩,⟨_,ex743_7⟩] ex743_8_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_5_p,ex743_7_p] ex743_8_p.1 ex743_8_p.2 ex743_8_w = true))
  have ex743_9 : Closed true ex743_9_p := join _ [⟨_,ex743_8⟩] ex743_9_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_8_p] ex743_9_p.1 ex743_9_p.2 ex743_9_w = true))
  have ex743_10 : Closed true ex743_10_p := join _ [] ex743_10_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_10_p.1 ex743_10_p.2 ex743_10_w = true))
  have ex743_11 : Closed true ex743_11_p := join _ [⟨_,ex743_9⟩,⟨_,ex743_10⟩] ex743_11_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_9_p,ex743_10_p] ex743_11_p.1 ex743_11_p.2 ex743_11_w = true))
  have ex743_12 : Closed true ex743_12_p := join _ [] ex743_12_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_12_p.1 ex743_12_p.2 ex743_12_w = true))
  have ex743_13 : Closed true ex743_13_p := join _ [⟨_,ex743_12⟩] ex743_13_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_12_p] ex743_13_p.1 ex743_13_p.2 ex743_13_w = true))
  have ex743_14 : Closed true ex743_14_p := join _ [⟨_,ex743_11⟩,⟨_,ex743_13⟩] ex743_14_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_11_p,ex743_13_p] ex743_14_p.1 ex743_14_p.2 ex743_14_w = true))
  have ex743_15 : Closed true ex743_15_p := join _ [⟨_,ex743_4⟩,⟨_,ex743_14⟩] ex743_15_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_4_p,ex743_14_p] ex743_15_p.1 ex743_15_p.2 ex743_15_w = true))
  have ex743_204 : Closed true ex743_204_p := join _ [] ex743_204_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_204_p.1 ex743_204_p.2 ex743_204_w = true))
  have ex743_205 : Closed true ex743_205_p := join _ [⟨_,ex743_204⟩] ex743_205_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_204_p] ex743_205_p.1 ex743_205_p.2 ex743_205_w = true))
  have ex743_206 : Closed true ex743_206_p := join _ [] ex743_206_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_206_p.1 ex743_206_p.2 ex743_206_w = true))
  have ex743_227 : Closed true ex743_227_p := join _ [] ex743_227_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_227_p.1 ex743_227_p.2 ex743_227_w = true))
  have ex743_228 : Closed true ex743_228_p := join _ [⟨_,ex743_227⟩] ex743_228_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_227_p] ex743_228_p.1 ex743_228_p.2 ex743_228_w = true))
  have ex743_229 : Closed true ex743_229_p := join _ [] ex743_229_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_229_p.1 ex743_229_p.2 ex743_229_w = true))
  have ex743_230 : Closed true ex743_230_p := join _ [⟨_,ex743_206⟩,⟨_,ex743_226⟩,⟨_,ex743_228⟩,⟨_,ex743_229⟩] ex743_230_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_206_p,ex743_226_p,ex743_228_p,ex743_229_p] ex743_230_p.1 ex743_230_p.2 ex743_230_w = true))
  have ex743_253 : Closed true ex743_253_p := join _ [] ex743_253_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_253_p.1 ex743_253_p.2 ex743_253_w = true))
  have ex743_254 : Closed true ex743_254_p := join _ [⟨_,ex743_252⟩,⟨_,ex743_253⟩] ex743_254_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_252_p,ex743_253_p] ex743_254_p.1 ex743_254_p.2 ex743_254_w = true))
  have ex743_255 : Closed true ex743_255_p := join _ [⟨_,ex743_15⟩,⟨_,ex743_27⟩,⟨_,ex743_203⟩,⟨_,ex743_205⟩,⟨_,ex743_230⟩,⟨_,ex743_254⟩] ex743_255_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_15_p,ex743_27_p,ex743_203_p,ex743_205_p,ex743_230_p,ex743_254_p] ex743_255_p.1 ex743_255_p.2 ex743_255_w = true))
  exact ex743_255

private def ex743_273_w : Tree := unpack 16 0x6285082c016002284002000a102084000c21000800500200140
private def ex743_273_p : Point := (76,⟨[23,37,6143,11887,131071,770047],[1],4835713498192780946792457,83,770048⟩)
private def ex743_274_w : Tree := unpack 22 0xc60a302204043c0181081040408400100005040000000a002802001400210400200100
private def ex743_274_p : Point := (74,⟨[23,47,131071,524287,1572607,3518551],[1],316912835313337635213003450339,99,3518552⟩)
private def ex743_275_w : Tree := unpack 23 0x2a42021800c084082821000a0840028001f0a0021420010008001082001000800400200100
private def ex743_275_p : Point := (75,⟨[23,37,47,11887,131071,524287,1572607],[1],39614115672808734442600935591,96,1572608⟩)
private def ex743_276_w : Tree := unpack 13 0x1c6081050020216108085002821600c00600280100
private def ex743_276_p : Point := (73,⟨[23,37,47,6143,11887,4194271,6291437],[],19807043671260768288973404503,95,6291438⟩)
private def ex743_277_w : Tree := unpack 30 0x2841610a106080041000a004042801430b1850800004008180000000010b0040420014108105042821400b005802c2140
private def ex743_277_p : Point := (72,⟨[23,37,47,1048573,4194271,4564607,25161727],[],5192297137585554190413689449299223,113,25161728⟩)
private def ex743_278_w : Tree := unpack 31 0x4182821000a104002c21030800504200140080800428218200104002001010a0007c2821610a085042c21610010600000140
private def ex743_278_p : Point := (73,⟨[23,37,47,6143,1048573,4194271,4564607],[],1267650718735961939008053552407,101,4564608⟩)
private def ex743_279_w : Tree := unpack 27 0x33007e142000000003e1410b085040000440b004000c200102001002c006308001000801000800400080040
private def ex743_279_p : Point := (74,⟨[23,37,47,6143,11887,1048573,4194271],[1],9903523409757540727376135061,94,4194272⟩)
private def ex743_280_w : Tree := unpack 22 0xc60050b0068820010002102040040440d0040000010000001000820a10200100000000
private def ex743_280_p : Point := (72,⟨[23,131071,1048573,7037101,9239071],[1],158456327632856294509710310269,98,9239072⟩)
private def ex743_281_w : Tree := unpack 21 0x650c0007c08204400000080020010800100082040020800028214002101040c0100
private def ex743_281_p : Point := (73,⟨[23,47,6143,131071,1048573,7037101],[1],4951760774485432811062721619,93,7037102⟩)
private def ex743_282_w : Tree := unpack 29 0x47032801020010008004003040010b00004300043000040000000000005082801010a0858003e1600208000080100
private def ex743_282_p : Point := (74,⟨[23,47,6143,131071,1048573,3518551],[1],2475880739075152410459584169,92,3518552⟩)
private def ex743_283_w : Tree := unpack 17 0x1660b084042801400a0818c20014208004000020000d00400202160
private def ex743_283_p : Point := (74,⟨[23,37,47,6143,131071,1048573,2282303],[],19807042863386773907632070903,95,2282304⟩)
private def ex743_284_w : Tree := unpack 19 0x22c0be18208085802801410f000fc202161000007c2c01000a004000c2100
private def ex743_284_p : Point := (75,⟨[23,37,47,6143,11887,131071,1048573],[1],309485180342503052539503861,89,1048574⟩)
private def ex743_285_w : Tree := unpack 13 0x1830a184002820000a086002c61400800504200160
private def ex743_285_p : Point := (75,⟨[23,37,47,6143,11887,131071,524287,786431],[],40564828662698201854878330281843,106,786432⟩)
private def ex743_286_w : Tree := unpack 21 0x84022018c0c20010800008200100000010408004108004001461400800180200100
private def ex743_286_p : Point := (74,⟨[23,37,6143,11887,131071,770047,16777183],[1],81129650294750455223250314108631,107,16777184⟩)
private def ex743_287_w : Tree := unpack 28 0x2101181ca100000850408416108084042821e003001881400400e0018020004208001800820a00800100102000
private def ex743_287_p : Point := (74,⟨[37,6143,11887,524287,770047,12058531],[1],10141206050309530076399109532413,104,12058532⟩)
private def ex743_288_w : Tree := unpack 43 0x1a42c01610a1850428216108085002821800a084042c0142000040007e1010a08504000042022001008614008004000000000000188200100080040010001f0208100082100
private def ex743_288_p : Point := (75,⟨[23,37,6143,11887,131071,524287,770047],[1],2535301722826998544250976903159,102,770048⟩)
private def ex743_289_w : Tree := unpack 40 0x2701fc0be16108000fc28614108085003041410b080002c21600808508282161000050428200000f85042821010a0860400010008085002c01000208180200080
private def ex743_289_p : Point := (76,⟨[23,37,47,6143,11887,131071,524287],[1],154742737745707640676213159,88,524288⟩)
private def ex743_290_w : Tree := unpack 30 0xcc10002505002c004300101102c21000a004002000000a0000400014008001082c00600b001800800400a004000c0100
private def ex743_290_p : Point := (75,⟨[23,37,47,6143,131071,3043063],[1],75557898064587207726993,77,3043064⟩)
private def ex743_291_w : Tree := unpack 23 0x3982c41410d005082001400b184040001a10a0050820018003081002000420208100100040
private def ex743_291_p : Point := (75,⟨[23,37,47,131071,380383,1572607],[1],2417851995132411465541737,82,1572608⟩)
private def ex743_292_w : Tree := unpack 21 0x6601f840428410108081003001020a106003021000e085042c001f0a00188200100
private def ex743_292_p : Point := (76,⟨[23,37,47,6143,131071,380383],[1],9444740361767691249513,74,380384⟩)
private def ex743_293_w : Tree := unpack 48 0x44817c08c0460d00000088140080040020010000004000821a0080040020000100000fc0881020a080003400430a0010408200108000040001000a0050820410100085002c01c000f8500200100
private def ex743_293_p : Point := (77,⟨[23,37,47,6143,11887,131071],[1],295148912228812922457,69,131072⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ex743_293 : Closed true ex743_293_p := by
  have ex743_273 : Closed true ex743_273_p := join _ [] ex743_273_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_273_p.1 ex743_273_p.2 ex743_273_w = true))
  have ex743_274 : Closed true ex743_274_p := join _ [] ex743_274_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_274_p.1 ex743_274_p.2 ex743_274_w = true))
  have ex743_275 : Closed true ex743_275_p := join _ [⟨_,ex743_274⟩] ex743_275_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_274_p] ex743_275_p.1 ex743_275_p.2 ex743_275_w = true))
  have ex743_276 : Closed true ex743_276_p := join _ [] ex743_276_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_276_p.1 ex743_276_p.2 ex743_276_w = true))
  have ex743_277 : Closed true ex743_277_p := join _ [] ex743_277_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_277_p.1 ex743_277_p.2 ex743_277_w = true))
  have ex743_278 : Closed true ex743_278_p := join _ [⟨_,ex743_277⟩] ex743_278_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_277_p] ex743_278_p.1 ex743_278_p.2 ex743_278_w = true))
  have ex743_279 : Closed true ex743_279_p := join _ [⟨_,ex743_276⟩,⟨_,ex743_278⟩] ex743_279_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_276_p,ex743_278_p] ex743_279_p.1 ex743_279_p.2 ex743_279_w = true))
  have ex743_280 : Closed true ex743_280_p := join _ [] ex743_280_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_280_p.1 ex743_280_p.2 ex743_280_w = true))
  have ex743_281 : Closed true ex743_281_p := join _ [⟨_,ex743_280⟩] ex743_281_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_280_p] ex743_281_p.1 ex743_281_p.2 ex743_281_w = true))
  have ex743_282 : Closed true ex743_282_p := join _ [⟨_,ex743_281⟩] ex743_282_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_281_p] ex743_282_p.1 ex743_282_p.2 ex743_282_w = true))
  have ex743_283 : Closed true ex743_283_p := join _ [] ex743_283_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_283_p.1 ex743_283_p.2 ex743_283_w = true))
  have ex743_284 : Closed true ex743_284_p := join _ [⟨_,ex743_279⟩,⟨_,ex743_282⟩,⟨_,ex743_283⟩] ex743_284_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_279_p,ex743_282_p,ex743_283_p] ex743_284_p.1 ex743_284_p.2 ex743_284_w = true))
  have ex743_285 : Closed true ex743_285_p := join _ [] ex743_285_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_285_p.1 ex743_285_p.2 ex743_285_w = true))
  have ex743_286 : Closed true ex743_286_p := join _ [] ex743_286_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_286_p.1 ex743_286_p.2 ex743_286_w = true))
  have ex743_287 : Closed true ex743_287_p := join _ [] ex743_287_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_287_p.1 ex743_287_p.2 ex743_287_w = true))
  have ex743_288 : Closed true ex743_288_p := join _ [⟨_,ex743_286⟩,⟨_,ex743_287⟩] ex743_288_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_286_p,ex743_287_p] ex743_288_p.1 ex743_288_p.2 ex743_288_w = true))
  have ex743_289 : Closed true ex743_289_p := join _ [⟨_,ex743_275⟩,⟨_,ex743_284⟩,⟨_,ex743_285⟩,⟨_,ex743_288⟩] ex743_289_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_275_p,ex743_284_p,ex743_285_p,ex743_288_p] ex743_289_p.1 ex743_289_p.2 ex743_289_w = true))
  have ex743_290 : Closed true ex743_290_p := join _ [] ex743_290_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_290_p.1 ex743_290_p.2 ex743_290_w = true))
  have ex743_291 : Closed true ex743_291_p := join _ [] ex743_291_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_291_p.1 ex743_291_p.2 ex743_291_w = true))
  have ex743_292 : Closed true ex743_292_p := join _ [⟨_,ex743_290⟩,⟨_,ex743_291⟩] ex743_292_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_290_p,ex743_291_p] ex743_292_p.1 ex743_292_p.2 ex743_292_w = true))
  have ex743_293 : Closed true ex743_293_p := join _ [⟨_,ex743_273⟩,⟨_,ex743_289⟩,⟨_,ex743_292⟩] ex743_293_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_273_p,ex743_289_p,ex743_292_p] ex743_293_p.1 ex743_293_p.2 ex743_293_w = true))
  exact ex743_293

private def ex743_260_w : Tree := unpack 28 0xa18500282103081060020214208006802c01600c10580284142030800400218003105800020010c00104002000
private def ex743_260_p : Point := (69,⟨[37,94207,131071,144383,1048573,1572511,6086623],[],170141188139932890787304262464318565871,128,6086624⟩)
private def ex743_261_w : Tree := unpack 42 0x3021020a1050028410200f85882c418208107003801010a005043821010c005042821410c1040830018008085002c2141080840428214008085042821020a085042c0180
private def ex743_261_p : Point := (74,⟨[37,743,49141,94207,131071,144383],[],618975557076499345364286017,90,144384⟩)
private def ex743_262_w : Tree := unpack 27 0x19008e01f032050008404308004000c01000418400102100080040028014000001800c21000a00204000000
private def ex743_262_p : Point := (76,⟨[37,47,743,49141,94207],[1],4611794401653127629,63,94208⟩)
private def ex743_263_w : Tree := unpack 32 0x3404082821410b1050828016100005842841400a0050028416108087802c001f0c001940821400a005001020000000100200100
private def ex743_263_p : Point := (77,⟨[23,37,47,743,49141],[1],1125938319212181,51,49142⟩)
private def ex743_264_w : Tree := unpack 23 0x58428418208105040061010a080000000010a005042021400b085002021410a08008000100
private def ex743_264_p : Point := (77,⟨[47,743,24571,40847],[],9007469335628989,54,40848⟩)
private def ex743_265_w : Tree := unpack 36 0x2181102021010818000002140080800008c10108086802c00a3000040000200000004000c010008004042021610a0840420214108086000c2080
private def ex743_265_p : Point := (77,⟨[37,743,24571,34591],[1],18014858909688621,55,34592⟩)
private def ex743_266_w : Tree := unpack 30 0x604600204002c00430b0800008414000084002001000c00114200160021840020010000000002001000800104200100
private def ex743_266_p : Point := (75,⟨[24571,27823,131071,136711],[1],9444766786597945462983,74,136712⟩)
private def ex743_267_w : Tree := unpack 30 0x8801f0808504280004002850428004308085042800430a004000801000a0000420010008001042000000210400082100
private def ex743_267_p : Point := (76,⟨[23,743,24571,27823,131071],[1],1180604484029612028417,71,131072⟩)
private def ex743_268_w : Tree := unpack 51 0x1c2021010808408000161080011008c06103185802801400808000200100080040000a0450a0040020004208004002001000018400000100080000000610002084002001000a0840003e0400c00004082100
private def ex743_268_p : Point := (77,⟨[23,743,24571,27823],[1],9007366114774527,54,27824⟩)
private def ex743_269_w : Tree := unpack 37 0x4b0c0850828414008084042c01010d001fc0be14208185802021010d0050028214108104042821400c000fc03e1600b001040821000a00108080100
private def ex743_269_p : Point := (78,⟨[23,37,47,743,24571],[1],562980615806811,50,24572⟩)
private def ex743_270_w : Tree := unpack 15 0x1100840e20a0050020008403084002800610800400080100
private def ex743_270_p : Point := (77,⟨[23,37,47,6143,380383],[1],72058200225585303,57,380384⟩)
private def ex743_271_w : Tree := unpack 41 0x4508100002821400010400280004001000808400008000002000040218404202100021000800010000001802c0001080040000210008000040c21400210104280100
private def ex743_271_p : Point := (77,⟨[37,47,11887,282577],[1],4503633416122431,53,282578⟩)
private def ex743_272_w : Tree := unpack 17 0x1030a0868828200008086802001420b085042020000a08404282100
private def ex743_272_p : Point := (77,⟨[37,47,6143,11887,141311],[],4611704303195533573,63,141312⟩)
private def ex743_294_w : Tree := unpack 18 0xce080022830800000008000002000600a086002800810200304200100
private def ex743_294_p : Point := (77,⟨[37,47,6143,11887,94207],[1],9223375971250821903,64,94208⟩)
private def ex743_295_w : Tree := unpack 34 0x15609f03f817c208001080050028410108085802821010a005802821010a0850420003f0c0050438001f03080082001000518180200060
private def ex743_295_p : Point := (78,⟨[23,37,47,6143,11887],[1],2251824676921767,52,11888⟩)
private def ex743_296_w : Tree := unpack 48 0x2580fc28616208185082800000800400202142080000028210208185842021e20a004042001a00a085042001800c085002821010a0007c28006308085003021010c005000821400800500000100
private def ex743_296_p : Point := (79,⟨[23,37,47,743,6143],[1],140750882052063,48,6144⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ex743_296 : Closed true ex743_296_p := by
  have ex743_260 : Closed true ex743_260_p := join _ [] ex743_260_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_260_p.1 ex743_260_p.2 ex743_260_w = true))
  have ex743_261 : Closed true ex743_261_p := join _ [⟨_,ex743_260⟩] ex743_261_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_260_p] ex743_261_p.1 ex743_261_p.2 ex743_261_w = true))
  have ex743_262 : Closed true ex743_262_p := join _ [⟨_,ex743_261⟩] ex743_262_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_261_p] ex743_262_p.1 ex743_262_p.2 ex743_262_w = true))
  have ex743_263 : Closed true ex743_263_p := join _ [⟨_,ex743_262⟩] ex743_263_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_262_p] ex743_263_p.1 ex743_263_p.2 ex743_263_w = true))
  have ex743_264 : Closed true ex743_264_p := join _ [] ex743_264_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_264_p.1 ex743_264_p.2 ex743_264_w = true))
  have ex743_265 : Closed true ex743_265_p := join _ [] ex743_265_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_265_p.1 ex743_265_p.2 ex743_265_w = true))
  have ex743_266 : Closed true ex743_266_p := join _ [] ex743_266_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_266_p.1 ex743_266_p.2 ex743_266_w = true))
  have ex743_267 : Closed true ex743_267_p := join _ [⟨_,ex743_266⟩] ex743_267_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_266_p] ex743_267_p.1 ex743_267_p.2 ex743_267_w = true))
  have ex743_268 : Closed true ex743_268_p := join _ [⟨_,ex743_267⟩] ex743_268_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_267_p] ex743_268_p.1 ex743_268_p.2 ex743_268_w = true))
  have ex743_269 : Closed true ex743_269_p := join _ [⟨_,ex743_263⟩,⟨_,ex743_264⟩,⟨_,ex743_265⟩,⟨_,ex743_268⟩] ex743_269_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_263_p,ex743_264_p,ex743_265_p,ex743_268_p] ex743_269_p.1 ex743_269_p.2 ex743_269_w = true))
  have ex743_270 : Closed true ex743_270_p := join _ [] ex743_270_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_270_p.1 ex743_270_p.2 ex743_270_w = true))
  have ex743_271 : Closed true ex743_271_p := join _ [] ex743_271_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_271_p.1 ex743_271_p.2 ex743_271_w = true))
  have ex743_272 : Closed true ex743_272_p := join _ [] ex743_272_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_272_p.1 ex743_272_p.2 ex743_272_w = true))
  have ex743_294 : Closed true ex743_294_p := join _ [] ex743_294_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_294_p.1 ex743_294_p.2 ex743_294_w = true))
  have ex743_295 : Closed true ex743_295_p := join _ [⟨_,ex743_270⟩,⟨_,ex743_271⟩,⟨_,ex743_272⟩,⟨_,ex743_293⟩,⟨_,ex743_294⟩] ex743_295_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_270_p,ex743_271_p,ex743_272_p,ex743_293_p,ex743_294_p] ex743_295_p.1 ex743_295_p.2 ex743_295_w = true))
  have ex743_296 : Closed true ex743_296_p := join _ [⟨_,ex743_269⟩,⟨_,ex743_295⟩] ex743_296_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_269_p,ex743_295_p] ex743_296_p.1 ex743_296_p.2 ex743_296_w = true))
  exact ex743_296

private def ex743_1_w : Tree := unpack 50 0xc80650a105842021410a0058420216000300082c21010800500004001001010c2000c100000000000400b08504282160021010408200002080000820400200400080100020810828000003100000c0000
private def ex743_1_p : Point := (79,⟨[23,37,47,11887],[1,1],1099702756107,41,11888⟩)
private def ex743_2_w : Tree := unpack 46 0xcc1600d08404202000023840c2841610d105042001410a005042821410b004042041000b004003021010a005802c00610210184200100021810808210008001042001000200500200100
private def ex743_2_p : Point := (77,⟨[37,47,8831,23773],[1],281480189790147,49,23774⟩)
private def ex743_3_w : Tree := unpack 54 0x604203182000040000800000002041021010820004002001080c81000220504200063001040420210100001002041410c085002c004102081002021410808400084140000800028210108084000041400208400100040
private def ex743_3_p : Point := (79,⟨[37,743,8647],[1,1],549834047901,40,8648⟩)
private def ex743_256_w : Tree := unpack 39 0x1410c0430b0018830004104004002800440a001102021810c0040020010003104002000000a104080001400c0050008210008080042c00420b00400200100
private def ex743_256_p : Point := (74,⟨[47,94207,113647,131071,380383],[1],19342878242554110034747389,85,380384⟩)
private def ex743_257_w : Tree := unpack 54 0x14808500385042c21010b0868020214000f8114282101080020c2c004308004000c01000a00104200100080000420000002106042821800c0050028004103084000c81a10a084042041e00d005002800410208400280000
private def ex743_257_p : Point := (77,⟨[47,7103,11887,94207],[1],288236839662787299,59,94208⟩)
private def ex743_258_w : Tree := unpack 38 0x8e0040a00008200100021800008400000000000001020a085802c001f05201182c01610a087002801400a0020020010008002902001600800500200100
private def ex743_258_p : Point := (78,⟨[23,47,7103,11887],[1],70371069158811,47,11888⟩)
private def ex743_259_w : Tree := unpack 48 0x2400082020000800504286141080040038001f080840c2c610000000082c21400a00504284101081050020216008085802c01010a0840428004402101841000400b0018c2800600000400080100
private def ex743_259_p : Point := (79,⟨[23,47,743,7103],[1],4398561822579,43,7104⟩)
private def ex743_297_w : Tree := unpack 41 0x4700101102c21c00410104200100000840020010008104040040000a005042821e00a084080001400c080042021e10a001080c61010b005000c00000210400000100
private def ex743_297_p : Point := (79,⟨[23,37,47,4457],[1],137443570959,38,4458⟩)
private def ex743_298_w : Tree := unpack 66 0xd40df05f827c0fe05f0328404202140023040c0001610a004040021010a000fc0c41010b085842021410808580144140080010820214003085000001400c005001000020010404300041030000008204302201042800020a084043000000008000080100080007c082100
private def ex743_298_p : Point := (80,⟨[23,37,47,743],[1,1],68737204323,37,744⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ex743_298 : Closed true ex743_298_p := by
  have ex743_1 : Closed true ex743_1_p := join _ [] ex743_1_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_1_p.1 ex743_1_p.2 ex743_1_w = true))
  have ex743_2 : Closed true ex743_2_p := join _ [] ex743_2_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_2_p.1 ex743_2_p.2 ex743_2_w = true))
  have ex743_3 : Closed true ex743_3_p := join _ [] ex743_3_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_3_p.1 ex743_3_p.2 ex743_3_w = true))
  have ex743_256 : Closed true ex743_256_p := join _ [] ex743_256_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_256_p.1 ex743_256_p.2 ex743_256_w = true))
  have ex743_257 : Closed true ex743_257_p := join _ [⟨_,ex743_256⟩] ex743_257_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_256_p] ex743_257_p.1 ex743_257_p.2 ex743_257_w = true))
  have ex743_258 : Closed true ex743_258_p := join _ [⟨_,ex743_257⟩] ex743_258_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_257_p] ex743_258_p.1 ex743_258_p.2 ex743_258_w = true))
  have ex743_259 : Closed true ex743_259_p := join _ [⟨_,ex743_258⟩] ex743_259_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_258_p] ex743_259_p.1 ex743_259_p.2 ex743_259_w = true))
  have ex743_297 : Closed true ex743_297_p := join _ [] ex743_297_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex743_297_p.1 ex743_297_p.2 ex743_297_w = true))
  have ex743_298 : Closed true ex743_298_p := join _ [⟨_,ex743_1⟩,⟨_,ex743_2⟩,⟨_,ex743_3⟩,⟨_,ex743_255⟩,⟨_,ex743_259⟩,⟨_,ex743_296⟩,⟨_,ex743_297⟩] ex743_298_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex743_1_p,ex743_2_p,ex743_3_p,ex743_255_p,ex743_259_p,ex743_296_p,ex743_297_p] ex743_298_p.1 ex743_298_p.2 ex743_298_w = true))
  exact ex743_298

private def ex1103_3_w : Tree := unpack 28 0x2306042c21400c08584280082041010c2821010000204200100080010420004302104002001000800104200100
private def ex1103_3_p : Point := (70,⟨[1103,7933,28411,131071,524221,524287,770047],[1],5316933332362019428940582109259435881,123,770048⟩)
private def ex1103_4_w : Tree := unpack 45 0x8704505042821010a0850400018000f86002c00a2041000c200100080040008610008001801060430800400200100080010c2001000800000000100080018c2801400300400200060
private def ex1103_4_p : Point := (72,⟨[47,1103,7933,28411,131071,524221],[1],618974489430759940600763463,90,524222⟩)
private def ex1103_5_w : Tree := unpack 42 0x1101020a085082801400d0040828218208105802001010f0058003e08708005000c81400a0018408206002081042001400a0018408208003081040001000800204200100
private def ex1103_5_p : Point := (73,⟨[47,1103,7933,28411,131071,262111],[1],309487835090898530945549133,89,262112⟩)
private def ex1103_6_w : Tree := unpack 35 0x58c3061040a085040001010a084002021400d0040c2021410a080002021800f00508280141080850428418003004082821810800580202160
private def ex1103_6_p : Point := (72,⟨[1103,7933,8191,28411,131071,144383,524287],[],5192318202643012456355012483511713,113,524288⟩)
private def ex1103_7_w : Tree := unpack 22 0x286144080850428214008085042821000a0040420001f0a1068428214108084042801a0
private def ex1103_7_p : Point := (73,⟨[1103,7933,8191,28411,131071,144383],[],9903579914518217038292027999,94,144384⟩)
private def ex1103_8_w : Tree := unpack 23 0x1942000450508004200141000010c280160030040020010108085042000620800104200100
private def ex1103_8_p : Point := (71,⟨[8191,28411,103681,131071,524287,1015423],[1],1298074742928551143918530688273521,111,1015424⟩)
private def ex1103_9_w : Tree := unpack 19 0x10c0080400218404280044020050010204000000002800000808504380060
private def ex1103_9_p : Point := (71,⟨[7933,8191,103681,131071,524287,909151],[1],324518648374873255890601271718231,109,909152⟩)
private def ex1103_10_w : Tree := unpack 36 0x3404080040000a005802c003f00f81142000450a0840020214100002082001400800400200100080010c08814108004002001000800400280100
private def ex1103_10_p : Point := (72,⟨[7933,8191,28411,103681,131071,524287],[1],10141218916306008653246680398291,104,524288⟩)
private def ex1103_11_w : Tree := unpack 44 0x23858003e102080050020610008084002800020408110002082000800028010008001842000420208004200040001010c2821010b0850008404208002002000410800400082100
private def ex1103_11_p : Point := (73,⟨[7933,8191,28411,103681,131071],[1],19342876928678393042830893,85,131072⟩)
private def ex1103_12_w : Tree := unpack 50 0xc01f08105002821010b004042c004508105042001c003181142820000a10400202100001010808610008001040001000200008082100080020020014002204002c004103002002001000b00188200100
private def ex1103_12_p : Point := (74,⟨[7933,8191,28411,103681],[1],147575565370512112083,68,103682⟩)
private def ex1103_13_w : Tree := unpack 21 0x6708004000041000800390002160021858028000100000002000620000400200000
private def ex1103_13_p : Point := (72,⟨[1103,8191,28411,63463,524287,770047],[1],5070610566770465665500134955591,103,770048⟩)
private def ex1103_14_w : Tree := unpack 44 0x25040c200100000007c2841000b0050820014002281100001000308400000042000000020010000002140ca00000000000000410000500280140080018c2001000000400200000
private def ex1103_14_p : Point := (73,⟨[47,1103,8191,28411,63463,524287],[1],309485910130436046473145591,89,524288⟩)
private def ex1103_15_w : Tree := unpack 43 0x22c008000000000000000208000000040000a004102001600a0840034001f0a084042c0064040800400006100080000820c10a001082001000b005800c20810800208200100
private def ex1103_15_p : Point := (74,⟨[47,1103,8191,28411,63463],[1],590298653467349078793,70,63464⟩)
private def ex1103_16_w : Tree := unpack 18 0x80450e08000284000000050014400208005000820400800400200100
private def ex1103_16_p : Point := (73,⟨[47,1103,8191,56821,1015423],[1],18889503516028335426783,75,1015424⟩)
private def ex1103_17_w : Tree := unpack 23 0x29020008402284042001020808000282101080020828000002080002001400800400280060
private def ex1103_17_p : Point := (72,⟨[47,1103,7933,56821,524287,1048447],[1],9903521437110922300820936547,94,1048448⟩)
private def ex1103_18_w : Tree := unpack 16 0x3200000860630a0060000204102005842800010000104000080
private def ex1103_18_p : Point := (72,⟨[47,1103,8191,56821,524287,1015423],[1],9903521129907947895901778721,94,1015424⟩)
private def ex1103_19_w : Tree := unpack 29 0x901f807c1081400a080000c200002005042820000a0850428000500081002c00420a000040801000200400200100
private def ex1103_19_p : Point := (73,⟨[47,1103,7933,8191,56821,524287],[1],77371335023492426957227491,87,524288⟩)
private def ex1103_20_w : Tree := unpack 49 0x4b01f840828010100004082001a0022840020006308005042021400a00190200003080010420010002004002001420800584280142080050428200000f819028010004106000821000800400200060
private def ex1103_20_p : Point := (74,⟨[47,1103,7933,8191,56821],[1],147574391551750142493,68,56822⟩)
private def ex1103_21_w : Tree := unpack 57 0xa04f81fc0be04b01f84082841420a085043c01400a105002801c0080850003e1600b00198200100031850020006008004000c010008001042001000a087042821010a087002c0100002050020000104184002000800308400000100
private def ex1103_21_p : Point := (75,⟨[47,1103,7933,8191,28411],[1],73788494366110650963,67,28412⟩)
private def ex1103_22_w : Tree := unpack 33 0x42023040003e063021018808614002105800c014000003801840a30c004000841000800100102040030810410006103080000c0160
private def ex1103_22_p : Point := (77,⟨[47,1103,7103,7933],[1],2252200327999689,52,7934⟩)
private def ex1103_23_w : Tree := unpack 27 0x20803e04300185042c41420b084002041400a004042801010a105882041800b000040801800208180280140
private def ex1103_23_p : Point := (78,⟨[47,1103,3967,7103],[1],1126242115363011,51,7104⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ex1103_23 : Closed true ex1103_23_p := by
  have ex1103_3 : Closed true ex1103_3_p := join _ [] ex1103_3_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1103_3_p.1 ex1103_3_p.2 ex1103_3_w = true))
  have ex1103_4 : Closed true ex1103_4_p := join _ [⟨_,ex1103_3⟩] ex1103_4_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1103_3_p] ex1103_4_p.1 ex1103_4_p.2 ex1103_4_w = true))
  have ex1103_5 : Closed true ex1103_5_p := join _ [⟨_,ex1103_4⟩] ex1103_5_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1103_4_p] ex1103_5_p.1 ex1103_5_p.2 ex1103_5_w = true))
  have ex1103_6 : Closed true ex1103_6_p := join _ [] ex1103_6_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1103_6_p.1 ex1103_6_p.2 ex1103_6_w = true))
  have ex1103_7 : Closed true ex1103_7_p := join _ [⟨_,ex1103_6⟩] ex1103_7_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1103_6_p] ex1103_7_p.1 ex1103_7_p.2 ex1103_7_w = true))
  have ex1103_8 : Closed true ex1103_8_p := join _ [] ex1103_8_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1103_8_p.1 ex1103_8_p.2 ex1103_8_w = true))
  have ex1103_9 : Closed true ex1103_9_p := join _ [] ex1103_9_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1103_9_p.1 ex1103_9_p.2 ex1103_9_w = true))
  have ex1103_10 : Closed true ex1103_10_p := join _ [⟨_,ex1103_8⟩,⟨_,ex1103_9⟩] ex1103_10_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1103_8_p,ex1103_9_p] ex1103_10_p.1 ex1103_10_p.2 ex1103_10_w = true))
  have ex1103_11 : Closed true ex1103_11_p := join _ [⟨_,ex1103_10⟩] ex1103_11_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1103_10_p] ex1103_11_p.1 ex1103_11_p.2 ex1103_11_w = true))
  have ex1103_12 : Closed true ex1103_12_p := join _ [⟨_,ex1103_11⟩] ex1103_12_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1103_11_p] ex1103_12_p.1 ex1103_12_p.2 ex1103_12_w = true))
  have ex1103_13 : Closed true ex1103_13_p := join _ [] ex1103_13_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1103_13_p.1 ex1103_13_p.2 ex1103_13_w = true))
  have ex1103_14 : Closed true ex1103_14_p := join _ [⟨_,ex1103_13⟩] ex1103_14_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1103_13_p] ex1103_14_p.1 ex1103_14_p.2 ex1103_14_w = true))
  have ex1103_15 : Closed true ex1103_15_p := join _ [⟨_,ex1103_14⟩] ex1103_15_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1103_14_p] ex1103_15_p.1 ex1103_15_p.2 ex1103_15_w = true))
  have ex1103_16 : Closed true ex1103_16_p := join _ [] ex1103_16_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1103_16_p.1 ex1103_16_p.2 ex1103_16_w = true))
  have ex1103_17 : Closed true ex1103_17_p := join _ [] ex1103_17_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1103_17_p.1 ex1103_17_p.2 ex1103_17_w = true))
  have ex1103_18 : Closed true ex1103_18_p := join _ [] ex1103_18_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1103_18_p.1 ex1103_18_p.2 ex1103_18_w = true))
  have ex1103_19 : Closed true ex1103_19_p := join _ [⟨_,ex1103_17⟩,⟨_,ex1103_18⟩] ex1103_19_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1103_17_p,ex1103_18_p] ex1103_19_p.1 ex1103_19_p.2 ex1103_19_w = true))
  have ex1103_20 : Closed true ex1103_20_p := join _ [⟨_,ex1103_16⟩,⟨_,ex1103_19⟩] ex1103_20_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1103_16_p,ex1103_19_p] ex1103_20_p.1 ex1103_20_p.2 ex1103_20_w = true))
  have ex1103_21 : Closed true ex1103_21_p := join _ [⟨_,ex1103_5⟩,⟨_,ex1103_7⟩,⟨_,ex1103_12⟩,⟨_,ex1103_15⟩,⟨_,ex1103_20⟩] ex1103_21_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1103_5_p,ex1103_7_p,ex1103_12_p,ex1103_15_p,ex1103_20_p] ex1103_21_p.1 ex1103_21_p.2 ex1103_21_w = true))
  have ex1103_22 : Closed true ex1103_22_p := join _ [⟨_,ex1103_21⟩] ex1103_22_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1103_21_p] ex1103_22_p.1 ex1103_22_p.2 ex1103_22_w = true))
  have ex1103_23 : Closed true ex1103_23_p := join _ [⟨_,ex1103_22⟩] ex1103_23_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1103_22_p] ex1103_23_p.1 ex1103_23_p.2 ex1103_23_w = true))
  exact ex1103_23

private def ex1103_24_w : Tree := unpack 22 0x28214202101082841030b0868028216108085002c018108085042821600c00600282180
private def ex1103_24_p : Point := (76,⟨[37,47,1103,6143,8191,23801],[],590365354919936931197,70,23802⟩)
private def ex1103_25_w : Tree := unpack 34 0x860650a080042c01410b005000040010a081042821410b000002800420318404282100031810c280140030040020004108005000c2140
private def ex1103_25_p : Point := (74,⟨[1103,3967,16381,24571,27823],[1],37779768200306728230483,76,27824⟩)
private def ex1103_26_w : Tree := unpack 32 0xb1050c2841610b104042041000c0050028414208085002021000a086802c01810c1070420210102080002001a10a08584282160
private def ex1103_26_p : Point := (75,⟨[37,47,1103,6143,16381,23801],[],1180658634958306295927,71,23802⟩)
private def ex1103_27_w : Tree := unpack 37 0x450b0858420214001f829403e0450b080042800020208104280040021818c3000420a00500000140020010828006008005000c004104001042c0140
private def ex1103_27_p : Point := (76,⟨[37,47,1103,3967,6143,16381],[1],590354120189857704627,70,16382⟩)
private def ex1103_28_w : Tree := unpack 38 0x2881410a1050028010308105040021400a0840428214108085002c2141000050428214100085002061010a080042c01600b005042021410a08504342100
private def ex1103_28_p : Point := (70,⟨[8191,14207,49141,103681,126943,131071,524287],[],1329229762006995438799413317013049579,121,524288⟩)
private def ex1103_29_w : Tree := unpack 14 0x2821420d105802820010d006042820010a08584202140
private def ex1103_29_p : Point := (70,⟨[47,1103,3967,8191,56827,131071,524287,1572511],[],2658457634921387591423280258777920741,122,1572512⟩)
private def ex1103_30_w : Tree := unpack 27 0x4082c41410b00584286142081000000006100080002841420b085802c21600b084042801a00a085082c0140
private def ex1103_30_p : Point := (70,⟨[47,1103,3967,8191,49141,56827,131071,1048573],[],166153549387089780916769682615955109,118,1048574⟩)
private def ex1103_31_w : Tree := unpack 17 0x1420a1050c2841410a0840020214108005043001010a00500202160
private def ex1103_31_p : Point := (69,⟨[47,1103,3967,56827,131071,524287,1048447,6290047],[],1361129660028844034968999349777717259269,131,6290048⟩)
private def ex1103_32_w : Tree := unpack 24 0xa205042021e00a104002821410b08500302162081040028200008085002821420800504282100
private def ex1103_32_p : Point := (67,⟨[47,1103,49141,56827,1048447,4194271,16777183,519962623],[],1427247693199436140078634052169881137482413047,151,519962624⟩)
private def ex1103_33_w : Tree := unpack 21 0x1440a1050828614300006042c014200005000fe1610b005000be03f00f8504202140
private def ex1103_33_p : Point := (71,⟨[47,1103,3967,8191,49141,56827,131071,524287],[],83076853921957879868650467434953271,117,524288⟩)
private def ex1103_34_w : Tree := unpack 20 0xc10588200141080050428410108084082c21a10b086842041600d00500202100
private def ex1103_34_p : Point := (72,⟨[47,1103,8191,49141,56827,126943],[],38685738932180938183234967,86,126944⟩)
private def ex1103_35_w : Tree := unpack 31 0x5102c41010a0000420003f081807c2c214308085042841600b006842820000c085042021a00c006042021410a08508200180
private def ex1103_35_p : Point := (73,⟨[47,1103,3967,8191,49141,56827],[],1208938865033611792480823,81,56828⟩)
private def ex1103_36_w : Tree := unpack 40 0xa200fc284142081807c2021420a0858428214108104042821000800780280161080858028216108085042821610a084042841600b084002821410a084042c0140
private def ex1103_36_p : Point := (74,⟨[47,1103,3967,8191,14207,49141],[],302240034763977030914443,79,49142⟩)
private def ex1103_37_w : Tree := unpack 47 0x504206141080850428214108085802041420b186882041600c004042c00010b1040820014008085002821400a085042801610b105082001000a085002821010a085042c21410c10500202140
private def ex1103_37_p : Point := (72,⟨[6143,14207,16381,103681,126943,131071],[],633827352818835548531842993181,100,131072⟩)
private def ex1103_38_w : Tree := unpack 28 0xa206002821010a105802c01410a107002821610f005042821010a1058420410008006042041410a08404280140
private def ex1103_38_p : Point := (70,⟨[47,1103,3967,6143,16381,56827,1048573,4194271],[],1329228081483870826972392052846578637,121,4194272⟩)
private def ex1103_39_w : Tree := unpack 18 0x3021430a0807c2841a10c086002021410a005042021420a085040001c0
private def ex1103_39_p : Point := (73,⟨[47,1103,3967,6143,16381,56827,131071],[],39614206593122115291876457969,96,131072⟩)
private def ex1103_40_w : Tree := unpack 29 0x1630a185040020010b005042841620a1040828214103005003c0141080840430010108000fc00414100f8500202140
private def ex1103_40_p : Point := (75,⟨[47,1103,3967,6143,14207,16381],[],75560008878714490176899,77,16382⟩)
private def ex1103_41_w : Tree := unpack 42 0x2841010a105082021410c08404280142000060020014308104102041410b0000028200008004042c01800b086042041610a105002021410a085840c20410200504280160
private def ex1103_41_p : Point := (76,⟨[1103,3967,6143,8191,10433],[],590333575844090464753,70,10434⟩)
private def ex1103_42_w : Tree := unpack 34 0x8e09f0a101fc30405f0c105083021420a104043001410c005842821010d0070028218001f84042821610a0850003e0420208100080040
private def ex1103_42_p : Point := (77,⟨[37,47,1103,3967,6143,8191],[1],295195079572378026897,69,8192⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ex1103_42 : Closed true ex1103_42_p := by
  have ex1103_24 : Closed true ex1103_24_p := join _ [] ex1103_24_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1103_24_p.1 ex1103_24_p.2 ex1103_24_w = true))
  have ex1103_25 : Closed true ex1103_25_p := join _ [] ex1103_25_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1103_25_p.1 ex1103_25_p.2 ex1103_25_w = true))
  have ex1103_26 : Closed true ex1103_26_p := join _ [] ex1103_26_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1103_26_p.1 ex1103_26_p.2 ex1103_26_w = true))
  have ex1103_27 : Closed true ex1103_27_p := join _ [⟨_,ex1103_25⟩,⟨_,ex1103_26⟩] ex1103_27_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1103_25_p,ex1103_26_p] ex1103_27_p.1 ex1103_27_p.2 ex1103_27_w = true))
  have ex1103_28 : Closed true ex1103_28_p := join _ [] ex1103_28_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1103_28_p.1 ex1103_28_p.2 ex1103_28_w = true))
  have ex1103_29 : Closed true ex1103_29_p := join _ [] ex1103_29_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1103_29_p.1 ex1103_29_p.2 ex1103_29_w = true))
  have ex1103_30 : Closed true ex1103_30_p := join _ [] ex1103_30_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1103_30_p.1 ex1103_30_p.2 ex1103_30_w = true))
  have ex1103_31 : Closed true ex1103_31_p := join _ [] ex1103_31_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1103_31_p.1 ex1103_31_p.2 ex1103_31_w = true))
  have ex1103_32 : Closed true ex1103_32_p := join _ [] ex1103_32_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1103_32_p.1 ex1103_32_p.2 ex1103_32_w = true))
  have ex1103_33 : Closed true ex1103_33_p := join _ [⟨_,ex1103_29⟩,⟨_,ex1103_30⟩,⟨_,ex1103_31⟩,⟨_,ex1103_32⟩] ex1103_33_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1103_29_p,ex1103_30_p,ex1103_31_p,ex1103_32_p] ex1103_33_p.1 ex1103_33_p.2 ex1103_33_w = true))
  have ex1103_34 : Closed true ex1103_34_p := join _ [] ex1103_34_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1103_34_p.1 ex1103_34_p.2 ex1103_34_w = true))
  have ex1103_35 : Closed true ex1103_35_p := join _ [⟨_,ex1103_33⟩,⟨_,ex1103_34⟩] ex1103_35_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1103_33_p,ex1103_34_p] ex1103_35_p.1 ex1103_35_p.2 ex1103_35_w = true))
  have ex1103_36 : Closed true ex1103_36_p := join _ [⟨_,ex1103_28⟩,⟨_,ex1103_35⟩] ex1103_36_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1103_28_p,ex1103_35_p] ex1103_36_p.1 ex1103_36_p.2 ex1103_36_w = true))
  have ex1103_37 : Closed true ex1103_37_p := join _ [] ex1103_37_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1103_37_p.1 ex1103_37_p.2 ex1103_37_w = true))
  have ex1103_38 : Closed true ex1103_38_p := join _ [] ex1103_38_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1103_38_p.1 ex1103_38_p.2 ex1103_38_w = true))
  have ex1103_39 : Closed true ex1103_39_p := join _ [⟨_,ex1103_38⟩] ex1103_39_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1103_38_p] ex1103_39_p.1 ex1103_39_p.2 ex1103_39_w = true))
  have ex1103_40 : Closed true ex1103_40_p := join _ [⟨_,ex1103_37⟩,⟨_,ex1103_39⟩] ex1103_40_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1103_37_p,ex1103_39_p] ex1103_40_p.1 ex1103_40_p.2 ex1103_40_w = true))
  have ex1103_41 : Closed true ex1103_41_p := join _ [] ex1103_41_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1103_41_p.1 ex1103_41_p.2 ex1103_41_w = true))
  have ex1103_42 : Closed true ex1103_42_p := join _ [⟨_,ex1103_24⟩,⟨_,ex1103_27⟩,⟨_,ex1103_36⟩,⟨_,ex1103_40⟩,⟨_,ex1103_41⟩] ex1103_42_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1103_24_p,ex1103_27_p,ex1103_36_p,ex1103_40_p,ex1103_41_p] ex1103_42_p.1 ex1103_42_p.2 ex1103_42_w = true))
  exact ex1103_42

private def ex1103_44_w : Tree := unpack 29 0x860b001942821410c084042801410a085842021010f0010c0c4140040040020004108004002801400710400200100
private def ex1103_44_p : Point := (72,⟨[37,47,1103,6143,63463,131071,262111,524287],[1],10384642145562493307999065363042761,114,524288⟩)
private def ex1103_45_w : Tree := unpack 24 0x328588206141000060020016108085803421620a006000c416108084042800610208400280140
private def ex1103_45_p : Point := (70,⟨[37,47,1103,6143,63463,131071,524221,1048573],[1],41538449729477051011458467212665009,116,1048574⟩)
private def ex1103_46_w : Tree := unpack 19 0x1142820010c0840420018108085801041010a085800840610a004002c00c0
private def ex1103_46_p : Point := (69,⟨[37,1103,63463,131071,524221,524287,770047,1572607],[1],87112357484514343232462631287858384642379,137,1572608⟩)
private def ex1103_47_w : Tree := unpack 24 0x4387842c00a3000010820000108000002c41410d104002841000d005842001000308100200060
private def ex1103_47_p : Point := (68,⟨[37,1103,6143,63463,524221,770047,1048573,4194271],[1],21778077257931288212529408908745725527809,135,4194272⟩)
private def ex1103_48_w : Tree := unpack 30 0xd01a10a085802841610a006840800450d000fc28216100001082c21410b084082c0140020810020001f0d005802800a0
private def ex1103_48_p : Point := (70,⟨[37,1103,6143,63463,131071,524221,524287,770047],[1],340282862805120167007407409480762871371,129,770048⟩)
private def ex1103_49_w : Tree := unpack 18 0x2861400f1050828210108004040001010a0850028210108085042821c0
private def ex1103_49_p : Point := (70,⟨[37,6143,63463,131071,524221,524287,622091],[],83076845142964226092738207818504707,117,622092⟩)
private def ex1103_50_w : Tree := unpack 25 0x6902f80fc3821420a0850820010108080002c01810c085042041400a0840003e1600a00184280100
private def ex1103_50_p : Point := (71,⟨[37,47,1103,6143,63463,131071,524221,524287],[1],20769244671871519334986238821261371,115,524288⟩)
private def ex1103_51_w : Tree := unpack 32 0x2201141461a00a003083400a00b0058000210008001943021400b08404382100021820820006108005002000610800400200100
private def ex1103_51_p : Point := (72,⟨[1103,6143,63463,131071,262111,445183],[1],5070624329130596992754942597691,103,445184⟩)
private def ex1103_52_w : Tree := unpack 19 0x5882841a30a006080001600a085802c41810b005040001c10a08604282000
private def ex1103_52_p : Point := (71,⟨[37,47,1103,6143,131071,262111,380777,524287],[],20769229746786051265251459442212173,115,524288⟩)
private def ex1103_53_w : Tree := unpack 16 0xb185802c41800c105842821610a085802820410c005080001a0
private def ex1103_53_p : Point := (69,⟨[37,47,1103,6143,131071,380777,524221,16777183],[],1329228088940420552592491018699295527,121,16777184⟩)
private def ex1103_54_w : Tree := unpack 17 0x1430d0058828a1010b005042c003f0b005043401420d085002c001f
private def ex1103_54_p : Point := (72,⟨[37,47,1103,6143,131071,262111,380777],[],39614237520262854629718950579,96,380778⟩)
private def ex1103_55_w : Tree := unpack 35 0x2202041410b084042021800a105082c21600c006042021610d001fc0be06601f84000881400a00004200100080040020001f0800204200100
private def ex1103_55_p : Point := (73,⟨[37,47,1103,6143,63463,131071,262111],[1],19807170777765791080074587703,95,262112⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ex1103_55 : Closed true ex1103_55_p := by
  have ex1103_44 : Closed true ex1103_44_p := join _ [] ex1103_44_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1103_44_p.1 ex1103_44_p.2 ex1103_44_w = true))
  have ex1103_45 : Closed true ex1103_45_p := join _ [] ex1103_45_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1103_45_p.1 ex1103_45_p.2 ex1103_45_w = true))
  have ex1103_46 : Closed true ex1103_46_p := join _ [] ex1103_46_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1103_46_p.1 ex1103_46_p.2 ex1103_46_w = true))
  have ex1103_47 : Closed true ex1103_47_p := join _ [] ex1103_47_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1103_47_p.1 ex1103_47_p.2 ex1103_47_w = true))
  have ex1103_48 : Closed true ex1103_48_p := join _ [⟨_,ex1103_46⟩,⟨_,ex1103_47⟩] ex1103_48_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1103_46_p,ex1103_47_p] ex1103_48_p.1 ex1103_48_p.2 ex1103_48_w = true))
  have ex1103_49 : Closed true ex1103_49_p := join _ [] ex1103_49_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1103_49_p.1 ex1103_49_p.2 ex1103_49_w = true))
  have ex1103_50 : Closed true ex1103_50_p := join _ [⟨_,ex1103_45⟩,⟨_,ex1103_48⟩,⟨_,ex1103_49⟩] ex1103_50_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1103_45_p,ex1103_48_p,ex1103_49_p] ex1103_50_p.1 ex1103_50_p.2 ex1103_50_w = true))
  have ex1103_51 : Closed true ex1103_51_p := join _ [] ex1103_51_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1103_51_p.1 ex1103_51_p.2 ex1103_51_w = true))
  have ex1103_52 : Closed true ex1103_52_p := join _ [] ex1103_52_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1103_52_p.1 ex1103_52_p.2 ex1103_52_w = true))
  have ex1103_53 : Closed true ex1103_53_p := join _ [] ex1103_53_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1103_53_p.1 ex1103_53_p.2 ex1103_53_w = true))
  have ex1103_54 : Closed true ex1103_54_p := join _ [⟨_,ex1103_52⟩,⟨_,ex1103_53⟩] ex1103_54_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1103_52_p,ex1103_53_p] ex1103_54_p.1 ex1103_54_p.2 ex1103_54_w = true))
  have ex1103_55 : Closed true ex1103_55_p := join _ [⟨_,ex1103_44⟩,⟨_,ex1103_50⟩,⟨_,ex1103_51⟩,⟨_,ex1103_54⟩] ex1103_55_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1103_44_p,ex1103_50_p,ex1103_51_p,ex1103_54_p] ex1103_55_p.1 ex1103_55_p.2 ex1103_55_w = true))
  exact ex1103_55

private def ex1103_43_w : Tree := unpack 45 0x450b002143821010c0040828216208004082800010a00504282141080018c0c80630e007800c20400a005000821000208400200063021050020010008001802801400210104200100
private def ex1103_43_p : Point := (74,⟨[47,6143,8191,63463,163243],[1],18889690521187701921129,75,163244⟩)
private def ex1103_56_w : Tree := unpack 14 0x2041010a105002821000a085842841820a004042801c0
private def ex1103_56_p : Point := (73,⟨[37,47,1103,6143,63463,131071,196583],[],4951786397118692090875370453,93,196584⟩)
private def ex1103_57_w : Tree := unpack 23 0x10c28214208004042801410a104082001800a084042c004302102040821000300104200100
private def ex1103_57_p : Point := (72,⟨[6143,8191,63463,131071,163243,770047],[1],40564939342817724390051064989159,106,770048⟩)
private def ex1103_58_w : Tree := unpack 10 0x881a003186042001a10a00100280140
private def ex1103_58_p : Point := (70,⟨[47,6143,63463,131071,163243,1048447,1048573],[1],332307146945046738343901203240140219,119,1048574⟩)
private def ex1103_59_w : Tree := unpack 27 0x19803e1420a080040801010d085000c6043020810c200100080050020016002084000861600a00180200100
private def ex1103_59_p : Point := (71,⟨[47,6143,63463,131071,163243,524287,1048447],[1],166153731929372317717611391999568361,118,1048448⟩)
private def ex1103_60_w : Tree := unpack 29 0x1a20a105080001c00a184042c21410a084002841a000086803801420a080002841010d084082801600b08104202180
private def ex1103_60_p : Point := (71,⟨[47,6143,8191,63463,131071,524287,979457],[],2596151886981386327274638264579689,112,979458⟩)
private def ex1103_61_w : Tree := unpack 18 0xc406400081000861010a085042c2100040850020014002080000820a0
private def ex1103_61_p : Point := (70,⟨[6143,63463,131071,163243,524287,770047,1048447],[1],2722259208745050322159436161172162078361,132,1048448⟩)
private def ex1103_62_w : Tree := unpack 17 0x470a0868003e061020818010610002105040000800800500280060
private def ex1103_62_p : Point := (71,⟨[6143,8191,63463,131071,163243,524287,770047],[1],21267670353227876267286702709971204633,125,770048⟩)
private def ex1103_63_w : Tree := unpack 21 0x6702f86883420010a0050400216001f807c086141080868008204108004002c0060
private def ex1103_63_p : Point := (72,⟨[47,6143,8191,63463,131071,163243,524287],[1],1298077268792307722207183493174633,111,524288⟩)
private def ex1103_64_w : Tree := unpack 26 0xd00420d001840c0141080050c2021610b080002861410800504280160080860007e01f0d006000c2100
private def ex1103_64_p : Point := (73,⟨[47,6143,8191,63463,131071,163243],[1],2475890626302593278504299159,92,163244⟩)
private def ex1103_65_w : Tree := unpack 28 0xd084042c41440b084042801420c105083401a0080850028206200000040001610a084002021410810400200160
private def ex1103_65_p : Point := (71,⟨[37,1103,6143,8191,63463,131071,144383,1048573],[],664614395981648172223166203696679257,120,1048574⟩)
private def ex1103_66_w : Tree := unpack 22 0x2821430a185042801420a105002c01410a105002c01010a086042c01610a00584282140
private def ex1103_66_p : Point := (70,⟨[37,1103,6143,63463,144383,524287,1048447,4194271],[],1361129958293191527925179535065181565011,131,4194272⟩)
private def ex1103_67_w : Tree := unpack 32 0xc106082061430a086803041a00a085042021400b086042c003f0a0007c2c41430a005082c400008005040001010a00684202140
private def ex1103_67_p : Point := (73,⟨[37,1103,6143,8191,63463,131071,144383],[],633827493156554834258717517709,100,144384⟩)
private def ex1103_68_w : Tree := unpack 40 0x2581fc0be03f00f84042c010208085042821610b085802821410b001080861400a001840c206008001142000430a005000820800a004000820800800104200100
private def ex1103_68_p : Point := (74,⟨[37,47,1103,6143,8191,63463,131071],[1],618976448301214350931059543,90,131072⟩)
private def ex1103_69_w : Tree := unpack 42 0x81420a081042021000a08100084005022010c0000c20a000002000610e004002001010b004042800a108004002c00630b084042c004202101082001000000000080100
private def ex1103_69_p : Point := (73,⟨[37,6143,63463,103681,262111],[1],302232831672393061437513,79,262112⟩)
private def ex1103_70_w : Tree := unpack 39 0x11414806402105800020000a004002001020a085802000620310680084100020040008210008085082041410a08000280141080860003e10108087000c2140
private def ex1103_70_p : Point := (74,⟨[37,6143,8191,63463,103681],[1],9444812023259502906153,74,103682⟩)
private def ex1103_71_w : Tree := unpack 48 0x34840820410008005800be03f0b1040c2801420a184002001000a0850400216008085802841610a085082821400a085042801010a0007c2800840a005000c200102084000820a20800280280140
private def ex1103_71_p : Point := (75,⟨[37,47,1103,6143,8191,63463],[1],4722451559087932120233,73,63464⟩)
private def ex1103_72_w : Tree := unpack 35 0x5900081000a000002801820a104042c41400a080003401010a005082841000800584204102080078030210108005042821010a08504202040
private def ex1103_72_p : Point := (73,⟨[37,47,1103,7933,8191,524287,589711],[],9903550400247757436832758399,94,589712⟩)
private def ex1103_73_w : Tree := unpack 41 0x14508006100001a008085802c41410a085002001420a184002821010a0850020218002104082c0140080850400016200f858428210108085003821e10a084042c2100
private def ex1103_73_p : Point := (75,⟨[37,47,1103,7933,8191,36857],[],1180599461048119738999,71,36858⟩)
private def ex1103_74_w : Tree := unpack 47 0x12007e01f0a086000840430a08600280061020820420004002285842821420a084042821410a085042821600b001103001400310500082062080018000014008001842001400210500000140
private def ex1103_74_p : Point := (76,⟨[37,47,1103,6143,7933,8191],[1],590315746470298686003,70,8192⟩)
private def ex1103_75_w : Tree := unpack 45 0x6600f85040041010a084002801410a1860c2021400a085880041600b0058420000108085002c41420b005042841400a0000428016100085002021410a085042c00420208200100060
private def ex1103_75_p : Point := (77,⟨[37,47,1103,6143,7933],[1],72068825109302733,57,7934⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ex1103_75 : Closed true ex1103_75_p := by
  have ex1103_43 : Closed true ex1103_43_p := join _ [] ex1103_43_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1103_43_p.1 ex1103_43_p.2 ex1103_43_w = true))
  have ex1103_56 : Closed true ex1103_56_p := join _ [] ex1103_56_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1103_56_p.1 ex1103_56_p.2 ex1103_56_w = true))
  have ex1103_57 : Closed true ex1103_57_p := join _ [] ex1103_57_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1103_57_p.1 ex1103_57_p.2 ex1103_57_w = true))
  have ex1103_58 : Closed true ex1103_58_p := join _ [] ex1103_58_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1103_58_p.1 ex1103_58_p.2 ex1103_58_w = true))
  have ex1103_59 : Closed true ex1103_59_p := join _ [⟨_,ex1103_58⟩] ex1103_59_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1103_58_p] ex1103_59_p.1 ex1103_59_p.2 ex1103_59_w = true))
  have ex1103_60 : Closed true ex1103_60_p := join _ [] ex1103_60_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1103_60_p.1 ex1103_60_p.2 ex1103_60_w = true))
  have ex1103_61 : Closed true ex1103_61_p := join _ [] ex1103_61_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1103_61_p.1 ex1103_61_p.2 ex1103_61_w = true))
  have ex1103_62 : Closed true ex1103_62_p := join _ [⟨_,ex1103_61⟩] ex1103_62_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1103_61_p] ex1103_62_p.1 ex1103_62_p.2 ex1103_62_w = true))
  have ex1103_63 : Closed true ex1103_63_p := join _ [⟨_,ex1103_59⟩,⟨_,ex1103_60⟩,⟨_,ex1103_62⟩] ex1103_63_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1103_59_p,ex1103_60_p,ex1103_62_p] ex1103_63_p.1 ex1103_63_p.2 ex1103_63_w = true))
  have ex1103_64 : Closed true ex1103_64_p := join _ [⟨_,ex1103_57⟩,⟨_,ex1103_63⟩] ex1103_64_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1103_57_p,ex1103_63_p] ex1103_64_p.1 ex1103_64_p.2 ex1103_64_w = true))
  have ex1103_65 : Closed true ex1103_65_p := join _ [] ex1103_65_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1103_65_p.1 ex1103_65_p.2 ex1103_65_w = true))
  have ex1103_66 : Closed true ex1103_66_p := join _ [] ex1103_66_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1103_66_p.1 ex1103_66_p.2 ex1103_66_w = true))
  have ex1103_67 : Closed true ex1103_67_p := join _ [⟨_,ex1103_65⟩,⟨_,ex1103_66⟩] ex1103_67_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1103_65_p,ex1103_66_p] ex1103_67_p.1 ex1103_67_p.2 ex1103_67_w = true))
  have ex1103_68 : Closed true ex1103_68_p := join _ [⟨_,ex1103_55⟩,⟨_,ex1103_56⟩,⟨_,ex1103_64⟩,⟨_,ex1103_67⟩] ex1103_68_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1103_55_p,ex1103_56_p,ex1103_64_p,ex1103_67_p] ex1103_68_p.1 ex1103_68_p.2 ex1103_68_w = true))
  have ex1103_69 : Closed true ex1103_69_p := join _ [] ex1103_69_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1103_69_p.1 ex1103_69_p.2 ex1103_69_w = true))
  have ex1103_70 : Closed true ex1103_70_p := join _ [⟨_,ex1103_69⟩] ex1103_70_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1103_69_p] ex1103_70_p.1 ex1103_70_p.2 ex1103_70_w = true))
  have ex1103_71 : Closed true ex1103_71_p := join _ [⟨_,ex1103_43⟩,⟨_,ex1103_68⟩,⟨_,ex1103_70⟩] ex1103_71_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1103_43_p,ex1103_68_p,ex1103_70_p] ex1103_71_p.1 ex1103_71_p.2 ex1103_71_w = true))
  have ex1103_72 : Closed true ex1103_72_p := join _ [] ex1103_72_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1103_72_p.1 ex1103_72_p.2 ex1103_72_w = true))
  have ex1103_73 : Closed true ex1103_73_p := join _ [⟨_,ex1103_72⟩] ex1103_73_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1103_72_p] ex1103_73_p.1 ex1103_73_p.2 ex1103_73_w = true))
  have ex1103_74 : Closed true ex1103_74_p := join _ [⟨_,ex1103_71⟩,⟨_,ex1103_73⟩] ex1103_74_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1103_71_p,ex1103_73_p] ex1103_74_p.1 ex1103_74_p.2 ex1103_74_w = true))
  have ex1103_75 : Closed true ex1103_75_p := join _ [⟨_,ex1103_74⟩] ex1103_75_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1103_74_p] ex1103_75_p.1 ex1103_75_p.2 ex1103_75_w = true))
  exact ex1103_75

private def ex1103_1_w : Tree := unpack 40 0x3101080821c20b0840428414008006842861620a184042841600a004042c01a0080850400214008105082801600a084042c016002105042021600500004002040
private def ex1103_1_p : Point := (79,⟨[37,1103,5827],[1,1],550044577161,40,5828⟩)
private def ex1103_2_w : Tree := unpack 51 0x20c0c20030b085042020420000004280041030800008006200285082c41410a08584202180080040428004302181040c214002181000000000000004080041000010800206002080000800400b001080c0040
private def ex1103_2_p : Point := (77,⟨[37,47,1103,7933,8191],[1,1],288287032298697063,59,8192⟩)
private def ex1103_76_w : Tree := unpack 19 0x40c2c01c40c105802801430a005042001410b005042021400c085843001e0
private def ex1103_76_p : Point := (72,⟨[47,1103,6143,7103,126943,131071,524287,1048447],[],5316915580185471582504394864935891041,123,1048448⟩)
private def ex1103_77_w : Tree := unpack 18 0x284163081850420010008005082c41010b005042801610c00504280140
private def ex1103_77_p : Point := (70,⟨[1103,6143,7103,8191,524287,770047,4194271,16248703],[],2787593238280901894778829158647449688095633,142,16248704⟩)
private def ex1103_78_w : Tree := unpack 27 0x5082c41430b0859420014001f85082c21400b0050420001f0c085082801410b004042821410b00584202160
private def ex1103_78_p : Point := (75,⟨[47,1103,6143,7103,8191,126943],[],604469659939248336199649,80,126944⟩)
private def ex1103_79_w : Tree := unpack 18 0x3841020b085042821010a085042821000a086000041020b00500002100
private def ex1103_79_p : Point := (72,⟨[47,1103,3967,8191,113647,131071,524287,1572607],[],5316912370296732795131802401664856337,123,1572608⟩)
private def ex1103_80_w : Tree := unpack 31 0x50c28401f0a185082820010b005043401410a080082801400a085842c21600a104042841400a080002821400c08584282140
private def ex1103_80_p : Point := (74,⟨[47,1103,3967,6143,8191,113647,131071],[],39614184889810878214605551599,96,131072⟩)
private def ex1103_81_w : Tree := unpack 29 0x14400085042820000a0840428214100086042021000b0840c2001010a10504000141000040430018108085042c2100
private def ex1103_81_p : Point := (75,⟨[3967,6143,7103,8191,103681],[],37779286974961361801921,76,103682⟩)
private def ex1103_82_w : Tree := unpack 28 0xa2017c2861030a005043021000b000fc2041010b085082001010a0050003e1410b084042821410a085042021c0
private def ex1103_82_p : Point := (76,⟨[47,1103,3967,6143,7103,8191],[],18889825677500911036481,75,8192⟩)
private def ex1103_83_w : Tree := unpack 36 0x43050c2061010a004043401e002f84042821610b100082821010a105082c01810b0040834214008100042001600a0000428003f00f8500280040
private def ex1103_83_p : Point := (78,⟨[37,47,1103,3967,6143],[1],36038954898349167,56,6144⟩)
private def ex1103_84_w : Tree := unpack 14 0x10805f01f820803e00002181040c00420308400200060
private def ex1103_84_p : Point := (79,⟨[37,47,1103,3967],[1,1],17600010531507,45,3968⟩)
private def ex1103_85_w : Tree := unpack 49 0x6203380002021400a084000d0101080800008810008001082801000000408280140081040420010000204002000610a00400200100020840020004100000002c414108105002820000b08008000160
private def ex1103_85_p : Point := (77,⟨[47,1103,8191,13757],[1],4503896601757257,53,13758⟩)
private def ex1103_86_w : Tree := unpack 34 0x860440b080042801410a0010c08606100085002c0040030010020000300f81040c41410b084042821020a005800840610200100080040
private def ex1103_86_p : Point := (79,⟨[47,1103,2293],[1,1],274949578269,39,2294⟩)
private def ex1103_87_w : Tree := unpack 49 0x4702280042c0001020820820014006185840041410a004000040400210104200100080050008005f01f807c1481010a08604082160023040020014008004000c000000001040841000800288080040
private def ex1103_87_p : Point := (80,⟨[31,37,47,1103],[1,1],137534743251,38,1104⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ex1103_87 : Closed true ex1103_87_p := by
  have ex1103_1 : Closed true ex1103_1_p := join _ [] ex1103_1_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1103_1_p.1 ex1103_1_p.2 ex1103_1_w = true))
  have ex1103_2 : Closed true ex1103_2_p := join _ [] ex1103_2_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1103_2_p.1 ex1103_2_p.2 ex1103_2_w = true))
  have ex1103_76 : Closed true ex1103_76_p := join _ [] ex1103_76_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1103_76_p.1 ex1103_76_p.2 ex1103_76_w = true))
  have ex1103_77 : Closed true ex1103_77_p := join _ [] ex1103_77_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1103_77_p.1 ex1103_77_p.2 ex1103_77_w = true))
  have ex1103_78 : Closed true ex1103_78_p := join _ [⟨_,ex1103_76⟩,⟨_,ex1103_77⟩] ex1103_78_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1103_76_p,ex1103_77_p] ex1103_78_p.1 ex1103_78_p.2 ex1103_78_w = true))
  have ex1103_79 : Closed true ex1103_79_p := join _ [] ex1103_79_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1103_79_p.1 ex1103_79_p.2 ex1103_79_w = true))
  have ex1103_80 : Closed true ex1103_80_p := join _ [⟨_,ex1103_79⟩] ex1103_80_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1103_79_p] ex1103_80_p.1 ex1103_80_p.2 ex1103_80_w = true))
  have ex1103_81 : Closed true ex1103_81_p := join _ [] ex1103_81_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1103_81_p.1 ex1103_81_p.2 ex1103_81_w = true))
  have ex1103_82 : Closed true ex1103_82_p := join _ [⟨_,ex1103_78⟩,⟨_,ex1103_80⟩,⟨_,ex1103_81⟩] ex1103_82_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1103_78_p,ex1103_80_p,ex1103_81_p] ex1103_82_p.1 ex1103_82_p.2 ex1103_82_w = true))
  have ex1103_83 : Closed true ex1103_83_p := join _ [⟨_,ex1103_42⟩,⟨_,ex1103_75⟩,⟨_,ex1103_82⟩] ex1103_83_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1103_42_p,ex1103_75_p,ex1103_82_p] ex1103_83_p.1 ex1103_83_p.2 ex1103_83_w = true))
  have ex1103_84 : Closed true ex1103_84_p := join _ [⟨_,ex1103_2⟩,⟨_,ex1103_23⟩,⟨_,ex1103_83⟩] ex1103_84_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1103_2_p,ex1103_23_p,ex1103_83_p] ex1103_84_p.1 ex1103_84_p.2 ex1103_84_w = true))
  have ex1103_85 : Closed true ex1103_85_p := join _ [] ex1103_85_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1103_85_p.1 ex1103_85_p.2 ex1103_85_w = true))
  have ex1103_86 : Closed true ex1103_86_p := join _ [⟨_,ex1103_85⟩] ex1103_86_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1103_85_p] ex1103_86_p.1 ex1103_86_p.2 ex1103_86_w = true))
  have ex1103_87 : Closed true ex1103_87_p := join _ [⟨_,ex1103_1⟩,⟨_,ex1103_84⟩,⟨_,ex1103_86⟩] ex1103_87_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1103_1_p,ex1103_84_p,ex1103_86_p] ex1103_87_p.1 ex1103_87_p.2 ex1103_87_w = true))
  exact ex1103_87

private def ex1471_34_w : Tree := unpack 30 0xc804403084000c618000000002000000a0858428006102181080001000518500000000080018c2800420208180100060
private def ex1471_34_p : Point := (67,⟨[47,1471,56821,63463,786271,1048447,4194271],[1],664614185077988838108314179458053367,120,4194272⟩)
private def ex1471_35_w : Tree := unpack 39 0x21c344163030050800014108085800820010a0040428014308185002821010a005000801800d00114280141030800430014103080040c01400300500280140
private def ex1471_35_p : Point := (66,⟨[47,1471,63463,131071,786271,2096893,29092351],[1],21267648119642355500966295548653527663,125,29092352⟩)
private def ex1471_36_w : Tree := unpack 29 0x4602300fc28216008085043c00420800400000100081040420218208085803821010a0068003e0020800100300040
private def ex1471_36_p : Point := (68,⟨[47,1471,56821,63463,131071,786271,1048447],[1],20769198235487662814275674560786967,115,1048448⟩)
private def ex1471_37_w : Tree := unpack 19 0x1942041410c005043c01410b0800828014000f85843021420000784000140
private def ex1471_37_p : Point := (69,⟨[47,1471,8191,56821,63463,131071,786271],[1],162259515976372144812023927129751,108,786272⟩)
private def ex1471_38_w : Tree := unpack 17 0x82080010c08a1020a084043001400a084042001800a00100000000
private def ex1471_38_p : Point := (66,⟨[1471,24571,63463,770047,1048447,4194271,7273087],[1],43556148077471802542397911029130544073449,136,7273088⟩)
private def ex1471_39_w : Tree := unpack 35 0x1183021410a085802c21000a0800003e1410a104000021830a005083821610800504202142080050028214005101080820010000104000060
private def ex1471_39_p : Point := (67,⟨[1471,24571,56821,63463,770047,1048447,4194271],[1],340282453641765221873681932113039022467,129,4194272⟩)
private def ex1471_40_w : Tree := unpack 21 0x6504205800060420808700082100030868000008200000000001410b00400000000
private def ex1471_40_p : Point := (67,⟨[1471,24571,56821,63463,131071,770047,2096893],[1],21267648280796344651643839815437405673,125,2096894⟩)
private def ex1471_41_w : Tree := unpack 37 0x450228194280140020818400204000105800801010a005842c41020a080082001600b0040428010000004002021010b084043401600210400200000
private def ex1471_41_p : Point := (66,⟨[8191,56821,63463,131071,770047,786271,24100861],[1],43556145176746850694445148138626070644341,136,24100862⟩)
private def ex1471_42_w : Tree := unpack 23 0x1900861600210400200000022807c086160021040000000008004001400620208400200060
private def ex1471_42_p : Point := (68,⟨[1471,8191,56821,63463,131071,770047,786271],[1],2658456457426754063746055085414539751,122,786272⟩)
private def ex1471_43_w : Tree := unpack 38 0xca05f0a1050028214108085042821410a08584282141080012007e1020a0050428001f0b084042820000b084042020010a007000821600a00500082100
private def ex1471_43_p : Point := (69,⟨[1471,8191,24571,56821,63463,131071,770047],[1],83076869953785366750527896238982051,117,770048⟩)
private def ex1471_44_w : Tree := unpack 23 0x6082860000a1860800214000086002840410a085802c01410a005042820410808580202160
private def ex1471_44_p : Point := (68,⟨[47,1471,8191,24571,63463,131071,524287,2727407],[],42535315928314535496946778434110718493,126,2727408⟩)
private def ex1471_45_w : Tree := unpack 28 0x52807c2c21820a084002821a10a0850400006402185840000610b004002821410c0018428014002105000c0140
private def ex1471_45_p : Point := (69,⟨[47,1471,8191,24571,56821,63463,131071,524287],[1],2658458220239326460779795128564902637,122,524288⟩)
private def ex1471_46_w : Tree := unpack 23 0x50c2841630a205802821400b084003000600c004042801410a082043421410a085002821a0
private def ex1471_46_p : Point := (69,⟨[47,1471,8191,24571,56821,131071,380777],[],10141206013464566736463346742143,104,380778⟩)
private def ex1471_47_w : Tree := unpack 40 0x2401fc0be03f00f84042c41410b0058828200008085040001010b105002821810e001902c214208105002c01a1080800008614002101042001000300400180100
private def ex1471_47_p : Point := (70,⟨[47,1471,8191,24571,56821,63463,131071],[1],5070616323195742905660058572051,103,131072⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ex1471_47 : Closed true ex1471_47_p := by
  have ex1471_34 : Closed true ex1471_34_p := join _ [] ex1471_34_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_34_p.1 ex1471_34_p.2 ex1471_34_w = true))
  have ex1471_35 : Closed true ex1471_35_p := join _ [] ex1471_35_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_35_p.1 ex1471_35_p.2 ex1471_35_w = true))
  have ex1471_36 : Closed true ex1471_36_p := join _ [⟨_,ex1471_34⟩,⟨_,ex1471_35⟩] ex1471_36_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_34_p,ex1471_35_p] ex1471_36_p.1 ex1471_36_p.2 ex1471_36_w = true))
  have ex1471_37 : Closed true ex1471_37_p := join _ [⟨_,ex1471_36⟩] ex1471_37_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_36_p] ex1471_37_p.1 ex1471_37_p.2 ex1471_37_w = true))
  have ex1471_38 : Closed true ex1471_38_p := join _ [] ex1471_38_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_38_p.1 ex1471_38_p.2 ex1471_38_w = true))
  have ex1471_39 : Closed true ex1471_39_p := join _ [⟨_,ex1471_38⟩] ex1471_39_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_38_p] ex1471_39_p.1 ex1471_39_p.2 ex1471_39_w = true))
  have ex1471_40 : Closed true ex1471_40_p := join _ [] ex1471_40_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_40_p.1 ex1471_40_p.2 ex1471_40_w = true))
  have ex1471_41 : Closed true ex1471_41_p := join _ [] ex1471_41_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_41_p.1 ex1471_41_p.2 ex1471_41_w = true))
  have ex1471_42 : Closed true ex1471_42_p := join _ [⟨_,ex1471_41⟩] ex1471_42_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_41_p] ex1471_42_p.1 ex1471_42_p.2 ex1471_42_w = true))
  have ex1471_43 : Closed true ex1471_43_p := join _ [⟨_,ex1471_39⟩,⟨_,ex1471_40⟩,⟨_,ex1471_42⟩] ex1471_43_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_39_p,ex1471_40_p,ex1471_42_p] ex1471_43_p.1 ex1471_43_p.2 ex1471_43_w = true))
  have ex1471_44 : Closed true ex1471_44_p := join _ [] ex1471_44_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_44_p.1 ex1471_44_p.2 ex1471_44_w = true))
  have ex1471_45 : Closed true ex1471_45_p := join _ [⟨_,ex1471_44⟩] ex1471_45_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_44_p] ex1471_45_p.1 ex1471_45_p.2 ex1471_45_w = true))
  have ex1471_46 : Closed true ex1471_46_p := join _ [] ex1471_46_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_46_p.1 ex1471_46_p.2 ex1471_46_w = true))
  have ex1471_47 : Closed true ex1471_47_p := join _ [⟨_,ex1471_37⟩,⟨_,ex1471_43⟩,⟨_,ex1471_45⟩,⟨_,ex1471_46⟩] ex1471_47_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_37_p,ex1471_43_p,ex1471_45_p,ex1471_46_p] ex1471_47_p.1 ex1471_47_p.2 ex1471_47_w = true))
  exact ex1471_47

private def ex1471_16_w : Tree := unpack 38 0x28614305006080c01010208004080141080810c0861610800104202000020858008416100001003001020b085042801800a085042821410a085040c21a0
private def ex1471_16_p : Point := (64,⟨[1471,24571,56821,131071,524221,524287,1015423,1155061],[],22300753329112201991380016597211136461573527,145,1155062⟩)
private def ex1471_17_w : Tree := unpack 15 0x5043421420b085080041600c006040001010008504202160
private def ex1471_17_p : Point := (65,⟨[1471,7933,56821,131071,524221,524287,577531,786271],[],2787595779432355596491544280245870411133007,142,786272⟩)
private def ex1471_18_w : Tree := unpack 36 0xa180fc2041630c085842821610a0858020400103100000020000a080002021610b0007c2021610a107802841010b004042021610b08204002040
private def ex1471_18_p : Point := (66,⟨[1471,7933,24571,56821,131071,524221,524287,577531],[],87112478899046778224548195863666956904107,137,577532⟩)
private def ex1471_19_w : Tree := unpack 36 0x3285082841020a1007c2821010a085043801a00a085842c21610b085042c01800a086002800430a00184106100020838008210007104000c0140
private def ex1471_19_p : Point := (71,⟨[47,1471,7933,8191,24571,56821,131071],[1],633837027747062516278796222241,100,131072⟩)
private def ex1471_20_w : Tree := unpack 30 0x3041620a184042c40000c004082020000c005042c01820c105840001410a085040001420a087002801410b08584282100
private def ex1471_20_p : Point := (70,⟨[47,7933,24571,56821,70607,262111],[],2475900267531554713121185349,92,262112⟩)
private def ex1471_21_w : Tree := unpack 13 0x14200087043821410c005082c21410a00684342000
private def ex1471_21_p : Point := (67,⟨[47,24571,56821,70607,131071,524287,1015423,1048447],[],87112328966745712267551907831336305488951,137,1048448⟩)
private def ex1471_22_w : Tree := unpack 23 0x40803e14108106002821410a084043021620a105083401010b084002821010b08400282140
private def ex1471_22_p : Point := (68,⟨[47,8191,24571,56821,70607,131071,524287,1015423],[],680565719169985825877242890719774750903,130,1015424⟩)
private def ex1471_23_w : Tree := unpack 22 0x2ca1610b100002c010100004002821430a104002001e00c085042021010808600002160
private def ex1471_23_p : Point := (62,⟨[47,8191,70607,524287,786271,8123383,536866807,930955231],[],11692013106485041395792558386111075940107309355281,164,930955232⟩)
private def ex1471_24_w : Tree := unpack 22 0x2c21020a1068c03e1020a085040001400a100042001600b105842021400c086002021a0
private def ex1471_24_p : Point := (66,⟨[47,8191,56821,70607,131071,524287,786271,8123383],[],174224581076821366002135169660136072298563,138,8123384⟩)
private def ex1471_25_w : Tree := unpack 40 0x82050c0821010a0007c2821410b084042c41420a004042821020a007002821600b084082000000a085040021400a085082c40010a105002c01400a08504282100
private def ex1471_25_p : Point := (68,⟨[47,7933,8191,56821,70607,131071,524287,786271],[],170141380959438191760124852036874226113,128,786272⟩)
private def ex1471_26_w : Tree := unpack 27 0x61020616300005802821400e0850028214001f807c2841a10a084002821420b180003c01810b00504282140
private def ex1471_26_p : Point := (69,⟨[47,7933,8191,24571,56821,70607,131071,524287],[],5316924917177863369929741449701231013,123,524288⟩)
private def ex1471_27_w : Tree := unpack 36 0xa1859434014108100042821a1000050420003f0b104082801410a085042c2100080840420218008104042021a00b0007c2021610b08584282160
private def ex1471_27_p : Point := (71,⟨[47,7933,8191,24571,56821,70607],[],77372178547832653552028069,87,70608⟩)
private def ex1471_28_w : Tree := unpack 21 0xa50a10404282002020010028214100005801860020b005000041000200580380100
private def ex1471_28_p : Point := (67,⟨[47,1471,56821,63463,524221,524287,786271],[1],41538436061386649692645538576570757,116,786272⟩)
private def ex1471_29_w : Tree := unpack 33 0x630210580000045052800020000000000000880e20b0850808414000085002c0100080000000004208000002000000510184200100
private def ex1471_29_p : Point := (66,⟨[1471,56821,63463,524221,524287,770047,786271],[1],680564852633246924167502532856863440757,130,786272⟩)
private def ex1471_30_w : Tree := unpack 39 0x1100cc0a501f8508000181000029400400000086802c20010b005840021600c001040c0000080007c300180031050020010000101042001000310400200100
private def ex1471_30_p : Point := (69,⟨[47,1471,24571,56821,63463,524221],[1],2475891597246288183684783111,92,524222⟩)
private def ex1471_31_w : Tree := unpack 28 0xb1040c2840010b085840021a00a084002021400a0850400014308085040001410a100002021610208580202180
private def ex1471_31_p : Point := (69,⟨[47,1471,24571,56821,262111,380777],[],2475889818034078862318533793,92,380778⟩)
private def ex1471_32_w : Tree := unpack 30 0x10c142080040430200100000fc03e04502182882000420200400280060061850028004108004002000600208280082100
private def ex1471_32_p : Point := (70,⟨[47,1471,24571,56821,63463,262111],[1],1237948160119151735840041101,91,262112⟩)
private def ex1471_33_w : Tree := unpack 27 0x50c2c41020a1050420206100084002821a00b0050428410100081002821400a105002021410008500202140
private def ex1471_33_p : Point := (70,⟨[1471,8191,24571,56821,63463,144383],[],39614217890567293528904681503,96,144384⟩)
private def ex1471_48_w : Tree := unpack 38 0x8e0c804f81fc2821610a085800be1010b004042c21610a085042821010c080042000630210184280140031050020014003000fc03e1600a00000082100
private def ex1471_48_p : Point := (72,⟨[47,1471,7933,8191,24571,56821],[1],4835829647649461103362271,83,56822⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ex1471_48 : Closed true ex1471_48_p := by
  have ex1471_16 : Closed true ex1471_16_p := join _ [] ex1471_16_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_16_p.1 ex1471_16_p.2 ex1471_16_w = true))
  have ex1471_17 : Closed true ex1471_17_p := join _ [] ex1471_17_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_17_p.1 ex1471_17_p.2 ex1471_17_w = true))
  have ex1471_18 : Closed true ex1471_18_p := join _ [⟨_,ex1471_16⟩,⟨_,ex1471_17⟩] ex1471_18_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_16_p,ex1471_17_p] ex1471_18_p.1 ex1471_18_p.2 ex1471_18_w = true))
  have ex1471_19 : Closed true ex1471_19_p := join _ [⟨_,ex1471_18⟩] ex1471_19_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_18_p] ex1471_19_p.1 ex1471_19_p.2 ex1471_19_w = true))
  have ex1471_20 : Closed true ex1471_20_p := join _ [] ex1471_20_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_20_p.1 ex1471_20_p.2 ex1471_20_w = true))
  have ex1471_21 : Closed true ex1471_21_p := join _ [] ex1471_21_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_21_p.1 ex1471_21_p.2 ex1471_21_w = true))
  have ex1471_22 : Closed true ex1471_22_p := join _ [⟨_,ex1471_21⟩] ex1471_22_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_21_p] ex1471_22_p.1 ex1471_22_p.2 ex1471_22_w = true))
  have ex1471_23 : Closed true ex1471_23_p := join _ [] ex1471_23_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_23_p.1 ex1471_23_p.2 ex1471_23_w = true))
  have ex1471_24 : Closed true ex1471_24_p := join _ [⟨_,ex1471_23⟩] ex1471_24_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_23_p] ex1471_24_p.1 ex1471_24_p.2 ex1471_24_w = true))
  have ex1471_25 : Closed true ex1471_25_p := join _ [⟨_,ex1471_24⟩] ex1471_25_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_24_p] ex1471_25_p.1 ex1471_25_p.2 ex1471_25_w = true))
  have ex1471_26 : Closed true ex1471_26_p := join _ [⟨_,ex1471_22⟩,⟨_,ex1471_25⟩] ex1471_26_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_22_p,ex1471_25_p] ex1471_26_p.1 ex1471_26_p.2 ex1471_26_w = true))
  have ex1471_27 : Closed true ex1471_27_p := join _ [⟨_,ex1471_20⟩,⟨_,ex1471_26⟩] ex1471_27_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_20_p,ex1471_26_p] ex1471_27_p.1 ex1471_27_p.2 ex1471_27_w = true))
  have ex1471_28 : Closed true ex1471_28_p := join _ [] ex1471_28_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_28_p.1 ex1471_28_p.2 ex1471_28_w = true))
  have ex1471_29 : Closed true ex1471_29_p := join _ [] ex1471_29_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_29_p.1 ex1471_29_p.2 ex1471_29_w = true))
  have ex1471_30 : Closed true ex1471_30_p := join _ [⟨_,ex1471_28⟩,⟨_,ex1471_29⟩] ex1471_30_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_28_p,ex1471_29_p] ex1471_30_p.1 ex1471_30_p.2 ex1471_30_w = true))
  have ex1471_31 : Closed true ex1471_31_p := join _ [] ex1471_31_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_31_p.1 ex1471_31_p.2 ex1471_31_w = true))
  have ex1471_32 : Closed true ex1471_32_p := join _ [⟨_,ex1471_30⟩,⟨_,ex1471_31⟩] ex1471_32_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_30_p,ex1471_31_p] ex1471_32_p.1 ex1471_32_p.2 ex1471_32_w = true))
  have ex1471_33 : Closed true ex1471_33_p := join _ [] ex1471_33_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_33_p.1 ex1471_33_p.2 ex1471_33_w = true))
  have ex1471_48 : Closed true ex1471_48_p := join _ [⟨_,ex1471_19⟩,⟨_,ex1471_27⟩,⟨_,ex1471_32⟩,⟨_,ex1471_33⟩,⟨_,ex1471_47⟩] ex1471_48_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_19_p,ex1471_27_p,ex1471_32_p,ex1471_33_p,ex1471_47_p] ex1471_48_p.1 ex1471_48_p.2 ex1471_48_w = true))
  exact ex1471_48

private def ex1471_63_w : Tree := unpack 28 0x310110088001080850008608308004042821400408500000000021010008210000004000c20410000180102000
private def ex1471_63_p : Point := (68,⟨[1471,8191,49141,63463,524287,770047,909151],[1],10633859257667944627967068775956559847,124,909152⟩)
private def ex1471_64_w : Tree := unpack 26 0x1c81420c086880021600a005042c2001080850428001f022018c20014002081802001000200108000100
private def ex1471_64_p : Point := (69,⟨[1471,8191,28411,49141,63463,524287,770047],[1],332308467316874726888242317275900067,119,770048⟩)
private def ex1471_65_w : Tree := unpack 31 0x11c03e1610a0850438014108084043c0082041810c2c01000300400200041080011008610008004002001000800184200100
private def ex1471_65_p : Point := (70,⟨[47,1471,8191,28411,49141,63463,524287],[1],20282525565183829251652676930067,105,524288⟩)
private def ex1471_66_w : Tree := unpack 26 0x2c41440a085882c01600a105002821610b005802041010a085040001600c081080001410a08104002160
private def ex1471_66_p : Point := (68,⟨[47,1471,8191,49141,380777,524287,909151],[],1298076799356886663180294744231571,111,909152⟩)
private def ex1471_67_w : Tree := unpack 39 0x58c2c616202005082801400a18508200141000050430214208004002821810b100002c20000a102042001010c0007c28418204100000021400a084043801e0
private def ex1471_67_p : Point := (69,⟨[47,1471,8191,28411,49141,380777,524287],[],40564944598343407187161817980031,106,524288⟩)
private def ex1471_68_w : Tree := unpack 16 0xb0850828410200005801001410a105842800420008000282160
private def ex1471_68_p : Point := (70,⟨[47,1471,8191,49141,63463,340931],[],154743230892799764237053687,88,340932⟩)
private def ex1471_69_w : Tree := unpack 19 0x5842c4162081000030006100080002840410a085040001010a08504282060
private def ex1471_69_p : Point := (70,⟨[1471,8191,28411,49141,63463,288767],[],79228492237643577755007534367,97,288768⟩)
private def ex1471_70_w : Tree := unpack 20 0x33000020218003084000880410a0040434016002104002000410208400082100
private def ex1471_70_p : Point := (68,⟨[47,1471,28411,49141,63463,262111,1048573],[1],1298075445834001609676381583787353,111,1048574⟩)
private def ex1471_71_w : Tree := unpack 28 0x2101100ca1410b1000020004508105042001400b005002800600a0050028000308001040001000a001000c2100
private def ex1471_71_p : Point := (67,⟨[47,1471,63463,262111,524287,909151,1572511],[1],664614108421935093413036379165607077,120,1572512⟩)
private def ex1471_72_w : Tree := unpack 39 0x1a40c60410a084040801410a085842c2000041058018204102084003801420a087003c006301f81080021800b0018003e1410a085042821400800580082100
private def ex1471_72_p : Point := (69,⟨[47,1471,28411,49141,63463,262111,524287],[1],649038341889378423755333268565107,110,524288⟩)
private def ex1471_73_w : Tree := unpack 28 0x401080821010c00108280041020060030214002101040c4042080010400010002005042821010a004002c0040
private def ex1471_73_p : Point := (69,⟨[47,1471,28411,49141,63463,524221],[1],2475884787496643508637662471,92,524222⟩)
private def ex1471_74_w : Tree := unpack 33 0xaa02085042820000a085842801620a084082000010a0020400214001f807c088141000858008400003000002801600a00184200100
private def ex1471_74_p : Point := (70,⟨[47,1471,28411,49141,63463,262111],[1],1237944755237834284953342861,91,262112⟩)
private def ex1471_75_w : Tree := unpack 35 0x1ac2821610a085840021000c107042c41600a105042001a00c080042c009f03f817c2c403f0b085042c21e10a0007c0c41400200500200060
private def ex1471_75_p : Point := (71,⟨[47,1471,8191,28411,49141,63463],[1],38685921194276854569448941,86,63464⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ex1471_75 : Closed true ex1471_75_p := by
  have ex1471_63 : Closed true ex1471_63_p := join _ [] ex1471_63_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_63_p.1 ex1471_63_p.2 ex1471_63_w = true))
  have ex1471_64 : Closed true ex1471_64_p := join _ [⟨_,ex1471_63⟩] ex1471_64_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_63_p] ex1471_64_p.1 ex1471_64_p.2 ex1471_64_w = true))
  have ex1471_65 : Closed true ex1471_65_p := join _ [⟨_,ex1471_64⟩] ex1471_65_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_64_p] ex1471_65_p.1 ex1471_65_p.2 ex1471_65_w = true))
  have ex1471_66 : Closed true ex1471_66_p := join _ [] ex1471_66_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_66_p.1 ex1471_66_p.2 ex1471_66_w = true))
  have ex1471_67 : Closed true ex1471_67_p := join _ [⟨_,ex1471_66⟩] ex1471_67_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_66_p] ex1471_67_p.1 ex1471_67_p.2 ex1471_67_w = true))
  have ex1471_68 : Closed true ex1471_68_p := join _ [] ex1471_68_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_68_p.1 ex1471_68_p.2 ex1471_68_w = true))
  have ex1471_69 : Closed true ex1471_69_p := join _ [] ex1471_69_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_69_p.1 ex1471_69_p.2 ex1471_69_w = true))
  have ex1471_70 : Closed true ex1471_70_p := join _ [] ex1471_70_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_70_p.1 ex1471_70_p.2 ex1471_70_w = true))
  have ex1471_71 : Closed true ex1471_71_p := join _ [] ex1471_71_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_71_p.1 ex1471_71_p.2 ex1471_71_w = true))
  have ex1471_72 : Closed true ex1471_72_p := join _ [⟨_,ex1471_70⟩,⟨_,ex1471_71⟩] ex1471_72_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_70_p,ex1471_71_p] ex1471_72_p.1 ex1471_72_p.2 ex1471_72_w = true))
  have ex1471_73 : Closed true ex1471_73_p := join _ [] ex1471_73_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_73_p.1 ex1471_73_p.2 ex1471_73_w = true))
  have ex1471_74 : Closed true ex1471_74_p := join _ [⟨_,ex1471_72⟩,⟨_,ex1471_73⟩] ex1471_74_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_72_p,ex1471_73_p] ex1471_74_p.1 ex1471_74_p.2 ex1471_74_w = true))
  have ex1471_75 : Closed true ex1471_75_p := join _ [⟨_,ex1471_65⟩,⟨_,ex1471_67⟩,⟨_,ex1471_68⟩,⟨_,ex1471_69⟩,⟨_,ex1471_74⟩] ex1471_75_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_65_p,ex1471_67_p,ex1471_68_p,ex1471_69_p,ex1471_74_p] ex1471_75_p.1 ex1471_75_p.2 ex1471_75_w = true))
  exact ex1471_75

private def ex1471_95_w : Tree := unpack 18 0x8a0440000500082000000050008214003180000840410000000080140
private def ex1471_95_p : Point := (66,⟨[1471,7933,49141,56821,770047,1048573,2096893],[1],42535304051469074576964819047334738039,126,2096894⟩)
private def ex1471_96_w : Tree := unpack 38 0x8e0650a0011028006308005800820400800400300041080040003e0420a1040420016008085002821c10a085000c61610a087002c21410f00300280140
private def ex1471_96_p : Point := (67,⟨[1471,7933,49141,56821,770047,1048447,1048573],[1],21267662168193892980230766966040214781,125,1048574⟩)
private def ex1471_97_w : Tree := unpack 40 0x23807c2021810a085842c008402285082821010a0860028410108004002041400d006842821810a003041421400208400280140080018c3001400a00000200100
private def ex1471_97_p : Point := (68,⟨[1471,7933,49141,56821,524287,770047,1048447],[1],10633841225337550717905427776916176639,124,1048448⟩)
private def ex1471_98_w : Tree := unpack 24 0x3186082841600a084002c214108085800c4042040818400218108085800c00410200284082080
private def ex1471_98_p : Point := (66,⟨[1471,8191,56821,770047,1015423,1048573,6290047],[1],2722260240296923501936429945115630948061,132,6290048⟩)
private def ex1471_99_w : Tree := unpack 21 0x6500100000001430c085042821400c08504282140080840000400100001003000a0
private def ex1471_99_p : Point := (66,⟨[1471,8191,56821,770047,1015423,1048573,1572511],[1],680564735482827945952320767940800114493,130,1572512⟩)
private def ex1471_100_w : Tree := unpack 38 0xcc03f021850c00000000004082c200108085082001000b005043401620a1850c28000107080040001c00a1050420014100006000821010a0007c300080
private def ex1471_100_p : Point := (67,⟨[1471,8191,49141,56821,770047,1015423,1048573],[1],21267661508480162041501137262237821183,125,1048574⟩)
private def ex1471_101_w : Tree := unpack 18 0x10404205101840821010a0010808400000000000020400408104082040
private def ex1471_101_p : Point := (65,⟨[1471,524287,770047,1015423,1048447,6290047,7273087],[1],22300752819754642473921993955066402490689341,145,7273088⟩)
private def ex1471_102_w : Tree := unpack 30 0x881430b10004200142000000030214200080002c20000c0007c084042050818808404100000000800410200180082080
private def ex1471_102_p : Point := (66,⟨[1471,56821,524287,770047,1015423,1048447,6290047],[1],174224655359035102977693188397282757091103,138,6290048⟩)
private def ex1471_103_w : Tree := unpack 22 0x3041430a185000021010a00000284141000050420216100005842c21a00b08504282000
private def ex1471_103_p : Point := (66,⟨[1471,49141,56821,524287,1015423,1048447,4620281],[],2722260083575512848654112069073043037169,132,4620282⟩)
private def ex1471_104_w : Tree := unpack 22 0x88063000000000004304187002c21410a085000c404202005000000000000104000000
private def ex1471_104_p : Point := (65,⟨[49141,56821,524287,770047,1015423,2096893,12050431],[1],22300746945602858012416566804969256207853631,145,12050432⟩)
private def ex1471_105_w : Tree := unpack 24 0x2302083000410000184002140031811000200002006001000c0020007c2820400210104000000
private def ex1471_105_p : Point := (66,⟨[1471,49141,56821,524287,770047,1015423,2096893],[1],2722259374538703564732644813294211292671,132,2096894⟩)
private def ex1471_106_w : Tree := unpack 14 0xc41020a104042c216008085042821410b00580202100
private def ex1471_106_p : Point := (66,⟨[1471,56821,524287,770047,1015423,1048447,1572511],[1],43556143065908990635293391826770055237439,136,1572512⟩)
private def ex1471_107_w : Tree := unpack 48 0x53032013e07f0b1850c0000000000508002001080858438016100005043420000a1858c2001010a005042021a00d0840020214002f80fc282141080858008206000f85000c61800a00500200100
private def ex1471_107_p : Point := (68,⟨[1471,8191,49141,56821,524287,770047,1015423],[1],10633840895480370671619912730736801877,124,1015424⟩)
private def ex1471_108_w : Tree := unpack 35 0x58c2c6184000070028410000086003c20000a1058428014100005042c216108005882861000b100002c20000e004042c01810b105802c2000
private def ex1471_108_p : Point := (68,⟨[1471,7933,8191,49141,56821,524287,770047,786431],[],21778099908946603544942690385360781910059,135,786432⟩)
private def ex1471_109_w : Tree := unpack 13 0x6602f80fc03e08308001882801000000400082000
private def ex1471_109_p : Point := (69,⟨[1471,7933,8191,49141,56821,524287,770047],[1],83076963810988898752500945608810367,117,770048⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ex1471_109 : Closed true ex1471_109_p := by
  have ex1471_95 : Closed true ex1471_95_p := join _ [] ex1471_95_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_95_p.1 ex1471_95_p.2 ex1471_95_w = true))
  have ex1471_96 : Closed true ex1471_96_p := join _ [⟨_,ex1471_95⟩] ex1471_96_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_95_p] ex1471_96_p.1 ex1471_96_p.2 ex1471_96_w = true))
  have ex1471_97 : Closed true ex1471_97_p := join _ [⟨_,ex1471_96⟩] ex1471_97_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_96_p] ex1471_97_p.1 ex1471_97_p.2 ex1471_97_w = true))
  have ex1471_98 : Closed true ex1471_98_p := join _ [] ex1471_98_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_98_p.1 ex1471_98_p.2 ex1471_98_w = true))
  have ex1471_99 : Closed true ex1471_99_p := join _ [] ex1471_99_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_99_p.1 ex1471_99_p.2 ex1471_99_w = true))
  have ex1471_100 : Closed true ex1471_100_p := join _ [⟨_,ex1471_98⟩,⟨_,ex1471_99⟩] ex1471_100_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_98_p,ex1471_99_p] ex1471_100_p.1 ex1471_100_p.2 ex1471_100_w = true))
  have ex1471_101 : Closed true ex1471_101_p := join _ [] ex1471_101_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_101_p.1 ex1471_101_p.2 ex1471_101_w = true))
  have ex1471_102 : Closed true ex1471_102_p := join _ [⟨_,ex1471_101⟩] ex1471_102_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_101_p] ex1471_102_p.1 ex1471_102_p.2 ex1471_102_w = true))
  have ex1471_103 : Closed true ex1471_103_p := join _ [] ex1471_103_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_103_p.1 ex1471_103_p.2 ex1471_103_w = true))
  have ex1471_104 : Closed true ex1471_104_p := join _ [] ex1471_104_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_104_p.1 ex1471_104_p.2 ex1471_104_w = true))
  have ex1471_105 : Closed true ex1471_105_p := join _ [⟨_,ex1471_104⟩] ex1471_105_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_104_p] ex1471_105_p.1 ex1471_105_p.2 ex1471_105_w = true))
  have ex1471_106 : Closed true ex1471_106_p := join _ [] ex1471_106_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_106_p.1 ex1471_106_p.2 ex1471_106_w = true))
  have ex1471_107 : Closed true ex1471_107_p := join _ [⟨_,ex1471_100⟩,⟨_,ex1471_102⟩,⟨_,ex1471_103⟩,⟨_,ex1471_105⟩,⟨_,ex1471_106⟩] ex1471_107_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_100_p,ex1471_102_p,ex1471_103_p,ex1471_105_p,ex1471_106_p] ex1471_107_p.1 ex1471_107_p.2 ex1471_107_w = true))
  have ex1471_108 : Closed true ex1471_108_p := join _ [] ex1471_108_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_108_p.1 ex1471_108_p.2 ex1471_108_w = true))
  have ex1471_109 : Closed true ex1471_109_p := join _ [⟨_,ex1471_97⟩,⟨_,ex1471_107⟩,⟨_,ex1471_108⟩] ex1471_109_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_97_p,ex1471_107_p,ex1471_108_p] ex1471_109_p.1 ex1471_109_p.2 ex1471_109_w = true))
  exact ex1471_109

private def ex1471_76_w : Tree := unpack 42 0x8a0460d001040801600318108280140080858800400000000042000400220404300043021010c280100030040028004002081002001400c084082821400c00500280060
private def ex1471_76_p : Point := (66,⟨[1471,56821,1048447,1048573,1491403,1572511],[1],166153609390762942989736910956196703,118,1572512⟩)
private def ex1471_77_w : Tree := unpack 30 0x8a01f02206842c41420a1000000016100005042021800320600104140030810410010004004000c01400210400200100
private def ex1471_77_p : Point := (67,⟨[1471,49141,56821,1048447,1048573,1491403],[1],5192303595378017566464502659312693,113,1491404⟩)
private def ex1471_78_w : Tree := unpack 28 0x33050828218108085802841610a105840001c00b005842c001f031818c300041080050020006003105000c0100
private def ex1471_78_p : Point := (68,⟨[47,1471,7933,49141,56821,1048447,1048573],[1],1298076769216830881843375855504781,111,1048574⟩)
private def ex1471_79_w : Tree := unpack 27 0x19008a18208105842001800a085042821410a085002c2141080850008404105001000820600300500200060
private def ex1471_79_p : Point := (67,⟨[47,1471,56821,524287,1015423,1048447,1572511],[1],2658459450004639404943840331639747439,122,1572512⟩)
private def ex1471_80_w : Tree := unpack 33 0x1620a1858c2c20400a1800000000102081040021000a10504000141000800034214100004042c01420a1058428400000005802821c0
private def ex1471_80_p : Point := (66,⟨[1471,49141,56821,524287,1015423,1155071,2096893],[],1361130276467018621469122783906505244501,131,2096894⟩)
private def ex1471_81_w : Tree := unpack 17 0x63001818c2800e004002040c20800a001880820410800680002100
private def ex1471_81_p : Point := (64,⟨[47,1471,1015423,1048573,2096893,6290047,7273087],[1],5444519012973769028842564809171869365941,133,7273088⟩)
private def ex1471_82_w : Tree := unpack 27 0x1942861000a0058420001f021811008606004000002820000a0018010214008001880c41600800400082100
private def ex1471_82_p : Point := (65,⟨[47,1471,56821,1015423,1048573,2096893,6290047],[1],42535310637172706718325158907346328903,126,6290048⟩)
private def ex1471_83_w : Tree := unpack 13 0x64021000808210000006002000020000000082140
private def ex1471_83_p : Point := (65,⟨[49141,56821,1015423,1048573,2096893,4424767],[1],21267653893243798448745700658904959619,125,4424768⟩)
private def ex1471_84_w : Tree := unpack 35 0x11c0061010b0840428200208004000021610a084002c003f00f86840c20010c085800c4042021050028000003084000840e10800400082100
private def ex1471_84_p : Point := (66,⟨[47,1471,49141,56821,1015423,1048573,2096893],[1],332307167183536781338075317062957709,119,2096894⟩)
private def ex1471_85_w : Tree := unpack 12 0x101040c81400b080042001600b08700082040
private def ex1471_85_p : Point := (65,⟨[47,1471,1015423,1048447,1048573,1572511,7273087],[1],680564876588955907982883566545587497607,130,7273088⟩)
private def ex1471_86_w : Tree := unpack 17 0xa5040040c2801a00d0040c2801410d0078003e0610410580142060
private def ex1471_86_p : Point := (66,⟨[47,1471,56821,1015423,1048447,1048573,1572511],[1],5316913829390610018482582036305467981,123,1572512⟩)
private def ex1471_87_w : Tree := unpack 38 0xd2101000840428210008105002041400c000fc03e1420b084082c20000d006842c21410a08504000043031850028008008004000c61400a00180200100
private def ex1471_87_p : Point := (67,⟨[47,1471,49141,56821,1015423,1048447,1048573],[1],166153662829756972713229073657409711,118,1048574⟩)
private def ex1471_88_w : Tree := unpack 31 0x11c0be1820c1050c2021010e005082801410a085042001410b085042801610a085042c003f0e0007c0861400a00180200100
private def ex1471_88_p : Point := (68,⟨[47,1471,49141,56821,524287,1015423,1048447],[1],83076910643345569600686581993454309,117,1048448⟩)
private def ex1471_89_w : Tree := unpack 24 0x22807c0881610a1040c2c01420a005042020000a0050420214008001082800600800500200080
private def ex1471_89_p : Point := (69,⟨[47,1471,8191,49141,56821,524287,1015423],[1],649038983448513430434942150731877,110,1015424⟩)
private def ex1471_90_w : Tree := unpack 47 0x5082841630b085882c214208005042c00000e105080001410b081080000a00a0050428414200086802001410a080002841600a086042820010b084042001a10a185002821010a08400202160
private def ex1471_90_p : Point := (69,⟨[7933,8191,49141,56821,524287,829643],[],20282463759950485089113429304871,105,829644⟩)
private def ex1471_91_w : Tree := unpack 23 0x6100801410a085042c21a20a10508280141080858028216108085802021800d105802001e0
private def ex1471_91_p : Point := (67,⟨[47,1471,7933,49141,56821,786431,1048447,1048573],[],340282603897320509079655972473493475537,129,1048574⟩)
private def ex1471_92_w : Tree := unpack 28 0xd1007c28416208105042801410a084042c01010c005842061420a1000000018100081002821610b08004280160
private def ex1471_92_p : Point := (68,⟨[47,1471,7933,49141,56821,524287,786431,1048447],[],170141464208514312063962729195020731803,128,1048448⟩)
private def ex1471_93_w : Tree := unpack 25 0x1440c005102000000b086002c21810b0050428414200000042801410a080003021610a08504282000
private def ex1471_93_p : Point := (67,⟨[47,1471,49141,56821,524287,786431,1015423,1048447],[],21778085971385633215545849787898088560393,135,1048448⟩)
private def ex1471_94_w : Tree := unpack 21 0x1430a100fc2861a10a005042c214100005842821410c0007c2821410b08604282140
private def ex1471_94_p : Point := (69,⟨[47,1471,7933,8191,49141,56821,524287,786431],[],1329231456937680903389411877602220059,121,786432⟩)
private def ex1471_110_w : Tree := unpack 35 0x588384183000010c000001000000420216002100000021600a086840020000b1058c00004200085000021010d0010800200000085802821a0
private def ex1471_110_p : Point := (68,⟨[1471,8191,49141,56821,524287,761567,770047],[],2658459351176241970513294157084956711,122,770048⟩)
private def ex1471_111_w : Tree := unpack 24 0xa1007c2841440a084042001030b005842c21410a005842c218008084043401600808584202180
private def ex1471_111_p : Point := (69,⟨[47,1471,8191,49141,56821,524287,761567],[],162259692597053650769530723946711,108,761568⟩)
private def ex1471_112_w : Tree := unpack 34 0x940bf04f81fc0be03f023007c280140021800c0841000800400200002000040000004203084002000a007184002800410300400200080
private def ex1471_112_p : Point := (70,⟨[47,1471,7933,8191,49141,56821,524287],[1],5070622051792264941448436840367,103,524288⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ex1471_112 : Closed true ex1471_112_p := by
  have ex1471_76 : Closed true ex1471_76_p := join _ [] ex1471_76_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_76_p.1 ex1471_76_p.2 ex1471_76_w = true))
  have ex1471_77 : Closed true ex1471_77_p := join _ [⟨_,ex1471_76⟩] ex1471_77_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_76_p] ex1471_77_p.1 ex1471_77_p.2 ex1471_77_w = true))
  have ex1471_78 : Closed true ex1471_78_p := join _ [⟨_,ex1471_77⟩] ex1471_78_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_77_p] ex1471_78_p.1 ex1471_78_p.2 ex1471_78_w = true))
  have ex1471_79 : Closed true ex1471_79_p := join _ [] ex1471_79_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_79_p.1 ex1471_79_p.2 ex1471_79_w = true))
  have ex1471_80 : Closed true ex1471_80_p := join _ [] ex1471_80_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_80_p.1 ex1471_80_p.2 ex1471_80_w = true))
  have ex1471_81 : Closed true ex1471_81_p := join _ [] ex1471_81_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_81_p.1 ex1471_81_p.2 ex1471_81_w = true))
  have ex1471_82 : Closed true ex1471_82_p := join _ [⟨_,ex1471_81⟩] ex1471_82_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_81_p] ex1471_82_p.1 ex1471_82_p.2 ex1471_82_w = true))
  have ex1471_83 : Closed true ex1471_83_p := join _ [] ex1471_83_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_83_p.1 ex1471_83_p.2 ex1471_83_w = true))
  have ex1471_84 : Closed true ex1471_84_p := join _ [⟨_,ex1471_82⟩,⟨_,ex1471_83⟩] ex1471_84_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_82_p,ex1471_83_p] ex1471_84_p.1 ex1471_84_p.2 ex1471_84_w = true))
  have ex1471_85 : Closed true ex1471_85_p := join _ [] ex1471_85_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_85_p.1 ex1471_85_p.2 ex1471_85_w = true))
  have ex1471_86 : Closed true ex1471_86_p := join _ [⟨_,ex1471_85⟩] ex1471_86_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_85_p] ex1471_86_p.1 ex1471_86_p.2 ex1471_86_w = true))
  have ex1471_87 : Closed true ex1471_87_p := join _ [⟨_,ex1471_84⟩,⟨_,ex1471_86⟩] ex1471_87_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_84_p,ex1471_86_p] ex1471_87_p.1 ex1471_87_p.2 ex1471_87_w = true))
  have ex1471_88 : Closed true ex1471_88_p := join _ [⟨_,ex1471_79⟩,⟨_,ex1471_80⟩,⟨_,ex1471_87⟩] ex1471_88_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_79_p,ex1471_80_p,ex1471_87_p] ex1471_88_p.1 ex1471_88_p.2 ex1471_88_w = true))
  have ex1471_89 : Closed true ex1471_89_p := join _ [⟨_,ex1471_88⟩] ex1471_89_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_88_p] ex1471_89_p.1 ex1471_89_p.2 ex1471_89_w = true))
  have ex1471_90 : Closed true ex1471_90_p := join _ [] ex1471_90_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_90_p.1 ex1471_90_p.2 ex1471_90_w = true))
  have ex1471_91 : Closed true ex1471_91_p := join _ [] ex1471_91_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_91_p.1 ex1471_91_p.2 ex1471_91_w = true))
  have ex1471_92 : Closed true ex1471_92_p := join _ [⟨_,ex1471_91⟩] ex1471_92_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_91_p] ex1471_92_p.1 ex1471_92_p.2 ex1471_92_w = true))
  have ex1471_93 : Closed true ex1471_93_p := join _ [] ex1471_93_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_93_p.1 ex1471_93_p.2 ex1471_93_w = true))
  have ex1471_94 : Closed true ex1471_94_p := join _ [⟨_,ex1471_92⟩,⟨_,ex1471_93⟩] ex1471_94_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_92_p,ex1471_93_p] ex1471_94_p.1 ex1471_94_p.2 ex1471_94_w = true))
  have ex1471_110 : Closed true ex1471_110_p := join _ [] ex1471_110_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_110_p.1 ex1471_110_p.2 ex1471_110_w = true))
  have ex1471_111 : Closed true ex1471_111_p := join _ [⟨_,ex1471_110⟩] ex1471_111_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_110_p] ex1471_111_p.1 ex1471_111_p.2 ex1471_111_w = true))
  have ex1471_112 : Closed true ex1471_112_p := join _ [⟨_,ex1471_78⟩,⟨_,ex1471_89⟩,⟨_,ex1471_90⟩,⟨_,ex1471_94⟩,⟨_,ex1471_109⟩,⟨_,ex1471_111⟩] ex1471_112_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_78_p,ex1471_89_p,ex1471_90_p,ex1471_94_p,ex1471_109_p,ex1471_111_p] ex1471_112_p.1 ex1471_112_p.2 ex1471_112_w = true))
  exact ex1471_112

private def ex1471_113_w : Tree := unpack 32 0x8186042c418200004002c218100005042c414300105042821010000100284000000050428200002080040001410808584202140
private def ex1471_113_p : Point := (70,⟨[1471,7933,8191,49141,56821,288767],[],19807086577031349720076314667,95,288768⟩)
private def ex1471_114_w : Tree := unpack 20 0x220184080002030810420214002081000c20630b001080820400800100082100
private def ex1471_114_p : Point := (68,⟨[47,1471,56821,262111,1015423,1572511],[1],1267651039962519785746170086961,101,1572512⟩)
private def ex1471_115_w : Tree := unpack 26 0xcc1010000408280102020060003e1420b084082c20000c006042821410a0850400004102082000c2060
private def ex1471_115_p : Point := (69,⟨[47,1471,49141,56821,262111,1015423],[1],39614120190445844125320932091,96,1015424⟩)
private def ex1471_116_w : Tree := unpack 13 0x18302005042821410b080080821020a007802801c0
private def ex1471_116_p : Point := (69,⟨[47,1471,7933,49141,56821,262111,786431],[],81129694885619794766185674916997,107,786432⟩)
private def ex1471_117_w : Tree := unpack 30 0x880460a000101021400a004002001800210500200100080010828410100005802021400a086842821400208104002040
private def ex1471_117_p : Point := (69,⟨[1471,7933,49141,56821,262111,770047],[1],5070605793167895518418989977761,103,770048⟩)
private def ex1471_118_w : Tree := unpack 11 0x1902c004408005000820a00208400200100
private def ex1471_118_p : Point := (66,⟨[47,1471,7933,56821,262111,16777183,2147483647,25764036607],[1],5846006550291775830169862424397369311125841336147,163,25764036608⟩)
private def ex1471_119_w : Tree := unpack 22 0x8c1810000108200060021810c280062000000000014002080000c41400208400200040
private def ex1471_119_p : Point := (65,⟨[1471,49141,262111,16777183,2147483647,6108790783,29790568447],[1],95780971304803730837232475275167695091679230375428191,177,29790568448⟩)
private def ex1471_120_w : Tree := unpack 32 0x2301280821400a005082000000f001142800420800400200100080040014200002084002001000c0007c2000a10810400280100
private def ex1471_120_p : Point := (66,⟨[1471,49141,56821,262111,16777183,2147483647,6108790783],[1],182687704673803090988812459219009665472205333013,158,6108790784⟩)
private def ex1471_121_w : Tree := unpack 20 0x2580fc1421600a00700340043080000020001f0a001102001000800400000100
private def ex1471_121_p : Point := (67,⟨[47,1471,7933,49141,56821,262111,16777183,2147483647],[1],11150372601544726413700410769537885609558161,144,2147483648⟩)
private def ex1471_122_w : Tree := unpack 38 0x9401f0800188202140000020c08c0000a004002001000800180084000020818408210003081080001a003201080001010a004002000000000400200040
private def ex1471_122_p : Point := (68,⟨[47,1471,7933,49141,56821,262111,16777183],[1],5192296862014114519448264170897263,113,16777184⟩)
private def ex1471_123_w : Tree := unpack 15 0x11803e100022018434010108085800c21400800500080000
private def ex1471_123_p : Point := (69,⟨[47,1471,7933,49141,56821,262111,524287],[1],162259286609366665372725092011407,108,524288⟩)
private def ex1471_124_w : Tree := unpack 47 0x12c08800004182042000430a00500082100000050008007f081850400010108086002c005f01f85082001010a0007c2821410b084042c01010b0010808418108105042801800300500082100
private def ex1471_124_p : Point := (70,⟨[47,1471,7933,49141,56821,262111],[1],309485618772478938773467761,89,262112⟩)
private def ex1471_125_w : Tree := unpack 30 0x2c81400a0858428416200105002800020a106002c01400a087040021010a0058834014208085042021400a085040001c0
private def ex1471_125_p : Point := (70,⟨[47,1471,7933,49141,56821,196583],[],77371306297904611940367011,87,196584⟩)
private def ex1471_126_w : Tree := unpack 45 0x4b0a105042c20000a0850438007f02f80fc03e16002185842021a10a0840c3401410a005842821c0030810c20000203084002000c002104000801600a002041041000800188200100
private def ex1471_126_p : Point := (71,⟨[47,1471,7933,8191,49141,56821],[1],9671462484845637869045841,84,56822⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ex1471_126 : Closed true ex1471_126_p := by
  have ex1471_113 : Closed true ex1471_113_p := join _ [] ex1471_113_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_113_p.1 ex1471_113_p.2 ex1471_113_w = true))
  have ex1471_114 : Closed true ex1471_114_p := join _ [] ex1471_114_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_114_p.1 ex1471_114_p.2 ex1471_114_w = true))
  have ex1471_115 : Closed true ex1471_115_p := join _ [⟨_,ex1471_114⟩] ex1471_115_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_114_p] ex1471_115_p.1 ex1471_115_p.2 ex1471_115_w = true))
  have ex1471_116 : Closed true ex1471_116_p := join _ [] ex1471_116_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_116_p.1 ex1471_116_p.2 ex1471_116_w = true))
  have ex1471_117 : Closed true ex1471_117_p := join _ [] ex1471_117_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_117_p.1 ex1471_117_p.2 ex1471_117_w = true))
  have ex1471_118 : Closed true ex1471_118_p := join _ [] ex1471_118_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_118_p.1 ex1471_118_p.2 ex1471_118_w = true))
  have ex1471_119 : Closed true ex1471_119_p := join _ [] ex1471_119_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_119_p.1 ex1471_119_p.2 ex1471_119_w = true))
  have ex1471_120 : Closed true ex1471_120_p := join _ [⟨_,ex1471_119⟩] ex1471_120_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_119_p] ex1471_120_p.1 ex1471_120_p.2 ex1471_120_w = true))
  have ex1471_121 : Closed true ex1471_121_p := join _ [⟨_,ex1471_118⟩,⟨_,ex1471_120⟩] ex1471_121_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_118_p,ex1471_120_p] ex1471_121_p.1 ex1471_121_p.2 ex1471_121_w = true))
  have ex1471_122 : Closed true ex1471_122_p := join _ [⟨_,ex1471_121⟩] ex1471_122_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_121_p] ex1471_122_p.1 ex1471_122_p.2 ex1471_122_w = true))
  have ex1471_123 : Closed true ex1471_123_p := join _ [⟨_,ex1471_122⟩] ex1471_123_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_122_p] ex1471_123_p.1 ex1471_123_p.2 ex1471_123_w = true))
  have ex1471_124 : Closed true ex1471_124_p := join _ [⟨_,ex1471_115⟩,⟨_,ex1471_116⟩,⟨_,ex1471_117⟩,⟨_,ex1471_123⟩] ex1471_124_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_115_p,ex1471_116_p,ex1471_117_p,ex1471_123_p] ex1471_124_p.1 ex1471_124_p.2 ex1471_124_w = true))
  have ex1471_125 : Closed true ex1471_125_p := join _ [] ex1471_125_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_125_p.1 ex1471_125_p.2 ex1471_125_w = true))
  have ex1471_126 : Closed true ex1471_126_p := join _ [⟨_,ex1471_112⟩,⟨_,ex1471_113⟩,⟨_,ex1471_124⟩,⟨_,ex1471_125⟩] ex1471_126_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_112_p,ex1471_113_p,ex1471_124_p,ex1471_125_p] ex1471_126_p.1 ex1471_126_p.2 ex1471_126_w = true))
  exact ex1471_126

private def ex1471_13_w : Tree := unpack 33 0xc302185082c21810d084082c214208005042821610a005042821420a007002c0062021858020006108001000c20400b001040c2000
private def ex1471_13_p : Point := (73,⟨[47,1471,7103,7933,8191,49141],[1],1208996639092211784090963,81,49142⟩)
private def ex1471_14_w : Tree := unpack 30 0x2c8140081840028214008087802041410b085102800010808600284141080840420216100004003001010b00404282100
private def ex1471_14_p : Point := (69,⟨[47,8191,24571,28411,63463,131071,282427],[],162259705376246263013265035468539,108,282428⟩)
private def ex1471_15_w : Tree := unpack 38 0x2c41a30a20580300100080007c2861430b105002821410d005042821a00c005082821a00c005042c018108105842c41620c005802c21400a08504282100
private def ex1471_15_p : Point := (71,⟨[47,8191,24571,28411,63463,70607],[],309489284234011652831705969,89,70608⟩)
private def ex1471_49_w : Tree := unpack 37 0x850b0840430016108085800c80660a0018c28006102081800820a00a004000c204103001841401000208400200065080018820006008004000c0100
private def ex1471_49_p : Point := (70,⟨[47,1471,7933,28411,49141,131071,262111],[1],20282651719746975128944862419521,105,262112⟩)
private def ex1471_50_w : Tree := unpack 26 0x2c21020a085082841420a105040001800a086002c21410a085042820000a085082021600c08404280180
private def ex1471_50_p : Point := (70,⟨[47,1471,8191,28411,49141,131071,190391],[],5070655642562396115791287597409,103,190392⟩)
private def ex1471_51_w : Tree := unpack 29 0x1420a105082821010b005082841010c080042801410a086802821410d005042021400b085042c21410a08504282140
private def ex1471_51_p : Point := (64,⟨[1471,49141,131071,524287,909151,1015423,1048447,1155061],[],1427249524156821489123628982073180978176198489,151,1155062⟩)
private def ex1471_52_w : Tree := unpack 37 0x1420a105082861a20a084042c21010a0050828016108085842021400a105002821010b005842821810a0850434001f0a087802821410d08504202140
private def ex1471_52_p : Point := (67,⟨[1471,7933,8191,49141,131071,524287,577531,909151],[],43556321004615939358939231914678141134597,136,909152⟩)
private def ex1471_53_w : Tree := unpack 32 0xa106883401420a185042c21010a0058c08014108006842801a0080870028214108086043c21410c1040c2801000800604202140
private def ex1471_53_p : Point := (67,⟨[1471,7933,49141,131071,144383,262111,524287,909151],[],348449841984136436874581927559928748939041,139,909152⟩)
private def ex1471_54_w : Tree := unpack 36 0xb206082821400b105003001a20a1010028400000005082c41800c005843420000a104082801600a085802841020a185002801010a087802801a0
private def ex1471_54_p : Point := (67,⟨[1471,7933,28411,49141,131071,262111,524287,577531],[],43556202738755888136511675625520573864857,136,577532⟩)
private def ex1471_55_w : Tree := unpack 17 0x1430e005080001620b080040001a10a104002c20400a08504382100
private def ex1471_55_p : Point := (66,⟨[1471,28411,49141,131071,144383,524221,524287,1015423],[],2787593739177444766185878205376170448245541,142,1015424⟩)
private def ex1471_56_w : Tree := unpack 28 0xa2050828014208081002841800a085042821c000f860828218108085002841020a0050028218108085002821a0
private def ex1471_56_p : Point := (67,⟨[1471,7933,28411,49141,131071,144383,524221,524287],[],21778097534618252029107644600574499657711,135,524288⟩)
private def ex1471_57_w : Tree := unpack 39 0x50c03e1630a105042801020a006002c4102020050400014208106003001010d000082c210208005002801410b0860428414102080040001620a08400342140
private def ex1471_57_p : Point := (68,⟨[1471,7933,28411,49141,131071,144383,524221],[],41538503786319805810763273933121553,116,524222⟩)
private def ex1471_58_w : Tree := unpack 39 0x50c0be14301f807c2821410a085842021a10a1050420216108105042001400a005083021420d10504002001000050828016100080040001410a084042c0180
private def ex1471_58_p : Point := (69,⟨[1471,7933,28411,49141,131071,144383,262111],[],20769291512427145461293943763955323,115,262112⟩)
private def ex1471_59_w : Tree := unpack 23 0x7082841620c005082820000a084002821000a1050c3401010a005042820000810500202140
private def ex1471_59_p : Point := (68,⟨[47,7933,8191,49141,282427,524287,909151],[],5192310726957813924440440621823083,113,909152⟩)
private def ex1471_60_w : Tree := unpack 43 0x5102861430b085082820000a080002021410e004042c01420a100002821410a080042801410b005842c200000f85042821420a084042c01410b085840001410a08504202100
private def ex1471_60_p : Point := (69,⟨[47,7933,8191,28411,49141,282427,524287],[],162259888691315800573587180244663,108,524288⟩)
private def ex1471_61_w : Tree := unpack 41 0x1430b185802841a0080840028214108085802c414508086040001800c005003001610a085002c41620a105040001400a085042820000a105042021800a08504282140
private def ex1471_61_p : Point := (70,⟨[47,7933,28411,49141,70607,262111],[],2475893457758063084484235589,92,262112⟩)
private def ex1471_62_w : Tree := unpack 40 0x8205142041400a085002c21010a1000428004108005842821810a105000c01420a004042801410a0850428003f0a1007c2c2161080850420214108005042821c0
private def ex1471_62_p : Point := (71,⟨[47,7933,8191,28411,49141,70607],[],77371965741599149692345509,87,70608⟩)
private def ex1471_127_w : Tree := unpack 38 0x920df05f827c08e10303f858430405f0a085042821c10a085082c01010b0050007e14000f850028006308001042001000a086002801000410400200000
private def ex1471_127_p : Point := (72,⟨[47,1471,7933,8191,28411,49141],[1],4835816347071495001803231,83,49142⟩)
private def ex1471_128_w : Tree := unpack 42 0xc806603f817c08c03f02305842841410a085842c21610a006002800640a005002800a00a00400200140000010820010000005042800820a0050000001f0210500140140
private def ex1471_128_p : Point := (74,⟨[47,1471,7103,7933,8191,24571],[1],604510620848878446651453,80,24572⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ex1471_128 : Closed true ex1471_128_p := by
  have ex1471_13 : Closed true ex1471_13_p := join _ [] ex1471_13_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_13_p.1 ex1471_13_p.2 ex1471_13_w = true))
  have ex1471_14 : Closed true ex1471_14_p := join _ [] ex1471_14_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_14_p.1 ex1471_14_p.2 ex1471_14_w = true))
  have ex1471_15 : Closed true ex1471_15_p := join _ [⟨_,ex1471_14⟩] ex1471_15_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_14_p] ex1471_15_p.1 ex1471_15_p.2 ex1471_15_w = true))
  have ex1471_49 : Closed true ex1471_49_p := join _ [] ex1471_49_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_49_p.1 ex1471_49_p.2 ex1471_49_w = true))
  have ex1471_50 : Closed true ex1471_50_p := join _ [] ex1471_50_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_50_p.1 ex1471_50_p.2 ex1471_50_w = true))
  have ex1471_51 : Closed true ex1471_51_p := join _ [] ex1471_51_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_51_p.1 ex1471_51_p.2 ex1471_51_w = true))
  have ex1471_52 : Closed true ex1471_52_p := join _ [⟨_,ex1471_51⟩] ex1471_52_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_51_p] ex1471_52_p.1 ex1471_52_p.2 ex1471_52_w = true))
  have ex1471_53 : Closed true ex1471_53_p := join _ [] ex1471_53_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_53_p.1 ex1471_53_p.2 ex1471_53_w = true))
  have ex1471_54 : Closed true ex1471_54_p := join _ [] ex1471_54_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_54_p.1 ex1471_54_p.2 ex1471_54_w = true))
  have ex1471_55 : Closed true ex1471_55_p := join _ [] ex1471_55_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_55_p.1 ex1471_55_p.2 ex1471_55_w = true))
  have ex1471_56 : Closed true ex1471_56_p := join _ [⟨_,ex1471_55⟩] ex1471_56_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_55_p] ex1471_56_p.1 ex1471_56_p.2 ex1471_56_w = true))
  have ex1471_57 : Closed true ex1471_57_p := join _ [⟨_,ex1471_56⟩] ex1471_57_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_56_p] ex1471_57_p.1 ex1471_57_p.2 ex1471_57_w = true))
  have ex1471_58 : Closed true ex1471_58_p := join _ [⟨_,ex1471_53⟩,⟨_,ex1471_54⟩,⟨_,ex1471_57⟩] ex1471_58_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_53_p,ex1471_54_p,ex1471_57_p] ex1471_58_p.1 ex1471_58_p.2 ex1471_58_w = true))
  have ex1471_59 : Closed true ex1471_59_p := join _ [] ex1471_59_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_59_p.1 ex1471_59_p.2 ex1471_59_w = true))
  have ex1471_60 : Closed true ex1471_60_p := join _ [⟨_,ex1471_59⟩] ex1471_60_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_59_p] ex1471_60_p.1 ex1471_60_p.2 ex1471_60_w = true))
  have ex1471_61 : Closed true ex1471_61_p := join _ [] ex1471_61_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_61_p.1 ex1471_61_p.2 ex1471_61_w = true))
  have ex1471_62 : Closed true ex1471_62_p := join _ [⟨_,ex1471_60⟩,⟨_,ex1471_61⟩] ex1471_62_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_60_p,ex1471_61_p] ex1471_62_p.1 ex1471_62_p.2 ex1471_62_w = true))
  have ex1471_127 : Closed true ex1471_127_p := join _ [⟨_,ex1471_49⟩,⟨_,ex1471_50⟩,⟨_,ex1471_52⟩,⟨_,ex1471_58⟩,⟨_,ex1471_62⟩,⟨_,ex1471_75⟩,⟨_,ex1471_126⟩] ex1471_127_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_49_p,ex1471_50_p,ex1471_52_p,ex1471_58_p,ex1471_62_p,ex1471_75_p,ex1471_126_p] ex1471_127_p.1 ex1471_127_p.2 ex1471_127_w = true))
  have ex1471_128 : Closed true ex1471_128_p := join _ [⟨_,ex1471_13⟩,⟨_,ex1471_15⟩,⟨_,ex1471_48⟩,⟨_,ex1471_127⟩] ex1471_128_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_13_p,ex1471_15_p,ex1471_48_p,ex1471_127_p] ex1471_128_p.1 ex1471_128_p.2 ex1471_128_w = true))
  exact ex1471_128

private def ex1471_153_w : Tree := unpack 19 0x5082c61010a005043021820810500200182080040428016108005042821a0
private def ex1471_153_p : Point := (69,⟨[1471,7103,7933,16381,131071,144383,524287,786271],[],2722259341291134037785734823337391788073,132,786272⟩)
private def ex1471_154_w : Tree := unpack 31 0x58820601f0a105082c41800b086002c41430c005002801810b0858038014108086002c41410b085842c400008084002821a0
private def ex1471_154_p : Point := (71,⟨[1471,7103,7933,16381,24571,131071,144383],[],162259816875805041520871173552979,108,144384⟩)
private def ex1471_155_w : Tree := unpack 26 0x14e01f0a085082c214108085802021410b004042801010b0019028004203085002800e10a00400200060
private def ex1471_155_p : Point := (72,⟨[47,1471,7103,7933,16381,24571,131071],[1],158457949893605970609024853833,98,131072⟩)
private def ex1471_156_w : Tree := unpack 14 0x2021410a085042020020c107040021400a08580002000
private def ex1471_156_p : Point := (71,⟨[47,1471,7933,24571,113647,393143],[],154743517080555580686591527,88,393144⟩)
private def ex1471_157_w : Tree := unpack 10 0xc61410a087001461000800400002060
private def ex1471_157_p : Point := (68,⟨[47,1471,16381,24571,113647,4194271,8123383],[1],83076758776754784698760491879277867,117,8123384⟩)
private def ex1471_158_w : Tree := unpack 20 0x23010c280140020040028001f0a086082821410a084002000420308004080060
private def ex1471_158_p : Point := (69,⟨[47,1471,16381,24571,113647,1015423,4194271],[1],10384596125452742255679619555735827,114,4194272⟩)
private def ex1471_159_w : Tree := unpack 44 0x18190090101080050c2001000a08580084060020860028218002101040800000d002800801000800400280042042029400210002086802821010a006000c00000800000082000
private def ex1471_159_p : Point := (69,⟨[1471,24571,113647,131071,1015423,3079627],[1],1298074403665335156603972903406347,111,3079628⟩)
private def ex1471_160_w : Tree := unpack 21 0x4701f807c0061410200204202180080050420214100005842021c10a00104300140
private def ex1471_160_p : Point := (70,⟨[47,1471,16381,24571,113647,131071,1015423],[1],324518706292277342163675979637427,109,1015424⟩)
private def ex1471_161_w : Tree := unpack 29 0x43022050828000003201183000650a005002001000800000000100000040430006108000000c41400400400200040
private def ex1471_161_p : Point := (70,⟨[47,1471,7933,16381,113647,131071,786271],[1],81129653287675366996582103665317,107,786272⟩)
private def ex1471_162_w : Tree := unpack 35 0x10c2821410b08684282180022019408206002285043021010a004002001000800000000000041821020010008004000000000308000000040
private def ex1471_162_p : Point := (70,⟨[1471,7933,16381,24571,113647,131071,770047],[1],41538381370232638642835443833369417,116,770048⟩)
private def ex1471_163_w : Tree := unpack 14 0x2821430c085842c216208087002001420000504000180
private def ex1471_163_p : Point := (70,⟨[47,1471,16381,24571,113647,131071,761567],[],81129649940596440642492250285361,107,761568⟩)
private def ex1471_164_w : Tree := unpack 25 0x4b03f817c07e1010c0040420001f0a0850428214208000000c40430c005002801000500304080040
private def ex1471_164_p : Point := (71,⟨[47,1471,7933,16381,24571,113647,131071],[1],2535304889702750632381225899417,102,131072⟩)
private def ex1471_165_w : Tree := unpack 30 0x9203f0a1840438014000005042c41000e004042821e000f8210280062021050008014002185002000600800400140060
private def ex1471_165_p : Point := (72,⟨[47,1471,7933,16381,24571,113647],[1],19342988835842792321575527,85,113648⟩)
private def ex1471_166_w : Tree := unpack 14 0x84042051010c2801410d085042000600800104000060
private def ex1471_166_p : Point := (70,⟨[47,7103,16381,24571,63463,524287,12050431],[1],41538380529444137172257102521245771,116,12050432⟩)
private def ex1471_167_w : Tree := unpack 18 0x840440210008000100000011428000000000000000000000104142000
private def ex1471_167_p : Point := (70,⟨[1471,16381,24571,63463,524287,10682911],[1],162259297219483354484831796645381,108,10682912⟩)
private def ex1471_168_w : Tree := unpack 31 0x11810a1e203005840020000b1050400200000085040021000b104002021a10c1040020003f00f81840000610000500200100
private def ex1471_168_p : Point := (72,⟨[47,1471,7103,16381,24571,63463],[1],9671427124370903715409653,84,63464⟩)
private def ex1471_169_w : Tree := unpack 22 0x9005f0a1850428014408004042801400a086002820010a0858007e01f0b00500280100
private def ex1471_169_p : Point := (73,⟨[47,1471,7103,7933,16381,24571],[1],1208947439888350364375223,81,24572⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ex1471_169 : Closed true ex1471_169_p := by
  have ex1471_153 : Closed true ex1471_153_p := join _ [] ex1471_153_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_153_p.1 ex1471_153_p.2 ex1471_153_w = true))
  have ex1471_154 : Closed true ex1471_154_p := join _ [⟨_,ex1471_153⟩] ex1471_154_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_153_p] ex1471_154_p.1 ex1471_154_p.2 ex1471_154_w = true))
  have ex1471_155 : Closed true ex1471_155_p := join _ [⟨_,ex1471_154⟩] ex1471_155_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_154_p] ex1471_155_p.1 ex1471_155_p.2 ex1471_155_w = true))
  have ex1471_156 : Closed true ex1471_156_p := join _ [] ex1471_156_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_156_p.1 ex1471_156_p.2 ex1471_156_w = true))
  have ex1471_157 : Closed true ex1471_157_p := join _ [] ex1471_157_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_157_p.1 ex1471_157_p.2 ex1471_157_w = true))
  have ex1471_158 : Closed true ex1471_158_p := join _ [⟨_,ex1471_157⟩] ex1471_158_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_157_p] ex1471_158_p.1 ex1471_158_p.2 ex1471_158_w = true))
  have ex1471_159 : Closed true ex1471_159_p := join _ [] ex1471_159_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_159_p.1 ex1471_159_p.2 ex1471_159_w = true))
  have ex1471_160 : Closed true ex1471_160_p := join _ [⟨_,ex1471_158⟩,⟨_,ex1471_159⟩] ex1471_160_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_158_p,ex1471_159_p] ex1471_160_p.1 ex1471_160_p.2 ex1471_160_w = true))
  have ex1471_161 : Closed true ex1471_161_p := join _ [] ex1471_161_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_161_p.1 ex1471_161_p.2 ex1471_161_w = true))
  have ex1471_162 : Closed true ex1471_162_p := join _ [] ex1471_162_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_162_p.1 ex1471_162_p.2 ex1471_162_w = true))
  have ex1471_163 : Closed true ex1471_163_p := join _ [] ex1471_163_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_163_p.1 ex1471_163_p.2 ex1471_163_w = true))
  have ex1471_164 : Closed true ex1471_164_p := join _ [⟨_,ex1471_160⟩,⟨_,ex1471_161⟩,⟨_,ex1471_162⟩,⟨_,ex1471_163⟩] ex1471_164_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_160_p,ex1471_161_p,ex1471_162_p,ex1471_163_p] ex1471_164_p.1 ex1471_164_p.2 ex1471_164_w = true))
  have ex1471_165 : Closed true ex1471_165_p := join _ [⟨_,ex1471_156⟩,⟨_,ex1471_164⟩] ex1471_165_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_156_p,ex1471_164_p] ex1471_165_p.1 ex1471_165_p.2 ex1471_165_w = true))
  have ex1471_166 : Closed true ex1471_166_p := join _ [] ex1471_166_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_166_p.1 ex1471_166_p.2 ex1471_166_w = true))
  have ex1471_167 : Closed true ex1471_167_p := join _ [] ex1471_167_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_167_p.1 ex1471_167_p.2 ex1471_167_w = true))
  have ex1471_168 : Closed true ex1471_168_p := join _ [⟨_,ex1471_166⟩,⟨_,ex1471_167⟩] ex1471_168_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_166_p,ex1471_167_p] ex1471_168_p.1 ex1471_168_p.2 ex1471_168_w = true))
  have ex1471_169 : Closed true ex1471_169_p := join _ [⟨_,ex1471_155⟩,⟨_,ex1471_165⟩,⟨_,ex1471_168⟩] ex1471_169_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_155_p,ex1471_165_p,ex1471_168_p] ex1471_169_p.1 ex1471_169_p.2 ex1471_169_w = true))
  exact ex1471_169

private def ex1471_141_w : Tree := unpack 16 0xb105082821410f087040021010d005042021410a08780002140
private def ex1471_141_p : Point := (73,⟨[47,1471,7103,7933,16381,36857],[],604481920312087818699247,80,36858⟩)
private def ex1471_142_w : Tree := unpack 30 0x2c4164080858820014008105003001020b087040001a008085042c20000a085882841420d004002821400e08504302100
private def ex1471_142_p : Point := (72,⟨[47,6143,7933,16381,28411,70607],[],19342991483455245745595437,85,70608⟩)
private def ex1471_143_w : Tree := unpack 22 0x2821620b104082021000a080000041010b085040001010d007842841620b00400282140
private def ex1471_143_p : Point := (71,⟨[47,1471,6143,16381,28411,380777],[],19342909846669090669525609,85,380778⟩)
private def ex1471_144_w : Tree := unpack 35 0x1200021a008085842821010e00404282141080007c2021810e08404282160032818c300041040010420014008001841400410800104200100
private def ex1471_144_p : Point := (72,⟨[47,1471,6143,16381,28411,63463],[1],9671480322596904496543413,84,63464⟩)
private def ex1471_145_w : Tree := unpack 32 0x220118202142081850420410008005040001600a084042c00a40c00204200041080040020010000000002000030800100200100
private def ex1471_145_p : Point := (70,⟨[47,1471,6143,16381,56821,524287,1015423],[1],162259746265244208677573097018861,108,1015424⟩)
private def ex1471_146_w : Tree := unpack 20 0xa105843441010b005082041400a0040430014108086043421010b08408000000
private def ex1471_146_p : Point := (70,⟨[47,1471,6143,7933,16381,56821,524287,786431],[],332307865060001252096156829675773587,119,786432⟩)
private def ex1471_147_w : Tree := unpack 36 0x381802061400b080002c01620a105083000000a105000001410b1058800216000005840001810b0850430210100005042821010b001040c0040
private def ex1471_147_p : Point := (68,⟨[1471,6143,16381,56821,770047,1015423,1048573],[1],5316915390329310966954936239147869719,123,1048574⟩)
private def ex1471_148_w : Tree := unpack 33 0x14208185082840410d000002c41e20b001002820000b086882c61600000500284181030840428010108085842821400b00504202160
private def ex1471_148_p : Point := (69,⟨[1471,6143,7933,16381,56821,524287,770047,786431],[],5444524990762952854742325068539157943587,133,786432⟩)
private def ex1471_149_w : Tree := unpack 23 0x11407e04500f81903001400a0010408010008004000860430a004002001000000184000100
private def ex1471_149_p : Point := (70,⟨[1471,6143,7933,16381,56821,524287,770047],[1],20769241004346037432688913847009431,115,770048⟩)
private def ex1471_150_w : Tree := unpack 33 0x680b085042041410c1040c00014108005800c20010b005000be03f0a0850428218000f811020004200084002000410800400200080
private def ex1471_150_p : Point := (71,⟨[47,1471,6143,7933,16381,56821,524287],[1],1267655516097411923345430799431,101,524288⟩)
private def ex1471_151_w : Tree := unpack 26 0x2c81420a005040001430a1040028014100005042821400a105840021010a005843421020a00400202160
private def ex1471_151_p : Point := (69,⟨[47,1471,6143,56821,393143,524287,1015423],[],1298074668334389514928415442306861,111,1015424⟩)
private def ex1471_152_w : Tree := unpack 42 0x921a108105003401810a084043001420b205042c21010a104002c214001f85882821400b084043001010000404202142040800020214000f84000841400200400200060
private def ex1471_152_p : Point := (72,⟨[47,1471,6143,7933,16381,56821],[1],2417865627218321116765113,82,56822⟩)
private def ex1471_170_w : Tree := unpack 30 0x2821420a105882881420b0050438210200004003001410b007002c21020b086803820400b085843021020200704000180
private def ex1471_170_p : Point := (73,⟨[1471,6143,7103,7933,16381,18047],[],38685748935998892079135753,86,18048⟩)
private def ex1471_171_w : Tree := unpack 38 0xce0bf04f81200fe05f01f81182821010a0850428214108086802801400a005000c21000a0040000010000f810c2c21410b001841021400300500082060
private def ex1471_171_p : Point := (74,⟨[47,1471,6143,7103,7933,16381],[1],302249160523956545861259,79,16382⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ex1471_171 : Closed true ex1471_171_p := by
  have ex1471_141 : Closed true ex1471_141_p := join _ [] ex1471_141_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_141_p.1 ex1471_141_p.2 ex1471_141_w = true))
  have ex1471_142 : Closed true ex1471_142_p := join _ [] ex1471_142_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_142_p.1 ex1471_142_p.2 ex1471_142_w = true))
  have ex1471_143 : Closed true ex1471_143_p := join _ [] ex1471_143_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_143_p.1 ex1471_143_p.2 ex1471_143_w = true))
  have ex1471_144 : Closed true ex1471_144_p := join _ [⟨_,ex1471_143⟩] ex1471_144_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_143_p] ex1471_144_p.1 ex1471_144_p.2 ex1471_144_w = true))
  have ex1471_145 : Closed true ex1471_145_p := join _ [] ex1471_145_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_145_p.1 ex1471_145_p.2 ex1471_145_w = true))
  have ex1471_146 : Closed true ex1471_146_p := join _ [] ex1471_146_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_146_p.1 ex1471_146_p.2 ex1471_146_w = true))
  have ex1471_147 : Closed true ex1471_147_p := join _ [] ex1471_147_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_147_p.1 ex1471_147_p.2 ex1471_147_w = true))
  have ex1471_148 : Closed true ex1471_148_p := join _ [] ex1471_148_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_148_p.1 ex1471_148_p.2 ex1471_148_w = true))
  have ex1471_149 : Closed true ex1471_149_p := join _ [⟨_,ex1471_147⟩,⟨_,ex1471_148⟩] ex1471_149_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_147_p,ex1471_148_p] ex1471_149_p.1 ex1471_149_p.2 ex1471_149_w = true))
  have ex1471_150 : Closed true ex1471_150_p := join _ [⟨_,ex1471_145⟩,⟨_,ex1471_146⟩,⟨_,ex1471_149⟩] ex1471_150_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_145_p,ex1471_146_p,ex1471_149_p] ex1471_150_p.1 ex1471_150_p.2 ex1471_150_w = true))
  have ex1471_151 : Closed true ex1471_151_p := join _ [] ex1471_151_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_151_p.1 ex1471_151_p.2 ex1471_151_w = true))
  have ex1471_152 : Closed true ex1471_152_p := join _ [⟨_,ex1471_150⟩,⟨_,ex1471_151⟩] ex1471_152_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_150_p,ex1471_151_p] ex1471_152_p.1 ex1471_152_p.2 ex1471_152_w = true))
  have ex1471_170 : Closed true ex1471_170_p := join _ [] ex1471_170_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_170_p.1 ex1471_170_p.2 ex1471_170_w = true))
  have ex1471_171 : Closed true ex1471_171_p := join _ [⟨_,ex1471_141⟩,⟨_,ex1471_142⟩,⟨_,ex1471_144⟩,⟨_,ex1471_152⟩,⟨_,ex1471_169⟩,⟨_,ex1471_170⟩] ex1471_171_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_141_p,ex1471_142_p,ex1471_144_p,ex1471_152_p,ex1471_169_p,ex1471_170_p] ex1471_171_p.1 ex1471_171_p.2 ex1471_171_w = true))
  exact ex1471_171

private def ex1471_11_w : Tree := unpack 24 0xf104043441c200004042800030a10508000181080050800018108005042021610a08400280180
private def ex1471_11_p : Point := (63,⟨[1471,16381,56821,288751,1048573,1572511,2031103,4194271],[],1427247773253048175743200665446566412283497683,151,4194272⟩)
private def ex1471_12_w : Tree := unpack 45 0x440b085043021e10a105042021800a084042821420b0840c03e1610d105002c414000005042821410e005042821a00a085042c21610b0840428008102101080821400a00180082100
private def ex1471_12_p : Point := (75,⟨[47,1471,3967,6143,7103,16381],[1],151143630379243113252441,78,16382⟩)
private def ex1471_129_w : Tree := unpack 36 0xa185042821800818508280180081050430014108085002c216108087002841610a105083001420b0860800000108005042821c00a085043c0180
private def ex1471_129_p : Point := (71,⟨[1471,6143,8191,18047,28411,63463,131071],[],81130095408944034712547193414851,107,131072⟩)
private def ex1471_130_w : Tree := unpack 32 0xb185102801410a086042800010b081840020400a085002861420a085842021600a006042c010108085042821010a00604282100
private def ex1471_130_p : Point := (66,⟨[6143,7933,18047,56821,524287,2096893,4194271,12050431],[],713623940228874596593542098178082322161567811,150,12050432⟩)
private def ex1471_131_w : Tree := unpack 30 0x2841430b105802801a10c104000021400a085042821410e005082861430a08400380141080007c2821610b08500282180
private def ex1471_131_p : Point := (69,⟨[1471,6143,7933,18047,56821,131071,524287,1048447],[],1361130733329334688180730657601064146529,131,1048448⟩)
private def ex1471_132_w : Tree := unpack 18 0x34618208105002821000b104042001c00a0840c2c01010a00400382100
private def ex1471_132_p : Point := (67,⟨[1471,8191,18047,131071,524287,1015423,1572607,7273087],[],44601495992307404876581367970238028892699841,146,7273088⟩)
private def ex1471_133_w : Tree := unpack 22 0x3c2144080007c2861430b004042c01010b005082c01410b005042821000b085842c2160
private def ex1471_133_p : Point := (69,⟨[1471,6143,8191,18047,56821,131071,524287,1015423],[],1361130691107644909650580856452033171147,131,1015424⟩)
private def ex1471_134_w : Tree := unpack 18 0x28603f00f85043041630b1040820010008085002001400b08604002160
private def ex1471_134_p : Point := (70,⟨[1471,6143,7933,8191,18047,56821,131071,524287],[],10633843996597424982749118282955949537,124,524288⟩)
private def ex1471_135_w : Tree := unpack 22 0x2861420a204003040000c006043001010e0050434001f08084042021410a08504202160
private def ex1471_135_p : Point := (71,⟨[1471,6143,7933,8191,18047,56821,131071],[],20282486494224394239699092830751,105,131072⟩)
private def ex1471_136_w : Tree := unpack 36 0xa1850c07e16208107043021410b086040001610b085882041000a0840028218108100003001010a0078028401f0a086842021610b08504280140
private def ex1471_136_p : Point := (73,⟨[1471,6143,7933,8191,18047,28411],[],77373497754201048832821071,87,28412⟩)
private def ex1471_137_w : Tree := unpack 36 0xc104083021000d0850820014200000002061820800580284143080050c340000000050420214308000002801410a085042821800a085042c2180
private def ex1471_137_p : Point := (70,⟨[1471,7933,18047,24571,113647,131071,262111],[],5192313863927810903832346235575009,113,262112⟩)
private def ex1471_138_w : Tree := unpack 41 0x1420a1807c3c41630a0850428214100005802821610c0040820214108105002c01400b085842821410a085042c21410b085842c206100080002821610808504282180
private def ex1471_138_p : Point := (72,⟨[1471,7933,8191,18047,24571,113647],[],1237958261535504013241441599,91,113648⟩)
private def ex1471_139_w : Tree := unpack 33 0x1620a1850c2c600000005842801420a1040000014102005803021620b104000001c1080058428414100005042c01010b08404282140
private def ex1471_139_p : Point := (72,⟨[1471,7103,7933,8191,18047,49141],[],154742995359554227429004321,88,49142⟩)
private def ex1471_140_w : Tree := unpack 32 0xb105100be1830c0850428010300005043021c00a084002c2142001050428200008085002820410b000fc2821410b084042c001f
private def ex1471_140_p : Point := (74,⟨[1471,6143,7103,7933,8191,18047],[],19344055279577982114657283,85,18048⟩)
private def ex1471_172_w : Tree := unpack 33 0x4302181180fe05f01f81102c21610a085042c006202105800c0140020850028014003005042c0001020818010601f0a08500300000
private def ex1471_172_p : Point := (77,⟨[47,1471,3967,6143,7103],[1],9226764567440517261,64,7104⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ex1471_172 : Closed true ex1471_172_p := by
  have ex1471_11 : Closed true ex1471_11_p := join _ [] ex1471_11_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_11_p.1 ex1471_11_p.2 ex1471_11_w = true))
  have ex1471_12 : Closed true ex1471_12_p := join _ [⟨_,ex1471_11⟩] ex1471_12_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_11_p] ex1471_12_p.1 ex1471_12_p.2 ex1471_12_w = true))
  have ex1471_129 : Closed true ex1471_129_p := join _ [] ex1471_129_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_129_p.1 ex1471_129_p.2 ex1471_129_w = true))
  have ex1471_130 : Closed true ex1471_130_p := join _ [] ex1471_130_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_130_p.1 ex1471_130_p.2 ex1471_130_w = true))
  have ex1471_131 : Closed true ex1471_131_p := join _ [⟨_,ex1471_130⟩] ex1471_131_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_130_p] ex1471_131_p.1 ex1471_131_p.2 ex1471_131_w = true))
  have ex1471_132 : Closed true ex1471_132_p := join _ [] ex1471_132_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_132_p.1 ex1471_132_p.2 ex1471_132_w = true))
  have ex1471_133 : Closed true ex1471_133_p := join _ [⟨_,ex1471_132⟩] ex1471_133_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_132_p] ex1471_133_p.1 ex1471_133_p.2 ex1471_133_w = true))
  have ex1471_134 : Closed true ex1471_134_p := join _ [⟨_,ex1471_131⟩,⟨_,ex1471_133⟩] ex1471_134_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_131_p,ex1471_133_p] ex1471_134_p.1 ex1471_134_p.2 ex1471_134_w = true))
  have ex1471_135 : Closed true ex1471_135_p := join _ [⟨_,ex1471_134⟩] ex1471_135_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_134_p] ex1471_135_p.1 ex1471_135_p.2 ex1471_135_w = true))
  have ex1471_136 : Closed true ex1471_136_p := join _ [⟨_,ex1471_129⟩,⟨_,ex1471_135⟩] ex1471_136_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_129_p,ex1471_135_p] ex1471_136_p.1 ex1471_136_p.2 ex1471_136_w = true))
  have ex1471_137 : Closed true ex1471_137_p := join _ [] ex1471_137_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_137_p.1 ex1471_137_p.2 ex1471_137_w = true))
  have ex1471_138 : Closed true ex1471_138_p := join _ [⟨_,ex1471_137⟩] ex1471_138_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_137_p] ex1471_138_p.1 ex1471_138_p.2 ex1471_138_w = true))
  have ex1471_139 : Closed true ex1471_139_p := join _ [] ex1471_139_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_139_p.1 ex1471_139_p.2 ex1471_139_w = true))
  have ex1471_140 : Closed true ex1471_140_p := join _ [⟨_,ex1471_136⟩,⟨_,ex1471_138⟩,⟨_,ex1471_139⟩] ex1471_140_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_136_p,ex1471_138_p,ex1471_139_p] ex1471_140_p.1 ex1471_140_p.2 ex1471_140_w = true))
  have ex1471_172 : Closed true ex1471_172_p := join _ [⟨_,ex1471_12⟩,⟨_,ex1471_128⟩,⟨_,ex1471_140⟩,⟨_,ex1471_171⟩] ex1471_172_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_12_p,ex1471_128_p,ex1471_140_p,ex1471_171_p] ex1471_172_p.1 ex1471_172_p.2 ex1471_172_w = true))
  exact ex1471_172

private def ex1471_1_w : Tree := unpack 20 0xa18504288162080040030018208005003021400c105002821e100100000001a0
private def ex1471_1_p : Point := (65,⟨[1471,16381,18047,131071,1015423,1048573,1572511,3636991],[],89202992314743884934002506331637070271477161,147,3636992⟩)
private def ex1471_2_w : Tree := unpack 37 0x1410c1050c03e1620a105002801430b005082801400a084043021a10b1040820010008084002021600b085042041610a105880001610800504380160
private def ex1471_2_p : Point := (68,⟨[1471,14207,16381,18047,49141,131071,524287,1015423],[],5444528725509085504061492454632495134433,133,1015424⟩)
private def ex1471_3_w : Tree := unpack 30 0x2041420a10010200100080850428210008006802841060a084002c01000a005042c014008085042c21610c08404280140
private def ex1471_3_p : Point := (66,⟨[1471,7933,16381,18047,131071,909247,1048573,1572511],[],174224622232437527287394365010943189824827,138,1572512⟩)
private def ex1471_4_w : Tree := unpack 28 0xd105883001020b105043421600b080042001610c104002801e1081070820410008005042021010a087002c2180
private def ex1471_4_p : Point := (65,⟨[1471,16381,18047,131071,524287,909247,1572511,8123383],[],89202992824730234190131951552688504635592763,147,8123384⟩)
private def ex1471_5_w : Tree := unpack 37 0x1430a106040c20010800584284181000050420014308185002c21010200504282000081858420014100086803001020b085042821600b00504202180
private def ex1471_5_p : Point := (69,⟨[1471,7933,14207,16381,49141,131071,288751],[],1298076061380396458672536526248237,111,288752⟩)
private def ex1471_6_w : Tree := unpack 33 0x1410a101fc2841420a1050c28005f0e085082841410a081040020000b084002821e00a085042821410a08504282141080060407e01f
private def ex1471_6_p : Point := (71,⟨[1471,7933,14207,16381,18047,49141],[],618977766280460089516372259,90,49142⟩)
private def ex1471_7_w : Tree := unpack 26 0x28216300f85042c21410a1050820016108087842041010a004002021420b084002021600a08504202180
private def ex1471_7_p : Point := (73,⟨[1471,6143,7933,14207,16381,18047],[],77376944267737049101546057,87,18048⟩)
private def ex1471_8_w : Tree := unpack 34 0x8804400f81100c604304104042800420a0000028006002105000820000a001080c21400a001042801400a001802021600308184100100
private def ex1471_8_p : Point := (75,⟨[47,1471,6143,7933,8191,14207],[1],302288889188265361753881,79,14208⟩)
private def ex1471_9_w : Tree := unpack 43 0x18c2c21410a0850c284141080058430200008185041020010a0050c3021400b084082821000a006802821a008084042821410a0850428214002105042041600a00104000160
private def ex1471_9_p : Point := (72,⟨[1471,7933,10433,16381,49141],[1],75561072349051564914729,77,49142⟩)
private def ex1471_10_w : Tree := unpack 32 0x21821008606302200fc2c00410a005002801000210184200100080007c086042030818408214008002040820600300180000080
private def ex1471_10_p : Point := (77,⟨[37,47,1471,6143,7933],[1,1],288340639353901143,59,7934⟩)
private def ex1471_173_w : Tree := unpack 15 0x19007e01f031810408214002101082801400a001840c0000
private def ex1471_173_p : Point := (78,⟨[37,47,1471,3967,6143],[1,1],144188493169913757,58,6144⟩)
private def ex1471_174_w : Tree := unpack 15 0x11003e0020008204082080020818008204202002800c2000
private def ex1471_174_p : Point := (79,⟨[37,47,1471,3967],[1,1,1],70415998617897,47,3968⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ex1471_174 : Closed true ex1471_174_p := by
  have ex1471_1 : Closed true ex1471_1_p := join _ [] ex1471_1_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_1_p.1 ex1471_1_p.2 ex1471_1_w = true))
  have ex1471_2 : Closed true ex1471_2_p := join _ [⟨_,ex1471_1⟩] ex1471_2_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_1_p] ex1471_2_p.1 ex1471_2_p.2 ex1471_2_w = true))
  have ex1471_3 : Closed true ex1471_3_p := join _ [] ex1471_3_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_3_p.1 ex1471_3_p.2 ex1471_3_w = true))
  have ex1471_4 : Closed true ex1471_4_p := join _ [] ex1471_4_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_4_p.1 ex1471_4_p.2 ex1471_4_w = true))
  have ex1471_5 : Closed true ex1471_5_p := join _ [] ex1471_5_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_5_p.1 ex1471_5_p.2 ex1471_5_w = true))
  have ex1471_6 : Closed true ex1471_6_p := join _ [⟨_,ex1471_2⟩,⟨_,ex1471_3⟩,⟨_,ex1471_4⟩,⟨_,ex1471_5⟩] ex1471_6_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_2_p,ex1471_3_p,ex1471_4_p,ex1471_5_p] ex1471_6_p.1 ex1471_6_p.2 ex1471_6_w = true))
  have ex1471_7 : Closed true ex1471_7_p := join _ [⟨_,ex1471_6⟩] ex1471_7_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_6_p] ex1471_7_p.1 ex1471_7_p.2 ex1471_7_w = true))
  have ex1471_8 : Closed true ex1471_8_p := join _ [⟨_,ex1471_7⟩] ex1471_8_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_7_p] ex1471_8_p.1 ex1471_8_p.2 ex1471_8_w = true))
  have ex1471_9 : Closed true ex1471_9_p := join _ [] ex1471_9_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_9_p.1 ex1471_9_p.2 ex1471_9_w = true))
  have ex1471_10 : Closed true ex1471_10_p := join _ [⟨_,ex1471_8⟩,⟨_,ex1471_9⟩] ex1471_10_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_8_p,ex1471_9_p] ex1471_10_p.1 ex1471_10_p.2 ex1471_10_w = true))
  have ex1471_173 : Closed true ex1471_173_p := join _ [⟨_,ex1471_10⟩,⟨_,ex1471_172⟩] ex1471_173_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_10_p,ex1471_172_p] ex1471_173_p.1 ex1471_173_p.2 ex1471_173_w = true))
  have ex1471_174 : Closed true ex1471_174_p := join _ [⟨_,ex1471_173⟩] ex1471_174_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_173_p] ex1471_174_p.1 ex1471_174_p.2 ex1471_174_w = true))
  exact ex1471_174

private def ex1471_175_w : Tree := unpack 37 0x43031010c08614208085842041420e085003421400d085082821400a085002821010c005042821010a001040821400b005002800610208104280040
private def ex1471_175_p : Point := (76,⟨[47,1471,2293,6143,16381],[1,1],36898706649257095239,66,16382⟩)
private def ex1471_176_w : Tree := unpack 42 0x21810a1040c2801020c1058c00004002084042820000a1850c00216100005802801420b0050028214100004082c21410b0878420014108085002021600a08584202160
private def ex1471_176_p : Point := (75,⟨[1471,6143,8191,13757,18047],[],4722717770499308236669,73,18048⟩)
private def ex1471_177_w : Tree := unpack 33 0xa40a0850400214002202040040410000000086042021810c1400400200000000040021010408004002000040800400008100002040
private def ex1471_177_p : Point := (71,⟨[47,1471,16381,49141,131071,14087167],[1],79228162734713614317034006419,97,14087168⟩)
private def ex1471_178_w : Tree := unpack 14 0xca161060007c2c200100081800c40810808680280060
private def ex1471_178_p : Point := (72,⟨[47,1471,13757,16381,49141,131071],[1],77371258162940440200605049,87,131072⟩)
private def ex1471_179_w : Tree := unpack 51 0x19c03e14108105882c010203004043001410a085002821410a085040001010a0040428416200106042841400c084002801410a105002821010b0050428214108085002021420d004042c00a30408500280100
private def ex1471_179_p : Point := (73,⟨[47,1471,13757,16381,49141],[1],590300357538589315719,70,49142⟩)
private def ex1471_180_w : Tree := unpack 33 0x1410b084042041440a005082821000a1040020214008185803401410a085042021000a0800428204106005042821410a08504002160
private def ex1471_180_p : Point := (74,⟨[1471,6143,13757,16381,18047],[],9444858966981951925879,74,18048⟩)
private def ex1471_181_w : Tree := unpack 57 0x42021010c00804403f81940be141081050c28414100004042821410a080002021610a084002021410a085082041610a005000001a0022050028010008000000000400a000fc1020410a0000003e06102081040000010200104082040
private def ex1471_181_p : Point := (79,⟨[47,1471,2293],[1,1,1],1100047587399,41,2294⟩)
private def ex1471_182_w : Tree := unpack 36 0x2204042041410a105802821000c007042821810b085882861600a104002001410008600342142000040008406306184002801400800400200060
private def ex1471_182_p : Point := (74,⟨[37,1471,1487,16381,18047,131071,524287],[1],1267654417414507638997727347581,101,524288⟩)
private def ex1471_183_w : Tree := unpack 42 0xca04300000080c0000000800020210200000040820410000408284140000840420010108086800840630c080000840020210500280060000810008200102004000c2100
private def ex1471_183_p : Point := (73,⟨[1471,16381,131071,288751,880303],[1],618970217352647978339041623,90,880304⟩)
private def ex1471_184_w : Tree := unpack 32 0x23010c2041010f081040020000a085042821a001f82002801410a1050828416008006842841410b005043001010a0007c200140
private def ex1471_184_p : Point := (75,⟨[37,1471,1487,16381,18047,131071],[1],2417863531642988742802563,82,131072⟩)
private def ex1471_185_w : Tree := unpack 35 0x28c2841030b100003421020b086003801620a104043021400b0050428400000085002841810a005042820010a004042800420808580100140
private def ex1471_185_p : Point := (77,⟨[47,1471,1487,8191,14207],[1],9223912693990228413,64,14208⟩)
private def ex1471_186_w : Tree := unpack 50 0x8a0a20a085043021010a085002821610b080082021030a0040428210008085042821010c0050007e063022007c0861600b001082001000a005000c20420310108002140020840008006003085000c0040
private def ex1471_186_p : Point := (78,⟨[37,47,1471,1487,8191],[1,1],72066890197291149,57,8192⟩)
private def ex1471_187_w : Tree := unpack 34 0x2861420b185040001010a005042801600a1040828216100006042021610a004042801420810500282101080850400410008004042021e0
private def ex1471_187_p : Point := (73,⟨[37,47,1487,49141,131071,282427],[],1208928148000811658453197,81,282428⟩)
private def ex1471_188_w : Tree := unpack 39 0x1102c214300f84042c21030b004042801400c08684284102000050400010108085082c210108105042001400b084082801010a084000021400310500200000
private def ex1471_188_p : Point := (76,⟨[37,47,1471,1487,49141],[1],144119116558217733,58,49142⟩)
private def ex1471_189_w : Tree := unpack 44 0x3284082c410008100002821000a005000c804100181100061410a084042821400210184280100020050008604308001040000000800180200001080040003e1400200284100140
private def ex1471_189_p : Point := (78,⟨[37,47,1471,1487,6143],[1],18015989357504559,55,6144⟩)
private def ex1471_190_w : Tree := unpack 23 0x11407e0420a0840800218300005002c410208006802c21800a0018408214000f8000002100
private def ex1471_190_p : Point := (79,⟨[37,47,1471,1487],[1,1],8798301818739,44,1488⟩)
private def ex1471_191_w : Tree := unpack 18 0x18a05f01f807c0c20a1000810414004202081082001000218100080060
private def ex1471_191_p : Point := (80,⟨[31,37,47,1471],[1,1,1],550263664521,40,1472⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ex1471_191 : Closed true ex1471_191_p := by
  have ex1471_175 : Closed true ex1471_175_p := join _ [] ex1471_175_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_175_p.1 ex1471_175_p.2 ex1471_175_w = true))
  have ex1471_176 : Closed true ex1471_176_p := join _ [] ex1471_176_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_176_p.1 ex1471_176_p.2 ex1471_176_w = true))
  have ex1471_177 : Closed true ex1471_177_p := join _ [] ex1471_177_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_177_p.1 ex1471_177_p.2 ex1471_177_w = true))
  have ex1471_178 : Closed true ex1471_178_p := join _ [⟨_,ex1471_177⟩] ex1471_178_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_177_p] ex1471_178_p.1 ex1471_178_p.2 ex1471_178_w = true))
  have ex1471_179 : Closed true ex1471_179_p := join _ [⟨_,ex1471_178⟩] ex1471_179_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_178_p] ex1471_179_p.1 ex1471_179_p.2 ex1471_179_w = true))
  have ex1471_180 : Closed true ex1471_180_p := join _ [] ex1471_180_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_180_p.1 ex1471_180_p.2 ex1471_180_w = true))
  have ex1471_181 : Closed true ex1471_181_p := join _ [⟨_,ex1471_175⟩,⟨_,ex1471_176⟩,⟨_,ex1471_179⟩,⟨_,ex1471_180⟩] ex1471_181_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_175_p,ex1471_176_p,ex1471_179_p,ex1471_180_p] ex1471_181_p.1 ex1471_181_p.2 ex1471_181_w = true))
  have ex1471_182 : Closed true ex1471_182_p := join _ [] ex1471_182_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_182_p.1 ex1471_182_p.2 ex1471_182_w = true))
  have ex1471_183 : Closed true ex1471_183_p := join _ [] ex1471_183_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_183_p.1 ex1471_183_p.2 ex1471_183_w = true))
  have ex1471_184 : Closed true ex1471_184_p := join _ [⟨_,ex1471_182⟩,⟨_,ex1471_183⟩] ex1471_184_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_182_p,ex1471_183_p] ex1471_184_p.1 ex1471_184_p.2 ex1471_184_w = true))
  have ex1471_185 : Closed true ex1471_185_p := join _ [] ex1471_185_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_185_p.1 ex1471_185_p.2 ex1471_185_w = true))
  have ex1471_186 : Closed true ex1471_186_p := join _ [⟨_,ex1471_184⟩,⟨_,ex1471_185⟩] ex1471_186_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_184_p,ex1471_185_p] ex1471_186_p.1 ex1471_186_p.2 ex1471_186_w = true))
  have ex1471_187 : Closed true ex1471_187_p := join _ [] ex1471_187_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1471_187_p.1 ex1471_187_p.2 ex1471_187_w = true))
  have ex1471_188 : Closed true ex1471_188_p := join _ [⟨_,ex1471_187⟩] ex1471_188_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_187_p] ex1471_188_p.1 ex1471_188_p.2 ex1471_188_w = true))
  have ex1471_189 : Closed true ex1471_189_p := join _ [⟨_,ex1471_188⟩] ex1471_189_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_188_p] ex1471_189_p.1 ex1471_189_p.2 ex1471_189_w = true))
  have ex1471_190 : Closed true ex1471_190_p := join _ [⟨_,ex1471_186⟩,⟨_,ex1471_189⟩] ex1471_190_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_186_p,ex1471_189_p] ex1471_190_p.1 ex1471_190_p.2 ex1471_190_w = true))
  have ex1471_191 : Closed true ex1471_191_p := join _ [⟨_,ex1471_174⟩,⟨_,ex1471_181⟩,⟨_,ex1471_190⟩] ex1471_191_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1471_174_p,ex1471_181_p,ex1471_190_p] ex1471_191_p.1 ex1471_191_p.2 ex1471_191_w = true))
  exact ex1471_191

private def ex1487_1_w : Tree := unpack 36 0x6184042841610a105840061610b085842c014208085042021410a084043021000d086842c01400b085042821010c005800021a00318400200100
private def ex1487_1_p : Point := (79,⟨[37,47,1487,2207],[1],4400147771121,43,2208⟩)
private def ex1487_2_w : Tree := unpack 43 0x18c2041620a085842061010c084043001410b006042c21420a005042041400a001042021400b085842c21410a0858420216003101082821810a084042821a00500400082100
private def ex1487_2_p : Point := (77,⟨[37,1487,2161,6143,8191],[1],4612530795895659057,63,8192⟩)
private def ex1487_3_w : Tree := unpack 44 0x41800c0861420b1840820018008104082821400a10500200160001050428216108084042821010a086002801010a000fc0000010308184300041030007c0840010b001880c0100
private def ex1487_3_p : Point := (80,⟨[23,37,47,1487],[1,1],137566921707,38,1488⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ex1487_3 : Closed true ex1487_3_p := by
  have ex1487_1 : Closed true ex1487_1_p := join _ [] ex1487_1_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1487_1_p.1 ex1487_1_p.2 ex1487_1_w = true))
  have ex1487_2 : Closed true ex1487_2_p := join _ [] ex1487_2_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex1487_2_p.1 ex1487_2_p.2 ex1487_2_w = true))
  have ex1487_3 : Closed true ex1487_3_p := join _ [⟨_,ex1487_1⟩,⟨_,ex1487_2⟩] ex1487_3_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [ex1487_1_p,ex1487_2_p] ex1487_3_p.1 ex1487_3_p.2 ex1487_3_w = true))
  exact ex1487_3

private def ex2161_1_w : Tree := unpack 14 0x14404100081040c00c1031028400204103081042800c0
private def ex2161_1_p : Point := (80,⟨[31,37,2161],[1,1,1],17199470313,35,2162⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ex2161_1 : Closed true ex2161_1_p := by
  have ex2161_1 : Closed true ex2161_1_p := join _ [] ex2161_1_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex2161_1_p.1 ex2161_1_p.2 ex2161_1_w = true))
  exact ex2161_1

private def ex2207_1_w : Tree := unpack 30 0xc80810208188200100031810c0820010a00184086100080040008610008004000820c005001040820400010500102100
private def ex2207_1_p : Point := (80,⟨[31,37,47,2207],[1,1],275194178019,39,2208⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ex2207_1 : Closed true ex2207_1_p := by
  have ex2207_1 : Closed true ex2207_1_p := join _ [] ex2207_1_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex2207_1_p.1 ex2207_1_p.2 ex2207_1_w = true))
  exact ex2207_1

private def ex2293_1_w : Tree := unpack 1 0x60
private def ex2293_1_p : Point := (80,⟨[23,47,2293],[1,1,1],17199928287,35,2294⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ex2293_1 : Closed true ex2293_1_p := by
  have ex2293_1 : Closed true ex2293_1_p := join _ [] ex2293_1_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex2293_1_p.1 ex2293_1_p.2 ex2293_1_w = true))
  exact ex2293_1

private def ex2851_1_w : Tree := unpack 2 0x82080
private def ex2851_1_p : Point := (80,⟨[37,47,2851],[1,1,1],34402791771,36,2852⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ex2851_1 : Closed true ex2851_1_p := by
  have ex2851_1 : Closed true ex2851_1_p := join _ [] ex2851_1_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex2851_1_p.1 ex2851_1_p.2 ex2851_1_w = true))
  exact ex2851_1

private def ex3967_1_w : Tree := unpack 3 0x184102060
private def ex3967_1_p : Point := (80,⟨[23,37,47,3967],[1,1,1],1100997938961,41,3968⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ex3967_1 : Closed true ex3967_1_p := by
  have ex3967_1 : Closed true ex3967_1_p := join _ [] ex3967_1_w (useExact OMA.FastPool.pool_eq (by decide +kernel : checkWith OMA.FastPool.poolF true [] ex3967_1_p.1 ex3967_1_p.2 ex3967_1_w = true))
  exact ex3967_1


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem candidates {a : ℕ} {S : Finset ℕ} (real : Realizes true a origin S) (ha : 262≤a) :
    ∃q∈({751,887,991}:Finset ℕ), q∈S ∧ ∀r∈S,q ≤ r := by
  obtain ⟨p,mem,hit,least,short⟩ := Eleven283Prefix.next_in_prefix (C:=89920) (n:=12)
    (rich:=false) (codes:=[]) real ha
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
  have listed : (choices true origin (floor origin) 89920).take 12
      =[743,751,887,991,1103,1471,1487,2161,2207,2293,2851,3967] := by decide +kernel
  rw [listed] at mem
  have next := after_realizes real hit least short
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (close ex743_298 a _ ha next).elim
  · exact ⟨_,by decide,hit,least⟩
  · exact ⟨_,by decide,hit,least⟩
  · exact ⟨_,by decide,hit,least⟩
  · exact (close ex1103_87 a _ ha next).elim
  · exact (close ex1471_191 a _ ha next).elim
  · exact (close ex1487_3 a _ ha next).elim
  · exact (close ex2161_1 a _ ha next).elim
  · exact (close ex2207_1 a _ ha next).elim
  · exact (close ex2293_1 a _ ha next).elim
  · exact (close ex2851_1 a _ ha next).elim
  · exact (close ex3967_1 a _ ha next).elim

end OMA.ElevenAfter47

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro a S ha pr bal no sum small
  exact OMA.ElevenAfter47.candidates (OMA.ElevenAfter47.realize pr bal no sum small) ha
