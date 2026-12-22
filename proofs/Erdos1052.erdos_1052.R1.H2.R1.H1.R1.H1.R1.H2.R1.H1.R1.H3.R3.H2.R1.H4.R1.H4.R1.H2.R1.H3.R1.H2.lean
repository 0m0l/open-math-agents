import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1

/-! The general forest enumeration and soundness argument are from the merged four-unit least-prime proof, with its original credits below. The residual state after cancelling the prefix through 283 and both ternary partitions are derived separately. -/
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

namespace PP77Admissibility
private def w0x12 (i : Nat) : Nat := if i<6 then if i<3 then if i<1 then 0xe83e0069dcb00000629a8001303cce720000736000000dd0d346fbc480188da200614001beca818db740a8899d014c900008000005f9ed05000903d504022c2cf37e40049000c80172224c0640037aa0 else if i<2 then 0x782000018e7700a32c0d382006007c0040029ec0d82c001c2602814b80e0036fad822053560000a0632a0e0000100b53cf8095c00c5b36ed480000111801f0766002c02d2602045d3c8157580006de8b else 0xc19ac851673e000b1c10064000380fd884d04f148173bcd800353c30c22d03c0f5dc005812a04000079f707000a9e13680d500c03a0240a09eb06c1b031bc000083d400995009a800b03bc4824d1e16c else if i<4 then 0x5a0d05feaf00000000688000590125800e0000006b000034e900000038dfdf0001b7cf826c00000900c002cd7081a003be0a88000532dd8258c83a003c160000000ea0601269ede405c00001aa2165d else if i<5 then 0xa00009a40188000301494b80604000fa1e003c005640003c1405c000001e0440000407a00004800501cc64c35e0703f270c0000a099d4905fea01803064009001c0700003080069c3ea83d000000021b else 0x9000c63b60ab110061a203b4033ac0d0022f231b6c7c000011301a016c0007805de7a0f900003e1a2800e400c0c2b82072fb05016b9800a3800a4dd507467068050022006ba0048b8ba8d6c678268001 else if i<9 then if i<7 then 0xb93ce0327444ff70018fb92cf5580abbe2d000083a800e2000d83005801878008582fe070a83e0a0dbd600607f24bab28006e01a004ee402ee75000003000300e3000059801d2e40db82600741f1561a else if i<8 then 0x32e383600800088800000e0f000c4010004493ed98034c18d706001f1ed781b000c405000ea00200008cac000140d04c008d813003029c65c3b41cffb97e400e8f26306632680d6c02c046f60e8135 else 0x5831e0636f3801903d34061df000004826061c0e032fe05efa003ae38159f02803cbf98800c67800001a0024552a41eac81305400de2c7bca78003be03a6000c00e640161e0d000d800140bc2407680e else if i<10 then 0x2000034022c0d8d813a52207bd600000090000900173a17537580173f51101303c00469c600320930014c4005232002d2044c605821af81e0be01b6800c5a41d1c41e70338010129a3c0d1c00a8000 else if i<11 then 0x979a028f9a00000f9fe000ae03301903bf034c0d3b7350281cb0000003850100b60264fafe948018001bed03e8bdc0002411e801a0001100010d22406801701a2e382233e722803160537900860001c0 else 0xac0003828c01d437cc4ff7c13001c00246041800fa9fef0141a000e5d5e0a800bc97baf9e8d0566600120002a0033cf919c3dfc09e4800351d307400b219ae663ff2400000c399c5d044db281c0002c4
private def w12x25 (i : Nat) : Nat := if i<18 then if i<15 then if i<13 then 0xa15214c0b00000c0dcc9aac0abe2d0c81558134ce403daa8b64dd0a9f1601a60276201450002c00001a4000e22f91cd647230c000333d285720005ecc8e00832a40000709809f0000538003417903c0 else if i<14 then 0x2680801d0003769035c8081e00000806800101203cc030018b045a0e5cec40404079f00001800d91701a17837c0340004b82001a0f1ba80200d00014000005000fac18049e178881943c19078bd15ae0 else 0xac4fe0025f04c00003800359718000223ad94c000600333400c15403271dc3b7ee002701c1e06a84d8c00a2ac0003a2c02ebe0375b00000000000160001a000366074800011c01a55880bd79753b40e0 else if i<16 then 0xd00004919b5801e003e0eb8a806c0000c1a020e0982c02ea4c19d41da80000018be40b057801940d502406000af01599000cf0100070c1fd08c0214a89eeb114004017a002a028c19703d8a1d77a9b6d else if i<17 then 0x3203e755283710114000391eb16091049ce40029bf66dcc08e923042e5a5c00580050840f0000be6f1a9a416000f7483e00001704803d581bcfc00520008809929ea00000b9f98a671921c70b37419 else 0xdb200a1c1320006680090419904280f801562408008e69f40001cc007417a24151246000004053ef7000698c1f902b107781038040020002b400580002d3402d20abc0b077d196c0100006f8355071e4 else if i<21 then if i<19 then 0x10e600220dd0009801468361008196207d00030df406003c002c00f2b28000e00000206d00225806140b9b5a0b828f70100e0163e8025680000000004e6403c00584da7ca585ac0001c00670c798013 else if i<20 then 0x3c60b3400001aafc4000023e485ef102800000098000000e6003c0f468fb80003a240064000537c002d7b800e00e898e12704e20f1121078c00001fdf3a03940c054000000bf82256000080018 else 0x1a0c8a408001104bf105860981c0000ac51fd1083a003320000020b30d2ccd3cb000b01a005e0007000d000db8200000019e400003c0265fd7f406d800005646bd5ff07c192e000d80ee9824c else if i<23 then if i<22 then 0x40180c800046c004000cb001b0670301402062e8b201205780c8a7e41c0080000680800700f0000007002683e00181710011281800001c200180a8e0eb80000200000000130006fe0018017f00907c3b else 0x480d00344001c604c000440002000c5c206305174780b022030068002e00a18e0027000000a003104c00c2417f6cc100016fc800c000004a8003c19a98406fdb7053aeec66001016bad989ec0de0369 else if i<24 then 0x79c1d00140078c0c7be0957c000000b000378227e029d04c40d000b01c1b02580f0220011a007000280000652000014045400600b0400600002011f90000250010ca800e44081b13001e3c12800301eb else 0x904a0e20000f4c0000e0002e004c941301f03006c2100c9c40a9d7a0006bbff2036019a00b905d004807d015200100070bb0d840f8835a06c00cd805f8c00b4c1f014137001e7b80016000588b90601f
private def w25x37 (i : Nat) : Nat := if i<31 then if i<28 then if i<26 then 0xc045410001af0005c070ffc96e22022000000000003fc0b63019280c0fb0079384820003e7c605b937ab003aebfe07000002e7882c0001f9de0f48c80cf0c0910800b2c00f02a0a800de800baab60 else if i<27 then 0xb501700320dc00000000102c066c05f000015c00c001401ba9000090014e4e680f01cf240003dac0000c1db7e3073880764d06ea00140005ea004e00082800016007bd2ca32f000068012d98204 else 0xc8131c8120730a07806000016c7a6023c15a676604b83529e2003ad06ddb0b96002c00070c0380c1d801f015a0eddd7005e0bb1646cffb0340d018060b50c04c12000040027a002d1456fcf82fa70340 else if i<29 then 0xd4f600277b95000bae16c73573008070002d80000829500017f6400000e03baeee82800001500016e640070311004070753e62540500000001c51017ef3000020006c1fa9bc5b023004cb9001a0d0140 else if i<30 then 0x457be000dc7b841ba601f00a8000c60024d6f800400c000000b50090a0220683c097d60000a548000a00147001890000a80c0b8412d06e2077cf079a045fc006f6000004b80125629b92133b9069 else 0xfe8100032a00655982e080c4000020983400391300080e82aa400f200073001576825600378280195800e0000000000af400d00005b80700240e69bc250369eca0081967001800ed0900031564c01f60 else if i<34 then if i<32 then 0x1c1c017a75e400a00525800f014104c0135b005301eb0008085400900200030000174b80870480505f602da85002f19832a0001904f9a32d5c01800066d600a7a07c0041708b01e005800002162018d else if i<33 then 0x5f80050ff182310401f1ec140016fd17e00496006c08548146a1690800003b4703120026e00281f902c0000049a40507e04d016d8501c017cc00008eaf0900200f7c2000000684200760a1466007000 else 0xf7409400008d000cac0b7140600060300008f11edf821074063804c01139e84eee104026800023feadc00a7ae00781f580e503c0651400e00140085202800eaa40e8400a82f1983c6760c005c1b03980 else if i<35 then 0x181e0017da01700781c300bc00160003c3110dd8f40d90008ea81bc140000060f021c02400b4b1b01ea068100002600789fe1b405f61ae82a0803c23ac1ef100006f5401b1044360066d96205b580a4 else if i<36 then 0xb080600107141c0dfc0ff0019076a35b40d60db55331eb81204800071220100002c350c7811880170000d86000de40df2001bc59a702c494c0003fc04000f701ac0001a80f0600163ede200030c9e3e0 else 0xa00fe7ed33e0f1b389980e7a6089e13602b4ea27402a998000000000e002156b00fc8120f014dc001b054e0c240646744a458000000ec93307b80a0012883aa055e8950000641546fe0d58018a400
private def w37x50 (i : Nat) : Nat := if i<43 then if i<40 then if i<38 then 0xf00543800a0429402993988af00018000009100f31de070013bbaa55800a681e098000001d55000e22812000143817778c17a34e6f801255c007711575a203001e701609ca89d4c00fe8000000020740 else if i<39 then 0x790c0b8100400000604225c0b4c4b200000f0118b01d1e801122401001692026000012002c00016090c00939720716170100ba5d39800250334f2f0042579c001fd000b003250b700001200764afbc0c else 0x6749b82c0638c0a0000700af002a7ba80beb8000000a6640c01e2006503acc1a130604bc00703edf3f10383a6ed40d4af6000000b7ea0055200467983391000040003c02380a822100800000c0 else if i<41 then 0x3820058e029a2523ea6bac1bf000005c00c83b30012f9893800000d8240074130ce3d670a000000000f0001bb03c00450389081100160b6d8400020c80149800006c17c80a08836550815ab41104180 else if i<42 then 0xb01b408140683df6cc60002c42038467ca00384012001003a00441256d5820000ac0a6e81512801d68134f021ff4af8accf504806e010600160f0080000000013cd588300000dedad4c9b5c0397da018 else 0x13003e41f0741e6811e1032000360552c022c14b800500e00012b65bd80502d80113053c160341d58ac2c87207801ab82470234007c10ff80090300043d8d800002400c5c1e05b8b0095ad04c006756 else if i<46 then if i<44 then 0x605a0001ccc20005000fcee001c40b106a0570038000d7a484a41e0500d6dd637037e0250021e20d6731c01400740015558b9482d800a31bf9201e0f80175e1ec00000002d701660f4000002c0e5ee0 else if i<45 then 0x7a3a00701b03fc2a4c01a827cb04000bd9130279eb80975fc40728c473260000f7e3fe0000aa96ee050406096305100f0094f24d602c00000110501100240d766040291cc34fd801e4800d32254e001b else 0x660e00682007064be574e800104402a616801900c8260004190023a00da804c005655e9a8177201604bd4acb20003240000ebc453000e5a8360000018000011a6006540a83c07800007fa0001409802c else if i<48 then if i<47 then 0x619fa0038900c11071b106b1d537086016ddc01406c002809d03c0002d2a002da003c0002d7061a7280c0400000000600040002e51b9c0af01c071c0c1c0e0015d16e809cd805029a5b80926bb530007 else 0x10000008b00ec0f008000005028162030035300022c0f24148e800d5eb60741158060280600004300280881b400369024e0c25c500280a802005880e00137801a07914ea2cef0140000e02010f08009 else if i<49 then 0x98dc0751a6e3580f3c0cd5aa50681a05c0000014078a004c0ea8180f55c300df8f1e606f102483e05200007b802001955800f81bf0007cd8020084055001602a1d0022b0800000c1900000647f9fc049 else 0xab620ebc13000ed051782a8061c937f00d9d01da3800020183001a088000c681c0000b10008360135f7c87580f04f1f000a0000eaf7c60903a09834500805bfae09781d06c1a8441b5d00041de1023f5
private def w50x62 (i : Nat) : Nat := if i<56 then if i<53 then if i<51 then 0x9ea200627502fc002dfe000090578500808d80060029b680e0e5e91d8002f61ba000e00036d008db9ec20036c0e01609dc0001ee00405a50f7c00bcdc995931800064eb98211f811072c000001206811 else if i<52 then 0x38e087414000050101505c8000401800008781400220c8000032a001cea5343faa1e000573879dd0400361191c6c1ef800002812c800cd0149a580006943b98f09326006b9602840e64160496003840 else 0x641820186680012800afd9e05458000000053e3502a32812f0000029c000200e040040757da6c180008005800001c000200afdefd8182660a075000071a4ecb4f84628081700579a7df60003ad00100 else if i<54 then 0x1309406b2001e00b0280003363800005c00c80c078008002000780010000a805c054b80701d918000251d037f9d1a09047ef0016000817001c031f07683608c4004a876070160000062f1f06ac003573 else if i<55 then 0x22088040003c0ef24007436209239814018160e7800018003201f02da0000e3d801397c19002bab3aa0c83600000618954fb4fb0000ed7fc060000039c06290003df200280389403838030019f2000 else 0x6ec0070000481b380a6881e026411780900018a002ec04400038e048260053b0038a438380d0940044070700055af800db6c63429b7cbc83f303a1e18c077328e66ec00000a130000041706d20a0000 else if i<59 then if i<57 then 0x700d14fe80508603a38071409bb80002c0ac74007c8068156a2c0f0000008004f756000bc8fc573c01c002b230140906c1ec0300003d300000814de03808578df5ac13018c9aa4bd130082154000c60 else if i<58 then 0xf56cc05bb0000c000003380000681403d9b0496004000c301b22180349e6d5afc02b00002389037361a4025117003e2010112ec008000098208cb0dc28260d8014ac62af80c0044a1282200a36e881aa else 0x901910000922c110001480012882400241202e205000a00060016870020f000a031a272240b9d1b7f45ba136a47035b04c111458f03019595ffdf01c2d7900005ec81a0f000004b7b4cba07120006c60 else if i<60 then 0x95b9502920201a0d034029a20f81603a3ed0000800280303d55c8e0d3600780de00ca1b6819064173d01fc0303e4800d03d6509e51b81a020ffa7c1c003b901fb3003c2394c00448c00019a548000003 else if i<61 then 0x48680a17000664c00015038da5820000009012bd7838d0740036280f4060580170330ed2c0679ff9038ad00f6aa55200280003cc0003c0aa024037e0fa8126600f6f1ac888120040004b20001a0081e0 else 0x9713927008a81a04640050290dd300b440fb000209ee05828361c00fb80056213eac19716a088060900150281194e1fcd01a03e60a83b507548f820e2681bc000c803c7d023905e40b5ac0668341fcbb
private def w62x75 (i : Nat) : Nat := if i<68 then if i<65 then if i<63 then 0x982c301640000d807507002fe39fdbe31c08300000000001c2c838c29c8a020006264e0801bc801044100580322000f00059001ae001d79801b8000004411003c74800ccfcc303786bb41d0441807c12 else if i<64 then 0x182d340f087700321b740a00000482e0200990032002c00b83804000b03802030a06f68a03004edc001838701da8056e4038c0c01202dc20001000433d6a8d638000002c0700004181a00280e0410 else 0xc6e236061b7d001c08296000f50cc001dfd9fdc0000004e740f96bf802d200381e7d4000022021008757d40033a078000380075800a03e000320775cb025606adf906fa087ba600007035ba87088 else if i<66 then 0x34a0238127009650dd205400028107bd80e6ae49800a0000096a2802340500cc0b41c03a1a06254102b57001844a8028040003080215a0010b9001a6080067c14002a80000d5b160036c0a80f5c0012 else if i<67 then 0x7ac1b11af108249f03008b29e002c0314070001100015cac164381e7657903545203236a49802f601819a0001403ce004b2a6961f878134030b0000005406c0018681ddd1f2d4a740646fd3dd40b8c12 else 0x7ef38b800000177182490400010240c80000380a0001244820905f8da8436f600026f0bbc11a02520681fa780ec822005c00f66e2b8088a746078015edd20f4d6657940810b60611e0032f04c16380a0 else if i<71 then if i<69 then 0x371de0500558340b8000180005d000682b503b6704d8030080d530268c02282c10468d9f4a09b9609812800000042e0a3edfd0260a781d04c9453d800001510000fe8001340006399e640c0809f00001 else if i<70 then 0xf0780fbc005180f78054b801c48340ef41b00003d240000218b80b9c0ba0e4d89991a000249480092800245300069af02400003bfd726eede9801c0c2818be828850389c7a130300071d160256248010 else 0x4a815680004800005d5e89e096218fb8dd40001707ba0f83801f160c83dd9835a46f8a74993cd0769805701810047c20000005fe2a00000038000297ae41702400c075e8c4023a08002b800786f0c1af else if i<73 then if i<72 then 0x338000fc6e46409aa8000036090153002cf8fee03008b512226313360000182204822054400045e0002fcc5d9b07c0000019e088b001ab6841d05801025709038290280700004e59b8d144f5420f82dd else 0xa3c0043053581d200379003360304a92c0600100001206806ea0cc578380003808a450c5240308000030c743208b9ba92c10d2c20e97404000c05700c806e3cd90cf006df7400014e0614e3e203565e0 else if i<74 then 0x4813282ddd5fec01814148129a400b3f40000a0c01e05f0c08901502d70b7ba0f0360ac643063c404400fb17906c0000276fa009b3120001dc000a0a4d200000404411d000a072c051ab0cf55b7981e else 0x6db69d108eb84050181c01e01d03019b80018000608090b120c8323000609ac1e5ec000500005380580b30000a001604a81300013ecb40000101812a0001ed32a058302003c0323fd0000000018e7400
private def w75x88 (i : Nat) : Nat := if i<81 then if i<78 then if i<76 then 0x1b20013b9c0ae815f180008000410c0056c1204c8fe88767c00090a60503e0ccf20e2413d112c78340780bdf340d0000051ffa083400012003352003762801ccdf73014e0cb413cd7be0040010011 else if i<77 then 0x1c00001990716d02746383860581a70020a2e7da0000002c00e013c00890081b18040078008039165980d817960280ee80f82ecf017fb3a87000340aa4017f1e09812b0344003320001000dff70600d else 0x83b0004c1801ebe008004eb0b000dd20010015c0071e00341400037800000280047cf2c80c0c001e300e09ac00e3000e0002000cee3540c48c5002a9000a30510a078885d003200ad000151140f6ec19 else if i<79 then 0xaa800923a0602c99c000482150101da2cc0053c006bc00390000d60b826203812072e000fc1e2c00e02ba77a6088253e8000c8404acf801824d84233381bf4804829f2082600001800038000000001d4 else if i<80 then 0x17300417034037801100099064c088011ac4009c755848143cd2a00ca048360d8ea0014000200700013c002091ca018000f00009807ce836020400982609d660481049e6386e37d6826500514024c0 else 0x7f207e77504be0180009ad6da99556030004ef54e000050004d81ab3179074c0200170016028173e00a016d00000ea03ee002b9013ef1f0002f022b0001c9b81703600d84db57b2a673167034002480 else if i<84 then if i<82 then 0x6030b6000935e06d81c41c81a2da200030718200a80000025200006002409d06781a533574d00013cad000602000940b39e0000e700003c835cd1fd77abe00481da2fa0905a9400400001ef01e000009 else if i<83 then 0x9ce1e060016d401a034005d9ee0b0bd003e0e802000000c81dfcc4001024000905003890140035c000140f023a3003ea06c17b82b911c00c14611c453049400fc02d400004815ecc00a83c0f4580 else 0xb8a69800000140333e600000000041d00153001f0701707089481b4fec15812031d1fb38000f9403056a000228125122f3e0b19e0220024a5000540004d4007c00b83a020000000e89a991003c0101ad else if i<86 then if i<85 then 0x4cc090081e001fd3ac0a03800362bba0019002a0ec400f83e009c000000019662e6631583a0e0a837f5f10789c540092000d1cc10a82f0e80005b3f29db8530000f0200480c05e6a0cb000003c0a0b42 else 0x2973a000001c1d2680000b07002430301c900206a0009e5c384ea08300e01c1306a6001900df00004bc01800000fc086c00e5066b001702b2ad80c0844000154cfab004780ff6819e006603803bc000 else if i<87 then 0x2ce0032b60008b7d7c09001b002e62993ecce43000008000006951000a00001e0010e882a088c08b817e00000b000d0001a1eb2d06d64ab01a86800a29e103980a8c0faf3280ac08a38c90600a03400 else 0x4d606836090000b32c00298002ae0002a005c002013705dc004c338b16300014d800c6b4009e0110832c002c002820f6807c3c0077006033c038060b800ba83e2030005ace0ad00001f5000c00
private def w88x101 (i : Nat) : Nat := if i<94 then if i<91 then if i<89 then 0x7444e58036e8571801ed82f30000e0741b00128342be01009036e005420000008dea0f1fa030000281ef0481933e800836062c0607d3decfb207c00500000485605e0d6830062e6faf00fa900706018 else if i<90 then 0x86000000000000e44a50806f58120a459b05626d02d30648ed34053bcc0fa0aec9c1e002200035bc14000016466800c800606006003c0045403a0030490a02c007c007183e8682c089c6007e401e786 else 0x600e7fb620a0cf223de1bcb9e7890a06c03e8019026f70039d003a7b0e4000007702d90632006c20024d6269fa0692b0440e90000030002c3c00307d00000a0040142e03dc00d022be80800000500260 else if i<92 then 0x5c121f880003ddf801cdc80058047b000003d98014b9b814861cd70400303f4007000800040002000400009400381805dc9038180001d3a7e007b60002e0f1c04de80bb82110201f07dc69440801b60 else if i<93 then 0x60af01c1d003600224f0580001e61000a000000000000001da021a3441af800007f6990360a481c180c05801408802d440c9381b03f94a40e0a9be02010b05a6f703ae1eb003e8c20001b0025088000 else 0x9800f3544b9e80519004102daab0cc000e0040cbb8b492aff76814033802076a0f80000026f70018016b200002182d71fa06500096b00007c0078114a00ebfebee0280000860c801e06400500d9024a0 else if i<97 then if i<95 then 0x67a0183bc8dc1d100f8b004779fa0dbc00482e0000000002005800ca277194d0b91a6050a0a72670040101c0fd941704940f00f20459a6800000340f7e6b8cfc000c3d2807f0600d2f01e02409ec0ba else if i<96 then 0xf308e018000140453bc058011aa40f024000010700040d097afc7c0061800582000000880c4a001e1e100544cc983b40241506f0000009a80f884c000580a000f803ede43288268110241ecb27a00d3c else 0xc6000000000070f580007800f07c000180fc3c0c74000c801a49b37f28000000000360bcab2a8276814000289c7f2826e800f1800002917a000003f205f6000000000600701670063074190001800014 else if i<99 then if i<98 then 0x201dc956830002002411003a0f241ae039a7800b0340a0140001959ea5b1375603dc000029a0037fd1660e8c0095f2102b8477000b240d04400001c0003c0afac4200183801f8d4030007661c11a8008 else 0x6839a0004160aa0cf44733d8602e60041b13028a063520481901d5ed3167ae75402a00e92a0058cb07d6820011056be0640060000003a00001e5f760f66cb06c1a83c00000402e41b00060ccdc010260 else if i<100 then 0x38c0002412da00051ee008160b03a6a8360d880078140061d42821e0000d0000c06d8f014060274078290003dd009400dc1500340f8813d0000c8080b47d27c060381a038c40ab41f722a3ca81a68204 else 0x640701ba806c80b1376e7ce08dfe0c801ace400f001b0040744f7400000b825c20100dc6e0a68000192010180048000001502c176bb87bcb2000c04136800031ebe060e04003e81f7b2204830657c04
private def w101x113 (i : Nat) : Nat := if i<107 then if i<104 then if i<102 then 0x2e707d607ad27055ec4d0040500c011ddc1de0a8880b01943e8002f8001881bf8000d019bf0000b013657000a08000025e0038027400a0001000000775ff5a4b003d30011a07ec00700000004ae130 else if i<103 then 0xfcc008992bd9d8001400b4c00bb7c01c81e074135700df0060078000440bad815b0000d7900000070026f281c701c003911afe400001f7603aad0360d70eab80c00010c382163037f0480b0080900120 else 0xc45c000000000182015f0600e07400000800000649800520067813ee00fe35ed900f02a0014002dfbcc7912f40bd0a0000192812075620dbc0001fdd408000229903808d2400620140752208c0307b00 else if i<105 then 0x1000028013024000037c04c630716e201c0f89ec78240872c091260eeccb3017268ea0d8840e4fad008004ae243010005c007c57f2481d000006a80d01005a0000c7006551f5b1c0e7f0e045576050cb else if i<106 then 0xac220bb81847420056c0e35e014e80fb4a4ab4584d80191006e03e6729ed0040038368d801306e606344c048a0f0000178009398400c0041c03da0fe02000079ab07c00002c0003a63c4460080d0115d else 0x833d6000929ada05000065c000f1d9e03c000200054167aa002800341659048000625e069e90000ebae4000203f301c0759ad4d5401aa0fd0cb0100200015001000000002cf34a4154800e97e7230014 else if i<110 then if i<108 then 0x1800069304e2ed004800c499aa7378003606ac03301490bbc0200007f9205001a102b697808002c0901b0001732f80007bec002a00000896b5a298736140000168c42e003814d3a3f9740bd029e38000 else if i<109 then 0x95000201ac003d3003c035c00fd800b0ce94200b2000033c10b0000180003ee8ba4de012413644040001c00140c5800064600031b0001756880d640f05c001cbac07e5f0581d88167fe205d82170176d else 0x2836406ae0000110010005636b02250009504c09a6e38d95b700120b5ad93bd005fd92903d52f0a0781eb90000e976f018000007200000d83006630601618c82bcf00002a9c317480f0000000006835e else if i<111 then 0x54000620f40289028050181ecd01ac4000923dc000f88801b6001100c1700ec1d801f5a8001021864ec001c1203d40bf800050003f2efeb360000001f14150001003cf6ad2002800d800005c40b280b else if i<112 then 0x3d6b54082a7a7708003d5c00497b548a000006031fe6826042c14041c06ae3128a407003c0000a58177883806000d11d20bc7e300e49ae1df5caae0e0ab03480fd803000037ac06b5c01d0800bebe0 else 0x65407f168e3000000000332d069850019a044140080027815dc5c04554000223440800000006818d5000e501b002e600400d00034001f00000070003f9a004c153028eb0002034b29dba00740000202
private def w113x126 (i : Nat) : Nat := if i<119 then if i<116 then if i<114 then 0x180000117800e7cc1ef7c00010e0a80000011b02c0861ad848c0d00004cb8000f0eb28200064e004004300560016000c0063a40222bc0711ba02f92801f000bea6e2000008742a0003603c238708e0 else if i<115 then 0xdbd0906809f03b20502befc80001cc583e0327b178007f00000001800320d02c0081f900000d2f90500158d8000000e019a380168280b658c0c0490007ba0074b70301698011dcc167027106c8002017 else 0x8812f6a949003f9b8c1da159504800c3c01662749c40b00003701f50200d0001a003b19dd717007e003bd016b4c7400000009001dd3f16c801106ca0002205834c1d80d45f0f00180a800045760f0320 else if i<117 then 0xf0000001a002656d03ad40360004022b0117972b7ac0840560c16f303ae86a90a2541d00013228060642ab8125a1e96c1c140000007000068000032000120d8f2318010482200394d03da8001c08835c else if i<118 then 0xe801aa810004f52eb001883efbf80002419881056f74207c018800110040b01c0058b2d8008caae93700c00372d0297002442d800b294004ca09f16c00000fa010e5d805d16a149e000c9dd80075a000 else 0x12181400458b20011001f91833dbe018600ec0406073a25d03000540001fe000011002062008af30d8c03c86b4132b014022de2beee151f90002001be070003001c027c1370018018800016f07f2e else if i<122 then if i<120 then 0xe5c0f56a86daf300050002800580d8b000080138000000000000000c00c000143014000035c8d0e0b03a014f3900000b04000008000360cc265057b0900005664c03fa1c1aa0068e0b3f60100204826b else if i<121 then 0x298e36ea302440d006000c6563d20388000453a0014040012a01e090060002805f0550000d6a0158ea99002b119449064000001f003d3900040200e04a1100060d2c05e8076e002c605800640000220 else 0xb4f0800c6ff0e000802012800000b5261486e000000982bd4028da06b08217e0641b5981f02b7c28c0020100980cbf1865d8c0b0180efcdd25a2606fe440740ec2b550180077fa07101105c270d260 else if i<124 then if i<123 then 0x57a0085c7336dab80068001e0981604e60008ae803e0002170566c078000400002b807016000220000197c360f7b1f60d3387c1ec800bc000a28260c00000040004413a8008003739c21605c00f01f9 else 0xa80e8a253c000e001d9b0319f682aa6bc01480000458901c0000002f8300010000002340caab15da0198f05b85900d62e8a02831700c00d81b516b20a82a000120380a4100007039da834c455e9683ba else if i<125 then 0x50385503e003000a01c006c201ec1e00220058a60034a000000000004808059150017f6824205a203028098000d016f3641a444e5030055a68a04b99000a0b8309c0d600d1a3a0000038006340099ca0 else 0x3d96e840c07887d1180c9f3805f1a00008c0000d00b704e20a01ae02f80030000000302de0e94e416500f5c000001f00114eb72e000dfeb81002b80300005f81e53c001341260000050f5cac03788d4
private def w126x138 (i : Nat) : Nat := if i<132 then if i<129 then if i<127 then 0x7a003f707072bb852b6016800a0800656a0743c033cdb0f6001ac0818c00001eb01c00255ffc813401503000005bc00000083c207dc05f3ae0e801805c00c00a006260053a07101010580fd000029a0 else if i<128 then 0xe800001c00038e0002000377ee3fc680800c8132d3807b815a4880b8c1209800068013482a002811d900e05c10ade308014e076600000533800380d00000237300001603d814800d135c000281b80000 else 0xdf001fa82f16819c3b56b03f80c821f3980f4ac051800000000cc7202d0a29000c00320a0017072d0002a00e0000040000000880fd5fc0434f20182c28c7e9dfc023019f78020800007272400006 else if i<130 then 0xc7029f084c00a015b501fd00060001d5001c000286503c460000ac2b500000ecc023dc6036c00b011908260047a0b3200df01107c60001ca046614825600387074043f2900024000000280102cb80 else if i<131 then 0x8010a2c0000001302500d81dae3360aac234ea97722800f760d18a1001608cf0006c159004eb00008a40005c6000ebef835c00001d1fa0181ef6c100795101afc0070d8648000020e3e40f00000d82c0 else 0xf94000541e7d40000172c000740002002e003d88082250411978000046a002860126e0756400020f88000b4da0bbdb9038184000599f600e34005c1703d724c8000000006d0036a32354000580d278ba else if i<135 then if i<133 then 0x4f2c0a004028122b65838b74003b00b0b7219dc090350002c0c2b4800080c85bc7d0403c00603419de8ed101d993281b981e600001e619e2fc004940048ea6e820d51e00367b37e940001906c00c8257 else if i<134 then 0x2eec05038d0a6e15808006ca03c800234ec377206800700003001a0324b604b00ed16075800071c0004d66181df81c0852efb0000eba060000b04ac3f800b0280b000000000015c0701afd30040500e0 else 0x30aa14000034b072cf01820034008ad4c00009981d6036809580000000c84c0a0000da41d0034f04d0403408dc000e800000000d81e0681000012ea74000700c7bc0d850bfc31a50000002adfae675 else if i<136 then 0x30010bb140f2c0a581ee103ae002e000000020b377ea00780ad00400640032fe103097fc85a00004066a0d8d82d78200d0c60001228313003813d8000774005e33703b7f80400734f708160139898000 else if i<137 then 0x1eaa3128f810019ae0dcfc000320e00090000ec8008ef41ef3800398002281902c02008ecc829d071b13059a882e0b8260480090801988016000bb038a0987a08c3f0002eb90220fc90e0001205ae0 else 0x12d200014a9c20000a2017fe00000d022d00320074006c41fa815ba201c0380300100003b34640001380615900742007400ee5200011640260b838084811c7880c001cc822e2a01301e4088da05380f
private def w138x151 (i : Nat) : Nat := if i<144 then if i<141 then if i<139 then 0x80128d8007800907e9700e4b1540003c006140f03013988168d0007ef92003d3380056e6ccb79557566bb98b3078004e01f001e068160cd5601d8c0b5dfe014040600065ae00201b21c0f0028c801c0 else if i<140 then 0x202800b5cc0007368901db03c006ec080122300240005f0cf00054c2004b20fbc00040000036c04bae01c003d2c0001e072407be0eb1d00107abc002af21e3c0040001100b29c2000009d20804410 else 0xcf9599e83b0782600018007e801f2200038006e20018600015790000303a0aec81c605e000007016000c0400838054a005a340037400293f040000125bf6a0b30045253089bd0079605008001e0b else if i<142 then 0x44d4079e107800000060018f484f0e3380d1c000080600f6f78004000003801c0180064400c80400500000a671a2e001bea102e06362570019003cd3881a07e200800a982aeb803b13200a830b60020 else if i<143 then 0x54400034008a31f04340278470212a07000139200100048980c8400d2000a80000001d0794e05416dc5a002e07002fea00000000000374029ff054a852800300171b01f1ccae78800077e0108c0c03d4 else 0x880044d9000f6de3800002d9e84948500e000443f8c11b8160610000055a00c00074000011220003c8681e09407ee6000d600000db02d6d2045f44f90022098231047f0000bae00003b6ad05c59d3f20 else if i<147 then if i<145 then 0x683c039fec8001e065ce02c0104e20019200000000100003d9780e0003c50180d0680c0165d9040c002c08e340a129c003202819b9b93eac00002011a000ed00e00640b13000bd8051820c0012f001a0 else if i<146 then 0x120b00a0025209fee09c00207f4afb43800534001402b02a53c0990000bc80e5016b608e007d60a832c3815800003c9d290000088260025c0e592001b207025a8981100223e7a480140005b2602c00 else 0x80001d300006eda6000800033d5883bf60c62390000001207de03013905c158000e617c0c580bfd69880040502c9fc34000360a11a0ed4001d414b00bd700000013b9bd8ab82cb000007c40f00000 else if i<149 then if i<148 then 0xeb004e0b00000040002b802834e001b3f3fc000000028035cf60ff000d503c1c808c03c002dd607745076fec801200a19001020740b680400600e045a668000b92a05800e0001499400000a08a640 else 0x62c0c6881df48107c62e22c04782cb61d40503219f80480010781f07c01600814d88110240dc800307802f8cc0003e2381f6402f00301ef08005cb20902e03901cd218d00011b0180033670180018180 else if i<150 then 0xac24c000787f006a001c0000000ee79acd400b62a80480405616f001d00c1c6a012b2980e00006000f001a006a7e79ec9cad9178329951c004800200000100080ca091aa000359a0c050140705ee0 else 0x11bf7741678000f001778100001b1401aa00003c822020c1b00011e03800700a50347029609040e5827003800cf4e034980b801400ed80032003b3167400073f1481579800ea2d0d00006901000330d
private def w151x163 (i : Nat) : Nat := if i<157 then if i<154 then if i<152 then 0xfc009cde08cf8c5980000003e01be016ce00c0e3fc10940059ae5e04dba43c0e40005001c80270df273506c076b2091140000003043e09c004ed800001404b0134f2a0000dec82a0482e96581300140 else if i<153 then 0xc83102ac000b2e19aa80b0e604819c050c05170cdb8001833902c40a8060064000001618d3148cc01e00802800771490640b04400a56debcd20980400440066e605e398003c003dded8180cf2504a400 else 0x980b10001901f5e903c4abd620050af034b15d00be3800044005a40f450e8a400e30002001cdb80dd000ce78c0628ee347590529206df8045e848017f033a00000034040754e00000d8000c8a9f503a3 else if i<155 then 0x7c0c1300d0370e000071f5c00020a0741939b0059d80c800dc0000d2880a00a002035417539024056317b82a0b8800ebc0adb2a0c08074bacc72c9696c403aab39d40006395dd09c4801e1801501400 else if i<156 then 0x317d126396dc0c80600030000240ee000f031b060160000a228000080053d1dd004000320046e0c2c1400000041000000000a9a1bc00f0000d824c3002bdeb60060000508edac00001ff0801e046e0 else 0x2ae0d0131556867e9200000006080c929100002d7800802baa021504f2003000500006d02aad2400000eec020e8024021c0680d158b800016cd14000000d30000909202080047a90580a0e800488123 else if i<160 then if i<158 then 0xf000048120c0057501b8018004b65305b220181e002cb3b5fa5ece001a43002ebe801900000803f80580090007e816c0000af50608a0090401d4823f50004a82ab413202c4004ac0839414001290341f else if i<159 then 0x4f9800e540906ac00b00f07ba0683acc18b94ec190490b0000066c83e800003000394375401d01b207246c768e00481d042393840058000f9acd03400178400000081b6ab023a04410053eb58158 else 0x5f80f00f8e19a00680000b20680e0000005d413476208fef02a81a551033740e481fa0363b0691d001761000000000db07678000680005540098009002b720313a0110000188801b4b98020c0098131 else if i<161 then 0x1f661b21f14bf59e0079a94e41e049ed2e8ab9028703c024800040000e3f2a000600680000354e93810000662e16f08043f2fa698009938a00016b100c0502e05740f1e201014098c0006c00a98a2 else if i<162 then 0xc9c0bd79000004f2ed90001607c00a824080007066fb9804b9bf23962c007d405a800bd0e0d37320001a001200776507419000b0001c0a8dcb0001a02680eec0c18015c8140f00000260b381009eca0 else 0x204011443d0000c003d31d800b03bc0329684006a194bf1dc0fdc00100400440703d40d800c25b609a980d80893540000000f01e8c817702c003020006ee0001000241b58019d02e77828000011e1800
private def w163x176 (i : Nat) : Nat := if i<169 then if i<166 then if i<164 then 0x19e465272f75c480a002f594032dbe00b00002782a020093a9e8005b80e03a7000003e41b3ad4ad80090000d0180306ad6ecfa2e8000eacfa7fb2075fd7092000002e078136b018a01ba3380e02b91 else if i<165 then 0x57fe8f81f0041800000001a0003b2364c0725b200da07615902f527000038000068135f805a03203b72000000a81f27f45c3020007c60e00e0e2815722a008000df760e4f00c000407c00f8050001c0 else 0x15b20641f0004002f60cc1200081405c0052417d44a800060415400007c9fa888c00e35540000054f00b02c00e2ac01d406381caa014014412a83faf766ba000003c0b02aece38000745006d0360fc0 else if i<167 then 0xf5a9a007d60fe65c302e0f83a28b9e83e0000004da000005240004e800cc0000000784076c000400002f42e024d03604a800e00000025e000000000202babda813a02c0048000ba0fe0001a00000 else if i<168 then 0x5002e5c000001a000011035600320f83d450002000988807401b603c3b90460044360a300290000a00b5100000c660ae060cf1bc002bce00400000e79adb0013cb006f487a07b76000320f000000000 else 0x380001b30022d0678007f9f040e0040bbf800c02c12658a3301eb3dd2006800003fb60a291780a000080340003c06a60bee108a0039190000070042001bc8160400000004024660002c005dcf03700 else if i<172 then if i<170 then 0xe9c00afc1e04f004340005615856c290100db300d340703419b9280980000015b00400b9d17bfc0de00000322e26f85003e0022cc068128d040c8002022c00351da81006ac0406571001896fee077720 else if i<171 then 0xfd8108f00004000b4400b82b98813a066ae8dc8c4800001a80d025405c00004000368a00200100c004810ccbedf0000b20150000d044069811470000a2a0e06de0000e0a00a000000c000e0280a00047 else 0x1d5db3c40006c0900004000057bc000147104002d3b11e000d01c20f1004000b697409480aa000068981d07d203980d939b100329dd568500044eb007026006e6055badaf8c0d041203c1c1801500216 else if i<174 then if i<173 then 0x4e02c0bb24009800ff009a0000144be0b020707800854002d812071a0e300bff00bd4c0001ba007401010000492dbbe40003380000302800007803ec1f3b00003220000003880085c0842e6043418 else 0x70540000c13180130048001008f50e0051e9900000021b38afd0033129015fbc80300cf00020d80000010003000004000000705000073602d000581d207ff3e000052a887755828000b836b55a69 else if i<175 then 0x3800dd40006ea3249703ac0303b0201c1db82400565e40000e000201ade0b41cb9c00903a0df5ab42f5600260000003000f0018766003881aa03a40392e60000d034609000b01ba8501005dc0d03c00 else 0x2e417f000130000117603287300e279592b0640e5440ab800004c14b017e000000b0020680065f44247eb02880001ae2000f0039706baf05ea00001d4012a003e006580d000b00f5770c0b049807d080
private def w176x189 (i : Nat) : Nat := if i<182 then if i<179 then if i<177 then 0xc46d303000c3cf6cb4002681670000141cc0000581fae88000f13600001c0028f500daa28006801d9601570008e8800e00000001e0240e0083403b12b4412b815bc800001c0000080b8260d680006e40 else if i<178 then 0x982b347400004600501b00220a2c01b9c0700000a27c0063a90006900800cfe3634800d813000d40000135001788014d6820ae80255f205822f0000b380170001d1836015000fb849074e0c68805c1cf else 0xfd1001e06c00027606e48000c05e251800c000280d01939900a002040400b4e88000800c1dc1ef5800d6400481a0004a00000200260d80fed1c1e0000096dc001816702802200fc01b400494bffda else if i<180 then 0x6fbb003006838e053c0018aa05400044002ff40c916000002bba11ce93e06e4056194400006ee60f018005353b036000c0702cdf0686c4eae2781530004048015e5f11001404826001a0000bfd62ce9 else if i<181 then 0x80000000170000104c6462781b50000441152814028002800825400ae40a00120881690001800f462f01b0520d02c0d00000001608548004c09f00c1c5000338a0d501d58004880008d960ee00000021 else 0xc0c31c7fd9000580c000c048018280079c0000280e78c000414c01813a032b003f506888000004f16013905af0c0fe12006c15001ca85c0010017000710001f050050070301140167208c4a11d913 else if i<185 then if i<183 then 0x69c00802f1c0010549365d0ec6800020260000cd00000d031504000001f9d01174a38b01c1501da006720d801706007a801e0066804605482a0e94003a94201400a80d85000010000ac1427c81602800 else if i<184 then 0xe2ccb51e7fe6d9100015e6dc004700502e00281000260001201c5648c0110502569633000c0780f0f401588240c0390c00e56b81bfa8510c0acd98917df2081000e500006220e80165bf0f31a3738300 else 0xb900062416060000150604d0ad000003000b3f6000380149e8000600600007bd1e1800f25c800240f540906000024e0074000080000306c9e3677c01001e7c8ae00780008b9806c00058185801290c00 else if i<187 then if i<186 then 0xda000001800740006c000481b0345c00efe00006983f9057c00073b000d007f3e773c0f582388320002e00781c1581e001e000004003dc480000279b000000540ff100003fe0f6813c6000003c0c8233 else 0x1940c00060b7c00100c077a2a3e00330740dd4005dda0079201e870021742000004d807800000340006c0ccf000036a080007d000003210701400198d6ac703000d980000ea8fef40001b2168b8033c0 else if i<188 then 0x5c003800055800182e00415fb000ff9817b82e03001ee8264181260753400120003d6680e0bd80405c1877bc0e3c5b00a2b0941688000027a0500138029606405cca8070013d00c01800006bdcf8008 else 0x93560bdda04fb6a02c800141a72400a000007d6525004071c806b05002320007e78be96981505c00063b10028fb00000001a01c05c8c00002c0034002ba430000d9f35021c603c000ed4e200000f3c15
private def w189x202 (i : Nat) : Nat := if i<195 then if i<192 then if i<190 then 0xf800003c261f80f05da0280131000041c8801287639c005c47f01bd003805803b2340cc83d50080eb800006c0003c00000012100b037a0a8180a7c000781800340383f70540c95c00658dbc2c0000000 else if i<191 then 0x27ba251a400009a7819200200132000c6e0000b0000a0701fa098202a0c58260e034040223002d2001a0075f300520000ba72133f0205458ef002950747e08c00401760000e72c00002003c10001800 else 0x544e0a80c241fe0015c00fca028028024004f81b8901212fc027000f94cfbaa31ca40000ec00001805400192830001803fa08000d7812a641ec03c1c000000040a0174d78011b80a6b7cbb85008a8006 else if i<193 then 0xcac00a1c0044000fdc0800109360a00680099aa0169d98e84003dfc002e10dbe0653a0d8004c800c00b4f003d100002e22c001000180b4339400601ed81ee3b530c400ba000d0031904408b000028013 else if i<194 then 0x4680200000781b7000460000e05b6000160000043984002f1ff8000a30bb0580bc8320d5c1505a20581198800004040ab660d00c61a810a9fa090000929660023a082807cc06002be980cf0001701c1e else 0x2a000000012c01801d07c00ea411781600201c39c0e0000b25cc9024100000081800e80075020fb816070240503b906f000254a076a0a565e0026c76174573aae8120b80003e80006dde580cf03ec2 else if i<198 then if i<196 then 0x13a64c0000040d8300700c02d8310707fe000902c02d540006000000106ec007c000015cea989774000282c03280b60008dcae400000480800081b400920000a428f3a000000d793641a641a0ef620 else if i<197 then 0x7000b026c0cac0e000de014000600a0289e2f2e077800010e0ee69916400c1e67665e500000c800000cd99c4b36809d0000702e9dcb57c00cd26c5a0eb4007fb80600042536c980c03f01e0310004380 else 0x596068357200b42d01ca5a800540cf34140624050fcdd8300c00e0bf8140152038000f02f301146f6c162f40ad8017b81c60b24de0280f80a0a800300240ac80004200b5000a032c000004800007280 else if i<200 then if i<199 then 0x2a80205d9ac0000000752ea07d00003d4aaf0000132010008f00c00002e7dcf002c00001204c00c62e0f1400b81c0002f9f461a8381601c1b01c1b84400e82c0503c0800000ac00077657c80000380 else 0x1e0b240cc6ac3e1680af80004800d7a1cbb8180001436d6f180000601a98004e8000f19b9680009038210015bd415fa320af9e0c0000070e3000009488107000a004001120483401e00048138c9b95 else if i<201 then 0x1809035e0cce608aa08002201f7027900107acfe3c0e50149dbe17f66200017d00189058608b9b200000503000440e04720074a0900008800004f60005b7a29a06f800cf10003800f080ac7ee004007 else 0x7817f000b90014250100e2a3003e0001fd01440035a40140bcb800b818006748980000140000300d0000780c0da2ad1801a0d012100180000f03000b824604c0742080046b5b03b8040000002300016
private def w0x202 (i : Nat) : Nat := if i<101 then if i<50 then if i<25 then if i<12 then w0x12 i else w12x25 i else if i<37 then w25x37 i else w37x50 i else if i<75 then if i<62 then w50x62 i else w62x75 i else if i<88 then w75x88 i else w88x101 i else if i<151 then if i<126 then if i<113 then w101x113 i else w113x126 i else if i<138 then w126x138 i else w138x151 i else if i<176 then if i<163 then w151x163 i else w163x176 i else if i<189 then w176x189 i else w189x202 i
private def w202x214 (i : Nat) : Nat := if i<208 then if i<205 then if i<203 then 0x5c000700f9b3dbbcd6906b3e670080031a280004000920b9700008d82f92340984e99c490000815000a207ab72801c6800a330070275101811001300008005640f6011071a00001dfa01600000 else if i<204 then 0xeb01d2bfd906800c040d07809d9c00002e004b60000000742e1e0c5354000038020000301f400a400700020000f801bcb405280d10004000010f800000000002de96d7d1801d00019070cce5f6b0001d else 0x6c1042c400580001c0700357003ba82dcd002a01ec169c010980602838072c1a002c80dc1da001b00b3b6584002400b81e0c0000058162b93804ec046000f001ae829b00008f3c0af5c1dcd7b900260 else if i<206 then 0x3d40087c020000f5c01872c0b0594959df0103400000002000a2970134000004626c000241e078c3b0e004024056001058804801500740903ab5011705000180008001f081800201d28c1f00000056c7 else if i<207 then 0xa56ea5918d96004e8003001a0001e7003a55cadc5810a00011002800c8000456929c193400805c018831862a9d4bafc20380e751e0026d71cd3004ca48e8eccb207104c000208800b30320d25bad521a else 0x401a43655ac00722cb2b408014667b65f018005b9cb78000154000100001b209a40fe001fe03c702c0504b40acc00063e00481500583682430000602c950000560660d8c0c04f6058189c834028092 else if i<211 then if i<209 then 0x1406c2c1e042350400005960e80195800400158080049d07906fd95fc00008083800007800ee0e0000c0f801c2b01d000033833e0951f180409100d010140035cbdc12b395b1831400d0000020a8001 else if i<210 then 0xb8011e8f0741c180240aeb40b0008e07ab73881587c0020020bd91ffd411000000364d881d800211a03ac7f7f6bd180b83e00ede096860e840002593a000000ddd02400d82c09026037c09ea400882e0 else 0x310606c189340c74c010015fa81e00041a036afc03c0c02ce00001766fc60c1104c000016d38080038ce33b8f803c4bfb8f5dcee6f100de900f0000d8000cc28002800000e0a000a30011000009836f else if i<212 then 0x2b411022a04501400220043b6a8014e836006976001e03d809002a0c00800006006eafa800143ea00026b183266450ccb000012e3a81a0045e58028d011fc10000000000577a3dc02001a0f01c080000 else if i<213 then 0x69c00edcbd0094b9900706800050000025a6e060ee3608101900007002d20020005c20400003b41f052eb0035c7eb60fc0851a41fc81e5200096ded6000009800780001028000600befb16882c0512c0 else 0xb821a0002b0001168004580457cc1fe030001dc4800125fa3343ab804f07001e0001feb82c007e40470925d382ae4874823507c04000117f2d8022fc0000000180d8129882036064010e182e6c032217
private def w214x227 (i : Nat) : Nat := if i<220 then if i<217 then if i<215 then 0x7a15d03000d8392002b60369d7a00e000070380a974e0b641af78c002cab003804830d380c0d20202804d0007b04c18b0003001c7074fca6c00002e090c3205740029b37800028000c98c0a824e00000 else if i<216 then 0x5280d001664034d340080241c080150297103bb300220000120000dc6c08018000000f07c00580dd02800b0000d089b60320581004681b402a06dc1e0200f2c8082dc00f64a0a2f8001440680ec8dbe0 else 0x6c0000016400e06f800003a03bcc00b5e006818002a0f12a7059350000005702a8040000c802d20251d5771d59581a05820d3820e813b0641e00ee004817f03800280700bab05f8b00ea002c00e005a else if i<218 then 0x32e007be08800020100f83600181bd3499380f1010e42015f01bc4001d66838038280be0003a6c2ef41f00251b0000d030698010f8013c000f26b600447cc09d12518040000000066f0421101fe0be5 else if i<219 then 0x79c2ff9811295b601000000190000005f640580007418000006000c032e0d03a006ea09000c0081308c9fa5880d00190318000326c3c04cf8005181ea82a00460fa01600014b0fcb505c007b7021d160 else 0xd840007c05060000001000f800040db8014d1e3bb1d4a076e0003000265c9f0a58821c00009028c0038e40681028800002c9000000001856c183904005ea0d002f9030235b80500293b9c80541240320 else if i<223 then if i<221 then 0xa8300002c000246b001f0021b07a130000000100cfb600001c8801a0001780012fa7090701c6c7c268000cd00078000ea320981a0d70120040006fca016c0d4c05734c01b803550a156360883317301e else if i<222 then 0x9262e06126003401bcb4b8000be014054200001903400958004a95258250c814e04fc08000f10126af4b05af160000e580205c440000dbb0034280002eb2035a0b07a4f054939bc124828000c1100000 else 0x95a3a0208003c00e474a05fc0f6221980b44800107c000341d4810023000b83006c4a05292c006b36800003b8a03416d30040140036a40f6c1c0694003bd0b231b0000c00c09d180056b4d046d7a8000 else if i<225 then if i<224 then 0x3f960f4983d000078928078800362007000a82800512070002c800bb00154800000ea006b777024bd140918216003a53e000a80172939b06c000280000015f0160f00d3742e0f61be180205800206f76 else 0x365f018054000d13a002400000040005ea800b00000e2f2069000731fd29b2ec2412ecc63681000736001b5c2d400000e0b9406e878000008ff41000000068001575565fb30006d06660925c238000 else if i<226 then 0xca01a018009b18095ab22000d02c0067020b00058001fc800df1e457801f00240049037001b0860edc200003a02800003e75a45000000000e7e05c000141bd12850356b01b201ec00090002bcb86900d else 0x82e569298000000a00000f0ede5d74e6ebe202d0e97a3c0b241a0262b0032d1807405fe5c35c00000007bd5a3000c800ee00b304b40dd80004c000000d05c09e001948ea065d240000002c02
private def w227x239 (i : Nat) : Nat := if i<233 then if i<230 then if i<228 then 0x3000a003be9ac1905c870341d03a40101c0c0000e0355c5168550079080080000036a08001b600034001f08015407e5000004800d0481c400198dca095185b81fc903408c80880220c5960f8011003e0 else if i<229 then 0xc08a4aa088320eca8d0301b7000006460cc80707c1ee981906a0911c0000003f82a006401b001b02c00d001104800000234839d75800e0380b0c5106c170400d010ca0080000c00ae6df0000000369 else 0x100001505a04e440105c0c002001dc0c4a00df81ce8800040233d8000000c07eabaf20193d4e209d2242140053c007c00b00aebca80183db0780c800040000000812000170720070009581e000800 else if i<231 then 0x3c000180606c960580900071880c0038e00b500980800628d06fa044e20002e00381f1818050000a000f200e0003b202800002002827a0000000007008009800f0c139d7720213733caa315148061f8 else if i<232 then 0x5f60a82a97811bb7ce00000001eea8804c05b400028001000581b200ea01dae0000001b42198c000480e000002bd31ee00007f902dc160001a6811cc03aec0017ba40034392934004810006b002c018 else 0x380000440e683a030280bec1b00000078002ac1d001a605e970028703000001a20000a4801e02f25d81e00767cb420d98008679370002d83ac003d40000083006e000001c400080400c8000414e002c0 else if i<236 then if i<234 then 0xe4ae7cf012b003d683803826cdb700b9c00044040004050120033dd061a600360b03c00280077c16c831106580500177f97e071a0fc3221f00503f657f10600011e500d005e20089e274e0a85afe2a5a else if i<235 then 0x36000000e00600c00013033be00d408a734f801b034000700f6c64003800c2800e63b6af2a0ec853c6424601403806d802eef1d34e000b868002000f07888483feaa4027875f010c0b03540001600093 else 0x480054c406c835cbc700c83a0a83b37e8002800060006b000f00360033e00000fa000be840005405000002f40c00320002b977800592a268011d5c8a04c160014001c520214032c1506008f000b0001a else if i<237 then 0xd88007800504c1d0000068000046a537c0006540064940280919a750034401c42e89608000906e39000b06e0b0003a0002ac03c1df80002340000060460030010dab400000000001f003606003c6d840 else if i<238 then 0xb59eca000fcf41fa82c5c7a1704334734000541cadb5544c60057f726520280c58820baf019e600000c000140d68000f47401ae80c01802e542a9520de41082ce0be41d06d000340073c400587f61000 else 0xe679a000e600000003605f6c0d500e05dd1163b1500003017e9f801054f3a68a056700003cc0001601c8561c03300405623922c1fe11c036bc204760723cd0002e00092e601f403c018000dfc00d0000
private def w239x252 (i : Nat) : Nat := if i<245 then if i<242 then if i<240 then 0x77b3154b0a83a0ebbc0c801c7000029000b0000d82a0803c0c00166808373422e34652800c0001c00000005f602800400600000445f009b2c301436f814088000555a0002e0001ec3140d0038000952 else if i<241 then 0x1693f006000000001738010051853ac05f543500007078002f1a0fb3001f46b523e22a865002d3000007f80e8901b1de004001f02ca4c8016b0282044a0c0015e0920f052000240880180520000180 else 0x5c8000381305c009830000200d800018010580c0e0060000009884f100e0d8160677af0432006400605a020280f00e6b806000016042f2020140740340000003290680000dc05c8c0f81402cc0e03bf3 else if i<243 then 0x484000000083180f934c03b4c25000a97560300b6834107810206f66a80011980dc66fb031c0756f62380c800b0000006800f81251001f18167000c0001db0400c7803d33c0a7951438060027c0020e2 else if i<244 then 0xb5c00000000469d002dd041c0e9ae005bb040340a1d20680803000250804ce600e8977101dc05003f001a0386048300074006ddc1f1c0088272b6fe0e80007d1e5025450000776c1eed7b152d9905f20 else 0x5ac00623fb17f402a8130520d00e800352001cc0ea1e00638006800b1ec006d60000007400048000020d6002970038003b01fa3009700a064d53e7c0003e0000c0a817e00010b000028009f28c705a39 else if i<248 then if i<246 then 0x41600b0c7f08c05e0147be9c0bb8070042067c00058bd581db02400002aa58100e68000000017f2be82b8902b9147aa05ea08000705000dd500a865250800035b700160400000180bebc12f9c0000015 else if i<247 then 0x71fccbef71404000000d003e9700067482a00d600200cf36b2000000c00e20015310caf800050000060055e800708e0040e004cafbb88004aa01712de000aa758c900e328111f15150400e058c04d99f else 0x480c002fb0522007c00cc5eb50213e01405d8000141f00004040b63eda0a800ff09d30001538000adfd6081711b01cb83c0001009ec0eb80007ce2d4001904402948104d40b580da00133c1400066c0 else if i<250 then if i<249 then 0x6201c5a0b90007303c5d6d4170517d072e98500ef7400d02e0000000000006786000c00d400e31e042c001344db4822ce4070680095e45582aa000295c0000016005e1bf8220b96a80000006fb65b81f else 0x502a2c801068240002bd01b0003007da006d6c70000039022f5240000b23e0000a0fcf7cc043cbc886a120780d00300f801e1f9400001605800001a009f0045f1e04c0f958e00981b9f800b8236002aa else if i<251 then 0x138078002002a012920c7010f0391c78c00681c60313931c1050c0ee8130080e297c001f7e0726040236700090243702c0001a32980dc064e0202b79580045a2070000fa40000017f59a5b59de00000 else 0x3403003dd100e0b7400c6c0059d20003ab0018ddd77d8038d06c1c2101ca6804514106827fa800005c060000060080a810200e0000160a800bb0012ccc00c581deceac056af0002a2f000ebc5304b17
private def w252x264 (i : Nat) : Nat := if i<258 then if i<255 then if i<253 then 0x183ce002cfce7287e40e482804800e999e10741000000c510fe031b003c044008780152c4108440e06486336bf30d60a004e85d68a8120b0072f01320500a008130b85ed83c09cf4f07e73f440020010 else if i<254 then 0x57eeef40ecc400a5810041c662c1b5b4420240005d40a800400362000c77541db03600101300135000f100000270bb00005680026e0b3002c04cc006c000f0138002d715400e034d50326078000787c else 0x3dd3d0827f0581d7c4030829d003737c6e0c40f30700c0000001c00980e0000a16040dddfa000a59066a0398004f40ebc3600023a001009f6a003c0948005db8306d7c0131292c400b8802e240001000 else if i<256 then 0x780db000110000300086800144fc4188020002ca010e8000177911def8e07000300c083c5102fa20002205dc00a800b002400041d8ec0005400280ea0000006800b25570001605ef8003e0854af10283 else if i<257 then 0xa016f8d81001c0000005c0801030064d18d01720f01a82273d01814bde8907b209000e682c0881a000000064e098000006000341900003c80000000084040e281700c0000c65d00a06b2c0039cf1e000 else 0x3a29001201a240682a060005500c800000e8397060c0011ffa1820f0120037b0b296b0200a057c872c00402d204c152f816b800ae001e18360041000100520000002a650012057fd2ac00303606a75f else if i<261 then if i<259 then 0x1615501c0a00026000138be9600017ec81f06f000454004a6088000a65b4f1818000800b2620000c0f93300004058001000000c1c0015cf800c140000023100040062d41ec00f028800014001dd01c05 else if i<260 then 0x1a76501c80000ece5a0fc4660440315400b800801c0505006a06c079f6005a6488320182f9fb4c048000f82e8002001000007ce0d0000000a00001a0000078008d800039f2d000a003a80882c065c00 else 0x171000003f24803df5812062400e4e0158000001c3100fad797a001f10037702b3d2829005f54001e00cae800344d210d6a00c800000106004c0901000068ea024000008eb18c9b0008003a002402 else if i<262 then 0x2816883b25d66b0031c0540000002c97000541d28000069809031d482e0980c01a0000830703c0005c008280010c405af4bb53bf00fd83801200180b0484014a06830c52400a547a03c195800790000 else if i<263 then 0x862bddb3b200000522aee169103c003b00098268300002817500120a8000800127000996313354a0e02600001e0241d060125815704c0005b8a056007fc1b000004cc130001502400a6ac006001702d1 else 0x1a103c701c53037a0e01950080728300cf2a094e497820000000002c0c156007aa0cb66a0200000c1401c1300000e000fd83220800020f20008f105c1d2100ba83a091800e5c00947400781e075b5
private def w264x277 (i : Nat) : Nat := if i<270 then if i<267 then if i<265 then 0xfa00000998380c101cb8e4d002ce6834a00343006c061c00000000000003400000105416b0501e0300ff361a0e7c0880f6f24000d4128cb60002000001ae5c15003606f1a0b82e3c2c00d61e001054 else if i<266 then 0x78c07dc57002a05548020c00002c020120d453e795d103c140740048008002d68c293320146400035bbc00aaa02b5c9e000df44052c00f00049ae4bbd46000001002a0008001000a3b1340300000000 else 0x821b2695c1d29bb00228042250708075000e44000100005614c7502380112801c578fde3379380004de830580079fc4eaeb77001405afc1001804ca702e9e680600780080106b800a8c8076000000019 else if i<268 then 0xb25a07980118a2a5a8a2baebc0040b883a0801203f82007d20baceb3001c96000781000431b655a87d000200c4038002000e0001adfe916b8604dc0a302a04eab358265c81cb02012c94000028b1a40e else if i<269 then 0x7720000000022002c00020031822c000f4002c8f0008f000f9813404c076000090077a75a038240d801300000a8000b02c00141b003c5c3f6058231e6e53900c000197d6253054040599e50164b5616 else 0x22080a0d1c3a9a7bf10060811c44000701bd81d4ada39c740fd00e0bbc00d58150021ce034007b60d080d6df2001c987c000000005b564e82c9078cb002c0c70003180dc1c0005f2000000380000000d else if i<273 then if i<271 then 0x2a058300042092541e00360a762b0eeb57021258400f3d33ecc1a064007af50a800006d961bc60d0048010160140005b4105800381e061c0005e20cb780bab400040206402181a0f81202000f00009 else if i<272 then 0x2a000817a8007c8003b0007e02b83046c00000f83e0b0000002b300000007ff1801c4fc1848800cdc14d000028000324e0181d301f616027104f0000000baf7f582dd003be001ae500000041918000 else 0x7106003b5400100f82c007807001409700002d20f740f4e01806c0ebd010002a05100098000af00b981ec07f00d8049df5efbe463f818800380000176d6600600000200c814c0038000016d50a048260 else if i<275 then if i<274 then 0xfbc000000a100000018f48000f83de6300fd03400000057136002ed0310b02380980000041a02284b80137e24000f20034375800603d807cc00eeb60020c16ffaee80000700005191535ea002009809b else 0x10258005c60000b0597c2b888905721e41618c13282d5c01bf401e802edd01c00b46c000080e1000e7800f180258c243be49903404141c3c273af337047d4bd008040031126007c17e3000f0859a03c0 else if i<276 then 0x9ceda002e018c00f800f01dde302adaeda919f4405c0006cea54400a01e0366c0b017d7a5732833a000bc4fc570000de82c0c832175c16649c016820000110281505fe0070221c4008800e0498018160 else 0x7e5da80990021020104000001e000222e007800050dd97a8000004030130028b0000070000f0059d010f801e02801c0246004e17d924000005a8484001a000120e02c0ee073a1a3e01685e000000000
private def w277x290 (i : Nat) : Nat := if i<283 then if i<280 then if i<278 then 0x6013b4f002ac1c2ee00079fdb04005000b01fe06440c03ad48740d0009f0035500c189e1c902c0e001dac158804400e004056c0000000001c8f801d681c02226007430201203e0146c100c1a0028815 else if i<279 then 0x2d03732a000010b02701401c41bb0320f0a7d5aa80780a0000000001097800a6a601001b0127e83c06038ee486207801d0030bd6000d81007480b1001a002805cda07658058960a700000280a2c00 else 0x7580301e5c6a60003ba0300e000064828150800e4c000014f70d8578180b4da100180d834048c1a03a970696007007041202e416401a702578ffc100038084013003200000048be14000e0014037ef6 else if i<281 then 0x9f40000280428005fc1800000e900700020500db06613400402f200f4a008532038ff23cc00024e0a01c0ded69ae3c0000120000018000280000074c000113006f4013d9f4a08143bc980fd82820369d else if i<282 then 0x26e003827380000000e589a04010001225001800064f027c00180000040a20c54009ec009f029a5fae0038a40046955eca0c1c1e07c0000147000000400090edd000688e6e0a000289403400ed028a8 else 0x9c01eb8008083d61d34098010002d1e181b03360073f300009022c0783a00016019000a116000100b000900016c7812eb4145815f5000000356c82af50012f0120002008800004800f2400ae0f36f008 else if i<286 then if i<284 then 0x50739002e04480004800afb00061972810102221b00160201405e20580000188006be60001498000f1b8402c007bc009000001c0005400e0000bf923a200005d80c201460000da3b6c6c00b4c09c8000 else if i<285 then 0x40042000000026b03015c6e60d013dd4ea006400168b70740f028076030c000c0e030a1040002000b36c078c100000058311024002cc9c01bb9ad0786830389c1302919b2415700ad00229b3000f00df else 0x4824300140502a061b0060a60000186658007640f80005b400c6000055800a4001822080000502be06f9ab700001710b96c00037b380975800971800e0208a820018807a4000e24000000033c01e000d else if i<288 then if i<287 then 0x78006b76d1ba2fc73c007000b48003bc00039e0003010014000000f148b48109023a0d5c9c003800eb87da40d5336cf5c1704520c016300ee0b8120038007000000002a02fe32960044006800002c07 else 0x780000007bbc006e69f00243208064ac88019203566c0c923752405801430280070000245e500002087ac006ac801968409003a00027700f3b054007c40c5e416b701e00005e49ac00277c027506520 else if i<289 then 0xf0000001305a419600000021c20260b83f603c07e34009bb4105107cd800be16028005027c00640002c0d06c0501e7f480137800099b80078b000000b8017000d4001c007c008c63e2940e00018602c0 else 0x454369030a480114b81b00000202e0000800001a0000001c14d22200241234400b1417d001d00b2276c00000c028015f000040000808080680000001050f4fefc000040d3e4002400b6b569381e3cc00
private def w290x303 (i : Nat) : Nat := if i<296 then if i<293 then if i<291 then 0x8153985ec888000034003e9e17c4001c007140aae41e00018b690070000521632dcbcf91607000f00c000024ccbae013c030540b3dd80a80008066000160d9a4003b3500000034002ae00dd5c00033e else if i<292 then 0x5389a848000014001fe3000001b800000000018000020032411197a80a8000123cc030602a02dca981e0000007022001fe0003e7064004200db83e007c00f1c1a9033505d52d0177d000072880f83e0 else 0x360058006d1801f40d05c40307e09e9bf010bbd80001ac4a010000500f0006ad8d600540000000480400641c5e86023804a80e05e800c1c0007c00010000004390120681598cc0002c1c6801d535c0 else if i<294 then 0xc00a072245f00e078001ee405d0317e80009dce0001b90036e4800d862f8383c0481e60980000000078091822c0020201c1ba540000010f0188c281dd0004c601f048ffd2eebd500237c0200000702a2 else if i<295 then 0x33dda180e819ec81e678320501200000abcd2705000002a0544005eb754a751000c805c000001f001b604ad1002c050005382e68001c3101b6839700000e3511002f38d0000146f2000600006c0012 else 0x2d40004ea006c00d82804e5c54b01e03000e265402c11202341481303120c01a202f4000005c3c0e0019a05e1f90005412ca0246205d40001200001303c657200107c048bc41be3100780ed1b2012964 else if i<299 then if i<297 then 0x9741eee7730000003800000000049dd3c00051167f3e0e96f894000c600f30be8b82d19c800283e00000000407c0033ccc0d04b4019f250640099006061c02c30001812dd96f5ac194e81f8a6d130015 else if i<298 then 0xb824b01e020000105b36882206000003e254ff60400fc7fef707f200001cb0260f75eb003a08298e03180e0c080400b069c00601598100000000100e20380afb898a5120341f5176005f4f181fb0c400 else 0x6982b008185ce0000a0a03c0b819ee02e3185d73dc18000000480d781e503ec001c18000000001700360e9980060062c275d800026400003c002c06049e807800881400029ac001ff000373636ee85e else if i<301 then if i<300 then 0x180afafcb4402b5c004800b000e00480d029c6036674df694800083ec092a5fe02a0a17dd7019d58314a3a31881604001a90020e9220ccc0097d9300260008000b017000007a060b3ba29800090000 else 0x7c06063b60000090043eba40b83a001d9f018c037380064de07820c4c3787483c75a09000a29b047000006bda80f7b7bc0d059201318000180f140d58068fa01700000ff80700060a03a0c000e000c0 else if i<302 then 0x7064501012058c1000001d4a8000107000cd22a01400000000d020c025f201be0e8000f9ee2418120031c00012b47a004c130440818ec002c1d6b1f002a20047400000005c0003c00001e044000a0000 else 0x88220d19e003c0d0006000013a640596fce6a220a541eb820000323bcc004800203940801c600221001201a97859d000001201c0e382209b1a8281fce3c007e0254901058c00000e043374000920501e
private def w303x315 (i : Nat) : Nat := if i<309 then if i<306 then if i<304 then 0x5813d003c00212053e20b5e4b05d40dec16ec4cc00000609351353205800b01180000f302a05b800c839fa1406e0000301a05b40c000c0e025fe8015a3409379c0c01ccbd0400000000141a06df781ac else if i<305 then 0x5c1200311a1ea00266000200eaa200328004c12f30007cb7600337582807ec1b182200241788003c01b3102e0418004834010b6884414003e02817c8b4a5a30c0002db0382086380d67b3880c0b3c00 else 0x100013813c90019f0004901ede800f60c4a0026300240b648061eec039200670019dae04ec5831ad001608d800000e002885980007f01c050008740f0000007b7f024030028606000f5a20a4b20b0240 else if i<307 then 0x28011f3400003c33000007808700006b01e2f3bdf01ef013380300d8580003910534006e70004c1d0034aea80800048a00005ec00c740b35c110522e07120082800141bbc415014be0037dfc5c047815 else if i<308 then 0x2dc0b800064bc9021e00472300000a81e001800d00156f8080000678166f00c00701503c0f0346892c00000000761ca56a5102e0d0016a080090001000003b0abcfcc880d20339c0d80100001c60120 else 0x4382383ee5f103000d583202d8000101b6d82a000c07e038775d6e065c0c84007804038000002e01541e000001805103c1a05fc901c11f81d5683a0b014e4c20f00c00070194ebd1008070228b02c1a else if i<312 then if i<310 then 0x9b400000111e4000581dc81f6000080000200a8e0144007ac0001a001bc00000b048018e8d78c589cd6cf0033f8fc00cce43781ab02160000a86f00f882e04040f0017200100902f968196111406f3e0 else if i<311 then 0x40f2000009ed800c00002801d37b00781c0d000800220012c048000deb1084bc000324c00a0f800004be90005a01f8003f60981eb00d1d01c0c1c56af8004c0014002e206688b00e000380e925203559 else 0xf031ed01a0f0247a4257c819cd88a0e24000003174520b480a0280038380f8d401eb204000482b80ea741002e0000408bf09070170018000100b8258713ba05c80ca63200008000400415deb40078800 else if i<313 then 0x5c00c00010140c00120d245205720002c006e331d1f208114d84005b662a31c70132090009051faaac1e00b8a58000ff00c002a202be00700e05c175b12f0180098253658040241e003402801758ae0 else if i<314 then 0xfa01000417daec00ee8001d8000381c4827e44a3b068006800d3801e9801c00010a517d074005ea27076e8b7c06ca809d03abcc018180007380060240552a0001c0c0c04080009c3094bac040000 else 0x1403fab04c0c044000081216fc000000a80a000240db00207b3f0001e5001913ee09540a82800390000001e8d1b30589dbbac00440420009001b605dd200000003986bc982801b01d60880115857d
private def w315x328 (i : Nat) : Nat := if i<321 then if i<318 then if i<316 then 0x11f8000001707f013003df001a000379ffc00d8000ba60002c08634006001558000a8048e80000440f903e006dc15818705c07002c10000e1001f40320bac0001d8d000000000085c00d830092800 else if i<317 then 0x282e4fbc0143f0001800000014061a0fcc8291051f304973703e9064b10033e00160cbea0f36e0bf0a006400002770000090002034143a8110372530000001c7024146c0116a803d0240b0000fb3de else 0x7006b19d0001c066e9a00038004000018ae90380b3808c900b7074000c00002c07801d681800000099092bd5e046f2a029800747c00013060c006944b448000000010164010188130302200010005815 else if i<319 then 0xe82c00012002200e9c00000e4631c0bcf6a000f7a00007804001000b04a061817981c0a8000900000780f03c0be000098406a6c002be8408000f026a5400083980525600402000000681ee0752063000 else if i<320 then 0xc381200269d307a02c1e000600000007d000380e8640f04f495e52f4d6d902d60c701800008e03d2a018006180000180780200d221809eb2c1700011c50d6a812dd6dc007800aad6b000c004eeaa0400 else 0xa003edad83ce3b3786d40030120aae422cc400700d238a08d2a0074a00037a03021016c05801201c11483e007cc031b83d4c003001f003ce0001660000a822cd00007801c024169005e000007a400 else if i<324 then if i<322 then 0xb616000c1586c080000d900144000d00124b00ec0008000300c0080603980000011800044dd1000a01880003e0034020028018bc4ce30052400e321e7f003b8000d80009381f0030088287001fef6804 else if i<323 then 0x28d92000e03b4130240000360f6c1cc6c17603409ec06102e071e6003c1981c000480801806c01a101c017801748c13bfa170216035e20b835d1cc85000c00283503c001000dc801302c000641b00000 else 0x2c923e8004720018003801530017682f2201a6603f5003a00008b05a200036b0000c000000388057bc0022d7002146801e00053002c0481c58559600000fa500c8000000ac4e808051600040003400 else if i<326 then if i<325 then 0xc64096030c048e002c009800b003c0c9e006836000165000006c01fcbbb807e60ea20006100c8120683000001690000c5e6c0780d0026002400602c0fb6cc1000dc78000819c04c01f080002800eab20 else 0x400179d0099834098300509cf5b000009c0a030b0000006da00240005c021e2330001401000000008d81c02d99a71a0182a09ac14580a3e0118019e0058108480005966001f27814000402980000503b else if i<327 then 0xa6c1000160c801eff40ff33c007874b78a01d815002a5a0098001000181310016db800b800ff6c00000006818ac1e80330107012002fb6072a000447a881400060043d1902600039650012c01a076253 else 0x5000dff2aba277206620055c0526c00bc000001aca968f001090335181b604c20f4817f8009c8295400c903cc0a001beef6158100000ff014000000067c0cd8b009f80500001008004b40000016026c0
private def w328x340 (i : Nat) : Nat := if i<334 then if i<331 then if i<329 then 0x3402801e575dd403600340dd6c180012f003fc20000dc00a0400ba800001525cd4801000498c000001f06400b900060a20000100033f0031f7117c010000038ec4c1c078121d417002600000000401 else if i<330 then 0x76b817a2d02abbf000400000f01e00036c8cebe20000003311f41a002408c007c68a0b8311ee8077e420f01a0a00940300cf886cc8015a0006b035e003c002c00c1c0fe00c00282400120c036001c0f else 0x45f4083805016070014002a088000001fb00111d80002820004640948a000320f40019001806800568090000077c8b05024008000300901420a800000000effc8ad7c05d86006c0043c00003da0140c else if i<332 then 0x3019701aa0000c000d4491ec3fee064000ac0100ae3f02ba07b406e02899001b00379081a087be07ac1a283b8be320040c0c17b7d02d4f43a00001700178aa36f0506202f00dcc0d05400002fe00160 else if i<333 then 0x40070033a0024028400180140234618004003da000190001ca01525d9c000040a81e00180b003a00080004f2d67c00e09e0079d400000f80000801f05c1100240d02bd1e4044ccd8959bcbfd4a05002 else 0xc010c026284d007001428601157dd4f8120072c0380126dd6b05ede6111b00240059c9a70004780f04000625a0ef804a02a02fb9b00da070280e371c58380aa000e0160000008901dcbc033800ba8c05 else if i<337 then if i<335 then 0x200e8f84d001120000118000002210601802c00228000001d682a0c00d4025fe044405e3a744a80202c2001ac00000600602de9e92f8050300be81b19684c7d3004015068091831610004f0019f7460 else if i<336 then 0x2834ed800001c406000000815300003801ffac00a1c0064511d6f101580a49ff230130ba9800341c000006ec310024065c000000037dcbb00b39000000000b4e960011002680001a02e40cfd8000001e else 0xdcd244000360074fd014000700e00000f637b425780493b002990668500c003e000380864d0120380388120fea20c83408100d5e4000001af2c00c815e03c120032053406580120206978091581a0 else if i<338 then 0x40e070020001c0018ab8140978100000850019a00c030275e8220401e09000005240050050624c0750006b322bc00ce00001413035609c00700000202c03034f5f800c80000000e034c00281310220 else if i<339 then 0x320d80000561a018000200000309043c0980150ed6f0201f0000ce706004743020f6ac405000c95000c0580000220d94120241803c17021c003010000008bca03481c0424157e60bd6600171f00015 else 0x4f4000284ddf249680005b9ea0000000000000005001cd8320a000cf981804c1c02b40c03a0003e0c02a00000f054f0064090000ea45c00002f16c40c53350036602418a4480ad810280000020cc032b
private def w340x353 (i : Nat) : Nat := if i<346 then if i<343 then if i<341 then 0x4a280600f00a0070176007f40dc00d60fc05839c068075d3f64822079a9d0016000c000764000201b80c08832303ee3bd48504000047e0010033001248007040da601e9f825fd6448700400012028000 else if i<342 then 0x340d3b413031bd01c45000004940007d2001880f46de02ca022000001590340000002280060380d5c16e0001cb0c002817dd82a0c816c1300003482bc4009801c6161e980001a7200801700e1d3800e else 0xea2a41dde40000067800440a08bb2091373303a05c000fadf4a801c01960720000000e0341022c0037400030a4b000094c0a02faa01c17a20002800001f40dade0068020000002f407fea09001a00000 else if i<344 then 0x10317064139840017220a010e038f307800bc1a0ef408c34e06800002920248b5fff7325640a459d00acf9287a580000015d003f007ccb04720cf5b30001d00000d9501280e878001064100440dd5410 else if i<345 then 0x2647704920f80a00028050480bbb6c003090040000103c1b5a7803c00000100cd0338000000ceca0bdc10ddc19003f607b0d0160089c13f00020000005e77500870000000c75281206800040c0400010 else 0x883e05f40001800001e0d8200c000d0000028c00452a034c1db941a05d60003a0b7ba06a40bff78e03c0000014c8000be8a00006006b0638000a800372edf05b0077dc000080d901bbe1e0d0220683f3 else if i<349 then if i<347 then 0x2000e00140b81f04801ce82e581c180000b02bf8794090700062400063df000dd01800fef7200004005c026f40000009b003a00173100a04c11564008f5f9983a4888003723006c151023048320001cc else if i<348 then 0x67903c84564004f9a4840c141600260d000191030003ad5302f9f81604940b00000682a810faf00320b8000758e0b001b00010a076f043beb9540d992705bb5003c8102249000000000001c005405 else 0x4dc0078019b000c0155f5b1eac808e8780078010baf32bfba0c856d61a550014978200020000400300321a80002825000177ef40ec9c007f41b00000006c08a0a0f00e00340004c0d05405001c29039c else if i<351 then if i<350 then 0x4c1ad800b1fa6080071003aa005aeb000417b9e965f2010115e6b719c00c01e02800003c1902000001cc4837106f58b82003b36804c00f8000e8000edd80be700002a601403002bb00000002ffa3400 else 0x571c0d000e0010c8808006000024730000001c00850006b413003c001c087826005800114c003800e830005ce00000049b9939c00081da03c084e41cb001723f2db800e00cc050014b00003f00008020 else if i<352 then 0x2400080001b26707bc0702b530100cc8170009e382b1070c0ce00001f52602d8f01e035005003b0e61e000260d46203fd866101cc019710120182250680006c0000166d41ebf66d802c000142002c10 else 0x7418782002fc182b40a1b40400015050652b00f00009eb8206001e020007801e000002801700806069070452858000d00006fe4007080000e000569d36f30032bda00302c01f83de0640000400
private def w353x365 (i : Nat) : Nat := if i<359 then if i<356 then if i<354 then 0xd801800000000f2c034500007d801302e46a801f10000980190000a55fe845e83002d8e000d070400041ab8220014190000085e8358fc00300b0180004400e82a0482c0248750081ee63caf0afd805a7 else if i<355 then 0x8c169328098b942c13def4f490021aa83a075011583c080fce8000b9b800003603800d031a3d80f65daa731aed01c00003eb0024c0001903dbf4b400182a0f8000080402801edac0ee50002a2e9773c1 else 0x1a00012901bc003549a82e00000000c1b900006ac0a07403302e00000050ab49800090000043f800000000d951800002f1d8bf400000600002c51101a07af01d0022a781f003b8a41c00015e7a03c1 else if i<357 then 0x90180000120001602c0002d320001e00203a00000028001d29e00001032048120e01ba603c0b4fc703c1c6254e002beb801666c00580082e1e0000003a1330023caac1000000f1ba0df27f00177711c0 else if i<358 then 0x2c01044000c4600401f480a0c0100940400224000072047b744c003998002002db41c00620514197f40000000596a0b4c000400025baa0452003813101afa818037ae0000001a06d83000c801200120 else 0x3800089c11a485c5830a4201e58f006ad1f01c19f000807caf07014001410024005c60a80010000202002002c8e64002000000019f000006c0dabc0d00011008003001802ac0700004812065d7a0329d else if i<362 then if i<360 then 0x480306c0b0381ccd3c0068a4e54a0050d9073000653399bf4880008e73da9376f32800501301c00b2ee0b8000b0329003400000014dda18011ec8190280002cb7eb259001c8001b92e1ad06cc948000 else if i<361 then 0x780009501170000104000673c0341ee81a050073a834006000025cb0300a1440d628090026cf0000663d9c03a04b1230030a0001d80ceab0000700044000098399f354000001045c8007200036e else 0x79000b01b6ae000048004ebe0a401678000601209a81101760f000e0020c02c080f07a32662500fd001c06f971b4500d5000027e0f400038350501ce04ebc00128171600001a786e0e6b801005c5b860 else if i<363 then 0x3000a000110001c05800120000641a8681a6fc1da825208156c027962ec09c014373604eee0001e03e0ea064eac02e0138150020086eb40001628802442a001cdd00041c880c82e4088c6c5a4021800a else if i<364 then 0xf36000001161017bdc120001a2b800cf00607b1500bd40000b4e480042e057c0073720002dfa8006e14009a66a003fb8c81ba481f2ccfe4538da2d600000000800200a5c5d4007000a00142681e0034d else 0x1dcc0480f18000a452b9037b009880000901815080e702800f0280900a20000000200b022f00002102ce8c40500360f001b589c0fdc02e4c170009db8a3d01a7bd80007b26678000d016ba00a079e80
private def w365x378 (i : Nat) : Nat := if i<371 then if i<368 then if i<366 then 0x781e0a54079c812c9a2bf6c1f3b560a0c1f500001ac0058128a02191e97b034000106000f6305d6af02420700019580048127017c582a402c0b010f10f4a202b224300005818f10094f000f001ea801b else if i<367 then 0xfbf210a9bbb6c02b0819003e05140c47c40c2c12277801532058150b16ad03a35cdec0049026035f0000000f60053c0a01922dc00000682640c600675833402c00602df560006000005b573880002003 else 0x4c0d02411042e0d0b93053008ffcaa6c0e900834e800d806d3e47b03414b04001031e0d4040436c04c0038000e2ec102620b5c0502c1df016a0041d1460001b280180603b9c04013001a00001e02d2a else if i<369 then 0x1e8800020c13dc01d44400c9c005a03b4bee000260382600011200360e82c0038000000d00182052a000140a3bd004d11bfe80003a0bdf007800002060501899ac00430008041d000f509d40 else if i<370 then 0x6d870400f071a7bbc00daac004c00b0000546d200000e00120028025400d15c402800e830e3e5c06001b00021f301c02410dc80fb14e08b0584d76cb8015b000ac7b32380001014441c005801e28004 else 0x4e80260800032000000080e5b6a00002e500394a7c81183a61000001c1a0809adac0103803000053faa04822c003e0c8000680145800e0001505c00a8080062e94441c002e0eb81d35a63051db001c0 else if i<374 then if i<372 then 0x4a7d30001a1801d202d8b0220b01ad7ec013c500481e00007fb3360000000b00de273e300009ff43a02222e18400221d002250800d81a018c630506000241a000000000f819b0701c002600016005c00 else if i<373 then 0x1807f000ca6a41acc607d800800025b9e34ed40085f004ab24401f58fb9b0030ce8397030000001105c0033400003a00701100c60d8043002525820a001800000c626f00001a0000005f8e060ddd8500 else 0xd01006a8078cd60003ce5998000fd87021d000000104004814000000164039000d80e0b6f970481f402b1f81205018008155014c0a6507180120640c4e250800d500117a3780dd80006340b81c003013 else if i<376 then if i<375 then 0xc600954fa6074be980b0a0009e7806000170000070815b6af69800900004e3b8f9810807400a9e402a01679809e000d8038f001606e0850000000e200012000120000c0002e6100c006810c0014f0c00 else 0xb00200039100800c0020e813c6b8008ec1225aa58c802002410345003227502c001243000000000000000ad460a71bdaebc0040f67616b00000000d2000004ac125080c0000600000d00206de6088489 else if i<377 then 0x51cabc6000884e30000868017f800e9f1403301b01a7b057c90000dcb55e0001406680c14000300329c00f000046e51d038006e380601f04d040100406fe0043dc3fcc60000b0571eb740083da000e00 else 0x1e3c000001d7800005c0b990000032006e4e0a6a2065140324002fc00679460682034000012018118fb41f245605e40e00b8ec3000d028090330e0ed4070001d1c05e68fa83ceab73b7e280d96cf
private def w378x391 (i : Nat) : Nat := if i<384 then if i<381 then if i<379 then 0x4524001a002c1b6ac3d02a450619306800112aa5e800003a000000e5c1930328b41a605800070604480630010001c07001a5c0160251305a80028065816c042c5000105f0069f84004c1f2d406c3054 else if i<380 then 0xa96a0001c007e4c00000062a008620000080101355c0000252d80000001e00000ae7bd0442015666003e05000038002026176014800240a452c0000a02400001c204440048108881b728c000197f7c18 else 0x8824903411e50000004000140e0000043650038debb002a88200000010a24709d066b5050af000006824002f510039b3000003000de5f138260472fc780074e7f000c0d5819a05c1545000a038000000 else if i<382 then 0x8802001401101800201200013602a1700160141f057800236080017ecc0368120047ec0006063b830481f00ee0e9c001e40d0440a065ced03ac00612d00115f400d340004c4006e3a8b8000372001880 else if i<383 then 0x11cdc0524e6641c583f6c02ff04c602b6a67a813dfbce00260235730140000180182d3000009800096c10b3400023d10397658000f00b800c0002814032c01688ed811100140524c070000a8015851af else 0x1ec48312f59e36214a06c0e074000000805800c02e0402a070002701e029c0529040ff36000c0b00817182c007c0d00001f3f4497e47c44e0003b03826f04c00f0320480e90001e000000009ad8034 else if i<387 then if i<385 then 0xa0080369c500260d00000001d053ace7d387001a050200101c0001a7b00806bc00016a079c0c57e0000c2f900087966002e0005400130040180c400003400000006a80507eaa0cc36cdc00028a000140 else if i<386 then 0x1949014091024000017b824d018c401811a800d782c0b01236000600280a367ef014904000f9400200050001a0000000120d3994de2006641b0562503d80e80e0400040640067c007035300142ee4c0 else 0x39142c00000239880160033cd001800016000800cd800034020000030000800b5d80e93060000100108000000047e0050175b815ecc000000c000df06bf101c13fa59802400c0880076402b934e00ad else if i<389 then if i<388 then 0x1003022c4d9c00c0001e00800001a000110157b77bc00380403c1807a2002cf7dcc9400000044000001601c2204817165d93814009c1e05cf56800304abac91600000f054002886c04013b940cdc2d5 else 0xd83130744003000e001900062f2f2e077c018f0c00100000001056075000000110300c000008e8065800070380a0014c80c0008000001a06400eb40002a7a5800c0000b00000000088a8009340ee87e0 else if i<390 then 0x63c068480074bb01c08000a8003769000006aef2026d002000000a300973fba800004288044001e07164001001f25202d9d0493c564c0ba4000000200221012b2002800026dcb40004815270c530417 else 0x239dc1c40002800000000038e8d41000019000093026dc3800074003029cf420005c07053e00540011c00000473e8096680000200183026dc1c02975d00005ce896bc00b74285818cc000c856fb80131
private def w391x404 (i : Nat) : Nat := if i<397 then if i<394 then if i<392 then 0x9835978e69ea6e040280044a073800003e0a000006c0000320c7c0000ebc7941f048007ec0c7d418073fba03a0000a0fbf4020000e81c0e80107801450340ed41603b80080a00178498132b01ea032a1 else if i<393 then 0xc3c1ba6e2a066765b72c0600034ae0182ac841936781ef8000127c3f7440047343813102400281609aa7dc02fa02004e000ae0c40026e00259a21db600000e01e404f5d001a005c00000a30000000360 else 0x285d800004800003013001f625205816003800040030007034cae1829c0024000280003e600000301c098c1401ec2c808030005a4a6000240af1e306c001c40b001df07400a7800ad5200022e00147 else if i<395 then 0xf840a600c0800003f0120012007680ec42b2200b8001a0004002c00001603f84001620103c03800001cab00ca203000200003d4000018c001670001178007d80001f000000d00734e002c0b787800060 else if i<396 then 0x4340c066ec0172b9029b883af00ac6003f1bac0f4641c00012881b430300d801a0666000000a8e2000400001a3000d1d01666a40007b266000005f1372a002f0a0e000000cfbd01ce63810b01a902800 else 0xd60875a406e0a02009b8014d0c00a600bd80a0f70a0649ec00160c8200bcb37aac000080021816003cf03540002f3d140d7ff80648000800f001791d01e03003c800b40200980160438328000b7403 else if i<400 then if i<398 then 0xf580058bc378010a700c06dc065cc0b740000006880f317d8f02db803c1a9001302c1c037b700003802cc06d9636000d9b10341cb0157800417b801c18c1d06c00c394b0027206801047201862e04c12 else if i<399 then 0x17ae000eef3b962f411594006000ed441f00340072ec64a8100331b6793a83a00020b18400100002e9a0da7403f80ee5226cfe6102e9601ceeba54d9e5400000003c14002200494476ca7d6400 else 0x1024062d2e70000b6c0e03c1a021ee043440001634702c50205c00fff8e62d400b81800000d902c0000c00000014aacbd8a01d78a001a638e800401c235c0031c3037a025400057208f81bd033703be0 else if i<402 then if i<401 then 0xd44002800a1b7530020fc5985530001014004800b000d0696390018033c0e11652000003400204047180086c010b8aa03a0015ec0df408af40f01800f9016000dce84000727000092f0303066f928100 else 0xc8013280090006000000b83600000907fa0037c098142cf0009801a901206d2c0049a0178151c41b06fa4c800f9800000000001200216805360c80019816c001800000000301500025200055880a00ef else if i<403 then 0x157201b880120101a0006f0001700000a800b0001a00011bf3e0750e0683a7084006bc0012f808841c0004c02c004a8ac8b3c00701be000f5ed2004ce003c00e827c0080670000055a000000eeb5b else 0x3760f23a5ae01f0280020160001fd001660f89d01ea718814f6c0008000000c0001800680a04c0088000394000000a183c0
private def w202x404 (i : Nat) : Nat := if i<303 then if i<252 then if i<227 then if i<214 then w202x214 i else w214x227 i else if i<239 then w227x239 i else w239x252 i else if i<277 then if i<264 then w252x264 i else w264x277 i else if i<290 then w277x290 i else w290x303 i else if i<353 then if i<328 then if i<315 then w303x315 i else w315x328 i else if i<340 then w328x340 i else w340x353 i else if i<378 then if i<365 then w353x365 i else w365x378 i else if i<391 then w378x391 i else w391x404 i
private def w0x404 (i : Nat) : Nat := if i<202 then w0x202 i else w202x404 i
private def word (i : Nat) : Nat := w0x404 i
private def cell (i : Nat) : Nat := (word (i/128) >>> (5*(i%128)))%32
def keep (p : Nat) : Bool :=
  (cell (0+((p*778336783)%1000000007)%17221) ^^^ cell (17221+((p*22341340)%1000000009)%17221) ^^^ cell (34442+((p*146625205)%998244353)%17221)) == p%31+1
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
  if PP77Admissibility.keep p then false else
  PP77Admissibility.extended p || Core243Event.fermatReject 128 p 2 || Core243Event.fermatReject 128 p 3

theorem excludesComposite_sound {p : Nat} (h : excludesComposite p=true) : ¬p.Prime := by
  unfold excludesComposite at h
  split at h
  · exact PP77Admissibility.trial_sound (by assumption)
  · split at h
    · cases h
    · simp only [Bool.or_eq_true] at h
      rcases h with (ha|hb)|hc
      · exact PP77Admissibility.extended_sound ha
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
def multFloor (s : Node) (p : Nat) : Nat :=
  (((factors (!s.parts.isEmpty)).filter (fun k=> !parentReject (2*k*p-1))).foldr min 23)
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
  apply default_lo
  intro x hx
  have h := (List.mem_filter.mp hx).1
  cases he : (!s.parts.isEmpty) <;> simp [factors,he] at h <;> omega

private theorem mult_max (s : Node) (p : Nat) : multFloor s p ≤ 23 := default_hi _
private theorem first_le {s : Node} {p k : Nat} (mem : k∈factors (!s.parts.isEmpty))
    (h : parentReject (2*k*p-1)=false) : multFloor s p ≤ k :=
  item_hi _ (List.mem_filter.mpr ⟨mem, by simp [h]⟩)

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

theorem lift_upper (p y : Nat) : liftHeight p y ≤ 2*p+1 := by
  unfold liftHeight
  have h:=quotient_le p y
  omega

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

private def B0 : Cache := (row 16381 55 [11,43,47] (row 15493 35 [7] (row 13301 38 [10] (row 10471 40 [11,33] (row 10433 45 [10,24,28,32,40,42] (leaf 10181 34 [10]) .nil) (row 10651 30 [11] (leaf 10631 50 [10]) (leaf 11467 35 []))) (leaf 14207 43 [2,6,8,20,30])) (row 15583 52 [7,31] .nil (leaf 15607 51 [5]))) (row 22889 41 [] (row 18047 36 [4,10,16,22,26,28] (row 17263 42 [7] .nil (row 18013 43 [3] .nil (leaf 18021 21 [3,5,6,14,15,17,18]))) (row 18793 47 [3] (leaf 18429 17 [1,7]) (row 20821 36 [1,3] .nil (leaf 20831 31 [14])))) (row 24571 45 [5,23,35] (leaf 23371 42 [5,19,41]) (row 27787 29 [] (row 27023 29 [10,14] (row 24573 18 [3,16] .nil (leaf 27011 30 [10])) (leaf 27077 33 [14])) (row 28351 27 [1,7] (row 27823 28 [23] .nil (leaf 28157 30 [12,14,20])) .nil)))))
private def B1 : Cache := (row 9397 44 [1,9] (row 6143 53 [2,8,12,14,38,42] (row 6007 49 [13,29] (row 5843 38 [2,4,6,10,12,34,38] (row 4699 44 [1,3,15] (row 4513 40 [] (leaf 2927 33 [4,32]) (leaf 4603 49 [])) .nil) (leaf 5969 44 [28,36])) (leaf 6091 45 [5,11,19,23,29,43])) (row 8191 46 [1,5,7,37,41] (row 7103 41 [2,4,34,40] (leaf 6791 41 [22]) (leaf 7747 36 [1,13])) (row 9007 39 [1,13,25] .nil (leaf 9011 31 [6,18])))) B0)
private def B2 : Cache := (row 2867 37 [2,6,14,18,20,32] (row 127 55 [25] (row 37 54 [1] (row 1 58 [1,2,3,5,7,13,17,19,31] .nil (leaf 3 49 [1,2,3,4,6,7,11,18,34,38,43])) (row 47 52 [4,14] .nil (row 61 55 [3,5,9,13,17,19,25,39] .nil (leaf 111 30 [2,3,6,7,21,22,23,26,29])))) (row 443 46 [6,10,34] (row 283 57 [11,55] (row 141 28 [1,2,7,10,11,13] .nil (leaf 183 29 [4,11,22])) (leaf 381 18 [1,2,7,9,11,17])) (row 1151 47 [2,10] (row 563 41 [2,4,14,16,18,20] (leaf 487 55 [5,29]) (row 751 51 [3,13,21,31,39] .nil (row 887 31 [2,6,10,12,22,24] (row 849 28 [1,3,16,21] (leaf 761 35 [22,30]) .nil) (leaf 1097 42 [4,6,10,14,16,38])))) (row 1951 49 [3,7,11,17,21,23,27,29,33] (row 1697 42 [8,14,26] (row 1523 46 [2,14,24] (leaf 1461 25 [2,5,6]) .nil) (leaf 1739 35 [4,8,16])) (row 2251 50 [5] .nil (leaf 2257 38 [1,5])))))) B1)
private def B3 : Cache := (row 56821 46 [7,9,19,25,27,45] (row 35941 44 [1,7,13,15,17,23,35] (row 31231 44 [] .nil (row 34343 28 [] .nil (leaf 35767 23 []))) (row 40589 29 [4,12,28] (row 37591 41 [1,7,13,23,29,41] (leaf 36857 33 [4,10,12,18,28,30]) (leaf 39903 16 [3,16])) (row 56261 27 [] (row 46831 36 [13,19] (row 45811 44 [1,7,11,21,37] (row 41689 24 [9,21] .nil (leaf 42587 28 [2,10,22,24])) (row 46821 21 [19] (leaf 46749 19 [1,8,9,13]) .nil)) (row 48767 38 [6,26] .nil (leaf 49143 19 [3]))) (row 56701 33 [5] (row 56351 40 [] .nil (leaf 56379 19 [1,19])) (leaf 56767 28 [5,9]))))) (row 72031 37 [1,37] (row 71501 29 [6,14] (row 61849 41 [] (leaf 56827 40 [17]) (row 70211 31 [2,10,26] (leaf 62789 29 [8,12]) .nil)) (leaf 71881 44 [9,25])) (row 92903 33 [10,12,14,22,28] (row 75181 37 [5,7,19,31] (row 72223 29 [23] (leaf 72187 31 [9]) (leaf 73713 22 [6,7,11,12,15,22])) (row 83287 31 [29] (leaf 79759 21 [19]) .nil)) (row 103517 31 [28] (row 93487 40 [] (leaf 92957 38 [6,18,26,30]) (row 95377 44 [1] (row 93497 32 [2,6,22] .nil (leaf 93693 19 [2,3,7,12,14])) .nil)) (row 113647 39 [] (row 112757 32 [8,20,22,32] (leaf 103577 27 [4,12,14,22]) .nil) (row 125369 37 [4,16,24,28] .nil (leaf 125651 25 [])))))))
private def B4 : Cache := (row 249727 36 [9,13] (row 150343 40 [3] (row 144061 44 [37] (row 137821 47 [1,3,25] (leaf 137311 33 [9,25,29]) (row 139319 32 [4,12,32] .nil (leaf 140407 25 [5]))) (row 144167 39 [4,6,16,34] (leaf 144103 34 [7,11]) (row 144383 27 [2,8,10,22] .nil (leaf 146203 34 [11])))) (row 212533 29 [7] (row 194911 45 [7,25,37] (row 170311 29 [13,23] (leaf 159329 32 [28]) (row 187003 29 [7,23] .nil (leaf 190753 35 [23]))) (row 196583 39 [4,12,24,36] (leaf 195071 34 [6,22]) .nil)) (row 225367 36 [13,21] (row 222259 41 [1,3,25,31,37] (row 215643 14 [2,7,8] (leaf 215519 27 [20]) (leaf 220853 27 [2,6,10,24])) .nil) (row 227291 35 [] (leaf 225527 35 [10]) (leaf 247777 37 [5,25]))))) (row 274621 33 [3,9] (row 262111 47 [1,21,31] (row 251267 36 [22,30] (leaf 251021 23 []) .nil) .nil) (row 288721 32 [5] (row 280843 30 [23] (row 275641 37 [1,21,37] (leaf 274667 23 [2,14]) (leaf 280783 29 [15])) (row 285877 34 [29] .nil (row 286639 27 [1,3,13,25] .nil (leaf 288383 25 [2,20,24])))) (row 319177 33 [9] (row 288767 32 [12,22,28] (leaf 288751 40 [35]) (row 303067 29 [9] .nil (leaf 310451 29 []))) (row 333841 27 [5,17] (row 333259 27 [3] (leaf 325733 34 [4,22,24]) .nil) (row 364109 30 [8,12] (leaf 340693 27 [3,15,19]) .nil))))))
private def B5 : Cache := (row 131071 50 [5,9,19,23,45,49] B3 B4)
private def B6 : Cache := (row 524221 43 [19,27] (row 453631 33 [15,25] (row 393143 39 [28,34] (row 374771 28 [] (row 374723 32 [6,12,18,24] (row 373951 26 [] (row 366973 34 [7,23,31] .nil (leaf 371551 28 [7,13,15])) (leaf 373987 45 [5,9])) .nil) (row 384977 39 [8,12,16,24] (leaf 374783 24 [4,6,22]) .nil)) (row 434431 33 [29] (row 431009 34 [4,24] (row 393213 25 [10,18,19] .nil (leaf 414251 23 [14,22])) (leaf 432183 31 [3,14,23])) (row 441659 27 [8] .nil (row 444517 36 [] .nil (row 451029 19 [5,9,16] (leaf 445183 30 []) .nil))))) (row 499423 37 [7] .nil (row 499711 40 [7,27,31,33] (row 499651 31 [13,17,25,27,29] .nil (leaf 499657 26 [9])) .nil))) (row 524287 47 [1,5,29] .nil (row 573151 20 [7,9,11,15,17] (row 551281 39 [9] .nil (leaf 552133 41 [7,11])) (row 576703 28 [23] (row 576571 34 [13] (leaf 573277 23 [5,13]) (leaf 576671 29 [26])) (row 577459 38 [13,23,37] .nil (leaf 577531 25 [1]))))))
private def B7 : Cache := (row 780161 33 [2,6,30] (row 762889 37 [5,7,13,23] (row 637033 41 [23] (row 606097 40 [13,25] (row 589711 29 [1,9] (leaf 584581 42 [21,29]) .nil) .nil) (row 732401 34 [2,14,18] (row 667729 31 [1,9,15,17] (row 638731 26 [1,3,9,25] .nil (leaf 666481 22 [17])) (leaf 728171 27 [2,26])) (row 747871 30 [15,29] (leaf 742061 26 [2,6,22]) (leaf 749543 31 [6,14,24,30])))) (row 770047 42 [17,21] (leaf 769907 31 [2,8,12,14,16,20]) .nil)) (row 862457 34 [16] (row 786271 42 [11,17,25] (leaf 780287 41 [8,18,32]) (row 786431 35 [] (leaf 786333 31 [7,15,22]) (row 823847 23 [10,16] (leaf 811361 26 []) .nil))) (row 909151 40 [19,25,33] (row 902081 28 [2,22] (row 864727 32 [29] (row 862571 24 [2,18] .nil (leaf 864401 20 [10])) (leaf 883271 28 [26])) (leaf 909127 31 [21])) (row 1040257 36 [17] (row 909247 36 [9,29] .nil (leaf 999241 41 [5,9])) .nil))))
private def B8 : Cache := (row 579583 49 [3,11,27] B6 B7)
private def B9 : Cache := (row 366427 34 [5] B5 B8)
private def B10 : Cache := (row 28411 43 [1,5,21,37] B2 B9)
private def B11 : Cache := (row 1738469 36 [4,32] (row 1572607 48 [13] (row 1329817 26 [] (row 1291417 25 [13] (row 1277179 32 [] (leaf 1270081 22 [11,17]) .nil) (row 1324991 29 [] (leaf 1302649 33 [15,29]) .nil)) (row 1350137 30 [] (row 1335457 39 [21] (leaf 1335317 34 []) .nil) (row 1467857 31 [14,18,20] (row 1456309 24 [1] .nil (leaf 1465201 27 [1,3,19,25])) (row 1498831 30 [5,7,21] (leaf 1484711 19 [2,6,14,18]) .nil)))) (row 1699981 36 [1,5,15,21,25] (row 1653569 30 [28] (row 1572861 21 [1,9,11,19] (leaf 1572663 20 [20]) (leaf 1647671 21 [])) (row 1689227 25 [16] .nil (leaf 1695007 20 [5,9]))) (row 1723753 36 [] .nil (leaf 1732279 23 [3])))) (row 1994623 37 [7,11] (row 1814431 31 [11,17] (row 1778071 32 [5,7,29] (row 1766777 31 [4,22,26] (leaf 1738749 21 [3,4,8,15]) .nil) (row 1804289 31 [] .nil (leaf 1804379 27 []))) (row 1982089 29 [] (leaf 1979041 37 [23,31]) (leaf 1983103 32 []))) (row 2080387 37 [5,13] (row 2010149 29 [] (leaf 2005903 27 [11,23]) .nil) .nil)))
private def B12 : Cache := (row 1202743 37 [3,27,35] (row 1048573 46 [11,23] .nil (row 1155547 35 [5,13,29] (row 1143889 28 [1,11,17,23] (row 1102567 29 [] (row 1098437 33 [32] (leaf 1098413 21 []) .nil) (row 1123327 28 [] .nil (leaf 1143773 25 [16]))) (row 1154837 29 [12,18,28] (row 1146373 27 [3,11] .nil (leaf 1153343 32 [6])) (row 1155071 32 [2] (leaf 1155061 26 [7]) .nil))) (row 1178623 37 [19,23] .nil (leaf 1179421 29 [1,5,29])))) B11)
private def B13 : Cache := (row 3079627 29 [] (row 2405791 33 [1,9,13,25,33] (row 2318053 34 [] (row 2209663 33 [31] (row 2192401 26 [7,11] .nil (leaf 2196967 26 [1,5,9])) (row 2306671 28 [] (row 2287777 29 [1,9] (leaf 2229103 32 [3]) (leaf 2293051 19 [3,5,7,15])) (leaf 2310141 17 [1,5]))) (leaf 2358841 32 [3,15])) (row 2666071 28 [9,21] (row 2659351 27 [27] (row 2644267 21 [13,21] (leaf 2548981 24 []) (leaf 2645537 20 [4,10])) (row 2659597 32 [13] .nil (row 2665147 31 [1,9,13] (leaf 2664947 25 [4,8,14,16]) .nil))) (row 2929603 32 [15] (row 2670869 22 [16] (leaf 2670587 27 [10,20]) (row 2906903 32 [12,16] (leaf 2721349 34 [7,31]) .nil)) (row 2991641 24 [] (leaf 2968117 30 [1,25]) (row 2996537 26 [2,8,14,24] .nil (leaf 3008573 24 [])))))) (row 3437411 27 [10] (row 3145721 34 [6,30] (row 3120517 35 [1] .nil (row 3120643 31 [] .nil (row 3145719 25 [1,11,13] (leaf 3145327 33 [9]) .nil))) (row 3399961 33 [1,11] (row 3378407 27 [18] (row 3307217 28 [2,8,24] .nil (leaf 3310847 20 [2,4])) (leaf 3389263 24 [7])) (leaf 3431921 21 []))) (row 3628927 23 [1,17] (row 3533521 19 [15,17] (row 3466081 33 [1,3,13,27] (row 3456853 39 [19] .nil (leaf 3459019 24 [5,9])) (row 3528949 22 [] (leaf 3466447 25 [5,9,17]) (leaf 3533507 28 [12,14,24]))) (row 3608197 33 [13] .nil (row 3608323 28 [27] (leaf 3608229 20 [13,15,19]) (leaf 3628613 21 [])))) (row 3989017 35 [17,33] (row 3966337 28 [9] (leaf 3636991 39 [19]) .nil) (leaf 3995647 38 [37])))))
private def B14 : Cache := (row 4194271 39 [3,15] B13 (row 4636663 39 [7] (row 4600447 40 [5] (row 4409989 43 [1,11,19,21,25,27] (row 4393889 35 [12,28] (row 4384741 25 [3,15,23] (leaf 4384519 23 [9,17]) .nil) (leaf 4393891 22 [5,17])) (row 4416781 29 [9] .nil (row 4576339 24 [1,3,5,7,17] (leaf 4574341 20 []) (leaf 4586041 21 [9,11])))) (row 4635823 43 [27] (leaf 4613393 21 [4,20]) .nil)) (row 4811263 34 [] (leaf 4717631 28 []) .nil)))
private def B15 : Cache := (row 2096893 39 [] B12 B14)
private def B16 : Cache := (row 7217029 25 [25] (row 6160337 33 [8] (row 5318419 26 [5,19] (row 4849627 31 [17] (leaf 4811647 29 []) (row 5107301 20 [2] (row 5080871 35 [6,30] .nil (leaf 5100041 18 [])) .nil)) (row 6152191 33 [3,5,11,17,23,27] (row 5341409 27 [24] (row 5330293 26 [3,7] (leaf 5330257 26 [21]) .nil) (row 5983231 36 [] (leaf 5936233 27 [7,15,27]) .nil)) .nil)) (row 6953593 29 [] (row 6799921 39 [1,9,19,25] (row 6291437 31 [6,10,18] (leaf 6241033 32 []) (row 6477587 25 [2,8,12] .nil (leaf 6613993 25 []))) (row 6914057 28 [26] (leaf 6873299 30 []) .nil)) (row 7216267 38 [13] (row 7066121 32 [18] (leaf 7057147 26 []) (leaf 7211707 27 [5])) .nil))) (row 8838373 33 [7,11,23,31] (row 7995331 36 [5,23,35] (row 7273087 34 [] (row 7257853 27 [] (leaf 7217627 29 [6,8]) .nil) (row 7977547 30 [] (row 7644113 22 [10,20] .nil (leaf 7873909 18 [1,13,17])) .nil)) (row 7995391 33 [1,5,11,19,21] .nil (row 8787721 28 [9,23] (row 8040313 31 [] .nil (leaf 8786741 27 [6,26])) (row 8789141 23 [] (leaf 8788889 21 [8]) (leaf 8819977 26 [17]))))) (row 9226687 31 [5,25] (row 9152191 33 [3,5,7,13,25,27,31] (row 9148661 33 [2,18] (leaf 9147937 24 [5]) .nil) (row 9222503 22 [20] (row 9170923 27 [] .nil (leaf 9172321 20 [9])) (leaf 9224191 28 [9]))) (row 9621943 42 [] (row 9239899 21 [3,15] (leaf 9239071 26 [9]) (leaf 9435263 33 [6,8,12,16,24,30])) .nil))))
private def B17 : Cache := (row 12474367 34 [17,25] (row 11719657 35 [17,29] (row 10193879 27 [] (row 9698107 29 [1,5,29] (leaf 9623167 39 [13]) .nil) (row 10638253 23 [7] (row 10430531 25 [2,18] (leaf 10424671 23 [3,7,13,17,19]) (leaf 10577449 22 [13])) (row 10886143 36 [] (leaf 10683787 30 []) .nil))) (row 11984993 31 [10] (row 11889571 37 [13,19,31] (row 11809549 22 [1,3,7] (leaf 11725663 28 []) (leaf 11872849 34 [])) (leaf 11966077 29 [17])) (row 12319217 30 [8] (row 12302131 37 [] (leaf 11992703 28 [6,18,22]) .nil) .nil))) (row 14546291 20 [14,18] (row 13620223 28 [11,23] (row 12955127 32 [2,12] (row 12474893 22 [] .nil (leaf 12484543 26 [])) (row 13599841 30 [15] (row 13249241 28 [] .nil (leaf 13253173 28 [3,19])) .nil)) (row 13909989 26 [1,4,12] (row 13827893 36 [18,28] .nil (row 13864321 26 [9] .nil (leaf 13900127 23 [4,10,16,18]))) (row 14433169 30 [] (leaf 13909991 24 [6]) .nil))) (row 15990781 34 [] (row 15988771 24 [] (row 15921863 19 [8,12,14] (leaf 15286541 21 [18]) (leaf 15980641 22 [9,13,15])) .nil) (row 16080343 37 [3,15] (row 16073947 20 [] (leaf 16046383 23 []) .nil) (leaf 16082041 27 [3,5,25])))))
private def B18 : Cache := (row 16646017 34 [1,9] B17 (row 16777183 37 [] .nil (row 18437941 28 [15,21] (row 17949359 21 [16] (row 17503267 33 [5,25,33] (leaf 17438497 23 [9]) (leaf 17575697 19 [6,18])) (leaf 18295747 24 [1])) (row 18489307 30 [9] (row 18480127 26 [] (leaf 18478651 27 [3,9,25]) .nil) (leaf 18870727 33 [])))))
private def B19 : Cache := (row 9623161 31 [3,7,13] B16 B18)
private def B20 : Cache := (row 27815503 29 [3,15] (row 24948263 30 [2] (row 21444607 36 [9] (row 20384773 23 [11] (row 19398619 32 [13] (leaf 19396213 33 []) .nil) (row 21444571 29 [7,17,25] (row 21320657 26 [2] (leaf 21276223 27 [3,7,11,19]) .nil) .nil)) (row 24638387 26 [] (row 23932927 33 [] (row 23486417 26 [2,18] (leaf 21629497 22 []) (leaf 23570221 23 [1,7,15])) (leaf 24412447 35 [9,33])) (leaf 24641489 31 []))) (row 25161727 34 [] (row 24948607 32 [5] .nil (leaf 24952831 30 [23])) (row 27240401 27 [18] (row 26456821 19 [7,9,17] (leaf 25910207 33 [2,10,14]) (row 27204223 25 [3,11] (leaf 27109591 17 [1,3,9]) .nil)) (row 27671827 35 [] (leaf 27671491 24 [1,7]) (row 27716417 23 [] .nil (leaf 27803647 31 [29])))))) (row 33288097 36 [] (row 31715329 26 [] (row 29092351 35 [5] (row 29092027 35 [9,29] (row 28865791 26 [3,9,11,13] (leaf 27819977 26 [10,16]) (leaf 28870619 26 [])) .nil) (leaf 29097947 26 [6])) (row 31977481 32 [5,11,23,29] (row 31910909 29 [4,16] .nil (leaf 31959331 21 [1,5,11,13,15,19,21])) (row 31981567 36 [] (leaf 31981507 25 [5]) .nil))) (row 33548287 41 [37] (leaf 33292033 33 [23]) .nil)))
private def B21 : Cache := (row 37093093 40 [] (row 36803071 27 [] (row 35354563 29 [] (row 35006407 28 [9] (leaf 35006047 20 []) (leaf 35149937 24 [2,12])) (row 36667567 20 [5] (leaf 36588637 32 []) (leaf 36671377 31 [5,17]))) (row 36901001 28 [2,14] (leaf 36896767 32 []) (row 36962257 21 [] (leaf 36954737 27 [14]) (row 36977503 29 [] (leaf 36965983 23 []) .nil)))) (row 40769263 26 [15] (row 38797201 33 [3,7] (row 38489509 21 [15] (leaf 37741471 33 [7,13,21,27]) (leaf 38792539 23 [1,9,15])) (leaf 40535479 20 [7,9,13])) (row 42642343 24 [19] (row 42303043 28 [11] (row 40793537 25 [10] .nil (row 41717113 23 [15] (leaf 41563099 17 [9,17]) .nil)) (row 42547069 28 [9,11,23,25] (leaf 42397807 18 [9]) .nil)) (row 48198013 21 [3,15] (row 42734609 19 [4] (row 42673691 27 [] .nil (leaf 42730097 23 [6])) (row 47938021 26 [1] .nil (leaf 47970751 26 [9,21,23]))) (row 49203337 31 [] (leaf 48892079 19 [8]) .nil)))))
private def B22 : Cache := (row 49209343 40 [] B21 (row 55346089 18 [5] (row 49282931 31 [18] (row 49277009 28 [] (leaf 49217527 31 [1]) .nil) (row 50331549 13 [1] (row 50317313 30 [] (leaf 49930303 29 []) .nil) (row 54399391 26 [11,15] (row 51820649 21 [8] (leaf 51820507 28 []) .nil) (leaf 55159813 24 [15])))) (row 63463423 28 [3,15] (row 57611137 25 [1] (row 56528921 29 [10] (leaf 55625081 27 [2]) (leaf 56898271 26 [9])) (row 63426721 25 [] (row 58180673 22 [12,14,16] .nil (leaf 58186459 28 [1,9,21])) (leaf 63463297 33 [21]))) (row 63926143 30 [7] (row 63831577 30 [5] .nil (leaf 63918661 31 [9,13])) (leaf 63962953 30 [3])))))
private def B23 : Cache := (row 33554167 40 [5] B20 B22)
private def B24 : Cache := (row 19396177 23 [5] B19 B23)
private def B25 : Cache := (row 4811581 27 [1,5,23,25] B15 B24)
private def B26 : Cache := (row 98553971 30 [14,22] (row 97649791 31 [23,29] (row 93014927 17 [8] (row 80903191 25 [] (row 76985287 24 [] (leaf 76970827 23 []) (leaf 77585041 28 [9])) (row 81716533 24 [] .nil (row 84617341 20 [17] .nil (leaf 85767961 21 [3])))) (row 93751249 30 [5,23] (leaf 93747281 24 []) (row 95873801 39 [] (leaf 94979617 17 [9]) .nil))) (row 97795969 33 [1,7,15] .nil (row 98434321 32 [7,27,31] (leaf 98400667 35 []) (leaf 98435053 25 [])))) (row 100646911 33 [7,31] (row 99856417 31 [] (row 99776671 28 [5] (leaf 98554111 27 [1,5,9]) .nil) (row 100628483 27 [14,18,20,26] (leaf 99876737 25 []) .nil)) (row 110857771 27 [15,25] (row 105987137 18 [] (row 100663097 30 [8,12] (leaf 100662501 10 [1,3]) (row 105828133 17 [15] .nil (leaf 105838321 37 [5,13,17,19,29]))) (row 110686049 23 [4] (row 108948491 20 [] .nil (leaf 109820329 25 [3,13])) (leaf 110856521 18 [14,18]))) (row 111243371 23 [22] (row 110865527 22 [] .nil (leaf 110888923 20 [])) (row 112889551 23 [5,11] (leaf 111259469 19 []) .nil)))))
private def B27 : Cache := (row 74177413 35 [] (row 67108351 39 [3,15] (row 66584449 31 [23] (row 66576067 31 [5] (row 66572383 32 [] (leaf 64323353 27 [2,6,10,16]) .nil) .nil) .nil) (row 73607041 33 [17] (row 70672741 26 [1,7,25] (row 70300981 27 [7,9] (row 70012687 28 [9] .nil (leaf 70120891 28 [1])) .nil) (row 73217041 31 [19] (row 71896003 25 [3] (leaf 71892991 24 [1,7,9]) .nil) (leaf 73367323 30 []))) (row 73912529 25 [] (row 73813951 29 [5,17] (leaf 73785343 24 [3,7,15,19]) .nil) .nil))) B26)
private def B28 : Cache := (row 199721089 34 [5,31] (row 171556531 25 [7,15,19] (row 155188027 31 [] (row 153970591 22 [3] (row 153933463 25 [11,15] (leaf 153932257 19 []) .nil) (row 153976831 27 [19] .nil (leaf 155170303 29 [7]))) (row 169603039 32 [3,15] (row 158712461 24 [6,10,14,22] .nil (row 169591181 22 [18] (leaf 163420897 23 [13]) .nil)) (row 170664877 25 [5,13,21] .nil (leaf 171525451 23 [3,13])))) (row 190228021 26 [5,15,21] (row 174528773 25 [2,4,16,18] (leaf 174527813 20 [2,6,8]) (row 187483799 28 [20] .nil (leaf 187604617 27 [17,21]))) (row 196870111 28 [9,15] (row 191852033 29 [18,24] (leaf 191431861 20 [1,3,5]) (leaf 195591937 29 [1])) (row 197130737 29 [] (leaf 197096191 26 [9,15]) .nil)))) (row 217923301 31 [13] (row 217633783 30 [] (row 207269483 24 [4,16] (row 201261061 24 [17,19] .nil (leaf 201325001 22 [2])) (row 215897587 28 [9,13,21] (leaf 212089721 20 []) .nil)) (leaf 217923161 29 [10])) (row 222514693 29 [] (row 221728657 22 [5,9] (leaf 221387681 28 [6]) (leaf 221833793 26 [20])) (leaf 222559973 22 [16]))))
private def B29 : Cache := (row 148373221 36 [] (row 133168771 34 [11] (row 127860223 32 [7,19] (row 127640353 25 [19] (row 115474369 24 [3,11,21] .nil (row 125798557 22 [1,9] (leaf 125798311 24 [1,3,9]) (leaf 127623263 25 []))) (row 127648057 30 [] .nil (leaf 127836937 23 []))) (row 133152769 28 [5,11,23,25] (row 127926013 27 [7,23] (row 127904071 27 [7] .nil (leaf 127910473 22 [7])) (row 128377573 21 [7] .nil (leaf 128656327 30 []))) .nil)) (row 148354543 35 [] (row 146670221 23 [] (row 141418213 32 [] (row 141336709 21 [] (leaf 140621737 23 []) .nil) (row 142662529 18 [7] .nil (leaf 146378161 33 [3,7,23,27]))) (row 147214303 30 [] (leaf 146754469 20 []) (row 147597997 28 [5] (leaf 147587071 25 [1,13]) .nil))) .nil)) B28)
private def B30 : Cache := (row 115462177 26 [] B27 B29)
private def B31 : Cache := (row 266305411 29 [1,17,19] (row 255327769 36 [5,23,27] (row 255265123 38 [7,35] (row 232714501 18 [9] (row 227593087 27 [17] (leaf 226147409 23 [20]) (row 230774623 24 [15] (leaf 227631067 22 [1]) .nil)) (row 232724867 29 [] .nil (row 232783169 22 [4,16] .nil (leaf 253317121 25 [11,13])))) (row 255295627 29 [1] (leaf 255280481 26 [2,14]) (leaf 255311743 31 [7]))) (row 255852511 33 [1,25] (row 255813121 22 [5] (row 255721471 32 [1] (leaf 255658267 30 []) .nil) (leaf 255850531 29 [7])) (row 257289733 24 [19,23] (row 257282941 22 [1,13,21] (leaf 256349243 25 [12]) .nil) (leaf 257316901 22 [])))) (row 296710501 31 [1] (row 293302351 20 [7,9,17] (row 282256921 29 [19] (leaf 281211857 22 [6]) (row 287189257 19 [1] (leaf 282836443 20 []) .nil)) (row 294428671 23 [5] (leaf 294392731 24 []) (row 295174141 27 [3,7,15,21] (leaf 295040821 30 [17,19,23]) (leaf 295253983 27 [27])))) (row 296746159 33 [15] .nil (leaf 301689761 20 []))))
private def B32 : Cache := (row 445047781 36 [13] (row 375012889 29 [17] (row 339200363 17 [8,14] (row 327019801 25 [] (row 310377607 28 [] (leaf 310339423 24 [19]) (leaf 326818871 21 [2])) (row 333550309 25 [1,5,17,25] .nil (leaf 338500457 28 [2,10]))) (row 341323747 29 [9] (row 341130821 27 [18] (leaf 340376269 28 []) (leaf 341295067 20 [1,5])) (row 341835089 25 [] (leaf 341359789 23 []) (leaf 346133257 22 [1])))) (row 402497551 25 [5,11] (row 382913977 21 [9] (leaf 382889893 23 []) (row 391112629 22 [7,13,15,19] .nil (row 391183873 32 [] .nil (leaf 393689971 20 [9])))) (row 443410477 24 [] (row 431795047 23 [13] .nil (leaf 435266833 21 [])) (leaf 443457361 27 [9])))) (row 510655051 28 [5,9,15] (row 465400591 25 [15] (row 461762803 20 [7] (row 452231321 29 [14] .nil (leaf 461551579 23 [5])) (row 461897857 20 [] .nil (leaf 464517839 20 [12]))) (row 489162521 19 [] (row 465534463 27 [] (row 465420811 23 [1,3] .nil (leaf 465469957 25 [1,5])) .nil) (row 510593689 21 [] (leaf 507447169 23 [3]) .nil))) (row 511705021 28 [1,9] (row 511595011 26 [] (row 511378561 24 [1,7,13] .nil (leaf 511442941 28 [])) .nil) (row 532672417 28 [] (leaf 532610821 27 [5,13,17]) .nil))))
private def B33 : Cache := (row 307945471 27 [7,17] B31 B32)
private def B34 : Cache := (row 765859609 34 [5] (row 593492863 36 [] (row 590011861 18 [3,9,11] (row 588856201 28 [7] (row 564478309 26 [17,21] (leaf 560931187 17 [1]) (row 586924183 24 [11] (leaf 585735841 19 [1]) .nil)) .nil) (row 593420719 25 [3,11] (row 591658897 25 [] (leaf 590348287 22 [21]) .nil) .nil)) (row 620755771 24 [5,7,17] (row 603378371 26 [10,22] .nil (leaf 603454337 28 [2])) (row 680838853 23 [3] (row 667100033 22 [6,20] (leaf 634870217 22 [6,18]) (leaf 678358943 20 [8,12])) (row 682203817 18 [5] .nil (leaf 696664901 17 [6]))))) (row 923682049 27 [7,9,25] (row 798355423 26 [3] (row 787478323 31 [3] (leaf 787343497 27 [9,17]) (leaf 788527601 24 [2])) (row 863589967 21 [9] (row 805169153 26 [2] (leaf 798489101 27 [6,14,26]) (leaf 829077649 20 [])) (row 903110401 25 [] (leaf 886924169 25 []) (leaf 923557049 21 [])))) (row 930955231 30 [3,25] (row 928923599 25 [12] (leaf 923794951 39 []) (leaf 930784801 31 [1,21])) (row 1021186891 21 [3] (row 978318251 19 [] (leaf 930983899 19 [3]) (leaf 1021119751 17 [1,5,13])) (leaf 1022755171 30 [17])))))
private def B35 : Cache := (row 1186985983 34 [7] (row 1073733343 28 [15] (row 1023410041 26 [5,7,9] (row 1022883937 28 [21] .nil (leaf 1023265283 18 [4,8])) (leaf 1073602561 27 [1,21])) (row 1180021471 17 [1] (row 1148755567 19 [1] (row 1124849461 25 [1,17,19] (row 1124847569 22 [] (leaf 1122473371 19 []) .nil) (leaf 1130768383 24 [3])) (row 1177714687 29 [] (row 1171025287 38 [5,21] (leaf 1150284581 22 [2,14]) .nil) (leaf 1180003651 19 [17]))) (row 1186978693 31 [] (row 1182601169 23 [] (leaf 1180170037 22 [5,21]) .nil) .nil))) (row 1361696101 21 [7,9,21] (row 1231764991 27 [13,27] (row 1206907523 17 [2,16] (row 1197490733 24 [4,12,16] .nil (leaf 1206496933 31 [])) (row 1231659589 19 [7,17] (leaf 1231459513 24 []) (leaf 1231764607 31 []))) (row 1241286619 25 [1] .nil (row 1241504179 25 [] .nil (leaf 1304641333 21 [3])))) (row 1564540559 23 [] (row 1500110089 22 [3,7,21] (row 1488396439 24 [1,7] (leaf 1361713627 22 []) .nil) (row 1534014721 26 [11,13] .nil (leaf 1534072961 23 [14]))) (row 1576769489 26 [] (row 1574500777 26 [] .nil (leaf 1574961151 34 [7,31])) (row 1577046271 27 [1,5,7] (leaf 1577045849 24 [20]) .nil)))))
private def B36 : Cache := (row 1022757121 30 [11,29] B34 B35)
private def B37 : Cache := (row 536866807 37 [17] B33 B36)
private def B38 : Cache := (row 226129361 19 [2,10] B30 B37)
private def B39 : Cache := (row 3530240053 22 [3] (row 3220289603 20 [8,14,16,20] (row 3193432117 26 [] (row 3192837091 29 [7,29] (row 3154110403 32 [7,19] (leaf 3153731551 27 [3,9,13]) .nil) .nil) (row 3195539329 27 [27] (leaf 3193438207 28 [1,25]) .nil)) (row 3386399791 18 [5] (row 3220695041 19 [] (row 3220545541 24 [5] .nil (leaf 3220676611 24 [1,9,19])) (leaf 3316662931 23 [19])) (row 3481555081 24 [21] (leaf 3441200927 23 [14,18,22]) (leaf 3481559551 24 [5])))) (row 3715691521 19 [17] (row 3560378369 32 [] (row 3541993369 22 [5,11,17] (leaf 3539938357 19 []) (leaf 3559984811 22 [2])) (row 3642096961 19 [1,13] (row 3560433017 20 [2] .nil (leaf 3640824679 27 [13,15,21])) (leaf 3694728577 28 []))) (row 4091543551 27 [5,17,21] (row 4084475713 17 [] (row 3723858181 21 [] (leaf 3723541763 17 []) .nil) (row 4090773793 18 [7] (leaf 4090766377 17 [5,17]) .nil)) (row 4261379209 28 [1,11,27] (row 4093478401 18 [1,9] .nil (leaf 4260632449 27 [])) .nil))))
private def B40 : Cache := (row 3149392009 27 [1] (row 2723356261 30 [] (row 2360054197 28 [] (row 2258054881 20 [7] (row 2250014369 25 [16,20] (leaf 2249600161 17 [9]) (leaf 2257775431 19 [])) (row 2346403201 17 [3,9] (leaf 2341618507 21 [9]) .nil)) (row 2482573237 26 [9] (row 2362046431 20 [1] .nil (row 2462768683 19 [] (leaf 2366107231 21 [7]) .nil)) (row 2611152421 22 [21] (leaf 2601136297 17 [9]) (leaf 2723009869 24 [])))) (row 3148995547 27 [] (row 2792420437 24 [] (row 2744564281 17 [9] (row 2731116187 22 [] (leaf 2723465089 29 [3,21]) .nil) (leaf 2744905087 27 [1,5,17])) (row 3000033961 19 [7] .nil (leaf 3067955489 18 []))) .nil)) B39)
private def B41 : Cache := (row 2147483647 37 [] (row 2058283621 17 [1] (row 1861774433 17 [8,10] (row 1610283007 34 [] .nil (row 1779995801 21 [] (row 1770256181 17 [2] (leaf 1741070053 25 []) (leaf 1773849137 19 [])) (row 1820745691 21 [] .nil (leaf 1821048499 21 [3,17])))) (row 2042609977 20 [1] (row 2042203561 28 [3,5,11,13,25] (row 1862125697 25 [6,14] .nil (leaf 2040913081 18 [])) (row 2042479393 35 [23] (leaf 2042419207 17 [5,9,17]) .nil)) (row 2046816223 30 [11] (row 2045763583 29 [15,23] (leaf 2045625097 26 []) .nil) (leaf 2046820351 37 [13,33])))) (row 2147477503 38 [15] (row 2130702241 28 [21] (leaf 2130434143 27 [27]) (row 2147074051 36 [1,25] .nil (leaf 2147205121 24 [7]))) .nil)) B40)
private def B42 : Cache := (row 6440329381 23 [13] (row 6298778011 22 [13] (row 6087265441 21 [15,19] (row 5872361057 19 [2,16] (leaf 5584914593 22 []) (row 5999458679 21 [] .nil (leaf 6033745931 17 []))) (row 6249586687 27 [] (row 6249586561 21 [13] (leaf 6126347369 25 [4]) .nil) (leaf 6298021129 22 [5]))) (row 6307454977 19 [1] (leaf 6298784017 27 [1,5,17]) (leaf 6386876413 27 [7]))) (row 7120003577 17 [2] (row 6972663521 17 [2,10] (row 6441383939 25 [] (leaf 6440345761 24 [5,11,13]) (row 6719939047 18 [9] (leaf 6441656321 17 []) (leaf 6772775011 17 []))) (row 7079988361 21 [5,7,13] (row 6973541387 17 [] .nil (leaf 7038436777 21 [1])) (leaf 7094900821 17 []))) (row 7446835621 17 [17] (row 7120768741 20 [7] .nil (row 7236131659 17 [] (leaf 7120859243 21 [14,20]) .nil)) (row 7447119041 21 [2] (leaf 7446855841 18 []) (leaf 7447585291 25 [19])))))
private def B43 : Cache := (row 5573695097 31 [] (row 4730404817 18 [2] (row 4685886241 25 [1] (row 4294434817 27 [] (leaf 4294148101 31 [5,13,27]) (row 4499606833 21 [] (leaf 4499169091 17 []) (leaf 4525391023 19 [3,11]))) (row 4723129897 29 [1] (row 4720106143 26 [11] (leaf 4710858751 28 [23]) .nil) (row 4730030131 24 [11] (leaf 4724092861 27 [7,11,15]) .nil))) (row 4925852023 24 [19] (row 4747942789 29 [] (leaf 4747364353 25 []) .nil) (row 5229389177 18 [12] (row 5177660311 21 [1] (row 4926724939 25 [5] (leaf 4926104737 17 [13]) .nil) (row 5202294913 17 [] .nil (leaf 5217937303 19 []))) (row 5461270057 21 [1] .nil (row 5469643841 17 [14] .nil (leaf 5489809177 19 [5])))))) B42)
private def B44 : Cache := (row 8588345347 25 [] (row 8181517147 17 [] (row 8169964321 28 [7,13] (row 7831127041 26 [5,11] (leaf 7448428543 28 [15,19]) (row 8164261783 17 [] .nil (leaf 8168935843 17 []))) (row 8170488121 24 [5,11,15] .nil (leaf 8181048163 23 []))) (row 8233135333 23 [7,11] (row 8182547209 20 [] (leaf 8182546303 27 []) (leaf 8185988641 19 [5])) (row 8522760577 26 [] (leaf 8522758417 30 [29]) (leaf 8522760703 25 [])))) (row 9494165221 28 [] (row 9446259793 26 [] (row 9190044049 24 [23] (row 8588861443 24 [] .nil (leaf 8588877823 26 [])) (row 9441304021 28 [] (leaf 9421514551 23 [11,17]) .nil)) (row 9494149123 35 [11] (leaf 9446650249 22 []) .nil)) (row 9851667913 17 [] (leaf 9495829261 30 [9]) (row 10831017397 17 [] (row 9851685253 17 [11] .nil (leaf 9852925591 17 [7,15])) (leaf 10940057729 22 [])))))
private def B45 : Cache := (row 12882526211 21 [] (row 12597568033 28 [7] (row 11999642401 25 [3] (leaf 11170227521 17 [6]) (row 12278249033 20 [10,20] (leaf 12273828617 17 [8]) (leaf 12596036251 19 []))) (row 12880634191 18 [15] (row 12614139907 26 [] .nil (row 12879905251 28 [7,11] .nil (leaf 12879921631 27 [7,9,13,17,21]))) (row 12882255877 22 [17] (leaf 12881213699 22 []) .nil))) (row 14471493271 20 [] (row 13882710427 21 [] (row 12882804607 26 [5] (leaf 12882796543 29 [11]) .nil) (row 14168811583 25 [] (row 13926244069 17 [7,9] .nil (leaf 13928560141 18 [])) (row 14240000363 17 [14,16] (leaf 14189119657 17 [9]) (leaf 14240933893 26 [11,23])))) (row 14893642831 17 [9] (row 14892802531 20 [17] (row 14779397783 17 [] (leaf 14778638513 22 [16]) .nil) (leaf 14893409131 28 [11,27])) (row 14895283693 28 [23] (leaf 14894230979 17 []) (row 14895517957 18 [] .nil (leaf 14897119231 26 [19]))))))
private def B46 : Cache := (row 11075037931 23 [17,23] B44 B45)
private def B47 : Cache := (row 7447641847 26 [1,9] B43 B46)
private def B48 : Cache := (row 4261412863 39 [] B41 B47)
private def B49 : Cache := (row 18882219331 24 [1,11,13] (row 17176674313 32 [11] (row 16366174207 26 [1] (row 16340879329 30 [13] (leaf 16339913059 27 [25]) (row 16366108543 25 [] (leaf 16365078811 18 [9]) .nil)) (row 16374007297 25 [21] (row 16371946051 17 [1,13] (leaf 16371718837 17 [13]) .nil) .nil)) (row 18840800791 18 [] (row 18771210001 22 [9,19] (leaf 18100956673 25 []) (leaf 18839984389 24 [7])) (row 18843399067 22 [1,9] (leaf 18841026961 23 [1]) (leaf 18880117441 18 [7])))) (row 21658562923 20 [3,11] (row 18991663333 28 [15] (row 18920824837 20 [13] .nil (leaf 18929015407 19 [13])) (row 19705607353 17 [] (row 19323396101 17 [6] (leaf 19310537633 17 [6]) .nil) (leaf 20755710631 21 [11,21]))) (row 25194985897 20 [9] (row 24505934881 31 [11] (row 24001851529 17 [5] (leaf 21959235931 25 [3,5,7,17]) (leaf 24503971057 17 [5,9])) (row 24561026561 18 [] (leaf 24545259521 17 []) .nil)) (row 25547304661 20 [] (leaf 25547179681 25 [1,25]) .nil))))
private def B50 : Cache := (row 37759972771 26 [] (row 32675883619 17 [] (row 27857119999 17 [15] (row 27676259227 24 [] (leaf 25765406753 21 []) (leaf 27852434641 23 [])) (row 29788128817 21 [] (row 28483020809 22 [] (leaf 27890773793 17 [8,16]) (leaf 28483518463 26 [19,23])) (row 29790568447 28 [1,5] (leaf 29790511627 27 []) .nil))) (row 34355150881 23 [21] (row 32726209051 17 [3] (leaf 32681766937 20 []) (leaf 32747983363 19 [])) (row 36124400131 22 [] (row 34355273761 19 [] .nil (leaf 36000214297 17 [])) (row 37686273847 18 [] (leaf 37681529701 17 [17]) .nil)))) (row 51522757903 17 [] (row 39406910149 17 [] (row 37765438933 25 [] (row 37764916897 18 [1] (leaf 37760162851 17 [3,17]) .nil) (leaf 39406554073 17 [15])) (row 43689433609 22 [] (row 39728133691 19 [] (leaf 39412200577 17 [13]) .nil) (row 43918481371 18 [3,13] (leaf 43754840587 24 []) (leaf 44640386521 17 [3,11])))) (row 57799011601 17 [1] (row 56639047477 19 [1] (row 55714241413 18 [] (leaf 54294125339 20 []) (leaf 55788341201 19 [10])) (row 56956880263 17 [] (leaf 56679538241 17 []) .nil)) (row 65459872033 17 [] (row 65452693507 17 [1,5,13] (leaf 59107595849 21 []) .nil) (row 65459987497 21 [] .nil (leaf 65487055681 17 []))))))
private def B51 : Cache := (row 25760875267 34 [29] B49 B50)
private def B52 : Cache := (row 78813335113 22 [] (row 72257758627 28 [1,17] (row 68706353251 22 [] (leaf 68182084489 21 []) (row 68718952447 29 [] (leaf 68718821377 22 [9]) (row 71988866371 17 [] (leaf 71799176329 20 [15]) (leaf 71989383889 17 [3,11])))) (row 75529309507 17 [] (row 75519801481 20 [5,7,15] (row 75084752089 17 [15] (leaf 73612039573 17 []) (leaf 75373593601 23 [15,17,19])) .nil) (row 78812957803 18 [] (leaf 75953176603 20 []) .nil))) (row 100780538281 21 [5,21] (row 79456894939 22 [3] (row 78822880441 17 [15] .nil (leaf 79456667611 22 [11,13,17])) (row 87836862781 20 [13] (leaf 87513531409 17 [7,9]) (row 89357102347 25 [1] .nil (leaf 96056621467 17 [9,13])))) (row 103058112511 22 [3,11,15] (row 100931600383 29 [3] (leaf 100931442641 18 []) (row 103057432741 19 [] (leaf 100931731409 18 [8]) .nil)) (row 103062235169 24 [] .nil (row 108357839719 17 [3] .nil (leaf 113294036291 17 [10]))))))
private def B53 : Cache := (row 151146494089 19 [11] (row 137421389857 25 [1] (row 130991277601 18 [] (row 119140438147 17 [9] (leaf 118234395833 17 []) (row 130928392801 23 [11,21] (leaf 130904261953 17 []) .nil)) (row 130996127683 24 [] .nil (leaf 130996502467 24 [17]))) (row 137437511683 25 [3] (row 137421905953 17 [] .nil (leaf 137422045183 22 [3])) (row 150169664401 17 [13] (row 144514992967 18 [] (leaf 137437872127 23 [13]) (leaf 144781388113 17 [3])) (row 151060898101 23 [1,5] (leaf 151041299683 17 []) .nil)))) (row 201559881169 18 [1,5] (row 173268359323 19 [15,19] (row 151934205823 23 [7] (row 151933306381 19 [11,13] (leaf 151915079713 19 []) .nil) (row 157655188651 17 [3,15] .nil (leaf 170756078993 17 []))) (row 196034605057 17 [5] (row 174757752457 18 [1] .nil (leaf 175673883193 17 [])) (leaf 201524560009 17 [15]))) (row 206099705857 17 [] (row 204505941889 22 [15] (row 204342605827 17 [] (leaf 201837789217 19 []) .nil) (leaf 206087127041 20 [2])) (row 216738269347 26 [] (row 206123247881 17 [] (leaf 206123172097 29 []) (leaf 206132215841 17 [2,10])) (row 225228821317 17 [] (leaf 223153311083 17 []) (leaf 227737853251 17 []))))))
private def B54 : Cache := (row 118231314337 19 [13] B52 B53)
private def B55 : Cache := (row 65488065283 17 [11] B51 B54)
private def B56 : Cache := (row 274842779647 27 [] (row 272730423169 23 [] (row 261840986401 17 [17] (row 261456134143 25 [7] (leaf 261438842689 17 []) (leaf 261808024483 17 [7,11])) (row 261959000131 18 [5,9,15] (row 261841495081 19 [] .nil (leaf 261944983561 18 [1])) (row 272729642881 23 [7,19] (leaf 261991981057 20 [9]) .nil))) (row 274827034723 19 [] .nil (leaf 274842517603 23 [19]))) (row 351284113177 17 [5] (row 303867832321 23 [3] (row 302292994049 27 [] (row 294436363297 17 [] .nil (leaf 302080502473 17 [])) (leaf 303866536069 18 [13])) (row 315252170473 17 [] (leaf 308930053153 18 []) (row 315293600119 23 [] (leaf 315253184299 17 [9]) .nil))) (row 403119864457 20 [1] (row 399972785143 18 [11] (leaf 392699073289 18 [17]) (leaf 403073728513 17 [7])) (row 412174249987 20 [13] (row 408752324611 17 [7] (leaf 408683131267 18 []) .nil) (row 412246600193 22 [8] .nil (leaf 412315549697 17 []))))))
private def B57 : Cache := (row 768010216201 26 [5,9,11] (row 607735085059 22 [3,11] (row 523968202273 17 [] (row 522782956321 22 [1] (leaf 455710090981 25 [3]) (row 523588115209 17 [3,9] .nil (leaf 523650798211 17 []))) (row 549686607871 25 [13] (row 549650809627 17 [] .nil (leaf 549684503041 17 [7])) (row 605728476643 17 [3,7] (leaf 602912862469 19 [17]) .nil))) (row 607737872101 26 [5] (leaf 607736133349 21 []) (row 630582519241 18 [1,11] .nil (row 669735396901 17 [3,17] (leaf 667962308443 22 [7,11,15]) (leaf 697089396169 18 [7]))))) (row 1047746551297 19 [] (row 806232309787 17 [] (row 806098247683 17 [] (row 785825895937 17 [] (leaf 779169945217 17 [1]) .nil) .nil) (row 824497406209 26 [19] (leaf 807452803063 22 [3]) (row 891277938547 17 [1,5,17] .nil (leaf 945874380233 17 [10])))) (row 1099373740291 17 [13] (row 1047930189577 19 [] (leaf 1047840497923 18 [7]) (leaf 1099301897731 18 [9])) (row 1205960691223 17 [] (leaf 1099503239167 28 []) (leaf 1205970316147 19 [1])))))
private def B58 : Cache := (row 446225765387 17 [10] B56 B57)
private def B59 : Cache := (row 4397476016137 17 [17] (row 2075308064281 23 [] (row 1387167803641 17 [11] (row 1210981302529 21 [21] (row 1208477268673 17 [] .nil (leaf 1208487182557 17 [5])) (row 1215325053211 17 [] (leaf 1215323535619 17 [9]) (leaf 1386146730523 21 [19]))) (row 1614905606143 30 [11,27] (row 1417604660257 17 [13] (leaf 1397128618603 17 []) (leaf 1612464603193 17 [])) (row 1722696119803 17 [] (leaf 1648993239811 25 [11,19]) (row 1906596380671 23 [1,7,11,15,23] (leaf 1906581323107 21 []) .nil)))) (row 2430942134281 17 [9,13] (row 2411954556289 17 [17] (row 2297573626921 17 [9,15,17] (leaf 2198745383689 19 [13]) (leaf 2305283503681 17 [3,9])) (row 2416937760163 17 [11] .nil (leaf 2430501733201 17 [3,15]))) (row 3074225140243 17 [11,15] (row 2522332023769 17 [] (leaf 2522023377499 17 [1]) .nil) (row 3813184963969 17 [] (leaf 3270057515713 17 []) .nil)))) (row 9722586188059 17 [1,3] (row 8378911065409 17 [9] (row 5044659629641 17 [] (row 4833985689397 19 [] (leaf 4805419638889 17 [9]) (leaf 4861879631899 18 [])) (row 5576714589769 17 [7] .nil (leaf 6595943926049 17 [4]))) (row 8794415165467 17 [] (row 8383742894113 17 [15] (leaf 8379381462409 17 [1,17]) (leaf 8383758598147 17 [9])) (row 9722006588803 17 [] (leaf 9693403044217 17 [17]) .nil))) (row 13191992043521 17 [] (row 10168600284751 17 [] (leaf 9723770054689 17 [1,5,17]) (row 13191954300929 17 [] (leaf 13189828110337 17 []) (leaf 13191966363649 17 []))) (row 16754786138401 17 [11] (row 15252741428737 17 [] (leaf 15132685092331 25 [9]) .nil) (row 17588825891683 17 [] (leaf 16766887249417 17 []) .nil)))))
private def B60 : Cache := (row 35177929621507 23 [] (row 25799818813441 17 [5,7,13] (row 17592013553929 21 [9,19] (leaf 17590038552577 17 []) (row 19444016824321 17 [] (row 19182565226347 24 [13] (leaf 18535375604353 17 [15]) .nil) (row 19447424772361 17 [] (leaf 19444017387523 17 []) .nil))) (row 34903034965921 17 [7] (row 33533766035233 17 [3] (leaf 28520898643969 19 [15]) (leaf 33722853388681 17 [])) (row 35177828976643 24 [7] (leaf 34905232760833 17 []) .nil))) (row 77790143660329 17 [] (row 44613707096209 17 [] (row 35179957592419 17 [1,7,17] .nil (row 38766622397989 17 [5] .nil (leaf 40357660178071 17 [7,13,17]))) (row 67068061779457 17 [] (leaf 52767517903369 20 [9]) (leaf 70359497903131 17 [15]))) (row 281472829095937 18 [] (row 155552101046281 17 [] (row 121082728022521 20 [11] (leaf 89227497502009 17 []) (leaf 122021911573921 17 [])) (leaf 155579364624721 17 [7])) (row 1125684824561929 17 [1] (row 562944400171561 17 [] (leaf 562845750335521 17 [13]) .nil) (row 3377147815657729 17 [] (leaf 1452766406507257 18 []) (leaf 36028726135226401 17 [1,11]))))))
private def B61 : Cache := (row 17588930746369 22 [3,13,15] B59 B60)
private def B62 : Cache := (row 1205979840229 23 [3] B58 B61)
private def B63 : Cache := (row 238298477761 17 [1,5] B55 B62)
private def B64 : Cache := (row 16238248321 23 [17,19] B48 B63)
private def B65 : Cache := (row 1610147873 19 [] B38 B64)
private def B66 : Cache := (row 63963007 31 [1,5,21,29] B25 B65)
private def B67 : Cache := (row 1048447 40 [1,13,17] B10 B66)
def table : Cache := B67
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
private theorem v2 : validate B2=true := checked_row (by decide +kernel) (by decide +kernel) v1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v3 : validate B3=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
private theorem v7 : validate B7=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v8 : validate B8=true := checked_row (by decide +kernel) v6 v7
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v9 : validate B9=true := checked_row (by decide +kernel) v5 v8
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v10 : validate B10=true := checked_row (by decide +kernel) v2 v9
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v11 : validate B11=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v12 : validate B12=true := checked_row (by decide +kernel) (by decide +kernel) v11
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v13 : validate B13=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v14 : validate B14=true := checked_row (by decide +kernel) v13 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v15 : validate B15=true := checked_row (by decide +kernel) v12 v14
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v16 : validate B16=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v17 : validate B17=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v18 : validate B18=true := checked_row (by decide +kernel) v17 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v19 : validate B19=true := checked_row (by decide +kernel) v16 v18
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v20 : validate B20=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v21 : validate B21=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v22 : validate B22=true := checked_row (by decide +kernel) v21 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v23 : validate B23=true := checked_row (by decide +kernel) v20 v22
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v24 : validate B24=true := checked_row (by decide +kernel) v19 v23
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v25 : validate B25=true := checked_row (by decide +kernel) v15 v24
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v26 : validate B26=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v27 : validate B27=true := checked_row (by decide +kernel) (by decide +kernel) v26
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v28 : validate B28=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v29 : validate B29=true := checked_row (by decide +kernel) (by decide +kernel) v28
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v30 : validate B30=true := checked_row (by decide +kernel) v27 v29
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v31 : validate B31=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v32 : validate B32=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v33 : validate B33=true := checked_row (by decide +kernel) v31 v32
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v34 : validate B34=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v35 : validate B35=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v36 : validate B36=true := checked_row (by decide +kernel) v34 v35
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v37 : validate B37=true := checked_row (by decide +kernel) v33 v36
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v38 : validate B38=true := checked_row (by decide +kernel) v30 v37
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v39 : validate B39=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v40 : validate B40=true := checked_row (by decide +kernel) (by decide +kernel) v39
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v41 : validate B41=true := checked_row (by decide +kernel) (by decide +kernel) v40
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v42 : validate B42=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v43 : validate B43=true := checked_row (by decide +kernel) (by decide +kernel) v42
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v44 : validate B44=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v45 : validate B45=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v46 : validate B46=true := checked_row (by decide +kernel) v44 v45
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v47 : validate B47=true := checked_row (by decide +kernel) v43 v46
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v48 : validate B48=true := checked_row (by decide +kernel) v41 v47
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v49 : validate B49=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v50 : validate B50=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v51 : validate B51=true := checked_row (by decide +kernel) v49 v50
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v52 : validate B52=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v53 : validate B53=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v54 : validate B54=true := checked_row (by decide +kernel) v52 v53
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v55 : validate B55=true := checked_row (by decide +kernel) v51 v54
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v56 : validate B56=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v57 : validate B57=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v58 : validate B58=true := checked_row (by decide +kernel) v56 v57
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v59 : validate B59=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v60 : validate B60=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v61 : validate B61=true := checked_row (by decide +kernel) v59 v60
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v62 : validate B62=true := checked_row (by decide +kernel) v58 v61
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v63 : validate B63=true := checked_row (by decide +kernel) v55 v62
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v64 : validate B64=true := checked_row (by decide +kernel) v48 v63
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v65 : validate B65=true := checked_row (by decide +kernel) v38 v64
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v66 : validate B66=true := checked_row (by decide +kernel) v25 v65
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v67 : validate B67=true := checked_row (by decide +kernel) v10 v66
theorem all_checked : validate table = true := v67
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
    P.any (fun (r,L)=>(p+1)%r==0 && (L ≤ p || (rich && L ≤ PP77DeepHeight.fast s p))))

def failure (s : Node) (scan : Nat) (rich : Bool) (codes : List Nat) (x : Nat) (xs : List Nat) : Bool :=
  if s.parts=[] then PP77ZeroBudget.kills true s x else
  let ps:=x::xs
  let P:=getPrices s ps scan codes
  let v:=upper s ps x scan P
  2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold) &&
    valid s ps scan P rich

def leafCut (side : Bool) (s : Node) (count : Nat) : Bool :=
  if count=0 ∧ s.parts=[] then PP77ZeroBudget.kills side s (floor s) else false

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
    exact Bool.false_ne_true ((PP77ZeroBudget.no_kill rt ha empty lo).symm.trans yes)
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
        exact PP77ZeroBudget.no_kill real ha test.2 (fun q mem=>low.trans (least q mem))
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

namespace PP77After283
open Finset OMA.ElevenCensusReplay OMA.ElevenPartitionBridge OMA.ElevenReplaySound
open OMA.ElevenGuidedFullChunks

def residual (parts : List Nat) : Node := ⟨[37,47,61,127,283],parts,8818509889107,44,284⟩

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
theorem uniform (carry : Closed true (81,residual [2])) (split : Closed true (81,residual [1,1])) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1.H2 := by
  refine ⟨0,?_⟩
  intro p U prime large pr bal no total
  have hp : Odd p := prime.odd_of_ne_two (by omega)
  have dvd : 257 ∣ (2:Nat)^(8*p)+1 := by
    have h := hp.nat_add_dvd_pow_add_pow (256:Nat) 1
    rw [one_pow] at h
    rw [pow_mul,show (2:Nat)^8=256 by decide]
    exact h
  have restored : (2^(8*p)+1)*2^44*(∏ r∈U,(r+1)) =
      2^(8*p+1)*8818509889107*(∏r∈U,r) := by
    calc
      _ = ((2^(8*p)+1)/257*257)*2^44*(∏r∈U,(r+1)) := by rw [Nat.div_mul_cancel dvd]
      _ = 257*(((2^(8*p)+1)/257)*2^44*(∏r∈U,(r+1))) := by ring
      _ = _ := by rw [bal];ring
  let O := ([37,47,61,127,283] : List Nat).toFinset
  have disj : Disjoint O U := by
    apply Finset.disjoint_left.mpr
    intro r slot mem
    have h : ∀q∈O,q≤283 := by decide
    exact (h r slot).not_gt (pr r mem).1
  have den : denominator 2 O=8818509889107 := by decide
  have state : State (8*p) 44 2 O U :=
    ⟨by decide,fun r h=>⟨(pr r h).2.1,by have := (pr r h).1;omega⟩,
     disj,no,total,by simpa only [den] using restored⟩
  have fixed : Disjoint (excluded true).toFinset U := by
    apply Finset.disjoint_left.mpr
    intro r old mem
    have h : ∀q∈(excluded true).toFinset,q≤283 ∨ q=331 ∨ q=661 := by decide
    rcases h r old with low | eq | eq
    · exact low.not_gt (pr r mem).1
    · exact (pr r mem).2.2 (by simp [eq])
    · exact (pr r mem).2.2 (by simp [eq])
  obtain h|h:=profiles total
  · have st : Realizes true (8*p) (residual [2]) U :=
      ⟨state,den.symm,by decide,by decide,h,by decide,fun r hr=>(pr r hr).1,fixed,by decide⟩
    exact (close carry (8*p) U (by omega) st).elim
  · have st : Realizes true (8*p) (residual [1,1]) U :=
      ⟨state,den.symm,by decide,by decide,h,by decide,fun r hr=>(pr r hr).1,fixed,by decide⟩
    exact (close split (8*p) U (by omega) st).elim
end PP77After283

namespace PP77After283
open OMA.ElevenGuidedFullChunks OMA.ElevenCensusReplay
private def box0 : Box := ((75,⟨[37, 127, 283, 1097, 6007, 131071, 262111],[],77371519065670598028763831,87,262112⟩),PP77Packing.unpack 124 0x2708400f8601008002704e07c218420100c00f84002100c21008610804201861800400303e184030000c1384300804210800001f03e100c2100008004308402108400f843008403084021080402001804300)
private def box1 : Box := ((78,⟨[37, 127, 283, 751, 1097, 8191],[],2306261209547796913,62,8192⟩),PP77Packing.unpack 147 0xc0f8421084210806186181f0840000f8000413801f0000c0020108430840f80601008400f827080402010842018004021084218600100c30806100804303e1084201804021086010804218618430084201080430c2100842100084210840210)
private def box2 : Box := ((72,⟨[61, 283, 1151, 6007, 75181, 131071, 524221],[],158457016631466467542785877777,98,524222⟩),PP77Packing.unpack 152 0x81f0c0f860100c2018042108400f843008421008430c002100c210080430c20108042007c0f8060bc210842001840201843000080270081f0c00200108430008403080610804200184210c30008402108421084030084210c303e0100840300084210)
private def box3 : Box := ((72,⟨[283, 1151, 6007, 75181, 131071, 262111, 499711],[],649039879395666460977691070753257,110,499712⟩),PP77Packing.unpack 98 0xc0f82703e100804210c0201842108006100840f800402108061800420108421084300801f0c3000842180061806010c3000084210c02010842108618040210)
private def box4 : Box := ((76,⟨[61, 283, 1151, 6007, 8191, 37591],[],9445025926515780693247,74,37592⟩),PP77Packing.unpack 125 0x4207c1381f0c30008420181f000842100843000861804021084003fc07fc210840f84210840f81f0000c0308402100840210861080061080420108421860100c300840210840210842108421081f0084218004210)
private def box5 : Box := ((77,⟨[61, 283, 1151, 6007, 9397],[],288251500231878739,59,9398⟩),PP77Packing.unpack 98 0x84207c30c0201080609c00f80004210c201008042184210c00030c30c2010840303e007c0021000c21008402181f003e00108060108061842100804210804210)
private def box6 : Box := ((78,⟨[37, 61, 127, 283, 751, 4603],[],72066885025269977,57,4604⟩),PP77Packing.unpack 130 0x1f04e10842009c020182f04e018000037086000bc3000c000002010000c207c002007c300842010c218004201008000042186010c3084002108402108610800610c3008421084002108421084021086184210000)
private def box7 : Box := ((79,⟨[37, 61, 127, 283, 751, 1151],[],18020635382160709,55,1152⟩),PP77Packing.unpack 97 0x138413840002108007f8618607c0f8402100c0f8402181f080400210080421084030c0210086010084210804210c210c02010842003fe05fe1084300c300c0308004210)
private def box8 : Box := ((81,⟨[37, 47, 61, 127, 283],[2],8818509889107,44,284⟩),PP77Packing.unpack 98 0xc7cb084210840a5463e18607c30084030c0000f807f84303e1008042010c201084210c0021842010c30c02010084210c30008000ff817fa430c02186010c020184002100)
private def box9 : Box := ((77,⟨[47, 61, 127, 283, 6143, 8191, 453631],[],604464972562519350701537,80,453632⟩),PP77Packing.unpack 138 0x270c02009c2184201806010c001383704e100080401384003003e10c02010842100800421800270800002700000084021800421003e01080420018601086100842007c0307e07c020184002010804002108004021080430c00300)
private def box10 : Box := ((78,⟨[47, 61, 127, 283, 443, 6143, 8191],[],590299126041201047461,70,8192⟩),PP77Packing.unpack 133 0x5e007c300860007c00201000ff03e07c2007c2001861804201000c20018060100861804000f81f0c021003e18043084002100c30080421008420182704e0180430840002018042010840201840021861084303e001800420100)
private def box11 : Box := ((78,⟨[47, 61, 127, 283, 443, 16381],[1],576522636473905971,60,16382⟩),PP77Packing.unpack 126 0x11f0c30c002184210c21804210842010084300842010860049c8f840f84002009c1bb6007e21024e10085609d0f840205814b00000c23e1000000004c009b8421084200000000568042108610c210084000a452)
private def box12 : Box := ((78,⟨[47, 61, 127, 283, 8191, 10631],[],2306014410112046759,62,10632⟩),PP77Packing.unpack 121 0x30c13861008060010840308040308610008420181f00c0f8270c21084210840003084021080061086184210084021084021008420108421084308420108402184210c300842108040210842100)
private def box13 : Box := ((78,⟨[47, 283, 443, 8191, 15493],[1],576520619383480839,60,15494⟩),PP77Packing.unpack 115 0x1323e4fc20108420010c0f8420100080421080430c030008420d8cb084220018420580004303e007c03000c3008042018607c30800610c002010843000c30800421080421084201084210)
private def box14 : Box := ((79,⟨[47, 61, 127, 283, 443, 8191],[1],288278915533713681,59,8192⟩),PP77Packing.unpack 126 0x97807f9609c178060010691f0080412049c2108421084201084210842108400000b08601860100c200591f25e04bd2047d1380040a50084201814a000010c201043e00000502800ff817f842108430c210804210804300)
private def box15 : Box := ((74,⟨[47, 283, 5843, 6143, 8191, 37591, 131071, 524287],[],2596153252232293996011752054618041,112,524288⟩),PP77Packing.unpack 132 0x2f03e007c30c30840210840210c210842100008421080042108042181f0000c21008401381f00c2100840300801f04e0100c308420010840218402007c30080420108402018420100840303e010840201840201084210)
private def box16 : Box := ((77,⟨[37, 47, 127, 283, 5843, 6143, 8191],[],4722545918586881384437,73,8192⟩),PP77Packing.unpack 157 0x1f03e1861000806001860018001f080270c300084003fc0f86010842007c30c020108400f80618420010804210806180040210804210c0030c308600018430080420108610840308402100840f81f0c030c0200180618402001080430c20010804210c308403000)
private def box17 : Box := ((76,⟨[37, 47, 127, 6791, 8191, 23371],[],73787768763849448271,67,23372⟩),PP77Packing.unpack 120 0x1827003e1003e09c3080420000181f0804002108400309e007c304e010008060108400f82700800403008420010860180006108000600100842184201080042108400f80042180042100c210084300)
private def box18 : Box := ((76,⟨[47, 127, 283, 5843, 8191, 28411],[],590310448249037080277,70,28412⟩),PP77Packing.unpack 145 0x3e07c13804308006184000f804021008601080607c0308402100842010840210843008400f8027004e100c2010804210804020108430c2100084030c30008420108402182700008600181f0c201008430804210840210840f8400201084300)
private def box19 : Box := ((78,⟨[37, 47, 127, 283, 5843, 8191],[1],2306305999635462177,62,8192⟩),PP77Packing.unpack 120 0x11391f2cb4c000a0047db02c2181f0c2018040303e10080402100842184218000421084218421861008060005816000500840210c210c0210084303e100842100c21008040b0843080430c002052)
private def box20 : Box := ((78,⟨[37, 47, 127, 5843, 6791],[],2252195275305673,52,6792⟩),PP77Packing.unpack 109 0xc0f807f86108042100c30c3084002180400f81f0c201080610084210c30008402184020181f080402010840308430842018402010842108042108421860100c02010c021840210)
private def box21 : Box := ((72,⟨[47, 127, 283, 487, 6143, 56821, 131071, 262111, 524287],[],1329230924049937189747446732593241713,121,524288⟩),PP77Packing.unpack 129 0x1381f0801f080430842010c303e18040210804210804002010c20100c3083703e0bc03008420180060010860100804218042010c020007c210080421080421806108402001084210c0210842001860108042100)
private def box22 : Box := ((73,⟨[47, 127, 283, 487, 6143, 56821, 131071, 262111],[],2535311621401898558895121817999,102,262112⟩),PP77Packing.unpack 115 0x4e184201004e09c1780004300804030c2010c021008421003e010c0201840000f84210806108004210c20100c3082f08420108400305e07c0020009c00000030c002010084210800007f84210)
private def box23 : Box := ((76,⟨[47, 127, 283, 487, 6143, 8191, 28411],[],302241475219955081272799,79,28412⟩),PP77Packing.unpack 123 0x181f0c03080400f807f8607c30842010842007c304e0000186001800421804021080607c021008042180421840f80040030804210842108600184210c20186100084210c308060000108421080421084210)
private def box24 : Box := ((76,⟨[47, 127, 283, 6143, 7103, 8191, 15583],[],2417861747017487146435243,82,15584⟩),PP77Packing.unpack 113 0x1382f08004020009c1384002100842009c0f86100804200186000184002009c1784002010003e100c0020182700842018000061000c3080040303e0100801f03e100c000218040210084210)
private def box25 : Box := ((74,⟨[47, 283, 8191, 9397, 15583, 36857, 131071],[],19807115577070250689913155439,95,131072⟩),PP77Packing.unpack 110 0x1382f084201840030842010801f0c3084002007c2100c300c0003080006108001f03e1084000207c0210003e1804030c20010003e10801f0c201008061008403086180402010840210)
private def box26 : Box := ((75,⟨[47, 283, 487, 9397, 16381, 36857],[],9444870286682711588891,74,36858⟩),PP77Packing.unpack 146 0x8607c30c2001800403084030c30804021080403081f03e1800618402100804201861000842108430003e07c1386001008421084020181f0861804201008402018421804003080421084030842100840210c02018618004300840210c0210)
private def box27 : Box := ((74,⟨[47, 283, 487, 18793, 24571, 262111],[1],604465927712529217092741,80,262112⟩),PP77Packing.unpack 138 0x111c30004e4500008012f23e47c002058000272811f08421000004c80b008022f25e592700816d80421080412586007c0210840210840009384210871f0c2100841300000023e5800004210802728011410f801402050826190140a50)
private def box28 : Box := ((74,⟨[47, 283, 487, 8191, 18793, 24571, 524287],[1],9903588653886676396690022427,94,524288⟩),PP77Packing.unpack 54 0x43e47d32c2094c938430023e09b68502814a92940000210842058421029402290842090)
private def box29 : Box := ((74,⟨[47, 8191, 18793, 24571, 275641],[1],37779127556911804411041,76,275642⟩),PP77Packing.unpack 53 0x4bc204bc1b941008fc002021f406c8b0043e0d94002010844a1043ed801605002942050)
private def box30 : Box := ((71,⟨[47, 487, 8191, 36857, 131071, 150343, 524287, 579583],[],10633871396572000418910864155336762663,124,579584⟩),PP77Packing.unpack 138 0x609c138601000804210801f03e001003e108270c003003e0001000c3086108000421008430084021080430860dc207c0201003e001003e0100842108060018402010804218004210861840218004201084210c210842100084210)
private def box31 : Box := ((72,⟨[47, 283, 487, 8191, 36857, 131071, 150343, 524287],[],5192328976574323467996429425915363,113,524288⟩),PP77Packing.unpack 82 0x1807f81f03e07c0f8040030c02010086100c0201842100842010842100c30c2010840218607c2184020108420010c02010842010842010)
private def box32 : Box := ((73,⟨[47, 283, 487, 8191, 36857, 131071, 150343],[],9903600464200568520669841949,94,150344⟩),PP77Packing.unpack 141 0x9c178027084000300802f0003e001008006180042007c30080402108421003e09c030806010c02007c210842001084030804210c21800421003e07c20010c30084021008042108421080618402010c2180042001fe1084210c300806100)
private def box33 : Box := ((75,⟨[47, 283, 487, 8191, 18793, 24571],[1],18889632308042496565221,75,24572⟩),PP77Packing.unpack 126 0x15723e47c20010aca58165000080270000814763e0102834b002a270800006089ca000010811f6c0013080420181400138027000008042001fe181f04e1008004030c00201080421001ff0861804210842010c0021002ff)
private def box34 : Box := ((75,⟨[47, 283, 6143, 8191, 18793, 46751],[],151119976240738149235363,78,46752⟩),PP77Packing.unpack 80 0x4218607c0f8610c00030c00201003e07c2100c2010c21804200100c002108601008420108430c300c2100840210804210842010)
private def box35 : Box := ((76,⟨[47, 283, 487, 6143, 8191, 18793],[1],4722600271389241642593,73,18794⟩),PP77Packing.unpack 83 0x89c03fc30c07fc30c30c2018004201843008042108042108421008618618607c0020100c300084210084201086180042010842108421002ff0)
private def box36 : Box := ((71,⟨[127, 6143, 14207, 15583, 16381, 131071, 524287, 579583, 770047],[],22300766730929446457656759944674212140551069,145,770048⟩),PP77Packing.unpack 121 0x4e1086182f08400f80001f0c20009c002100801f080402010840201086180400f8402010084218601003e10080400f8601084210842010c021804021804210c20007c002186100c2108006010840210)
private def box37 : Box := ((71,⟨[47, 127, 6143, 14207, 15583, 16381, 131071, 579583, 1048573],[],2722262502863745878300505492424373295751,132,1048574⟩),PP77Packing.unpack 103 0x2f03e07c30842010860108043000c0210c3008042100c002009c0308006001003e07c002103e00100c0218610080618420108060108042186010843000840210804210)
private def box38 : Box := ((75,⟨[47, 127, 283, 6143, 14207, 15583, 16381],[],9671537376321383268088897,84,16382⟩),PP77Packing.unpack 154 0x10c0f82f00ff05e009c3008430840300800042007c0f843008043080430080421086180402010840210860010842010842003fe10840210842100c304e09c304e1080040200bc30004e10008000600100c00308040209c210080000402010804210804210842010)
private def box39 : Box := ((71,⟨[47, 283, 15583, 16381, 24571, 75181, 1048573],[1],5070604683656395962705936579159,103,1048574⟩),PP77Packing.unpack 55 0x7372d0f861840300086010801f0c2018004300084200047c210806100063e500680042010)
private def box40 : Box := ((72,⟨[47, 283, 15583, 16381, 24571, 75181, 524287],[1],2535304759687843259457574600221,102,524288⟩),PP77Packing.unpack 135 0x51c9791f0860103e010080160004bc010f8040000011f911f084200005804393804300c021008340000f800007f81f084020047c979400210084303e100c0000b0c21084218042100842050a6b002801274c210803610804210002)
private def box41 : Box := ((73,⟨[47, 283, 15583, 16381, 24571, 37591, 131071],[1],316915496877050591475532886823,99,131072⟩),PP77Packing.unpack 129 0x25e09c2180060100c210800430c201084210840210840210c3084210861008600100860100086186184218413800004207c00003008040f80618610842100842108040020108412996d086108421804020090)
private def box42 : Box := ((73,⟨[47, 283, 15583, 16381, 24571, 75181],[1],4835719290556209212621283,83,75182⟩),PP77Packing.unpack 119 0x9f806018060001fe0dc9781600015023e049c000120100c30003e000983e47c2005840420184209084207c21008402106ca902a4132ca05822f023e40010000c0218042104c0f801f000c201000843000)
private def box43 : Box := ((75,⟨[37, 47, 127, 283, 15583, 16381, 36857],[],151124308070270381706173,78,36858⟩),PP77Packing.unpack 116 0x4210842186181f0c21000c21008403000842100c3081f00842010c300842100084210c0f8402001084210c20100842108421008618430c210084210c2100840210c210804210c000210)
private def box44 : Box := ((76,⟨[37, 47, 127, 283, 6143, 15583, 16381],[1],75564204179043678662481,77,16382⟩),PP77Packing.unpack 134 0x22f0c2010842181f03e184002108420007c308430c0201080000023743e1861008004308042047c8f84209080014093807f86181f08403081f03e1008400300000c02100c30840030804030c2108420184002003fe00980003610002ff4)
private def box45 : Box := ((77,⟨[47, 283, 487, 6143, 8191, 9397],[1],2361425783549444139597,72,9398⟩),PP77Packing.unpack 132 0x12f4c0f807f861861860010c000f840210804210c0021840210806103e07c00210081f000084210804210804210024e99000ff84210842108400209c0f80001f0c200108421008400f86001800420184210c2108402010842005fe50)
private def box46 : Box := ((77,⟨[37, 47, 127, 283, 6143, 8191, 15583],[1],37784408548351551915291,76,15584⟩),PP77Packing.unpack 125 0x93807f842182703e010c0021804210842007c20181f000842100c20108420181f0c0030008421008420181f03e18001f080402100c0210081f008042108042108402108420108042108430c2100c201008600942)
private def box47 : Box := ((77,⟨[47, 127, 283, 487, 6143, 8191, 14207],[],151136694887540102060563,78,14208⟩),PP77Packing.unpack 108 0x61807f86181f0804020181f03e180430080043084210003e1860010842018610008420103e01008042108402108430c2103e1084021080421000842010842108420108421084210)
private def box48 : Box := ((77,⟨[127, 283, 487, 6143, 8191, 10433],[],2361450734896501252451,72,10434⟩),PP77Packing.unpack 78 0x1843081f000842108061843080402108061804201008430c3000842007c0f860018618421800061080042010800421804210)
private def box49 : Box := ((78,⟨[47, 127, 283, 487, 6143, 7103],[],9225128598614234797,64,7104⟩),PP77Packing.unpack 112 0x82700ff0861840300804201861806180040303e108420108420010842010c0f81f0c000f84138027080601080040000020103e1842001860010840210084210c0201086184021080421001ff)
private def box50 : Box := ((78,⟨[37, 47, 127, 283, 487, 6143, 8191],[1],1180838539629545388099,71,8192⟩),PP77Packing.unpack 86 0x4dc03fc07fc0bfc0ffd13861861080430008607c218042100c021084218001f081f08420010c201080610c00207c030000843008420108610006d8908210)
private def box51 : Box := ((79,⟨[37, 47, 127, 283, 5843],[1],281565864929247,49,5844⟩),PP77Packing.unpack 154 0x64e07c03fc0f8040f81f00c0030c020100c0300080607c000303e001003e07c0f80402007c201840020181f000084020108042003fe10c0f8607c21008421000801f003e07c002018402010840210842100c30c0f860018430080421000c2001861084210084201084021002ff03ff)
private def box52 : Box := ((79,⟨[37, 47, 127, 487, 6791],[1],563145181793871,50,6792⟩),PP77Packing.unpack 120 0x23086108607c2108402100804210084e09ca49c00008f832700081276c001308000040f840f804218004210081f0c2100840210804210086005008402108421842108061002a6108618040210842104)
private def box53 : Box := ((79,⟨[37, 47, 127, 283, 487, 6143],[1],144162927558240189,58,6144⟩),PP77Packing.unpack 77 0x29381f04e18421000000c21084210840021000ff01ff494210c0f801f0084210842010860010801f0806180420184021008421084300)
private def box54 : Box := ((76,⟨[37, 1951, 8191, 9007, 71881],[1],295151211719235173769,69,71882⟩),PP77Packing.unpack 141 0x49c9392f08430003e1084002108400f8004204bca087c210831f25f80001080143b25e09842090860047c0120000100814a180408f9698141a01028421084200108421008421080420191f4c021084093804210c0201800054032a60050)
private def box55 : Box := ((71,⟨[37, 563, 15607, 16381, 1048573, 4194271, 4600447],[1],83076755621603138115697354715615667,117,4600448⟩),PP77Packing.unpack 131 0x1363e8bc207c020010823f08060050821f043e9003e00047c000a528061800408f80420d2a42047c21080420929419383272c020fa060004dd0f8001420d02280227081408a09680061840200d0043e9826103e07c0003000000)
private def box56 : Box := ((75,⟨[37, 127, 283, 563, 15607, 16381, 131071],[1],19342878640747515338524437,85,131072⟩),PP77Packing.unpack 158 0x1470064e10c0f80402180402007c30c200007c308400300840210008421080022f086103e07c021840200100080618600100081f08400208bc0f8421000842108411fd64923e180400210c0003fc3080420010821f000028142108400030c21804021003e10c00021000)
private def box57 : Box := ((78,⟨[37, 127, 283, 563, 1951, 8191],[1],9224627730499804881,64,8192⟩),PP77Packing.unpack 158 0x42744e07c201080607c2108040f8601804030c201008420010c0210804308402001fe10c201084210821f08430c210840f800402108042108400ad815b2c00025800618061804020184201861008402102d9f8601001ff084218618610008400210842010842000902)
private def box58 : Box := ((78,⟨[37, 127, 283, 1951, 9007],[1],18017050288615899,55,9008⟩),PP77Packing.unpack 148 0x87c03086181f081f00c308421080402108042108061806001804021080618402108601008420181f08060180420108421008400f8421842018042100c20108042184210c000a4bc0300842100cb4d0f8040210c020058024a58004210840a90)
private def box59 : Box := ((74,⟨[37, 61, 6143, 8191, 71881, 72031, 131071],[],19807163702383476110526106297,95,131072⟩),PP77Packing.unpack 150 0x303e10842100c305e100801f000801f000860100804300800607c1b80402007c002007c002180402007c13840002007c210842108042010c30c300080042186010084201842100804300804308610806010008430804304e100860100840030c02010)
private def box60 : Box := ((76,⟨[61, 283, 2251, 6143, 8191, 37591],[],18889749953476819505203,75,37592⟩),PP77Packing.unpack 136 0x7c30842100801f004e1008420010c013804201804020108400f81f000c3008400218607c00f843081f0860001084300804207c2100084308040210842010842010842010084210840f81f080403000c218004021008421084210)
private def box61 : Box := ((76,⟨[37, 127, 283, 2251, 6143, 8191, 31231],[],1208937447952647084733357,81,31232⟩),PP77Packing.unpack 113 0xc0f83705e09c30806001800402100c00138400f80402184002184201084200180006010801f0084200180402001840138610c00207c002010843000c000308060108420108421840210)
private def box62 : Box := ((74,⟨[61, 127, 283, 2251, 8191, 56821, 131071],[],77371500834706122411229367,87,131072⟩),PP77Packing.unpack 151 0x7c218430081f08402010806010860018270c138060180420018000610806108403008610084210008601086108042009c20108430000840207c138601842180042007c210842100c303e0100084210084210800001f0c20180004209c003000806010)
private def box63 : Box := ((76,⟨[61, 127, 283, 2251, 8191, 28411],[],295156298897475176807,69,28412⟩),PP77Packing.unpack 145 0x1f0c03fc30842108430c2108400201084218040300c0f804308400303e180042001084021080607c13840201843000c210080430c02108004303e0184201008043008420108430c30086010c00000f81f080420184002186010084210084210)
private def box64 : Box := ((74,⟨[283, 2251, 8191, 31231, 150343],[1],18889581530681087828829,75,150344⟩),PP77Packing.unpack 78 0xcbc204bc0a050000c3000812764e07c00210801f0800421023f87c2049c0000b00e3e1024e5063e0000000548042100842052940b00)
private def box65 : Box := ((70,⟨[61, 283, 131071, 144061, 150343, 524221],[1],19807119108729092704831846989,95,524222⟩),PP77Packing.unpack 149 0x4c9392f084201044e00584097842001081701c1f00000c924104c20584210816584021008c2100840210821f23e9c60095c0030024e00502c0323800160098042049c0210000200c20100840b4a140a9008421029421084012047c0b000284300)
private def box66 : Box := ((70,⟨[61, 283, 131071, 144061, 150343, 262111, 524287],[1],5192317432885548309565225110601713,113,524288⟩),PP77Packing.unpack 86 0xb03e180601544e18011f0811f0202c20098169801f082649d17811f28003600008bc09394225680031f040000029412528240210842108420500)
private def box67 : Box := ((71,⟨[61, 283, 131071, 144061, 150343, 262111],[1],9903578446319569834013097999,94,262112⟩),PP77Packing.unpack 84 0x12f03e1084030804300840210840300811f23e90840a591f0080410f8014a0107e323f49c00201024e0092c012000090c3008428a108421000ff01ff)
private def box68 : Box := ((75,⟨[61, 283, 8191, 18793, 72031],[1],147578513776579378869,68,72032⟩),PP77Packing.unpack 141 0x8f86186018060010c2018042100843080420108607c021084030842100084210845acbc30c0210842100c0f8403084210008421804210c0201084003fc21084218610c002108420108015a58430c2108402010842052c4b0840a50)
private def box69 : Box := ((76,⟨[61, 283, 2251, 8191, 18793],[1],4611892581125906649,63,18794⟩),PP77Packing.unpack 137 0x87c1386001842010801f03e1080420100c0f80042010084210084210812f0c03080409b824030024e4bc02049cb00c9384012d840000210843004d300c10f84300842100002844b48000402104a421081600001fe0d842102a4b0001ff)
private def box70 : Box := ((78,⟨[37, 61, 127, 283, 2251, 6143],[],288277567768353337,59,6144⟩),PP77Packing.unpack 139 0x3e0bc2001fe03fe18605fe181f000843084300080421080421800618607c2018042180403008042181f00c2018004020186010084201086108421840f84210842007c2010804200010842108400f86180042108040f8000430860108042100)
private def box71 : Box := ((78,⟨[37, 61, 127, 283, 2251, 8191],[1],1153157198888449707,61,8192⟩),PP77Packing.unpack 105 0x83e47cb25e0100811f23e1043e5802400000a007c205a2f0c3008043081f0084210084210c0021842010c200010843080014a50842005000ff00c2108601008618403080402108)
private def box72 : Box := ((78,⟨[37, 61, 127, 2251, 6791],[],1126101738204643,51,6792⟩),PP77Packing.unpack 99 0x30c2184210c30c00210804201804210c00303e1842018600100c0f80430842010c03000806180420108420108420108618402108402108421080430084210)
private def box73 : Box := ((79,⟨[37, 61, 127, 563, 1697],[],70381519782653,47,1698⟩),PP77Packing.unpack 125 0x1f0c20108430c300842108421008421840f842108430c002108042108403086010842100c2010842010842108402007c210840300c2104e180421008402010c30804201084021080421080421084210)
private def box74 : Box := ((79,⟨[37, 127, 283, 563, 1951],[1],1126190664204591,51,1952⟩),PP77Packing.unpack 110 0x4dc30861842108042010c0210842100842186181f04e184201003e0001080618600100840210842100080420108421843080420100c201080610c210c201008402184021000ff01ff6)
private def box75 : Box := ((79,⟨[37, 127, 283, 563, 2927],[],563191538378069,50,2928⟩),PP77Packing.unpack 74 0x108607c2010c30086186108004030c210000c0f84020010840218601800430c02010804210842108430c0021860010)
private def box76 : Box := ((77,⟨[283, 751, 4513, 6091],[1],4504376495574069,53,6092⟩),PP77Packing.unpack 74 0x4e18618400f8420108006108042108402108420050c0f801f08420184210c200018040210c300804210842010c20100)
private def box77 : Box := ((72,⟨[61, 283, 6007, 6091, 56827, 131071, 262111],[],316914576461511297342471104129,99,262112⟩),PP77Packing.unpack 101 0xc30c207c2001861804210806180430800421003e1008402108420100842108421008618607c03008420108610080618421080421804021086180042100842010)
private def box78 : Box := ((70,⟨[37, 6091, 16381, 31231, 131071, 524287, 579583, 1153343],[],1361129893837773480025712924716587941317,131,1153344⟩),PP77Packing.unpack 117 0x303e104e0bc013800002f0840000002100840304e1800400f8004020010c210804201083706e01008004021004e0100c210800042007c0f8403000800061084308040210800403086100840300)
private def box79 : Box := ((71,⟨[37, 6007, 6091, 16381, 31231, 131071, 524287, 579583],[1],21267673031223596001834122733928788999,125,579584⟩),PP77Packing.unpack 150 0x89c97a5f08270804002100000043e0000000186010c17804030003e0010801f000806010084210c030008420d08421080007f84130c210c300804020592703e010840210c300804300811f23f10000c20102a649c2010048011f0c2100842010805a5000)
private def box80 : Box := ((73,⟨[37, 283, 6007, 6091, 16381, 31231, 131071],[1],19807135957313793670076038077,95,131072⟩),PP77Packing.unpack 137 0x14700c21084201003e10c308004030801f0c00300800421023e1842050084a004dc2001fe10c30c200108421080618421008430c0021804021084210086108061847000c003000801f0000c210084003084020104c0000b000)
private def box81 : Box := ((75,⟨[61, 283, 6007, 6091, 8191, 14207],[],18890129347785708365779,75,14208⟩),PP77Packing.unpack 114 0x181f03e10000c2010084210806181f0c0210843008061084210c2108400210c2010842108061861008042108420103e07c030080430c0021084210842100084210c02001fe108421084210)
private def box82 : Box := ((73,⟨[37, 61, 283, 1523, 6007, 16381, 24571, 524287],[],316913678708865100413878352919,99,524288⟩),PP77Packing.unpack 125 0x30c305e07c30c201000804030c0f84000300080270c201006e180060018402007c0200108402010000c2010c00303e09c207c2000100c0020104e000001840210c1784000f8000000421080607c0210c021000)
private def box83 : Box := ((77,⟨[37, 61, 283, 6007, 6091],[1],18018498755427837,55,6092⟩),PP77Packing.unpack 86 0x49c210c30842001084200108430c03000840b00ff25e4fc007fc2089c3080421804308006100841a981f0c201002cb000023e0580000001605000)
private def box84 : Box := ((67,⟨[37, 283, 6143, 16381, 31231, 1048573, 4194271, 6152191, 24948607],[],5708991142954688582561467528958678328834403201,153,24948608⟩),PP77Packing.unpack 97 0x5e10842100c2108042007c138270804020007c03080042100c3084020108042180006184300080421080610842100c0f86018006001080618420100840210)
private def box85 : Box := ((74,⟨[37, 61, 283, 751, 6091, 16381, 24571],[],302233706117249071341497,79,24572⟩),PP77Packing.unpack 116 0xc138421084210c201004e10c0200181f04e100086180402010801f0084021840021861084201008430084200108402180430842100804210842100842108430c0210840210840f8600100)
private def box86 : Box := ((68,⟨[61, 751, 16381, 56821, 194911, 524287, 579583, 4194271],[],2722260887407942454686845643270785620627,132,4194272⟩),PP77Packing.unpack 115 0x3e09c00f86181f084030842100804210084218042010842100c138001f0c2100c20018610003e10008042180402010c02100c303e07c0210804308042108061008042100842010842000010)
private def box87 : Box := ((73,⟨[61, 283, 751, 6091, 16381, 56821],[],18889793632009839640331,75,56822⟩),PP77Packing.unpack 157 0x6180421080430c2108607c0f8004030c201080420108402108402108430c3086100840218004207c002010842180402182f04e001861008421003e07c00021084021860100804013800600104e1804030086001008421003e18006001086108420010c0201000ff)
private def box88 : Box := ((78,⟨[283, 751, 1523, 4513],[1],1126279002258957,51,4514⟩),PP77Packing.unpack 127 0x11782f43e500826102c2010002c218618420108042100842010861842010c020108421800007f84218607c303e00108402108061080421804201084210806186010c0f800040021842001084210842100840b00)
private def box89 : Box := ((78,⟨[37, 61, 283, 751, 6091],[1],2252687292379941,52,6092⟩),PP77Packing.unpack 116 0x938421807f842108420dc13800402003fe07c0f81f03e01000c201000086180006010c300084000f81f03e07c002100c2000010c200180430c02000186010c30c002100008004210c30842180042005fe50)
private def box90 : Box := ((75,⟨[61, 1697, 6007, 6143, 8191, 9397],[],75562984127884692692663,77,9398⟩),PP77Packing.unpack 149 0x1f0842018270c138600010080421004e108000607c218421080402184030080042108420184210c00210c20104e010c210800601008402108400f8270842100c0210840210c3080402100842100c207c210842001008421084021084210860100)
private def box91 : Box := ((78,⟨[37, 127, 751, 1697, 1951],[1],9008217671758113,54,1952⟩),PP77Packing.unpack 136 0x25e182700804210c00210804204bc207c0021080278c200d8402180421840210000c2018402052c20108421082402184210084308607c00300008025a49ea10c02180061842018402010c21084021084210284a10840250)
private def box92 : Box := ((72,⟨[127, 283, 6007, 6143, 8191, 15607, 28411, 131071],[],162259792547289613471629350927689,108,131072⟩),PP77Packing.unpack 151 0x2704e0dc21004e0180402010842007c030080403084200100080618042010005e10801f0c00178610c0003000804201800430c210800400f860007c3000804200108006184021003e09c0f842108040218040021000081f0008040f81f080402100c20100)
private def box93 : Box := ((71,⟨[127, 283, 6007, 6143, 16381, 28411, 131071, 249727],[],5192308288234714254014706233129539,113,249728⟩),PP77Packing.unpack 133 0x1f0c1f84030c30080601080061008027084300000802f08618004200007c30c0308042007c2018000421000804000f8270c20100840308000610c200100843008403008270c02100840201804030c218040210084210)
private def box94 : Box := ((73,⟨[127, 283, 1951, 6007, 6143, 16381, 28411],[],309489291596531140170188317,89,28412⟩),PP77Packing.unpack 131 0x21807f842181f00c1386184200184200181f00003e00010006e108610c02010c02100804013842108600010c000300840020bc20184000f84300c20100842108400138610086108042100080060010842186100804210)
private def box95 : Box := ((67,⟨[127, 6007, 8191, 56821, 131071, 249727, 524287, 579583, 786271],[],713623878228832857873215399289491658262132541,150,786272⟩),PP77Packing.unpack 116 0x2708060181f05e0103e07c20010080061843008042100861008004218421008420181f008040138402007c2001008040f86108040021080618601084201084210840002103e100c0300804210)
private def box96 : Box := ((68,⟨[127, 6007, 8191, 24571, 56821, 131071, 249727, 524287, 579583],[],22300774557322668839118796923633326849341841,145,579584⟩),PP77Packing.unpack 83 0x3e01fe07c218060bc0f81f00800420100080400210c0f860007c0002018042108403084303e100840003080421084021003e01086100843000)
private def box97 : Box := ((64,⟨[127, 283, 1951, 6007, 524221, 524287, 786271, 67108351, 930955231],[],1461501639230392787042397076331251546258125719993,161,930955232⟩),PP77Packing.unpack 130 0x1782703e000108402184002100c300840218610c000200dc300c001386000007c138004021008000270c002001080421861860100c0002010843008040f8402184021008401380270840210c210806100840002010)
private def box98 : Box := ((68,⟨[127, 283, 1951, 6007, 24571, 56821, 131071, 524221, 524287],[],5444525076416197430286386656178535729023,133,524288⟩),PP77Packing.unpack 106 0x1f06e1003e09c1b801f084021804000138430804000207c020108420108042001fe10c02108042108042100842007c3008000430804210c000200bc21084002010c00021084210)
private def box99 : Box := ((69,⟨[127, 283, 1951, 6007, 24571, 56821, 131071, 262111, 524287],[],2722267731175450668038470593199456295093,132,524288⟩),PP77Packing.unpack 150 0x6181f0c303e108420182f0008400210c00020181f003e01080040207c00f843080420010840218402010840218421842100081f08061084200108042007c0f8600184021080400f86100842186100084201008403084218420108040210c210804210)
private def box100 : Box := ((70,⟨[127, 283, 6007, 8191, 24571, 56821, 131071, 249727],[],20769290225677369887011218073447243,115,249728⟩),PP77Packing.unpack 157 0x3e1003e01fe18607c210861008400f82f0800270c03000c21861008042100840210c0002001008042184300080421860001084210086181f008420108042108400210842180607c0f8600100c02007c138040300080060100c0f84201008420108610008421840210)
private def box101 : Box := ((74,⟨[127, 283, 6007, 6143, 7103, 8191, 15607],[],309499247942331379694661707,89,15608⟩),PP77Packing.unpack 129 0x181f08400f81f0804210c2010c0021086180042018420100842100c3080430080430804201807f8618607c13861800006010084020108402104e010806000186104e010c0201800040218400218618042010084210)
private def box102 : Box := ((69,⟨[283, 6143, 8191, 131071, 144167, 150343, 499423],[],5192317314961659299451691244186219,113,499424⟩),PP77Packing.unpack 103 0xc13861800421004e103e18430800430800001f00c21080600018042108421008061804210842100804308402100c0f86184201084308600108402100c00210084300)
private def box103 : Box := ((65,⟨[6007, 6143, 131071, 499423, 524221, 524287, 579583, 1202743],[1],356812169095678548276530710542841011747049209,149,1202744⟩),PP77Packing.unpack 135 0x97961804300286138601023e49c938402100840a04bc00000000210080403080420181f08040300801f08402108042108420184300c02010c030c0201081631a1f23e49c130002a40a0500c01323e580600580026580024210)
private def box104 : Box := ((68,⟨[283, 6007, 6143, 131071, 150343, 499423, 524221],[1],41538588931527248318547753371324307,116,524222⟩),PP77Packing.unpack 138 0x10f9370c020cdc308421800601081270084308040b23e07c020102c300825247c3080042100c3000842010842100080430084003fd30843008000618430c2010084020108420d8408fa610c0209b6106c205200004940210840b00)
private def box105 : Box := ((70,⟨[283, 6007, 6143, 15607, 131071, 150343, 262111],[1],649042989742851650089408978416633,110,262112⟩),PP77Packing.unpack 92 0x11f43e01fe47c2184021043e184308402180421008421081610842102da108421086000000591f086180043080421584210842180342108421080016050)
private def box106 : Box := ((71,⟨[283, 6143, 8191, 15607, 18793, 131071, 144167],[],20282665031791074698639057963021,105,144168⟩),PP77Packing.unpack 127 0x303e0bc218601000084300804210084003fc303e09c21080270804030c21084021008610804201084030c00300804201860184218004210840210084308400210c3080042103e0001084218618004201804210)
private def box107 : Box := ((72,⟨[283, 6007, 6143, 8191, 15607, 112757],[],38686333821722727094607879,86,112758⟩),PP77Packing.unpack 95 0x8430c30c0f82708040300804030c0030003e1840201804021800610840210860010086184013840300842018004300842010843084210080421084210)
private def box108 : Box := ((73,⟨[283, 6007, 6143, 8191, 15607, 18793],[1],19343338458232354806059913,85,18794⟩),PP77Packing.unpack 105 0x9382708400210000ff2c07fc8f84210c303e1804218600010c02010c021084021806010c300806180042010c30c20010842108042108400bfca5814021084210c30842100804210)
private def box109 : Box := ((74,⟨[283, 1951, 6007, 6143, 9397, 16381],[1],2418053287943482402024551,82,16382⟩),PP77Packing.unpack 116 0x1249c0f840021840f840201080400b0842181f0c21842100c3008042010c0308600007c0f80001f03e010080607c2010804201080421008430c0210804030c0210c2010084210842010840a500)
private def box110 : Box := ((71,⟨[127, 283, 6007, 14207, 15607, 16381, 24571, 131071],[],649041665945955930007636397176411,110,131072⟩),PP77Packing.unpack 160 0x6103e07c304e18421080421080400f80421804201080420007c1380610003e18004210861806010000802f0840308040201840210c002100842184201003e0103e00100843000c21081f0861008421008607c020108402108042180420108402100842103e010084300)
private def box111 : Box := ((76,⟨[127, 283, 1951, 6007, 6143, 7103],[],4723462927897658575661,73,7104⟩),PP77Packing.unpack 130 0x40f807f86181f05e0184300003e0180402010860010080421804021804007fc21861804201817f86181ff840f86181f03e10c002184020010c200100c30801f0c210840210804210084020108400013fc21086108430084308040210)
private def box112 : Box := ((76,⟨[37, 127, 283, 1951, 6007, 6143, 8191],[1],604614559694140373736387,80,8192⟩),PP77Packing.unpack 94 0x6d34cb24e186186010840210c2010840303e10c20100800420103e10801f00c20100840210860010842103e01861080420108042108014a0001fe03fe10843002ff)
private def box113 : Box := ((78,⟨[37, 127, 283, 1951, 6007],[1, 1],36048102947834697,56,6008⟩),PP77Packing.unpack 127 0x1b43e181f0840f8043080402108420184207c021000c21860018610080607c2108042108421842001084030c02108042108400210086108402001fe03fe58430c021842100c3008601804201084021084210845ad2)
private def box114 : Box := ((79,⟨[37, 61, 283, 751, 1523],[1],563264282760573,50,1524⟩),PP77Packing.unpack 131 0x9e50842103e10080610840210801f000842108007f92f01ff084303e07c0209c138402001861800402100084021084003080400bfc218430c0f8400f80402108403008420181f00080402108042108400210861008412007fe00050)
private def box115 : Box := ((79,⟨[37, 61, 127, 751, 1697],[1],281651090711043,49,1698⟩),PP77Packing.unpack 110 0x4fc03fc308430084201084300c2010860047cb02c1201084210c21008421840210c00a047c207c07fc210c30801f000840210c00210861008420108165084210c02103e0010800420090)
private def box116 : Box := ((79,⟨[37, 127, 283, 751, 1951],[1, 1],4506762995475921,53,1952⟩),PP77Packing.unpack 88 0x21f00ff23e108618040f804300084210084300c2100048421084218618610084210c20100c2010c0210804210c210008430c2100804210816050)
private def box117 : Box := ((80,⟨[47, 61, 127, 283, 443],[1],35194593521391,46,444⟩),PP77Packing.unpack 137 0x22704e01fe1084303e108040210084201804207c1384030084030008430004e18040300804200186001080430c1386100080420108042108402108421084030c0f843000c0f8060010084308420108430804201084210008421001ff0)
private def box118 : Box := ((80,⟨[37, 61, 127, 283, 563],[1],35211496933101,46,564⟩),PP77Packing.unpack 115 0x247086018600001fe03ff4bd2005fe07fe103e1804013fc30c30084021003e07c2100c2001080618607c02180040300081f0008421080421084201084210802ff837f9610842001084210842108421861008600100)
private def box119 : Box := ((80,⟨[37, 47, 127, 283, 487],[1, 1],70403513376969,47,488⟩),PP77Packing.unpack 90 0x12f00ff01ff02ff09659610c201086184300c308004021080430081605280141a929429084303e018402108042108402186184020186010840210084300)
private def box120 : Box := ((80,⟨[37, 61, 127, 283, 751],[1, 1],140908530355731,48,752⟩),PP77Packing.unpack 78 0x25e5a649c3000804210842102d8f86100c021003e1024e047c02000102d42108400021081f084218042009c00000b02a007f80ff817f96900)
private def box121 : Box := ((81,⟨[37, 47, 61, 127, 283],[1, 1],8818509889107,44,284⟩),PP77Packing.unpack 127 0x13f00ff01ff02ff03ff43e108402105e009c03000806100802f0c201003e00018004020108421800421083408f84308607c0f84002009c0210080420184201008421086010842100841381f000c000f800403080402010814a050)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts0 : (((rowGood true box0 [] ∧ (rowGood true box1 [] ∧ rowGood true box2 [])) ∧ (rowGood true box3 [] ∧ (rowGood true box4 [box3,box2] ∧ rowGood true box5 []))) ∧ ((rowGood true box6 [] ∧ (rowGood true box7 [box6,box4,box5] ∧ rowGood true box8 [box0,box1,box7])) ∧ (rowGood true box9 [] ∧ (rowGood true box10 [box9] ∧ rowGood true box11 [])))) :=
 ⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts1 : (((rowGood true box12 [] ∧ (rowGood true box13 [] ∧ rowGood true box14 [box12,box13,box11])) ∧ (rowGood true box15 [] ∧ (rowGood true box16 [box15] ∧ rowGood true box17 []))) ∧ ((rowGood true box18 [] ∧ (rowGood true box19 [] ∧ rowGood true box20 [box17])) ∧ (rowGood true box21 [] ∧ (rowGood true box22 [box21] ∧ rowGood true box23 [box22])))) :=
 ⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts2 : (((rowGood true box24 [] ∧ (rowGood true box25 [] ∧ rowGood true box26 [])) ∧ (rowGood true box27 [] ∧ (rowGood true box28 [] ∧ rowGood true box29 []))) ∧ ((rowGood true box30 [] ∧ (rowGood true box31 [box30] ∧ rowGood true box32 [box31])) ∧ (rowGood true box33 [box27,box29,box28] ∧ (rowGood true box34 [] ∧ rowGood true box35 [box33,box32,box34])))) :=
 ⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts3 : (((rowGood true box36 [] ∧ (rowGood true box37 [] ∧ rowGood true box38 [box36,box37])) ∧ (rowGood true box39 [] ∧ (rowGood true box40 [box39] ∧ rowGood true box41 []))) ∧ ((rowGood true box42 [box40] ∧ (rowGood true box43 [] ∧ rowGood true box44 [box42,box41,box43])) ∧ (rowGood true box45 [box25,box26,box35] ∧ (rowGood true box46 [box44] ∧ rowGood true box47 [box38])))) :=
 ⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts4 : (((rowGood true box48 [] ∧ (rowGood true box49 [box24,box23] ∧ rowGood true box50 [box45,box48,box47,box46])) ∧ (rowGood true box51 [box16,box20,box18,box19] ∧ (rowGood true box52 [] ∧ rowGood true box53 [box49,box50]))) ∧ ((rowGood true box54 [] ∧ (rowGood true box55 [] ∧ rowGood true box56 [box55])) ∧ ((rowGood true box57 [box54,box56] ∧ rowGood true box58 []) ∧ (rowGood true box59 [] ∧ rowGood true box60 [])))) :=
 ⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts5 : (((rowGood true box61 [] ∧ (rowGood true box62 [] ∧ rowGood true box63 [box62])) ∧ (rowGood true box64 [] ∧ (rowGood true box65 [] ∧ rowGood true box66 []))) ∧ ((rowGood true box67 [box65,box66] ∧ (rowGood true box68 [box67] ∧ rowGood true box69 [box64,box68])) ∧ (rowGood true box70 [box61,box60,box59] ∧ (rowGood true box71 [box69] ∧ rowGood true box72 [])))) :=
 ⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts6 : (((rowGood true box73 [] ∧ (rowGood true box74 [box57,box58] ∧ rowGood true box75 [])) ∧ (rowGood true box76 [] ∧ (rowGood true box77 [] ∧ rowGood true box78 []))) ∧ ((rowGood true box79 [box78] ∧ (rowGood true box80 [box79] ∧ rowGood true box81 [box77])) ∧ (rowGood true box82 [] ∧ (rowGood true box83 [box81,box80] ∧ rowGood true box84 [])))) :=
 ⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts7 : (((rowGood true box85 [] ∧ (rowGood true box86 [] ∧ rowGood true box87 [box86])) ∧ (rowGood true box88 [box76] ∧ (rowGood true box89 [box85,box84,box87] ∧ rowGood true box90 []))) ∧ ((rowGood true box91 [] ∧ (rowGood true box92 [] ∧ rowGood true box93 [])) ∧ (rowGood true box94 [box93] ∧ (rowGood true box95 [] ∧ rowGood true box96 [box95])))) :=
 ⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts8 : (((rowGood true box97 [] ∧ (rowGood true box98 [box97] ∧ rowGood true box99 [])) ∧ (rowGood true box100 [box96] ∧ (rowGood true box101 [box92] ∧ rowGood true box102 []))) ∧ ((rowGood true box103 [] ∧ (rowGood true box104 [box103] ∧ rowGood true box105 [box104])) ∧ (rowGood true box106 [box102] ∧ (rowGood true box107 [] ∧ rowGood true box108 [box107,box106,box105])))) :=
 ⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts9 : (((rowGood true box109 [] ∧ (rowGood true box110 [] ∧ rowGood true box111 [box101,box94,box100,box98,box99])) ∧ (rowGood true box112 [box108,box109,box110] ∧ (rowGood true box113 [box111,box112] ∧ rowGood true box114 [box88,box83,box82,box89]))) ∧ ((rowGood true box115 [box91,box90] ∧ (rowGood true box116 [box113] ∧ rowGood true box117 [box10,box14])) ∧ ((rowGood true box118 [box73,box74,box70,box72,box63,box71,box75] ∧ rowGood true box119 [box51,box53,box52]) ∧ (rowGood true box120 [box114,box115,box116] ∧ rowGood true box121 [box117,box119,box118,box120])))) :=
 ⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩
private def ticket0 : Ticket true := giveRows box0 [] facts0.1.1.1
private def ticket1 : Ticket true := giveRows box1 [] facts0.1.1.2.1
private def ticket2 : Ticket true := giveRows box2 [] facts0.1.1.2.2
private def ticket3 : Ticket true := giveRows box3 [] facts0.1.2.1
private def ticket4 : Ticket true := giveRows box4 [ticket3,ticket2] facts0.1.2.2.1
private def ticket5 : Ticket true := giveRows box5 [] facts0.1.2.2.2
private def ticket6 : Ticket true := giveRows box6 [] facts0.2.1.1
private def ticket7 : Ticket true := giveRows box7 [ticket6,ticket4,ticket5] facts0.2.1.2.1
private def ticket8 : Ticket true := giveRows box8 [ticket0,ticket1,ticket7] facts0.2.1.2.2
private def ticket9 : Ticket true := giveRows box9 [] facts0.2.2.1
private def ticket10 : Ticket true := giveRows box10 [ticket9] facts0.2.2.2.1
private def ticket11 : Ticket true := giveRows box11 [] facts0.2.2.2.2
private def ticket12 : Ticket true := giveRows box12 [] facts1.1.1.1
private def ticket13 : Ticket true := giveRows box13 [] facts1.1.1.2.1
private def ticket14 : Ticket true := giveRows box14 [ticket12,ticket13,ticket11] facts1.1.1.2.2
private def ticket15 : Ticket true := giveRows box15 [] facts1.1.2.1
private def ticket16 : Ticket true := giveRows box16 [ticket15] facts1.1.2.2.1
private def ticket17 : Ticket true := giveRows box17 [] facts1.1.2.2.2
private def ticket18 : Ticket true := giveRows box18 [] facts1.2.1.1
private def ticket19 : Ticket true := giveRows box19 [] facts1.2.1.2.1
private def ticket20 : Ticket true := giveRows box20 [ticket17] facts1.2.1.2.2
private def ticket21 : Ticket true := giveRows box21 [] facts1.2.2.1
private def ticket22 : Ticket true := giveRows box22 [ticket21] facts1.2.2.2.1
private def ticket23 : Ticket true := giveRows box23 [ticket22] facts1.2.2.2.2
private def ticket24 : Ticket true := giveRows box24 [] facts2.1.1.1
private def ticket25 : Ticket true := giveRows box25 [] facts2.1.1.2.1
private def ticket26 : Ticket true := giveRows box26 [] facts2.1.1.2.2
private def ticket27 : Ticket true := giveRows box27 [] facts2.1.2.1
private def ticket28 : Ticket true := giveRows box28 [] facts2.1.2.2.1
private def ticket29 : Ticket true := giveRows box29 [] facts2.1.2.2.2
private def ticket30 : Ticket true := giveRows box30 [] facts2.2.1.1
private def ticket31 : Ticket true := giveRows box31 [ticket30] facts2.2.1.2.1
private def ticket32 : Ticket true := giveRows box32 [ticket31] facts2.2.1.2.2
private def ticket33 : Ticket true := giveRows box33 [ticket27,ticket29,ticket28] facts2.2.2.1
private def ticket34 : Ticket true := giveRows box34 [] facts2.2.2.2.1
private def ticket35 : Ticket true := giveRows box35 [ticket33,ticket32,ticket34] facts2.2.2.2.2
private def ticket36 : Ticket true := giveRows box36 [] facts3.1.1.1
private def ticket37 : Ticket true := giveRows box37 [] facts3.1.1.2.1
private def ticket38 : Ticket true := giveRows box38 [ticket36,ticket37] facts3.1.1.2.2
private def ticket39 : Ticket true := giveRows box39 [] facts3.1.2.1
private def ticket40 : Ticket true := giveRows box40 [ticket39] facts3.1.2.2.1
private def ticket41 : Ticket true := giveRows box41 [] facts3.1.2.2.2
private def ticket42 : Ticket true := giveRows box42 [ticket40] facts3.2.1.1
private def ticket43 : Ticket true := giveRows box43 [] facts3.2.1.2.1
private def ticket44 : Ticket true := giveRows box44 [ticket42,ticket41,ticket43] facts3.2.1.2.2
private def ticket45 : Ticket true := giveRows box45 [ticket25,ticket26,ticket35] facts3.2.2.1
private def ticket46 : Ticket true := giveRows box46 [ticket44] facts3.2.2.2.1
private def ticket47 : Ticket true := giveRows box47 [ticket38] facts3.2.2.2.2
private def ticket48 : Ticket true := giveRows box48 [] facts4.1.1.1
private def ticket49 : Ticket true := giveRows box49 [ticket24,ticket23] facts4.1.1.2.1
private def ticket50 : Ticket true := giveRows box50 [ticket45,ticket48,ticket47,ticket46] facts4.1.1.2.2
private def ticket51 : Ticket true := giveRows box51 [ticket16,ticket20,ticket18,ticket19] facts4.1.2.1
private def ticket52 : Ticket true := giveRows box52 [] facts4.1.2.2.1
private def ticket53 : Ticket true := giveRows box53 [ticket49,ticket50] facts4.1.2.2.2
private def ticket54 : Ticket true := giveRows box54 [] facts4.2.1.1
private def ticket55 : Ticket true := giveRows box55 [] facts4.2.1.2.1
private def ticket56 : Ticket true := giveRows box56 [ticket55] facts4.2.1.2.2
private def ticket57 : Ticket true := giveRows box57 [ticket54,ticket56] facts4.2.2.1.1
private def ticket58 : Ticket true := giveRows box58 [] facts4.2.2.1.2
private def ticket59 : Ticket true := giveRows box59 [] facts4.2.2.2.1
private def ticket60 : Ticket true := giveRows box60 [] facts4.2.2.2.2
private def ticket61 : Ticket true := giveRows box61 [] facts5.1.1.1
private def ticket62 : Ticket true := giveRows box62 [] facts5.1.1.2.1
private def ticket63 : Ticket true := giveRows box63 [ticket62] facts5.1.1.2.2
private def ticket64 : Ticket true := giveRows box64 [] facts5.1.2.1
private def ticket65 : Ticket true := giveRows box65 [] facts5.1.2.2.1
private def ticket66 : Ticket true := giveRows box66 [] facts5.1.2.2.2
private def ticket67 : Ticket true := giveRows box67 [ticket65,ticket66] facts5.2.1.1
private def ticket68 : Ticket true := giveRows box68 [ticket67] facts5.2.1.2.1
private def ticket69 : Ticket true := giveRows box69 [ticket64,ticket68] facts5.2.1.2.2
private def ticket70 : Ticket true := giveRows box70 [ticket61,ticket60,ticket59] facts5.2.2.1
private def ticket71 : Ticket true := giveRows box71 [ticket69] facts5.2.2.2.1
private def ticket72 : Ticket true := giveRows box72 [] facts5.2.2.2.2
private def ticket73 : Ticket true := giveRows box73 [] facts6.1.1.1
private def ticket74 : Ticket true := giveRows box74 [ticket57,ticket58] facts6.1.1.2.1
private def ticket75 : Ticket true := giveRows box75 [] facts6.1.1.2.2
private def ticket76 : Ticket true := giveRows box76 [] facts6.1.2.1
private def ticket77 : Ticket true := giveRows box77 [] facts6.1.2.2.1
private def ticket78 : Ticket true := giveRows box78 [] facts6.1.2.2.2
private def ticket79 : Ticket true := giveRows box79 [ticket78] facts6.2.1.1
private def ticket80 : Ticket true := giveRows box80 [ticket79] facts6.2.1.2.1
private def ticket81 : Ticket true := giveRows box81 [ticket77] facts6.2.1.2.2
private def ticket82 : Ticket true := giveRows box82 [] facts6.2.2.1
private def ticket83 : Ticket true := giveRows box83 [ticket81,ticket80] facts6.2.2.2.1
private def ticket84 : Ticket true := giveRows box84 [] facts6.2.2.2.2
private def ticket85 : Ticket true := giveRows box85 [] facts7.1.1.1
private def ticket86 : Ticket true := giveRows box86 [] facts7.1.1.2.1
private def ticket87 : Ticket true := giveRows box87 [ticket86] facts7.1.1.2.2
private def ticket88 : Ticket true := giveRows box88 [ticket76] facts7.1.2.1
private def ticket89 : Ticket true := giveRows box89 [ticket85,ticket84,ticket87] facts7.1.2.2.1
private def ticket90 : Ticket true := giveRows box90 [] facts7.1.2.2.2
private def ticket91 : Ticket true := giveRows box91 [] facts7.2.1.1
private def ticket92 : Ticket true := giveRows box92 [] facts7.2.1.2.1
private def ticket93 : Ticket true := giveRows box93 [] facts7.2.1.2.2
private def ticket94 : Ticket true := giveRows box94 [ticket93] facts7.2.2.1
private def ticket95 : Ticket true := giveRows box95 [] facts7.2.2.2.1
private def ticket96 : Ticket true := giveRows box96 [ticket95] facts7.2.2.2.2
private def ticket97 : Ticket true := giveRows box97 [] facts8.1.1.1
private def ticket98 : Ticket true := giveRows box98 [ticket97] facts8.1.1.2.1
private def ticket99 : Ticket true := giveRows box99 [] facts8.1.1.2.2
private def ticket100 : Ticket true := giveRows box100 [ticket96] facts8.1.2.1
private def ticket101 : Ticket true := giveRows box101 [ticket92] facts8.1.2.2.1
private def ticket102 : Ticket true := giveRows box102 [] facts8.1.2.2.2
private def ticket103 : Ticket true := giveRows box103 [] facts8.2.1.1
private def ticket104 : Ticket true := giveRows box104 [ticket103] facts8.2.1.2.1
private def ticket105 : Ticket true := giveRows box105 [ticket104] facts8.2.1.2.2
private def ticket106 : Ticket true := giveRows box106 [ticket102] facts8.2.2.1
private def ticket107 : Ticket true := giveRows box107 [] facts8.2.2.2.1
private def ticket108 : Ticket true := giveRows box108 [ticket107,ticket106,ticket105] facts8.2.2.2.2
private def ticket109 : Ticket true := giveRows box109 [] facts9.1.1.1
private def ticket110 : Ticket true := giveRows box110 [] facts9.1.1.2.1
private def ticket111 : Ticket true := giveRows box111 [ticket101,ticket94,ticket100,ticket98,ticket99] facts9.1.1.2.2
private def ticket112 : Ticket true := giveRows box112 [ticket108,ticket109,ticket110] facts9.1.2.1
private def ticket113 : Ticket true := giveRows box113 [ticket111,ticket112] facts9.1.2.2.1
private def ticket114 : Ticket true := giveRows box114 [ticket88,ticket83,ticket82,ticket89] facts9.1.2.2.2
private def ticket115 : Ticket true := giveRows box115 [ticket91,ticket90] facts9.2.1.1
private def ticket116 : Ticket true := giveRows box116 [ticket113] facts9.2.1.2.1
private def ticket117 : Ticket true := giveRows box117 [ticket10,ticket14] facts9.2.1.2.2
private def ticket118 : Ticket true := giveRows box118 [ticket73,ticket74,ticket70,ticket72,ticket63,ticket71,ticket75] facts9.2.2.1.1
private def ticket119 : Ticket true := giveRows box119 [ticket51,ticket53,ticket52] facts9.2.2.1.2
private def ticket120 : Ticket true := giveRows box120 [ticket114,ticket115,ticket116] facts9.2.2.2.1
private def ticket121 : Ticket true := giveRows box121 [ticket117,ticket119,ticket118,ticket120] facts9.2.2.2.2

theorem checked0 : Closed true (81,(⟨[37, 47, 61, 127, 283],[2],8818509889107,44,284⟩ : Node)) := ticket8.property
theorem checked1 : Closed true (81,(⟨[37, 47, 61, 127, 283],[1, 1],8818509889107,44,284⟩ : Node)) := ticket121.property
end PP77After283

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1.H2 := 
  PP77After283.uniform PP77After283.checked0 PP77After283.checked1
