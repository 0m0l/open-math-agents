import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1

/-!
For the 71, 73 and 127 residual equation, suppose 281 is the least ordinary
prime. Its successor consumes one of the two factors of three. The remaining
forest has a single factor of three. An exhaustive guided certificate excludes
that forest, so the uniform bound holds with P = 0.

The residual normalization is RGerhardt-Pressmind's. JinhyeokYun independently
investigated the least-prime cases and other finite searches in PRs 101289
and 101329. This proof uses the exponent-eleven census developed by kaleidoKurt
and the verified dyadic-row algorithm from PR 67114.
-/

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
bound, based on the path method of @studer and MatriX- in PR #42675.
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

/-! Checked dyadic rows used in the 71, 73 and 127 branch.
The row algorithm and the range and completeness proofs are taken from the
credited 23-and-31 certificate. The 2,000 row witnesses are specific to this branch. -/
namespace OMA.ResidualRows
open ElevenCensusReplay Core243Event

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
    baseline present s lo hi=ElevenCensusReplay.choices present s lo hi := by
  simp only [baseline,ElevenCensusReplay.choices,candidates,shifts,List.filter_filter,List.map_flatMap,List.filter_flatMap,scan_eq,Bool.and_comm]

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

/-- Bit j marks a surviving dyadic candidate 2*d*2^j-1. -/
private def survivors : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n+1, z, m =>
    if m == 0 then [] else
    let xs := survivors n (2*z) (m/2)
    if m%2 == 1 then (z-1)::xs else xs
private def r (d v : Nat) (left right : Cache) : Cache :=
  .node d (((2*d) <<< (v%64))-2) (survivors (v%64) (2*d) (v/64)) left right
private def l (d v : Nat) : Cache := r d v .nil .nil

def rr32 : Cache := (r 3337 17507 (r 743 134226591 (r 127 1073741870 (r 47 524848 (r 3 8461266 (l 1 68740716028) (l 31 5772704814189)) (r 73 16846892 (l 71 524466) (l 93 4873))) (r 281 8796093022379 (r 213 520 (l 191 52) (l 219 4107)) (r 381 86219 (l 283 65576) (l 383 8329)))) (r 1523 138 (r 849 330 (r 761 19 (l 751 268) (l 843 6791)) (r 1123 16781348 (l 991 65822) (l 1457 33440))) (r 2251 1048 (r 1697 532501 (l 1531 1140921452) (l 2201 2147485859)) (r 2971 5389 (l 2263 13) (l 3061 78))))) (r 6791 16 (r 5921 31 (r 3937 262239 (r 3371 12 (l 3369 328) (l 3431 163)) (r 5183 2204 (l 3967 4211811) (l 5827 13))) (r 6121 16846943 (r 6007 262170 (l 5969 8589934622) (l 6091 66575)) (r 6673 12 (l 6143 663710) (l 6737 655)))) (r 9271 1048925 (r 8191 4398046516328 (r 7927 1140850717 (l 7873 65816) (l 7933 4387)) (r 8977 39 (l 8803 285) (l 9017 2130591))) (r 13561 4378857502 (r 11887 1110 (l 9343 1048623) (l 12241 21239137)) (r 13943 8522277 (l 13723 24) .nil)))))
def rr33 : Cache := (r 79733 8396827 (r 47461 65567 (r 24257 549755945511 (r 20659 67387416 (r 19951 268436571 (l 18541 21748797473) (l 20513 2130068)) (r 23311 1047 (l 20731 65570) (l 23773 69644))) (r 35687 534 (r 24571 268436570 (l 24481 1327139) (l 26947 67125274)) (r 36067 274945294372 (l 35941 273944667) (l 39901 16777304)))) (r 70361 22 (r 54031 4171 (r 48991 17592253169705 (l 47533 11) (l 49141 1358959645)) (r 63463 32 (l 62983 18) (l 63487 23))) (r 72031 93 (r 71881 16406 (l 70423 4120) (l 71957 34896619556)) (r 74167 67371035 (l 72343 1114134) (l 79523 522))))) (r 142621 4294967581 (r 107791 69645 (r 94361 14 (r 81979 67125271 (l 79801 16782360) (l 82051 275)) (r 103447 24 (l 97927 67125280) (l 106783 1048858))) (r 125857 4194325 (r 108701 2147483812 (l 108061 67108885) (l 111763 21)) (r 131071 285230122 (l 126943 1118238) (l 140863 16777243)))) (r 189281 13 (r 149503 268435490 (r 144061 23 (l 143743 4294967582) (l 144271 16777241)) (r 164323 4104 (l 159821 13) (l 185039 532))) (r 208783 10 (r 194911 4115 (l 194437 16415) (l 195967 31)) (r 223087 4210706 (l 215519 7) .nil)))))
def rr16 : Cache := (r 16381 65574 rr32 rr33)
def rr34 : Cache := (r 507901 16777243 (r 391711 4299227229 (r 289633 26 (r 278471 2184 (r 262111 68786585696 (l 253951 5372908639) (l 278287 83)) (r 281657 661 (l 279527 526871) (l 289591 4120))) (r 331711 277 (r 292421 162 (l 290701 267281) (l 317809 1048914)) (r 384977 539107357 (l 370031 16) (l 388111 17181000030)))) (r 434591 20 (r 425413 13 (r 420391 268701719 (l 413741 32920) (l 423799 68158744)) (r 429941 139 (l 426497 16) (l 434431 9))) (r 446833 1048595 (r 435737 654 (l 434803 285212699) (l 439121 8388769)) (r 503809 1043 (l 448439 2228244) (l 507811 16778260))))) (r 642619 262226 (r 574771 262168 (r 558983 40971 (r 524287 17179870313 (l 524221 4311744544) (l 556573 4113)) (r 563243 2097171 (l 562817 2138128) (l 570991 262163))) (r 581561 32 (r 579109 16722 (l 578671 4179) (l 579583 65815)) (r 635617 4195345 (l 597943 22) (l 637367 8388631)))) (r 769907 36315294 (r 658241 17 (r 655321 1064986 (l 642661 262167) (l 656407 278609)) (r 745951 81943 (l 663353 2078) (l 751967 167911958))) (r 780161 2192 (r 776221 4294987806 (l 770047 71303209) (l 777367 16466)) (r 783487 27 (l 783421 1090519321) .nil)))))
def rr35 : Cache := (r 1285237 10 (r 1117981 17 (r 989953 268 (r 892351 4116 (r 869111 2069 (l 854263 268435479) (l 871427 8396823)) (r 974333 139 (l 893593 26) (l 974357 557075))) (r 1040257 4194337 (r 1007491 4115 (l 1006729 4214866) (l 1015423 283)) (r 1048573 268501024 (l 1048447 4456543) (l 1112893 4108)))) (r 1157341 13 (r 1140079 22 (r 1122661 1043 (l 1118077 16459) (l 1126627 86)) (r 1147337 32784 (l 1140967 67125269) (l 1149943 4296016156))) (r 1169683 1048603 (r 1163051 23 (l 1158217 16) (l 1163263 4132)) (r 1195813 268439577 (l 1186561 1346633756) .nil)))) (r 1681373 8337 (r 1554607 83 (r 1503743 144 (r 1316411 559124 (l 1312813 65557) (l 1491967 26)) (r 1517221 4172 (l 1514057 8206) (l 1518721 1037))) (r 1572511 5145 (r 1564481 134217760 (l 1554733 4112) (l 1566847 26)) (r 1654963 4363 (l 1572607 262162) (l 1655081 11)))) (r 1738469 521 (r 1719313 65551 (r 1701703 69899 (l 1695149 23) (l 1708543 24)) (r 1735807 89 (l 1722247 16405) (l 1738151 18))) (r 1787113 65809 (r 1770761 14 (l 1756483 268435490) (l 1784513 545259554)) (r 1967131 65868 (l 1793683 65804) .nil)))))
def rr17 : Cache := (r 786271 4259859 rr34 rr35)
def rr8 : Cache := (r 253921 268435483 rr16 rr17)
def rr36 : Cache := (r 3120643 20 (r 2621093 43025 (r 2245039 66582 (r 2096893 38 (r 2031103 278 (l 2029567 1041) (l 2080387 263192)) (r 2230667 40976 (l 2227487 8208) (l 2236153 15))) (r 2318053 21 (r 2301671 2147516446 (l 2253253 1052689) (l 2302577 537526298)) (r 2373247 85 (l 2325613 10) (l 2542471 20)))) (r 2960623 17 (r 2632891 262168 (r 2625383 2630289 (l 2623693 1048591) (l 2632837 1050)) (r 2653687 263249 (l 2644069 4194322) (l 2960497 1040))) (r 3104887 103 (r 3034441 11 (l 2983889 9) (l 3079627 16)) (r 3109213 15 (l 3109087 18) (l 3120517 83))))) (r 3959621 17 (r 3422269 65811 (r 3310273 17 (r 3135487 1052 (l 3128771 27) (l 3309881 32781)) (r 3369731 18 (l 3364303 273) (l 3390391 1049627))) (r 3576343 16777239 (r 3478361 8 (l 3471613 23) (l 3541331 23)) (r 3897331 275 (l 3587293 10) (l 3934261 278606)))) (r 4505873 146 (r 4454941 65615 (r 4194271 1048861 (l 4063201 81) (l 4452401 16)) (r 4472401 268 (l 4471793 2060) (l 4472431 1035))) (r 4603061 14 (r 4507577 9 (l 4506511 16408) (l 4600447 1046)) (r 4632799 22 (l 4605247 26) .nil)))))
def rr37 : Cache := (r 6879161 2063 (r 5952937 1032 (r 5247103 6 (r 5067553 69648 (r 4636663 4125 (l 4635823 17) (l 4746493 4114)) (r 5114201 10 (l 5108947 1044) (l 5136353 654))) (r 5265857 15 (r 5252861 15 (l 5247313 15) (l 5258263 14)) (r 5820509 10 (l 5307373 14) (l 5825473 4114)))) (r 6241033 16 (r 6160337 8223 (r 6027547 21 (l 6014971 1042) (l 6074977 4194327)) (r 6221857 12 (l 6209773 1048604) (l 6240907 4194321))) (r 6725491 65551 (r 6290047 84 (l 6267367 1045) (l 6620561 6)) (r 6873883 12 (l 6780737 2695) .nil)))) (r 8943721 12 (r 8062849 16654 (r 7026641 13 (r 6915697 1098 (l 6888797 8945686) (l 6952817 19)) (r 7868521 15 (l 7626001 65547) (l 8059801 21))) (r 8126431 1095763290 (r 8125441 23 (l 8123383 21) (l 8126401 83)) (r 8909881 14 (l 8908759 13) (l 8935847 131215)))) (r 9210449 33554453 (r 9147937 1036 (r 9065051 2064 (l 9012953 35684501) (l 9138539 17)) (r 9198493 19 (l 9187561 269) (l 9199543 26))) (r 9306041 152 (r 9265741 1310993 (l 9233407 23) (l 9266839 4109)) (r 9492991 1048595 (l 9357281 549890556066) .nil)))))
def rr18 : Cache := (r 4632871 333 rr36 rr37)
def rr38 : Cache := (r 13478893 16777235 (r 12031441 16400 (r 10493239 4194322 (r 10205753 33555093 (r 10134727 15 (l 10126091 2188) (l 10134827 2147483675)) (r 10411333 16 (l 10228331 7) (l 10492189 1102))) (r 10577407 80 (r 10516453 8 (l 10501531 4194321) (l 10531783 275)) (r 11934287 654 (l 10614713 131093) (l 11935697 23)))) (r 12534271 4456471 (r 12171083 7 (r 12053563 269 (l 12031471 65807) (l 12126017 14)) (r 12436729 11 (l 12319217 8211) (l 12474367 13))) (r 13137769 5129 (r 12540421 1311000 (l 12535807 16403) (l 12580093 25)) (r 13450793 12 (l 13239703 12) (l 13477393 1048592))))) (r 16121761 16405 (r 13805027 141 (r 13743787 262236 (r 13561567 16 (l 13561441 262223) (l 13612751 144)) (r 13757921 13 (l 13746643 69645) (l 13796863 22))) (r 14193901 9 (r 13913657 8389142 (l 13906903 10) (l 14165897 2182)) (r 14305591 1314832 (l 14304133 269549596) (l 15737047 12)))) (r 16252861 28 (r 16248823 26 (r 16123903 12 (l 16121887 278612) (l 16248703 4122)) (r 16250851 4194327 (l 16249951 8) (l 16252801 4194327))) (r 17843677 8 (r 16646017 16469 (l 16252897 88) (l 16777183 27)) (r 17889727 16465 (l 17889601 16781332) .nil)))))
def rr39 : Cache := (r 24638387 17 (r 20395553 34834 (r 18420991 16778263 (r 18241217 527 (r 18028391 2189 (l 18023491 75) (l 18030521 20)) (r 18295747 73 (l 18255361 1131542) (l 18395863 65550))) (r 18986881 278 (r 18538423 69647 (l 18466303 281) (l 18609881 2069)) (r 19758377 12 (l 19134103 4104) (l 20339743 272)))) (r 20989261 15 (r 20563943 33292 (r 20435741 17 (l 20411647 15) (l 20560961 11)) (r 20821543 16 (l 20761891 1118223) (l 20984377 76))) (r 23871347 523 (r 21346733 8 (l 21154813 4112) (l 23867117 13)) (r 24062851 13 (l 23871457 20) .nil)))) (r 27555761 11 (r 27014237 2056 (r 25079311 268697623 (r 24887809 1048848 (l 24641489 29) (l 25034561 8388643)) (r 25161727 18 (l 25083391 1045) (l 26904833 15))) (r 27487573 69651 (r 27333367 22 (l 27122947 16400) (l 27378151 4103)) (r 27515651 32784 (l 27492163 18) (l 27517487 8209)))) (r 28594903 8 (r 28332049 8 (r 27593233 7 (l 27555881 2070) (l 27811481 12)) (r 28386271 7 (l 28332103 262) (l 28555073 32780))) (r 31178647 1099 (r 30205067 10250 (l 30203093 13) (l 31177591 4194322)) (r 32243773 1052688 (l 31739161 11) .nil)))))
def rr19 : Cache := (r 17960029 339 rr38 rr39)
def rr9 : Cache := (r 9568183 19 rr18 rr19)
def rr4 : Cache := (r 2013457 278547 rr8 rr9)
def rr40 : Cache := (r 37219691 2073 (r 36046981 16653 (r 33292033 21 (r 32505727 23 (r 32251903 23 (l 32251777 262161) (l 32501857 83)) (r 32505793 24 (l 32505763 16777241) (l 33288097 17))) (r 35770439 11 (r 33554167 1056 (l 33548287 32) (l 35342449 73)) (r 35920057 17 (l 35779207 262221) (l 35925151 1099)))) (r 36778057 72 (r 36061153 17 (r 36054581 140 (l 36051811 1294) (l 36060971 12)) (r 36482387 2073 (l 36260173 5) (l 36591493 69643))) (r 37067647 262228 (r 36803071 18 (l 36783391 1100) (l 37063681 16)) (r 37137467 152 (l 37093093 14) (l 37209727 16397))))) (r 41973247 13 (r 40361743 267 (r 37429697 2065 (r 37224377 2097177 (l 37224163 1048857) (l 37429123 20)) (r 38272951 1053716 (l 38268133 17) (l 38273023 285212695))) (r 40808741 13 (r 40504363 12 (l 40503241 262416) (l 40679269 4113)) (r 41085641 7 (l 40823011 1310993) (l 41940497 12)))) (r 48504641 8390677 (r 42309559 8 (r 42127297 78 (l 42010343 663568) (l 42309349 267)) (r 42457087 1050 (l 42454591 16412) (l 48498911 12))) (r 49277009 19 (r 48892079 8204 (l 48560047 21) (l 49209343 9)) (r 49747297 262157 (l 49282931 8388627) .nil)))))
def rr41 : Cache := (r 56747791 12 (r 54673361 524314 (r 53389657 16 (r 50320351 82960 (r 50137111 1376530 (l 50063201 8388632) (l 50138623 24)) (r 52962521 34956 (l 52545107 11) (l 52964833 12))) (r 54451003 7 (r 53810047 15 (l 53810017 76) (l 54450973 21)) (r 54663397 1038 (l 54454423 1048591) (l 54673337 2621464)))) (r 55623103 18 (r 55219981 1065044 (r 55111691 526357 (l 54975101 146) (l 55185343 11)) (r 55319903 13 (l 55220107 1042) (l 55622891 11))) (r 56203211 12 (r 55768367 532625 (l 55627577 138) (l 56123401 13)) (r 56663587 73 (l 56213431 73) .nil)))) (r 66576067 1043 (r 64503427 262225 (r 61871317 1038 (r 57188503 4109 (l 57110527 262164) (l 57194551 10)) (r 63445103 13 (l 62357293 266) (l 64502791 11))) (r 65003683 269 (r 64946143 10 (l 64930057 1104) (l 64983427 262161)) (r 65011447 274877924386 (l 65003713 4113) (l 66572383 15)))) (r 72095033 2105360 (r 71268949 65552 (r 67108351 1048863 (l 66584449 268435480) (l 70684897 10)) (r 71558413 20 (l 71477759 6) (l 71841247 262159))) (r 73552147 16396 (r 73491217 11 (l 72105373 11) (l 73530607 1035)) (r 73566781 80 (l 73557439 9) .nil)))))
def rr20 : Cache := (r 49930303 12 rr40 rr41)
def rr42 : Cache := (r 84918199 282895 (r 81582929 13 (r 75938761 16399 (r 74135293 65547 (r 74125879 4364 (l 73858247 14) (l 74125927 1035)) (r 74439737 32913 (l 74177413 14) (l 74448683 8724))) (r 79024531 1036 (r 76536631 16395 (l 76528513 16777494) (l 76545829 1048850)) (r 80945609 8208 (l 80723359 74) (l 81008657 12)))) (r 83872111 25 (r 83047493 131089 (r 81645953 16 (l 81612613 8) (l 83047373 528)) (r 83290591 12 (l 83289541 81935) (l 83363689 1034))) (r 84250783 15 (r 84245831 524432 (l 83945839 4112) (l 84250303 65804)) (r 84902723 32906 (l 84254593 19) (l 84917983 1048595))))) (r 99494467 9 (r 97200097 14 (r 96991901 34828 (r 94735777 10 (l 93209723 9) (l 96251497 24)) (r 97034407 13 (l 97009091 8388627) (l 97116127 73))) (r 98553971 134742043 (r 97795969 1052756 (l 97200127 15) (l 98400667 12)) (r 99356287 19 (l 98554111 17490) (l 99356671 4115)))) (r 100335583 65560 (r 100138817 136445980 (r 99551743 23 (l 99502849 263182) (l 100126211 32913)) (r 100278271 16402 (l 100266031 15) (l 100323367 67108886))) (r 105929657 32780 (r 100646911 4110 (l 100628483 12) (l 105102121 1302)) (r 107620033 9 (l 107620003 65547) .nil)))))
def rr43 : Cache := (r 142762657 76 (r 123743339 9 (r 112426861 1099 (r 110377097 12 (r 109781261 16 (l 108492511 11) (l 109972021 16403)) (r 111078151 10 (l 110439961 15) (l 111246137 34833))) (r 114220927 16393 (r 113486311 70 (l 113328577 10) (l 114220543 270)) (r 114793303 14 (l 114379831 8) (l 122740229 8202)))) (r 129950473 268 (r 128861311 65551 (r 124710293 147 (l 123745877 650) (l 126700423 4110)) (r 129006853 14 (l 128958721 1099) (l 129852187 11))) (r 142450303 4105 (r 133152769 66581 (l 130022401 5138) (l 133168771 65557)) (r 142556989 4113 (l 142476641 11) .nil)))) (r 147734401 67372053 (r 147078977 147 (r 144208313 2064 (r 143680231 79 (l 142955447 10) (l 144081151 14)) (r 146042761 16401 (l 145929689 15) (l 147052237 1042))) (r 147324647 32907 (r 147192733 4112 (l 147085753 8) (l 147214303 16)) (r 147707477 8 (l 147367889 22) (l 147730423 23)))) (r 151868251 9 (r 148549741 13 (r 148354543 13 (l 148270519 10) (l 148373221 13)) (r 148879403 40979 (l 148549867 16401) (l 148897663 23))) (r 153047683 14 (r 151887871 77 (l 151869331 14) (l 151895047 19)) (r 153073189 1039 (l 153064063 1118482) .nil)))))
def rr21 : Cache := (r 107817613 4107 rr42 rr43)
def rr10 : Cache := (r 73607041 12 rr20 rr21)
def rr44 : Cache := (r 200523871 1052692 (r 192502963 4110 (r 168500537 2060 (r 166442557 15 (r 163165811 7 (l 163164233 524431) (l 163292047 11)) (r 167891869 19 (l 166727251 78) (l 168088121 32779))) (r 189479809 9 (r 169807621 1048592 (l 169217869 9) (l 186102187 8)) (r 190970447 140 (l 190493983 4106) (l 192479071 13)))) (r 198689087 25 (r 195591937 82 (r 194060887 16396 (l 192503551 267) (l 194203297 74)) (r 197108221 18 (l 197096191 1064978) (l 197130737 15))) (r 199708897 262162 (r 198989569 20491 (l 198712831 85) (l 199102471 65616)) (r 200277443 534 (l 200253377 18) (l 200519821 1114130))))) (r 222183233 2097176 (r 216984961 16649 (r 201281407 1045 (r 200555743 275 (l 200548351 16777235) (l 200669701 268435483)) (r 213534371 9 (l 211850083 12) (l 213770551 11))) (r 220745177 8 (r 220446977 25 (l 219900403 265) (l 220447489 266575)) (r 220878901 4103 (l 220766107 15) (l 222142741 12)))) (r 226633151 17 (r 222619577 131603 (r 222514693 9 (l 222510307 1035) (l 222618511 14)) (r 223073467 19 (l 223073341 4176) (l 224853721 74))) (r 226972621 19 (r 226960381 13 (l 226656751 4365) (l 226963351 8)) (r 228889093 9 (l 228400283 10) .nil)))))
def rr45 : Cache := (r 297758947 1043 (r 287360461 262414 (r 260045791 4277268 (r 257755009 9 (r 251434501 16396 (l 229566853 7) (l 253768171 16649)) (r 257950081 13 (l 257917441 5259282) (l 259979263 16781336))) (r 285525313 12 (r 266305411 79 (l 260046847 22) (l 285523919 9)) (r 286163131 265 (l 285903109 13) (l 286194751 11)))) (r 294392731 14 (r 288487271 8 (r 288414487 11 (l 287364709 267) (l 288416383 12)) (r 294282721 1035 (l 291859331 15) (l 294350653 17))) (r 295460863 29 (r 294649013 151 (l 294428671 1036) (l 295424797 262167)) (r 296746159 13 (l 296710501 76) .nil)))) (r 329023087 10 (r 316295227 11 (r 303775741 4264212 (r 297793303 272 (l 297793241 143) (l 303720121 11)) (r 306151423 23 (l 303792127 16) (l 306181783 16))) (r 325433869 5132 (r 322893817 13 (l 322893661 4107) (l 323773459 20559)) (r 326584087 14 (l 326331713 144) (l 326972537 11)))) (r 336983323 11 (r 335750047 8 (r 335488253 15 (l 333454501 4107) (l 335524351 14)) (r 336080383 13 (l 335832631 262224) (l 336973981 18))) (r 338476399 262159 (r 337018249 4169 (l 337001003 2186) (l 338474791 1032)) (r 339594511 13 (l 338477053 10) .nil)))))
def rr22 : Cache := (r 228890551 72 rr44 rr45)
def rr46 : Cache := (r 443428123 266 (r 398206849 78 (r 388798981 65548 (r 381942257 19 (r 381926911 12 (l 381895727 10) (l 381941551 1354)) (r 388476409 1114129 (l 388457023 268) (l 388753051 9))) (r 397425151 66837 (r 391183873 21 (l 389853209 10) (l 397353917 521)) (r 398011903 16 (l 397425661 262161) (l 398204941 16)))) (r 433970129 10 (r 401291941 18 (r 400506563 8590068255 (l 400504843 20) (l 401096887 13)) (r 402513931 14 (l 402497551 66572) (l 431323367 2236433))) (r 440893883 2574 (r 439792207 263187 (l 437383927 78) (l 439891453 12)) (r 440894977 12 (l 440894851 11) (l 441418807 10))))) (r 519958657 74 (r 494983507 12 (r 446170577 2055 (r 445020613 15 (l 444983057 32906) (l 446146681 12)) (r 449707441 1097 (l 449704601 137) (l 459173431 11))) (r 502882181 524304 (r 498858343 264 (l 498841171 16398) (l 502871867 7)) (r 516026527 72 (l 515445247 12) (l 519825433 4111)))) (r 565477727 10 (r 520092673 1048850 (r 520022017 1034 (l 519962623 65804) (l 520029463 11)) (r 532672417 13 (l 532610821 4457494) (l 536866807 4194325))) (r 572245871 11 (r 570989737 73 (l 570228481 8) (l 571050721 16398)) (r 572326897 7 (l 572323057 13) .nil)))))
def rr47 : Cache := (r 632262143 9 (r 590938111 5199 (r 588700183 14 (r 584866369 65811 (r 584171551 17 (l 576976601 32786) (l 584175103 9)) (r 588365473 13 (l 588315907 25) (l 588366811 11))) (r 588856201 4109 (r 588774301 13 (l 588749521 16713) (l 588775423 19)) (r 590005921 80 (l 589471711 1310994) (l 590813527 80)))) (r 598878017 8519698 (r 593229463 4107 (r 593007031 1031 (l 593006959 5) (l 593078401 10)) (r 593492863 15 (l 593420719 65806) (l 594197941 7))) (r 607576063 270 (r 607551103 4109 (l 607501897 12) (l 607551487 18)) (r 612366631 8 (l 612228103 4294967323) .nil)))) (r 739835071 72 (r 671489989 329 (r 647546917 11 (r 633437471 10 (l 632582527 11) (l 633507971 10)) (r 653167553 8203 (l 647564681 15) (l 653941879 75))) (r 674002423 268 (r 672294251 20 (l 671566639 4107) (l 674002361 10)) (r 679345591 263181 (l 674038711 4168) (l 683081513 16)))) (r 777018103 14 (r 763884467 131087 (r 763789997 10249 (l 745660543 13) (l 763883101 264)) (r 771522079 327 (l 763886159 9) (l 776071391 7))) (r 794851327 16402 (r 782362799 8203 (l 777596431 10) (l 788527601 142)) (r 798835969 1036 (l 796413697 262159) .nil)))))
def rr23 : Cache := (r 576906311 2056 rr46 rr47)
def rr11 : Cache := (r 372511453 8 rr22 rr23)
def rr5 : Cache := (r 162016333 4104 rr10 rr11)
def rr2 : Cache := (r 32247967 8 rr4 rr5)
def rr48 : Cache := (r 1038999817 8 (r 881790463 13 (r 867916241 11 (r 802582351 276 (r 802224127 12 (l 802193407 16) (l 802521571 277)) (r 802683397 262169 (l 802668511 1041) (l 847434487 10))) (r 879602177 533007 (r 874664407 76 (l 871305881 8) (l 874767853 4110)) (r 879850903 14 (l 879781783 7) (l 879855901 13)))) (r 915113911 1035 (r 889933241 524302 (r 882982333 8 (l 882956227 13) (l 883013249 521)) (r 890369891 138 (l 890042297 139) (l 915107863 4106))) (r 1007170999 70 (r 997673569 65549 (l 918346789 1032) (l 997741567 12)) (r 1031931007 7 (l 1015593443 8212) (l 1032056737 82))))) (r 1142050981 7 (r 1039996897 262157 (r 1039786243 12 (r 1039587403 15 (l 1039135843 10) (l 1039603783 11)) (r 1039794337 15 (l 1039790113 13) (l 1039917313 6))) (r 1130953997 135 (r 1073602561 82 (l 1040179177 262160) (l 1073733343 1048598)) (r 1140320029 76 (l 1140313219 72) (l 1141971547 1034)))) (r 1153953131 14 (r 1153657951 272 (r 1149604831 264 (l 1144645031 14) (l 1153657913 11)) (r 1153810421 11 (l 1153666433 8200) (l 1153948871 17))) (r 1176624367 262165 (r 1168341961 4364 (l 1160320607 8200) (l 1169727023 2056)) (r 1177405981 16 (l 1177398913 16) .nil)))))
def rr49 : Cache := (r 1307890361 141 (r 1191032383 10 (r 1181876221 9 (r 1178919377 131085 (r 1178590151 21 (l 1177714687 19) (l 1178727617 8206)) (r 1181627053 4107 (l 1178941957 20) (l 1181867207 2062))) (r 1186458853 267 (r 1186007299 18 (l 1185110281 332) (l 1186028449 9)) (r 1186985983 4108 (l 1186978693 13) (l 1188394351 16393)))) (r 1224596353 25 (r 1214929627 8 (r 1191178927 18 (l 1191172963 17) (l 1191179993 32785)) (r 1224512503 14 (l 1215159241 16396) (l 1224579073 268))) (r 1305326851 16653 (r 1224734431 20 (l 1224734359 20) (l 1296130631 14)) (r 1307883757 8 (l 1306344349 272) .nil)))) (r 1527770861 140 (r 1348004011 7 (r 1316169697 8 (r 1315897537 6 (l 1311082117 8) (l 1316092321 4366)) (r 1332641353 4103 (l 1328757967 8) (l 1342990849 1034))) (r 1358626783 65555 (r 1348040119 6 (l 1348004863 7) (l 1348068551 14)) (r 1527707647 12 (l 1527587279 8204) (l 1527769169 8207)))) (r 1576865791 1035 (r 1553909263 265 (r 1551959231 13 (l 1527772271 11) (l 1552148321 14)) (r 1564725551 12 (l 1564540559 12) (l 1576769489 16))) (r 1592047489 16394 (r 1577046271 5200 (l 1577045849 19) (l 1591852417 13)) (r 1604142187 8 (l 1592633467 17) .nil)))))
def rr24 : Cache := (r 1177547479 16398 rr48 rr49)
def rr50 : Cache := (r 1813161281 8 (r 1752201601 4104 (r 1694873447 518 (r 1605172357 17419 (r 1604452351 14 (l 1604445943 18) (l 1605165697 16465)) (r 1610251231 1037 (l 1605365263 16) (l 1610283007 11))) (r 1749325477 1034 (r 1745460949 72 (l 1735879687 8) (l 1749228703 4109)) (r 1749535661 7 (l 1749328813 4104) (l 1749545719 1100)))) (r 1765929853 15 (r 1759569181 13 (r 1759195759 4105 (l 1759168781 10) (l 1759558063 15)) (r 1763579911 15 (l 1763576383 7) (l 1763580737 2063))) (r 1780083301 11 (r 1767043423 11 (l 1766958397 14) (l 1777453831 9)) (r 1798828697 524302 (l 1780955653 4115) (l 1798832081 2188))))) (r 2064113473 9 (r 1953608281 72 (r 1827522953 8201 (r 1815682327 17419 (l 1815664507 7) (l 1816624891 65803)) (r 1830919681 16 (l 1830066223 7) (l 1831087543 9))) (r 2063585281 77 (r 1995483089 14 (l 1995365777 11) (l 2030124637 6)) (r 2063858077 1036 (l 2063600521 11) (l 2064113347 13)))) (r 2080366303 4117 (r 2079833983 65553 (r 2079453283 10 (l 2077761823 7) (l 2079584707 16)) (r 2080112641 267 (l 2079846529 11) (l 2080358881 4112))) (r 2147205121 4109 (r 2130702241 15 (l 2130434143 13) (l 2147074051 77)) (r 2147483647 29 (l 2147477503 1048597) .nil)))))
def rr51 : Cache := (r 2430187411 14 (r 2353650163 7 (r 2307333631 4109 (r 2284201477 8 (r 2280923683 11 (l 2279718127 14) (l 2280928669 1034)) (r 2298883687 19 (l 2289885113 8330) (l 2298917389 4104))) (r 2307911303 9 (r 2307906617 15 (l 2307631847 9) (l 2307909173 9)) (r 2339465857 73 (l 2334872767 4194324) (l 2352970447 75)))) (r 2372664193 14 (r 2363454887 523 (r 2354810839 4108 (l 2354654083 4111) (l 2363303251 4107)) (r 2370220561 20 (l 2363734343 6) (l 2372383903 13))) (r 2382346423 17 (r 2382060223 274 (l 2381928377 32778) (l 2382345857 525)) (r 2395500607 17424 (l 2395220411 16) .nil)))) (r 2686661251 9 (r 2590249477 16 (r 2449008643 11 (r 2430205951 82 (l 2430205927 15) (l 2448903073 15)) (r 2449454191 262222 (l 2449024951 83) (l 2583147361 9))) (r 2657508487 17418 (r 2615779333 4107 (l 2603470669 16652) (l 2631655333 12)) (r 2665138963 9 (l 2657520517 1039) (l 2684194769 9)))) (r 3103912541 10 (r 2732089403 18 (r 2717232901 266 (l 2689175473 13) (l 2717384633 10)) (r 3055538009 18 (l 2732325979 262158) (l 3080044897 13))) (r 3107267617 6 (r 3104297023 1048591 (l 3104296451 14) (l 3104303327 9)) (r 3107691583 9 (l 3107656183 9) .nil)))))
def rr25 : Cache := (r 2226791443 7 rr50 rr51)
def rr12 : Cache := (r 1604440111 74 rr24 rr25)
def rr52 : Cache := (r 3522130151 14 (r 3204439087 16 (r 3153731551 278799 (r 3119137057 1032 (r 3110403073 17 (l 3110291617 7) (l 3118635283 8)) (r 3153539071 270 (l 3129469103 11) (l 3153719551 14))) (r 3179017201 66576 (r 3154092541 16666 (l 3154092497 8207) (l 3154110403 4110)) (r 3179401207 262160 (l 3179389247 136) (l 3195539329 8)))) (r 3210739711 1302 (r 3209160727 9 (r 3208749151 65616 (l 3204441953 2129939) (l 3208880221 78)) (r 3210331393 265 (l 3209166847 1105) (l 3210343183 4114))) (r 3499088101 11 (r 3490921771 10 (l 3443843071 265) (l 3498667639 11)) (r 3518409281 14 (l 3499091437 262158) (l 3518972383 7))))) (r 4062364429 9 (r 3626121073 4110 (r 3544883431 20490 (r 3527148223 269 (l 3527063873 8388626) (l 3540838793 7)) (r 3561913231 262477 (l 3554487271 10) (l 3596840111 13))) (r 3866019083 9 (r 3655073791 11 (l 3644640547 7) (l 3659982943 7)) (r 3903232171 10 (l 3903226531 9) (l 3959554057 1034)))) (r 4159689091 1039 (r 4156023049 73 (r 4128227329 16400 (l 4127170561 11) (l 4155499867 1032)) (r 4159168771 4364 (l 4158645193 16) (l 4159668223 17))) (r 4160716831 13 (r 4159971331 20497 (l 4159700983 14) (l 4160217091 278542)) (r 4260632449 12 (l 4160741383 65548) .nil)))))
def rr53 : Cache := (r 4790927681 11 (r 4710166333 10 (r 4615812737 8519698 (r 4294434817 16 (r 4261412863 24 (l 4261379209 65615) (l 4294148101 1035)) (r 4568404559 9 (l 4561823881 10) (l 4614664321 6))) (r 4678930951 73 (r 4669745489 14 (l 4615827553 4107) (l 4669763537 12)) (r 4705931917 9 (l 4678931921 2059) (l 4706524399 65620)))) (r 4745319043 4110 (r 4727337757 16394 (r 4726639193 7 (l 4715772401 2061) (l 4726900757 41612)) (r 4727495879 11 (l 4727468701 65548) (l 4727500831 82194))) (r 4753571519 8 (r 4747364353 10 (l 4745835631 4104) (l 4747942789 8)) (r 4764692921 24 (l 4753581997 4456468) .nil)))) (r 5206972549 8 (r 4897796803 273 (r 4860411901 13 (r 4859800051 1030 (l 4859783959 9) (l 4860052891 10)) (r 4860664777 9 (l 4860608503 15) (l 4860673921 81932))) (r 4898908381 1035 (r 4898342047 10 (l 4898049901 79) (l 4898413441 71303196)) (r 4898937727 14 (l 4898909623 14) (l 5184378781 11)))) (r 6111083443 8 (r 5392124701 7 (r 5391733057 21 (l 5231561443 4106) (l 5392050049 1093)) (r 5954919881 9 (l 5433524423 43660) (l 6111052847 2055))) (r 6208600733 11 (r 6160113473 9 (l 6160089407 8330) (l 6208593857 11)) (r 6258932237 138 (l 6258180143 7) .nil)))))
def rr26 : Cache := (r 4260888607 8 rr52 rr53)
def rr54 : Cache := (r 7109815133 11 (r 6421299361 73 (r 6408845897 33587224 (r 6367605121 1033 (r 6358026527 9 (l 6358026211 4367) (l 6358778303 2061)) (r 6407722817 8396818 (l 6390684577 5) (l 6408105007 16))) (r 6417809407 14 (r 6417544087 1032 (l 6416989261 14) (l 6417797167 13)) (r 6418333693 4111 (l 6418315333 11) (l 6420658807 8)))) (r 6943516847 7 (r 6833856287 13 (r 6440960011 12 (l 6421428901 74) (l 6441005023 12)) (r 6915273571 11 (l 6901206887 8) (l 6943329881 14))) (r 7054296377 35339 (r 6997341881 10 (l 6997331941 1037) (l 6998190161 2059)) (r 7063674763 10 (l 7054323641 136) (l 7108960981 9))))) (r 8256453769 20 (r 7194549121 4194331 (r 7120332823 7 (r 7119752767 262157 (l 7109869567 80) (l 7119757241 9)) (r 7123826393 18 (l 7122959057 16) (l 7123826461 82))) (r 7346129953 5 (r 7310133641 12 (l 7252232803 65550) (l 7310147393 14)) (r 8108826881 148 (l 7346726923 65548) (l 8109303617 12)))) (r 8522760577 20 (r 8318329609 15 (r 8317329793 10 (l 8312038171 263) (l 8318158873 15)) (r 8320475263 19 (l 8318374531 1094) (l 8321465311 333))) (r 8588877823 17 (r 8588345347 16 (l 8522760703 18) (l 8588861443 18)) (r 9122362009 15 (l 9116747113 6) .nil)))))
def rr55 : Cache := (r 10463070017 8 (r 9528286303 14 (r 9419183113 15 (r 9413039821 16458 (r 9230527357 70 (l 9122559109 71) (l 9411908719 17418)) (r 9414670849 9 (l 9413048797 18) (l 9414981481 265))) (r 9487908889 271 (r 9431475947 15 (l 9431355391 1048592) (l 9454982741 11)) (r 9495829261 16399 (l 9490694113 271) (l 9507162463 7)))) (r 9796099801 267 (r 9719581561 5 (r 9580873453 263 (l 9528287233 1048591) (l 9719121151 4111)) (r 9720805267 1029 (l 9720307711 14) (l 9795640321 1048591))) (r 10442614807 75 (r 10400135843 10 (l 9796817539 1036) (l 10442611951 18)) (r 10450754791 1103 (l 10450684043 521) .nil)))) (r 12222201809 16 (r 10784320879 13 (r 10651758097 73 (r 10547016371 9 (l 10463120119 17417) (l 10547040437 34954)) (r 10743917449 5198 (l 10660987081 264) (l 10784034367 13))) (r 10928348269 9 (r 10868366209 65554 (l 10831265509 79) (l 10868993797 15)) (r 12220701697 8 (l 12126700063 13) (l 12222152177 11)))) (r 12516372097 71 (r 12417186377 20 (r 12344353171 9 (l 12320179681 9) (l 12415650133 1114127)) (r 12441565861 13 (l 12441313441 16399) (l 12516354317 9))) (r 12716028797 8 (r 12614156287 1036 (l 12517884031 4103) (l 12614909953 16)) (r 12717621247 78 (l 12717604831 15) .nil)))))
def rr27 : Cache := (r 9122497819 10 rr54 rr55)
def rr13 : Cache := (r 6307454977 79 rr26 rr27)
def rr6 : Cache := (r 3110024377 1034 rr12 rr13)
def rr56 : Cache := (r 16624123903 12 (r 14108611001 15 (r 12835582093 13 (r 12742619041 73 (r 12735340417 12 (l 12717653887 79) (l 12741067609 17674)) (r 12833454301 9 (l 12817695041 20) (l 12835070047 16))) (r 13939447681 12 (r 12879905251 5 (l 12842857801 14) (l 13886660561 143)) (r 14073634831 81935 (l 13994670509 518) (l 14076452263 8)))) (r 14388021943 11 (r 14247548771 137 (r 14219698453 264 (l 14217989767 8) (l 14219739133 14)) (r 14276701951 12 (l 14247652921 66572) (l 14387352253 4105))) (r 14616945983 12 (r 14532999127 17485 (l 14389116881 32784) (l 14533769221 264)) (r 14640380281 16394 (l 14637946933 4108) (l 16494239743 15))))) (r 18823835201 8 (r 18247293469 1033 (r 16642930621 14 (r 16638545953 4109 (l 16634652169 10) (l 16642867327 13)) (r 17176674313 65547 (l 17043546271 12) (l 18247167649 11))) (r 18678982097 15 (r 18463251161 8 (l 18458527673 523) (l 18463326137 12)) (r 18715721903 2056 (l 18679030079 8202) (l 18823808461 1105)))) (r 18910003201 14 (r 18840776509 332 (r 18840538753 11 (l 18837216283 9) (l 18840669823 10)) (r 18907684181 9 (l 18843434941 78) (l 18909459229 267))) (r 19055411203 268 (r 18978359329 16397 (l 18910019551 265) (l 19014382913 10)) (r 19058862847 262158 (l 19056481783 65550) .nil)))))
def rr57 : Cache := (r 25685344417 20 (r 24883130191 9 (r 21568642999 1040 (r 19592200063 4111 (r 19441591993 6 (l 19164096353 140) (l 19591271299 4117)) (r 21490009729 10 (l 19595507713 17) (l 21568059283 5))) (r 21736751033 131088 (r 21734097691 4107 (l 21568643071 11) (l 21736750591 17825816)) (r 23839468333 14 (l 23819665963 7) (l 24883038331 13)))) (r 25435235261 13 (r 25232739929 8205 (r 25229852407 10 (l 25228312567 10) (l 25229852671 72)) (r 25432129417 11 (l 25232740327 11) (l 25432178879 10))) (r 25667743897 11 (r 25435307773 4113 (l 25435242493 16) (l 25632420031 262157)) (r 25682774017 12 (l 25670115613 6) .nil)))) (r 28774720841 7 (r 28216510793 131088 (r 25764036607 75 (r 25685867173 13 (l 25685392351 65551) (l 25685917687 16)) (r 27774091217 9 (l 27117900247 1036) (l 28147266799 1032))) (r 28439478271 12 (r 28217270591 136 (l 28217185721 12) (l 28439453633 8202)) (r 28495305847 79 (l 28491727811 137) (l 28553387647 13)))) (r 33268637323 9 (r 29294864383 19 (r 29050916527 1030 (l 29008959241 1078198297) (l 29294855041 81933)) (r 33025815457 11 (l 32435307523 1048591) (l 33247986217 6))) (r 33285860863 277 (r 33277345663 11 (l 33272825881 4109) (l 33285733633 4107)) (r 34355150881 9 (l 33285865471 65557) .nil)))))
def rr28 : Cache := (r 19161763097 6 rr56 rr57)
def rr58 : Cache := (r 49668947777 8332 (r 38113127167 9 (r 37681332223 1048592 (r 37431443759 9 (r 37358059967 10 (l 36782647579 5133) (l 37386979327 16397)) (r 37647616921 15 (l 37645372481 10) (l 37681329541 263))) (r 37726119659 139281 (r 37718513837 139 (l 37681553017 1035) (l 37721578177 1033)) (r 37820006647 24 (l 37818882391 4112) (l 37966690303 14)))) (r 41474994181 262157 (r 38879898907 7 (r 38327912891 13 (l 38117543297 140) (l 38328172543 11)) (r 38883294847 1035 (l 38881230721 1036) (l 39187073953 4365))) (r 43026822721 65548 (r 42188161747 1038 (l 41803055033 40970) (l 42520339207 7)) (r 43477864447 16395 (l 43468195313 33554453) (l 49668746081 8))))) (r 56434444217 139276 (r 51342474751 1038 (r 50465480671 266 (r 50459705341 8 (l 49766268037 10) (l 50465467121 14)) (r 50870096881 16395 (l 50864333501 7) (l 51342344191 1035))) (r 51371835391 1048656 (r 51365515423 9 (l 51362427397 6) (l 51371429677 11)) (r 56294549503 65547 (l 54235797157 6) (l 56433024833 143)))) (r 58594801303 7 (r 57562518257 2061 (r 56990611693 12 (l 56878520873 9) (l 57556028591 144)) (r 58135064467 1035 (l 58017909139 10) (l 58474921793 10))) (r 66537591961 1031 (r 65001800197 16395 (l 64997978821 4107) (l 66017829991 8)) (r 66545588299 9 (l 66537655423 13) .nil)))))
def rr59 : Cache := (r 99532525357 278541 (r 75362586241 1035 (r 68718821377 16404 (r 66571993057 14 (r 66571722487 16402 (l 66563596321 1035) (l 66571802593 269)) (r 68706353251 10 (l 68182084489 9) (l 68710170691 262159))) (r 74716119743 142 (r 72978832609 7 (l 68718952447 17) (l 72979974619 12)) (r 75353099203 9 (l 74716120189 12) (l 75359922307 8)))) (r 77752969081 9 (r 75925244833 12 (r 75637981183 4107 (l 75362678173 10) (l 75640078207 13)) (r 76226290687 71 (l 76056948337 11) (l 76235067353 10))) (r 83704915691 11 (r 78372612163 15 (l 77766541183 9) (l 83704878947 141)) (r 97777216241 15 (l 86267721601 4106) .nil)))) (r 102742885381 16 (r 101928540871 17 (r 100931442641 9 (r 100913249791 269 (l 99532931041 10) (l 100930830337 1099)) (r 100931731409 8209 (l 100931600383 272) (l 101728666811 8))) (r 102680748031 13 (r 102541560137 10 (l 101940791419 12) (l 102671761921 10)) (r 102731128831 10 (l 102693339103 65547) (l 102741573631 14)))) (r 115112935423 14 (r 108471610999 9 (r 102743670751 65552 (l 102742950529 266) (l 102743670781 4112)) (r 113966764487 9 (l 111709476479 8) (l 115104172697 10))) (r 129995297351 8 (r 116935567673 518 (l 115125253183 14) (l 128408201941 65548)) (r 133109002339 73 (l 133093126273 266) .nil)))))
def rr29 : Cache := (r 66546186403 11 rr58 rr59)
def rr14 : Cache := (r 34355273761 16 rr28 rr29)
def rr60 : Cache := (r 153312528827 131215 (r 150725028739 72 (r 137422045183 269 (r 136348565503 14 (r 133143207937 16396 (l 133127184451 8) (l 133143444991 65549)) (r 137412739231 1098 (l 136364134561 16395) (l 137421905953 11))) (r 145959948289 1033 (r 137437872127 262165 (l 137437511683 270) (l 145901933197 5)) (r 149431856729 8 (l 147706007513 8) (l 150608771791 6)))) (r 152452508671 1094 (r 150904766417 9 (r 150886129601 12 (l 150726212071 1033) (l 150903800449 8)) (r 151280156407 13 (l 151274772157 14) (l 151850480323 8))) (r 152470902713 8331 (r 152470044673 4115 (l 152452581373 12) (l 152470173187 1033)) (r 153309685601 8 (l 152471338937 14) (l 153311520493 4106))))) (r 205487273983 17 (r 167409921857 8 (r 156749220769 11 (r 155533180927 11 (l 155524923391 11) (l 156745971841 1033)) (r 156766306231 72 (l 156764809219 14) (l 167212075549 8))) (r 201861922687 73 (r 200286404561 14 (l 172107318913 9) (l 201837789217 9)) (r 205083068513 523 (l 203481841663 12) (l 205485705091 7)))) (r 233924262569 139277 (r 227962323583 4109 (r 225177913787 8712 (l 222192539057 12) (l 225178157311 329)) (r 230225431727 663566 (l 230224114363 11) (l 233897903423 2577))) (r 266286886783 65556 (r 266218004677 11 (l 266181020473 7) (l 266254409857 10)) (r 266286891007 1034 (l 266286886903 274) .nil)))))
def rr61 : Cache := (r 403677257681 6 (r 302560313273 11 (r 274842779647 12 (r 274841862403 21 (r 272730423169 9 (l 272729642881 4105) (l 274827034723 7)) (r 274842255427 278541 (l 274842181897 1033) (l 274842517603 12))) (r 298864478971 12 (r 298862580241 1029 (l 295336443833 11) (l 298863711217 5)) (r 301215837761 6 (l 301180935329 10) (l 301450057477 72)))) (r 340162529723 32778 (r 313496582281 8 (r 304904028193 4108 (l 304903119133 12) (l 306624765233 9)) (r 313532612461 72 (l 313498161247 11) (l 337504321787 8206))) (r 391108907263 11 (r 347745554881 16399 (l 347743573013 11) (l 347787354311 2059)) (r 403674808387 17419 (l 397349963873 32780) .nil)))) (r 468717828613 8 (r 410923927423 4368 (r 407763943297 1039 (r 406961811391 72 (l 403725631489 327702) (l 406963879423 16)) (r 410168594431 262161 (l 410168203073 8840) (l 410169376577 21))) (r 460450424333 2054 (r 450356314621 72 (l 410971416577 8) (l 451474968127 77)) (r 467763765641 12 (l 464143497343 10) (l 467799375871 4113)))) (r 549686607871 11 (r 532508762377 1038 (r 510812987591 11 (l 468717830143 69647) (l 510813211823 131596)) (r 549683986633 12 (l 532573779967 1037) (l 549684503041 4110))) (r 602900165641 9 (r 583607759719 11 (l 549687132289 74) (l 602897096353 7)) (r 607401949321 277 (l 605102659261 73) .nil)))))
def rr30 : Cache := (r 266287972351 11 rr60 rr61)
def rr62 : Cache := (r 1065151889407 1036 (r 807450492931 332 (r 626993323393 9 (r 613175547953 10 (r 609883610851 10 (l 608457906181 4104) (l 609883668481 16)) (r 613251284801 14 (l 613249591021 264) (l 622098507007 9))) (r 693195028489 16460 (r 666031977641 11 (l 627065224921 16405) (l 673839268321 11)) (r 807305998327 20 (l 695489542147 12) (l 807353467009 330)))) (r 920789751053 12 (r 902949943001 8 (r 813929856833 14 (l 807452803063 270) (l 895768346623 14)) (r 902953425977 9 (l 902952658721 8) (l 920785274743 11))) (r 937321225693 13 (r 928285789441 5 (l 920901202621 15) (l 935596967231 2063)) (r 1029821013887 141 (l 937435351969 9) (l 1064730364729 8))))) (r 1576982669879 8205 (r 1207238131711 1037 (r 1099373740291 262159 (r 1090787483521 10 (l 1090785403261 8) (l 1099373216131 72)) (r 1099503239167 14 (l 1099376361463 274) (l 1181648074091 2056))) (r 1254122061823 10 (r 1219766173699 7 (l 1210092478591 8) (l 1244265435103 4108)) (r 1391150865409 7 (l 1390979075593 10) (l 1564435460561 32781)))) (r 1643852195497 1040 (r 1627851890569 1048596 (r 1614905606143 65553 (l 1614708260863 268) (l 1627847270207 2061)) (r 1640474882047 10 (l 1640472535613 2057) (l 1640475664193 8))) (r 2130295095223 18 (r 1874857016443 10 (l 1777540312409 11) (l 2075857945919 10)) (r 2199002152993 7 (l 2199001759777 7) .nil)))))
def rr63 : Cache := (r 8796067856383 11 (r 4260574035937 8 (r 3229784604719 12 (r 2439238041859 4111 (r 2414476263377 10 (l 2390908919689 19) (l 2430636114523 10)) (r 2507686305793 10 (l 2507682726271 13) (l 2760567325057 71))) (r 3281329096207 9 (r 3255309460489 7 (l 3229790765009 8) (l 3255700676251 10)) (r 3741932818109 8205 (l 3287797463557 10) (l 4151719362881 8)))) (r 6562659958783 12 (r 4905900783647 13 (r 4260607557631 16 (l 4260590256127 16463) (l 4839944396803 264)) (r 6357600304961 557198 (l 6357599424833 5) (l 6524223093253 7))) (r 7205688854869 9 (r 6575582388223 267 (l 6562697510911 4112) (l 7166092099631 9)) (r 7499470978171 9 (l 7223621269577 2132112) .nil)))) (r 25838523240703 11 (r 13125294883007 2059 (r 12515483678801 8 (r 9812020559681 8 (l 9681661591423 273) (l 10993201460881 4104)) (r 12917567532941 10 (l 12515483684441 8) (l 12917666086903 15))) (r 17592013553929 16395 (r 13151189859967 14 (l 13125319917377 135) (l 17590038552577 7)) (r 20063939713921 272 (l 19277960699119 8) (l 21986570665937 2057)))) (r 68169452484607 1096 (r 51670565793677 8 (r 39814380379009 6 (l 34084656513289 15) (l 50860795398473 8329)) (r 52603270255903 267 (l 52494795718973 14) (l 57902430176557 8))) (r 281472829095937 11 (r 119769457959911 10 (l 77453292731383 11) (l 154195445680457 10)) (r 1125897758834689 10 (l 281474439839743 9) .nil)))))
def rr31 : Cache := (r 2199006445567 13 rr62 rr63)
def rr15 : Cache := (r 607732056073 12 rr30 rr31)
def rr7 : Cache := (r 133126447171 12 rr14 rr15)
def rr3 : Cache := (r 12717629759 15 rr6 rr7)
def rr1 : Cache := (r 801105761 32782 rr2 rr3)

def table := rr1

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

private theorem checked_node {d hi : Nat} {ps : List Nat} {l r : Cache}
    (ok : (0 < d && ps == scan 0 hi (fun p => !excludesComposite p) 128 (2*d)) = true)
    (left : validate l = true) (right : validate r = true) :
    validate (.node d hi ps l r) = true := by
  simp only [validate, ok, left, right, Bool.true_and]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified32 : validate rr32=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified33 : validate rr33=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified16 : validate rr16=true := checked_node (by decide +kernel) verified32 verified33
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified34 : validate rr34=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified35 : validate rr35=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified17 : validate rr17=true := checked_node (by decide +kernel) verified34 verified35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified8 : validate rr8=true := checked_node (by decide +kernel) verified16 verified17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified36 : validate rr36=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified37 : validate rr37=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified18 : validate rr18=true := checked_node (by decide +kernel) verified36 verified37
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified38 : validate rr38=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified39 : validate rr39=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified19 : validate rr19=true := checked_node (by decide +kernel) verified38 verified39
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified9 : validate rr9=true := checked_node (by decide +kernel) verified18 verified19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified4 : validate rr4=true := checked_node (by decide +kernel) verified8 verified9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified40 : validate rr40=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified41 : validate rr41=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified20 : validate rr20=true := checked_node (by decide +kernel) verified40 verified41
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified42 : validate rr42=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified43 : validate rr43=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified21 : validate rr21=true := checked_node (by decide +kernel) verified42 verified43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified10 : validate rr10=true := checked_node (by decide +kernel) verified20 verified21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified44 : validate rr44=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified45 : validate rr45=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified22 : validate rr22=true := checked_node (by decide +kernel) verified44 verified45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified46 : validate rr46=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified47 : validate rr47=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified23 : validate rr23=true := checked_node (by decide +kernel) verified46 verified47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified11 : validate rr11=true := checked_node (by decide +kernel) verified22 verified23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified5 : validate rr5=true := checked_node (by decide +kernel) verified10 verified11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified2 : validate rr2=true := checked_node (by decide +kernel) verified4 verified5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified48 : validate rr48=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified49 : validate rr49=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified24 : validate rr24=true := checked_node (by decide +kernel) verified48 verified49
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified50 : validate rr50=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified51 : validate rr51=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified25 : validate rr25=true := checked_node (by decide +kernel) verified50 verified51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified12 : validate rr12=true := checked_node (by decide +kernel) verified24 verified25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified52 : validate rr52=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified53 : validate rr53=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified26 : validate rr26=true := checked_node (by decide +kernel) verified52 verified53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified54 : validate rr54=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified55 : validate rr55=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified27 : validate rr27=true := checked_node (by decide +kernel) verified54 verified55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified13 : validate rr13=true := checked_node (by decide +kernel) verified26 verified27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified6 : validate rr6=true := checked_node (by decide +kernel) verified12 verified13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified56 : validate rr56=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified57 : validate rr57=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified28 : validate rr28=true := checked_node (by decide +kernel) verified56 verified57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified58 : validate rr58=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified59 : validate rr59=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified29 : validate rr29=true := checked_node (by decide +kernel) verified58 verified59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified14 : validate rr14=true := checked_node (by decide +kernel) verified28 verified29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified60 : validate rr60=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified61 : validate rr61=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified30 : validate rr30=true := checked_node (by decide +kernel) verified60 verified61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified62 : validate rr62=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified63 : validate rr63=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified31 : validate rr31=true := checked_node (by decide +kernel) verified62 verified63
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified15 : validate rr15=true := checked_node (by decide +kernel) verified30 verified31
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified7 : validate rr7=true := checked_node (by decide +kernel) verified14 verified15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified3 : validate rr3=true := checked_node (by decide +kernel) verified6 verified7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified1 : validate rr1=true := checked_node (by decide +kernel) verified2 verified3
theorem all_checked : validate table=true := verified1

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

def choices (present : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  RowCache.Fast.choices present s lo hi

theorem choices_eq_reference (present : Bool) (s : Node) (lo hi : Nat) :
    choices present s lo hi=ElevenCensusReplay.choices present s lo hi := by
  rw [←baseline_eq_reference]
  simp only [choices,RowCache.Fast.choices_eq,RowCache.choicesRow,baseline,RowCache.cached_eq RowCache.all_checked]


end OMA.ResidualRows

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

/- The 71, 73 and 127 balance is the third residual balance classified by
RGerhardt-Pressmind. If the least prime consumes one of the two remaining
factors of three, exactly two successors have valuation one. This supplies
the starting state for the exponent-eleven prime forest certificate. -/
namespace OMA.ElevenResidual127
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenGuidedFullChunks

def start127 : Node := ⟨[31,47,71,73,127],[1,1],2218299157881,42,128⟩

private theorem two_singles {S : Finset ℕ} (total : ∑r∈S,cost r = 2)
    {m : ℕ} (hm : m∈S) (one : cost m=1) :
    ∀j, 0<j → ([1,1] : List ℕ).count j = count S j := by
  have small (r : ℕ) (hr : r∈S) : cost r ≤ 2 := by
    rw [←total]
    exact Finset.single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hr
  have eq := (partition_value S (fun q h => (small q h).trans (by decide))).trans total
  change count S 1 + 2*count S 2 + 3*count S 3 + 4*count S 4 + 5*count S 5 = 2 at eq
  have pos := count_pos hm
  rw [one] at pos
  intro j hj
  by_cases h : j=1
  · subst j
    have h1 : count S 1=2 := by omega
    rw [h1]; decide
  have no : count S j=0 := by
    by_cases h2 : j=2
    · subst j; omega
    · apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨mem,qj⟩ := Finset.mem_filter.mp hq
      have := small q mem
      omega
  simp [no,Ne.symm h]

theorem close_at_minimum {p m fuel : ℕ} {S : Finset ℕ}
    (done : Closed true (fuel, after start127 m)) (pp : p.Prime) (large : 53≤p)
    (pr : ∀r∈S,127<r ∧ r.Prime ∧ r∉({257,331,661}:Finset ℕ))
    (bal : ((2^(8*p)+1)/257)*2^42*(∏r∈S,(r+1))=2^(8*p+1)*8631514233*(∏r∈S,r))
    (no257 : ∀r∈S,¬257∣r+1) (total : ∑r∈S,cost r=2)
    (hm : m∈S) (least : ∀r∈S,m≤r) (one : cost m=1) (lim : m+1<2^128) : False := by
  have dvd : 257∣2^(8*p)+1 := by
    rw [pow_mul,show (2:ℕ)^8=256 by decide]
    change (256+1:ℕ)∣256^p+1
    simpa only [one_pow] using (pp.odd_of_ne_two (by omega)).nat_add_dvd_pow_add_pow 256 1
  have natbal : (2^(8*p)+1)*2^42*(∏r∈S,(r+1)) =
      2^(8*p+1)*2218299157881*(∏r∈S,r) := by
    calc
      _ = (((2^(8*p)+1)/257)*257)*2^42*(∏r∈S,(r+1)) := by rw [Nat.div_mul_cancel dvd]
      _ = 257*(((2^(8*p)+1)/257)*2^42*(∏r∈S,(r+1))) := by ring
      _ = _ := by rw [bal]; ring
  have old_small : ∀r∈start127.openPrimes.toFinset,r≤127 := by decide
  have ds : Disjoint start127.openPrimes.toFinset S := by
    apply disjoint_left.mpr
    intro q hq hs
    exact (Nat.not_le_of_gt (pr q hs).1) (old_small q hq)
  have real : Realizes true (8*p) start127 S := by
    refine ⟨⟨(by decide),fun q hq => ⟨(pr q hq).2.1, by have := (pr q hq).1; omega⟩,
      ds,no257,total,?_⟩,(by decide),(by decide),(by decide),two_singles total hm one,
      (by decide),fun q hq => (pr q hq).1,?_,(by decide)⟩
    · exact natbal
    · apply disjoint_left.mpr
      intro q he hs
      have cover : ∀x∈(excluded true).toFinset,x≤127 ∨ x∈({257,331,661}:Finset ℕ) := by decide
      rcases cover q he with lo|hi
      · exact (Nat.not_le_of_gt (pr q hs).1) lo
      · exact (pr q hs).2.2 hi
  exact close done (8*p) (S.erase m) (by omega) (after_realizes real hm least lim)

end OMA.ElevenResidual127

namespace OMA.ElevenResidual281
open ElevenCensusReplay ElevenGuidedFullChunks
private def x0 : Box := ⟨(68,⟨[73,127,283,6143,16381,63463,131071,524287,1149943],[],340282550813562869676285499571034429319,129,1149944⟩),(unpack 84 0x16c93c55e37e61e39b18a37e9b18f8a1015f2cdc68804201c8000fc30ff8b1802830a80f14100e80005c82a03c8540d61083084507d0001820a80890940f61010280ff4bd84027caf61010ad81f003be50c787f9278abe68631e0be17318328027e282000fe28201021718390410710805f0890240b162142e2816001fc504a09890980e42081c44002fbc80504480042012040b0958b08c7a428f7c5802fe584f8f7893e6c405f8b68b180b31a201008081000b316301000a8a0920f60015142241ec2283d04040503c8002f898b0808005f063e47bee70602dccd88054ce0467c02d921241467e30090017e6820263420162c06de07959c080a13f14104102024f02fcab8e002d5336104e966c2050c7c504054504040a2fe2e5141047c9545040bf16d16100be262c20210a26284092c6801431e99c016487c31f63df160)⟩
private def x1 : Box := ⟨(71,⟨[73,127,283,1123,6143,16381,63463,131071],[],633831812199528774430789335757,100,131072⟩),(unpack 97 0x3de09f18f45080fc57c90ef8ffc50809f05d9a180f787f9278c78cd0c0af966e282007e3d040402fe2c27c7bc49f3420050230e23a84098e202416282143d04017101219f0b3410a0e302033e0c20023e25516102f84dc60802c50818f48b14090f7d858a000a8a0d831e2cc58012b712000fac00be734117f4963de19a08508900c783fc522832a2c8a1815f2a630202bd040c2e41021c42054c500a079105f82dbd04057a10080c705c80059790809f15e821847208901f9fc03bf2a18fb127c60037e4ad628649e15f1529b1854d95fc60c01f93b1850081000af60034e30404ac50002040007e3d80057a0c815f0037e04f96b1a404f80efac78804202000b1210059a0027c15ec009f02c50c0388140448c02c48417e02cd00a07a04a8063e2c047e09f058e0027c03f1ec001fe519f8e080af8000fc49e2be2af0bf9b180ff0b334200b14101c6082143d08147c00288c0079e09f187a8c7cf0005448804017e2af16c93e3c205f04c60400c10001fa57180480fc15f450450afa6e2c031e0ff148a0a407e1e82283fd2f610bf02bd000ff14f40)⟩
private def x2 : Box := ⟨(72,⟨[73,1123,6143,7933,16381,71881],[],1208949694845875907648277,81,71882⟩),(unpack 61 0xad4207a390827c6fc03f18f3d0493c0fc57c5cc60ac09f151425827c545864a1ef18fb24f8a088f818f951ef8a102ae62c60162860060416001fc500001fc5000958a100b3140016628202a28004ac5040509f8a08a4918002f9b7a431f71c2049e54c688063c58d10018210005f8b080800017e6c202005817e3403de127858e094907be2c560a7c0840e22141e4028224001c8202101002af2dcc6847bc2af2563c20017e242292d8b10c788f82be04620e222417c3d00905f08a00c0e41041c42017c224031f63de13e2a2c007f8958b0d80fc0e284901f8f78c7dbd812018a08a089084f8bf943df6fe0003f93c8642be01fda300e18cf988209f00fcd21907f807e31ef80)⟩
private def x3 : Box := ⟨(67,⟨[73,127,283,8191,49141,63463,131071,524287,1149943],[],1361130199872678581361922885299144198383,131,1149944⟩),(unpack 60 0x2d80f78c79cd0c2fca2c31f324b05f04c5842041000be12b9a2002d921805ff22ff3630077d6e68604ac680031e17eb142015140015e4001e78efadd580002fc48804000324000b121003beb34002d62820210100002fcd8005f04580054ce880c78924f9c080589080f7cad668205228202101000218f9a114063e63020a3c80a04cd04c3883084081082497360015336100cb36100b12005fa8b0c7cd85417e08c0805f08c0488f9422805915f171410a1fe4c508901f88a0850890c8511605813e2c504104105400bf8a08018108143de734054d831e1ef9a1166c18f0f7cd8645b116129222c20a23016a918f1140)⟩
private def x4 : Box := ⟨(68,⟨[73,127,283,49141,63463,131071,143743,1048447],[],41538472944423401528822741083972553,116,1048448⟩),(unpack 64 0x483fc0be17f1ff8a08c780fce0bf19f8a124017de2841df172314305f0bf92b8a1011f091f8f7c590031f247f18205a8c7c58400bf54d10002fdcd0000c08005b8d0000bef1410100017ef210017f140002f8c7bd84040015782fc6054023f3143000bf122010048b1c1101c4203f03d80a48f60015e820237100ef8017d14205f805f1ef7b1284dbd0857c165ec403f022420a3790d82fea37c0027c31e5b7b0031e16628248545082863d31400a1e420b2d800c318404210388017e00bef4102f85bd0440c22283480230e2000be1e83602f817ef4002fc1fe5790ac0be13e3e04505f8f42101c41200be7a0940f4004adc485411f91e8023e5038a0850f2058649e0bfb16117f4847bcf16108fa4231ef60)⟩
private def x5 : Box := ⟨(66,⟨[127,283,1123,63463,131071,149503,524287,1048447,1572511],[],11150373556506521391966527014478017613401751,144,1572512⟩),(unpack 61 0x2fc07f8f3d47be7040bf024f1df59a18bf816493e6c7a0be0450460881138c2208203f0132200fc2447e6c001f82be911f9a08027c17ed36317f04adcd0140264207e0b94d840526c4b205cd80040001fca682a022401b8449000be07a0017c1714112783de4c584063c5890887c3de18f2af2cd82c0a17e9b200b71425031e1df98c082c2feb3812c0cf80fe7021426684a0224002101006870410596282029342010001488401664012546840c78210248c0006e6030f02c8f7cd934c710423aa4448475482ff3603a822423a924d007bed431e3e80abc7bc24f2dc684b0589083df618f1668001463e6821278abc2cd8448589084859a0141314009f02f8b450413e05f1ef5bf0017e049eb1a0)⟩
private def x6 : Box := ⟨(68,⟨[127,283,1123,8191,49141,63463,131071,149503,524287],[],2722263496692999507231344708422605003293,132,524288⟩),(unpack 68 0x12783fc0be4a6c807e4818f8e0803f0f1610102c43e30f782fce1003e548b4d0c0930f05f9b1b80efeac7000390063c0b7161481e80a022432a0b8c002923df362024abc17e6c6e03de47eb1c000e401ef02dc605207a00055e3338118f0285f88fcf8c05b8a1a805fe62c20047d66820017d341b07bc18f05f8b000721040e211402fe24010388450448001c10402c48401668002a28200e082026340504c50050448817c098a0805890818f067d628202be0bf14d08240be31f141015120004d241004910054914102ae282003f4c604147a008fa410c7927ce0417e50890ac2fca0c7c684a044801bf1831e0bf3630bf03fc3cf51ef9c082fcabc127ac68000c08817c098a028911400bf025a6c21020423104104a04481603f1863e2c223e50af93160)⟩
private def x7 : Box := ⟨(69,⟨[73,127,283,1123,49141,63463,131071,262111],[],81130162234007555991443032998629,107,262112⟩),(unpack 89 0x2fe03fb450843e17f01fda2c261e15f05fad53635b062686007e2282502240284dcc880be05cd0ec31e24b3413cf9b0a3de31f3610c7ac84584b288d08908d08288a000bf62534004c3c1000be04f818f9a2243cf2da7c40c3d5729a102cda282050bf7a0800bef2036f063d47be4efe34000e084095450007be40bf161029e8018f05f168a1120b141b1422c29022820202417c3d8031e17e01fad341241532102f8133430059b18a04c805026401fe00f7cce840420812200059b109059b007f8099c0808404000b3610ff01338101080800bf00fc8a0820810a88fa40c7c6805fd6c307be7802bf603f191420a6cc5043fc09f0b16101f81e4201fc9afc004fa8224217e2fe07e1714102f88f8d98a087f817e1628209f02f818f8a0807e0bf114114112150bf05c60405f098c0831e0b1a100b122010803f08a0027c059a001fe05f4936100b9c10847c0af96624205f013e7a082fec03f3d8410710181c6083223e031e316050df847c31f29a10c781fe0bf2a682b04f817c4d04901f9c63e2c223e2857d316105f11f04c500a0ff05f9140)⟩
private def x8 : Box := ⟨(69,⟨[73,127,283,8191,49141,63463,131071,143743],[],324519629402127224287529147604809,109,143744⟩),(unpack 78 0x3f0ff05f82fe3ff14300fce05fecd112031f633430bf28b0c7cd080324f59b11578047bc63e6c2240c7acd1002c480144ce80144500140bf8b0808e2000c60421a1c1040a79080a8a0285f81141017c114100b1201426242b013e58a08a08a08580bf1810110210289902a5618f0f7cd06455914128922820522820162401870c90c17c12b99100649eb3622af008f78c7cd84127c6df6b38201bfd817e74201628001ff496ac403d2cd8404207e037a05818b341281121144bd05412f2100ff2be0400fc7a0809840018c08414b8a0808804002050bf022800c0c085604f8b140524b0c7cd0654b116001fac00be734111f4818f0cd0417e508905827c0be22c4558c31f1820a2624017e02b8d0817c1312100b120b518f183df1e211f157a898d014089102fd42e28202f84c504601810805890802cd02447d4063e28001f)⟩
private def x9 : Box := ⟨(70,⟨[73,127,283,8191,49141,63463,143743],[],2475907175516530920550916279,92,143744⟩),(unpack 50 0x15f0efb84f8f6204f847c42fef83013d730808420c201ef01f82fc11f8b1ad830c7c701463c382fe2c6019458404210388152089180b71602a43d04147a10a0f20081c42283e025560c7a2804802fc504512890c817c1e8201c4000be05fc50640ac7be302503d05407a08a0f20b01f82fc7b0cd805f3d86ca19f040be03c80a07a15815e8000b88013e11f03f1e8409f08f81f8f41504f847c2fe3ff1819005f2284506b8c04ac1228417e02c5040be098a085f8a5927c584207109255a2c202a24059044864b6063e2c120ff0bf81f9180)⟩
private def x10 : Box := ⟨(66,⟨[73,7933,49141,71881,131071,524287,1048447,1149943],[],43556205226794599873831944165767720498041,136,1149944⟩),(unpack 76 0xc787bc0fce38b1a5637e31e2f82009f53d0400fc7a08072008f95231e7a082fc2dbd08057a1014f40010940f4002f84bd0404201b9008fe5618f0c5883beb243f618f8a1017e0b14300be02fe28002f808fc50802f80bf8a0927830f15788fc60c31e12787bd628010388490a8a080a8d0000bf890857c2a5343027c55c60401f87b08082407e08a1140f220104941f00901f8b8e0013e1518000be112105f02e2c2b04c58402c4842be2c59b000bf0b1c0908f82beafa100be09f3f88017c7a0005f0f40152224207e23e47e48c7bd0431e17e2dbc845fc0be23e4bd0417e02f8f42017c17e3d08a0790a825e44017e57d01413140081c4002f817e7a080843fc17c063df003768867e0844d848a084f8bf96c7bcf415093c8818f0bf2dbc8847c05f25e841039084071000be0fa005f82bd0405f07a0940f202c17c97a08b05f4bf0077d447c918f7c007fa463c3de2f60)⟩
private def x11 : Box := ⟨(67,⟨[73,8191,49141,71881,131071,143743,524287,1015423],[],5444530219067139694146183680250055543163,133,1015424⟩),(unpack 63 0x18f027c0be450d601f8d144142bf2b8a102f84ae280a02bf37141007facc6824b618f0f7c5082fc2d863e286016284600c08000c0800a98a1008002c50404204ac5800be25718100b16290017e2800017e240a246fec63e2840a2bf37162004f96302001fcc5840a4484009f2cc8001feb3181001f91800515f9b8a0803fd662c2003f22840017e24002026c07e45042fe50dfcdc5040bf03fcb162021041502e2c0017c09f4584017c44884041024017c8b026c0a2822fe9b0f78927c78031e09f02f916192ac18f8a105fa960c7c70802c509c01810001810029314100b1410030210908c7c602541bfb0c7c604a0afcae342013e2c604007e98b0808c04000a0400052201ef18f24f09f02f9160)⟩
private def x12 : Box := ⟨(69,⟨[73,7933,8191,49141,71881,131071,143743],[],81130057059959869557148732158479,107,143744⟩),(unpack 85 0x27c6fc2fe2b7b1807e71bd9144ade840be256f40502bf36f4100ff597d0280f230bf55831ef6201002a5ec202bd04005f79001f82bf26a1240ff56a0801f9b40914d210bf00fc6b0817c3b70404200b8825437f618f7a0005a8220cc2102f896a080c20d0617208831c4207e17e3be5b500abc0fc57c23e4c60c07f249e0ff02fb62c600fce38b228089185fa960c7c588040054c58402c504002fc4800fc0afc9e84901feaf411203f3e81207fa9e4217e00fc7b0817d231e19f7f0825df02013884047ca71609506fec31f160048bd0803c8017c24f2102f84bd0403c8340c304202a6242098720828f601033c0840fc2fc77c5bd800dfd98630261c5b04103f01e42a31e17e2de8202f8979082fc15e8202f83d0420710007ca04f9de822407e7a0850f2105f08f897d0805f0f8003fc17e2c58463c07e70e2c490afd89ec217e558f4150bf167b0814f410109449ec0900c50450448427c47c8fd431e7d012784f8af847c4fa0)⟩
private def x13 : Box := ⟨(67,⟨[7933,8191,49141,74167,131071,143743,524287,579583],[],348449825382209144857542142862155841211881,139,579584⟩),(unpack 76 0x1604f817c8a25a8c7834514014085651b16208102218f48524f8a08148900a039a02a411221ef141c5856508908a2514110620420a1c50463c93c50e3005483cd000240852535162011b818a08000a04202932100a9a08054d0000a440a022465034580a0689080148840ff84be296004069200509f116011f54857c8a102f85f81141017c07fa28322c07e8a0d851162590224602092822c2502240590268090228228224214134005f941fe45812b051411642243217f5b116048c780fce8c200990400a13e2282580fc27c8c008f9642be45842fc47c50dfa300483fc28b105f8a112202f811412809f22400bf1445840be013e8b00a08908504f9141001f9121041ec101203f391620210210f7d81f84f88c005f941fe22820be17e0450063e47bc0fce46045fe56c6fc46842fc47c5114102f85f82282017c2283602f8c784f9140)⟩
private def x14 : Box := ⟨(68,⟨[283,7933,8191,49141,74167,131071,143743,524287],[],170141809858407144437784452666814076781,128,524288⟩),(unpack 56 0x1427c57c23e22c601f1ef01f87f82fc8b148f792783fc0be8c11603f1a3440be013e448417e3de01f8afdc60447c013eb1401413e22840be02280a013e4504007e13e8b05a463c1450c47d4915f23020bf143fc87c7be302004fac58549089082ac7bc2fe6c201fe918f05f9b0256c57c45882fc288a10086400fc31f16002f809f22c0a243fc8a10284f9162000fd140001f84fa2800a13e450402682024a1121b1df928c791600c7827c0be450463d607e3238217ea07f88a0817c09f11211603f9450540448ca017ef402802fe2805002fe681649e07e2be0bf2302907f817c8b0d807e322c417ea07f831f14105f815f2c5889288a081f920ff18f7c082a5e8023e013e58a014089105f942e2c2009f2c5045858a081f891e812507f831f160)⟩
private def x15 : Box := ⟨(71,⟨[283,1123,7933,8191,49141,74167],[],19343203363663837634425433,85,74168⟩),(unpack 94 0x103fda84067c57c13ef420ff1bf0bf981f9ec604f817c7a18131c81601f8cfa105f013e3c8417e01f87f9f02003f3c82c07e31ec217ea0ff0f4105f81fe57a1018fb957b10b953d040ad20053504040007e3c8003e31e07e1fe0bf1e8418f03f0ff05f9e83249e31e0ff02fbe0463d6a1bd0d250f420bf11f507c0817c2fc1ef15f7d002fd40ff3d0405f027cf404a83c8c47d2a1ec405f03c881c6e602809f3c8142fc0f42017c1e8002f83d00950f415009f3d08007e790818e60009c422809f79080840416950f405a417a085fed217e058f781f8af82fcf8013f877c57c13ef8102fe1fe03f7a0d887c2fe13e05f8f08c7a83fc17e45047bec09f02fa28218f901f9d141254228217e23e508a0817c2fc112100be0dfa28231e90f783fd62c2524450d6148b18a0891001810000c8815208a100800404823021422420a134058a2284a9011f8a10005f8a00002fcd009011f8c08508908280bf9a058c7850efc584b208910b2047e2820a02fe6820a585fce8059011f9a00df9a1fe13ed410af877c3fc27db020ff027c0fda4320ff0bf81f9e8231ea09f08f9e82b00fc17ef410c7c805f7a08c7ad437a0a4a1e820bf507a080be0f20)⟩
private def x16 : Box := ⟨(71,⟨[73,127,283,1123,8191,49141,63463],[],19343159375448294691071419,85,63464⟩),(unpack 80 0xa7c41fe49e7b2817e23508a25a42026102817e1ec2b618f62144bc840a790020e2102f893d0011f302fb68c08d8820210102817e5bd8d6c31e8217e507a00afd80be6b028c78e97b1008dc8402bc80042020242bd04106e21017c350002f8d219b017cd402df11fe827c7bd18303f857c17e5ac5100bf609f02f88a12407e723072b01f8f6030220440bf0b58a080a89082fc31ea3d84b48f82029e400a3c8413e0c7a91a024f05f027c3df71a1017c1e420be587b1028f211415f05fc580287908a15f05fa280242458817c0448402c48008408449e287bee2c0901f9cf610bf283d0417c2fc0f40027c0be3d041fe03f19e842fe09f01f893df0009f027a0807e0f2105f80fc3d0417e03f2dfc1215f02fad141483fc0be7b000fc03e11fe827c7bdec2003fb791017f01fdbd05408f863e62c5200be4508a0c8a1080e200bf281efb8d02463c02fbf006fd405f9ec16077c07e31f160)⟩
private def x17 : Box := ⟨(71,⟨[73,1123,7933,8191,49141,71881],[],4835798767369512573549389,83,71882⟩),(unpack 72 0x3fe2e310c19f731c8601f023e607e7a1013e05f1e832027a0940f2150bf167a080be49e8200b8840c7817efa0507f82fc45087bd41fe0bf22c2a31e04f9d142242bf628b1004fa9121003f262c2069c18400c0840382fcc802fc55914150bf0b450405f128a080181082423f161008e0420282fe6804d80fc8a08b25a28217e17f2ad14102f847c94584017c450ac02f93140002f9121b002fe2c20060420ff0017e6816a15f2af0bf2340a43e1df0ff1f41a1ff7331081fe17f303f6a1007e0bf358c489b00a03c856459ec1600bed41952cd419516d612896b0815ac0a09f08f8f421ef504f847cf61918f005f7a116c1bd0a4559e832a16f61284bd84057b0050f2108f9497d00c7ad837a0a4a1e4217f54ade8208f952f4100be1e8200be3d02c03f05f9e82900be7a08c7a43de0be7c028af88fc3fcda035ccc41505fc3fcd60)⟩
private def x18 : Box := ⟨(72,⟨[73,127,283,1123,8191,24571,63463],[],9671776500562464110504789,84,63464⟩),(unpack 75 0x703f1bf4bd0c18f32b58867c711cc42be37e4b9ec403f09f07a1803f0891940ff922800a2240b215fb114105114110102000fc27c3d85404fd9f81203f0ff0f8004f853c8813e1fe29e8201f84f84509201f88a0003f0890a837f64c50418f2931a1b0c782c684a9031f14116c3e8241fe2be2a30012e7a081fe49f02053c85409f08a0801f8890804fa91201bf2c4d410af92ed4103fc96c0813e2b485409f0f41003f1e82020093cc0fc57db0207bc41fef6109703f79103fc481fbd0813e1fe29e84a09f0ff08c14d807e2280007e22440060420be04c58152171410bf145c50402c5082845064011f8c09408908a58c782fe740e061820a5601fbe02c07e13e1e82900fc790c941e82503c840be07908419c4120ff15f1516118f504f87f88d0a401f91221411410bf140ff46824b6114111f524450417e288a0840d02018f1bf21f25c0fe2c00c2be58a093f96f87bcc57cb1a0)⟩
private def x19 : Box := ⟨(73,⟨[73,127,283,1123,6143,7933,16381],[],604483256805771010375297,80,16382⟩),(unpack 81 0x7e2be97a2049e0ff1ef57b2011842a247b00b01fb50544adec4a03c84524f400ff907bd5ac003f0ff063c27c7a0827cb03f3e047bc07e485fe2c4b2168a08a0f21015e821038800a11f8a0c81ef15f24f05f8b0944dbd8003e007e1fed4102be04fbd043fc6fc09f18f03f7d0a84f8af8b458ac09f0b143b918f01f88a18027cb1415a407e45852508a0d94057e3025022442804fc50410348805004fcd0003fc6fe56302007e4c5082407e2ff1600b04fac686c12b1402a42beb8a105f80b14102f9609f4604001fc48063c507f8dfcc601203f08a100ff496282013e2c505418f09f5a28223e28459002408020410404010388e40be2dec008388400c10005f04482c2fc0c791a10410212417cb2680283fd28a085f815140b918f03f08a0952112211f0a9450417e0a8a080be04f9161018a0403de5915f21fb468063c07e1fe4a2c2b04f8a8a0da40fc0dfc504a07fa51420c78f784c6096508a0160b1411631e166c0013e545041875040087cdbc0fc57d3160)⟩
private def x20 : Box := ⟨(73,⟨[283,1123,6143,7933,8191,18541],[],604487555544401708326057,80,18542⟩),(unpack 72 0x37f727f36f09f1bf6c10c2b48057e603f15f6b084be249e0ff7b08180fde4409f36c0fde8403f1e4f2201fe35450e463c03f5a288013ed58a0ae416300283fc33f3142009f6ac5840358a0c831e0a2c252c98a085fd492382a17e0458417e0be04d00013e58a0800fd31602d82be98d10208109208c085089005f8a1e28210208202f8c7c88f04ad837e18f8b08bfaa45c58423e513140013e12285201fac8a11415f4dc58417c1b314059015f1ef8a08bf9407f8f7c5040be1731420c782f87bc98e04817c1e80013e118f8d05813e12282007e22432b18f01f914018f03fc6af415827c27a09203f1e43618f901f9e80a09f1bf6da28231e03fc6b1425813e1450ad203f0c7a28492857d7162000fd12011f284c6040be038a04d9437e18f8b08bfac85c58423e513141017c2628231040840a458c04408004408025631f1e10090210166e6c05813e18e00c7d813e14504900fc890d863e47bc07e8b058af83fe63de07f140)⟩
private def x21 : Box := ⟨(69,⟨[127,283,1123,3967,9343,16381,131071,524287,786271],[],340282767113811903147667188088961794637,129,786272⟩),(unpack 88 0x12784f9b7831ea33f363307cd8ea478a7e78618fb90b1e3005fae2c801fea18f8a0008c01710002e20003020002fa6244005f4c504031e2cd00005f4cd0000be4484005f4cd005047cf6303138800cc82010008402710002fcf81002f9e42002fa28031e950ef91612805fa246280bf450800be45840a4480005f26c20293201405fa2820017d3410049100a017e9a00591140503fe44506d415f93e00515f91e28201204801041010800c880704d022008210088031810a80f200005f990008400644007e247b10080147c0880e22081c8005f02240702681081f921ec60200a1f04023007e1e40020010080e2202f81e4005f02240143d0447c50fc0504bd025624f6817e68454d8c79141025628402a24160c792b1c01df548c79c9a0847c48628405f8a4488b0bf291415243d081479080af20051e425127a05863c2fc57a0017e29121b0c785f8af40)⟩
private def x22 : Box := ⟨(71,⟨[127,283,1123,3967,9343,16381,24571,131071],[],20282497938529218154705714520351,105,131072⟩),(unpack 78 0x37ea07f863e62866de2be48f04f9bfdacf1147bce7c61e5ccd885b0c799b7a74631e05b4d00027d6c7be2c60c7847eb7160031e2dc500480fcf8012b130f4e842a44d05418f0ff263c45247b0807308084040003f22820a224047eb0f78a73420bfaac34d8c0bf288a1049e0be915f1ef8b10084040050ff4481407a115604fbf04042020005c423df6900fdec008faa48b0485fcb14604a11f49141b063c2fcaf81480be3d84548f619053c802fe5b0e28208f964f401bf18f03f098a0a87fc8224423e03f248b102fc28f7ec6880b58c004f82d62c400e082023408140b8a0824b18005f851efd8c084f82d62c402dc6004078208098a080589080959a0013ea2bf67a0807e0ff93d04027d4f4109f007eb7a080fc25e832057c0808840710008003e09f01ef518f9a1007e91e282a3de0ff48c7a30031e03f033e0bf9a0ac07e1ef4c60063c3fc04f96282b09f30f01f8ffa3022a47a085f851e43a704dc400ff5027cf60)⟩
private def x23 : Box := ⟨(75,⟨[73,127,283,1123,6143,7933],[],36901486893704353237,66,7934⟩),(unpack 93 0x1660c7ab50897d437e924f7a182fc13ed04f90fadec8727f03f1bf4bd900fe05f01f8efcc87c2be61eb16121f17f88af87f91610df88ff43fc27d16103fc2fe13e07e8a101fe17f09f03f450640ff1bf17f03f11fce0463c01f87f85f93421efb009f05f4d0831f200fdd3825049343536fb02bf99d0c8b28c7c584031f2b1420a2624321ef017ed1612c2cc50016a3bf14103be24fb58c0005b9a000ab9a00bfa545927ce042fc47ca031f3601ef18f924f00fdcdbe742955818f9a108f8bfa92268405f0bf05cd8431e0bf059a082f8099a0802cd846fc0c7809f9c080840124400bf11f144d0405f0bf1ef173810289910088c04810008093c1e7a817f3c00bfaa4b4d0411f2929a080bf0a31f3411617e1668602011f12247acf824582f89a09449141b02a2c2302082282280b013e0be4d0463d201fb93614942e68217e23ea04d040be17e011f9a094b13341900b34329222c000b342016e66c20c7811f50bf9a0002cc8000b54200b735610063c47d42fea80120b520b057c87c77c27c0fd3a000f8e03f96a083dee43e07f2f60157b96f84f8dfb680a25a4228afa5ac203fd4d6114f827c57cd81003f5a083188207e02fcd2101f87f817e7b0813e02f9e832027a105f81fea1ef7b0140f21911f50c78f40)⟩
private def x24 : Box := ⟨(69,⟨[73,127,283,16381,26947,131071,524287,1015423],[],20769195338848742064923265198279797,115,1015424⟩),(unpack 83 0x594224a1647a10c23f2be06c22e8007fa863dec2194d8011f12518f8c28023e7181005c8000b91049e0f780fdf00020015e416057f0012b1430145fe2852031eaf6128348404c2228368040c2000dc84020000fde4200608005ac5847bc0f3d45fe2c2500ff7a10080003f79100af8150350000c1000578b0ac0b14005f8a18f7b080abd5f0005f0b98c100af420cf8d17300f781579bd800b58a092782462c03de515f4dbd8d203f03fdec428b7b00a0f400c781feb2f811404fbd0c01711008404000608001c412003f7a09402fde82a06a0a41b420205813ead412407e6a0851ac0b1ef524f0abe2c2a10f863e5ec40b27a1001f8f4301080800579100840be12f2000b14001080ce0009f2bd88040020037eb57b080ff29f04021517fb0d400105a47bd493cf40)⟩
private def x25 : Box := ⟨(70,⟨[73,127,283,7933,16381,26947,131071,524287],[],162259498379578826559016550558687,108,524288⟩),(unpack 84 0x3f1ef017ef14400f9249e0f78c510590f21018f50bf7b200840fc168001b7b18503fdec00a07fc58004207e12d400110058c402001005b5d058abc31e05f7b0825ac205690802e4011f2449ea31f14305f8a17f7c1814f20015e8490b7c08a25e82144c581216f831496b100c7ab700031eafc0284bd880c78af80018f163002897a08513160017c358404005f031f731610488fac5040a17e3bf14158017e28202bc8c042283c80017208058a08508900058a002fca18f1df7a0037eb618f7a00f7ad463c7b08ef95223f7c1000bef2301000af42017e2bd0005f858a004f82fe5bf0d427c2d8803f16c401610008003f0d6101000fc05fb50800bed22009c40a0690882980005f7a0a80f2110318007e08fa5e8201f847c98d002fc07e350405f0d615126a02d249e05f7a08efa5463c7a0c82f83584a0d40b18f03f017ef40)⟩
private def x26 : Box := ⟨(73,⟨[73,127,283,6737,7933,16381],[],590324151953461685701,70,16382⟩),(unpack 66 0x13fc90f95b0607f84f8d4215f00fc3beef4200f8f787f9279e794fd5f832ab1279e8452e5a8617e3fe1ef518f6e00593500255a4203fd4d6101011faa47bc55ef6105f8a49f6f630284fbd0c906fc17dec4056a0805884020005c40146d05a421f05f7c1015a84005f69100800171000c610108080a0d41018c2020242bd000ad2202b4800ad2101000be4b5840ad411205f690009f03f35854017ef425b487a0000bef212a463c7a082cb504a0d2002be96b182ad080a42103080043250d2001882021504f83d000d444013eb411030841fea4b60006c4001fe56a0807f95ec00afa56c21c548201fead40)⟩
private def x27 : Box := ⟨(76,⟨[73,127,283,1123,3967,6143],[],18453069268539665863,65,6144⟩),(unpack 84 0x1c15a8403f18b57a100af220dbe457d4fa118f009f1ef7a1945cbd0c0958a22e43ded58b09e7ca863dcdbd1e1051e4601388431eb15ec24947b0850f410110080040046710818f2dbd8424af6200e42041c4008371000c41010850f205126a0815a4002bc8031f60cfaa282256cf400c7819f5b8a08a0f20902bd04a079085934842a5a40286a0007c27d40ff1e84a13e03fc2ff1829001fdc50c548c7916102cbd0813e07a1020e22005c432b063d5f0000fc4c50010710803f0890002e21284bd00a0c7957927cc682431e1ef1628404ac50428b8a0852d1402560c5082c8f41063cb21fefa0152228322ac63df00003f05fc5080c798781f82fe38230f2af58af963012002fc486556112129367a082c9e82053c84287908255e82053d0063c27d4abc1fe7f0033f22be57a09aa1fe43e7b088fce4fe13ed810303f6a081df181fbe00224f4102e61082f922be43ed60)⟩
private def x28 : Box := ⟨(76,⟨[73,127,283,3967,6737],[],18020834066524579,55,6738⟩),(unpack 76 0x55912c55a0949349002c2450911f7a0281ac0005f6908081402fda8001f394b42041feb4204511da5431ed4055c968214b401c4a410c4a21526d68043e19fd0ff09f6d08709f03f6a1057c93dc27c0fdb42a0ff18f4291ef01f8c7d9e86007e37b0003f19e4250e7c1008e45a9f00020010004e42009cc20215011400050609518f0dfd9f8224a79102fca1e8202f83d041071002fca1e8202f83d04107105813e13d05203f18fb3d04524f420bf053d04042a487b0004fa9e82007e3c8242be703f3d0463d41fe33d0463ec09f0bd057203f1ef18f7a0aa45bd0847c525e85617e0af8005f82bd84ab91f401497a08027d5e82b900fcf600daa4107fcc57d78019f1463da820cfaa5b80b625a8228c7a5a824d95a821457cdc1028880a4103fb1ef918f368006c40)⟩
private def x29 : Box := ⟨(77,⟨[31,73,127,1123,1697],[],140761211748667,48,1698⟩),(unpack 59 0x43e5b5b1063c27ed2c2b03f94a09255a087f8a5a084288803f09f2d0540d20504f87f87bdb41a03f4bb50ce31e07e96c10325b107535880fc27c1a8601f86c0480fc1e80a09f0d21901f8690941a4217e0ad41007e350060c6204308810c205027c3d80042a09f07a00af8eab6104f85b102288803f1682206102813e360021442a09f0d600ec49eaf811bf21f0c8f8107f863d0809f0ff0f82007e1e4400fc27c31efc0001f9122001f91409b007e1ef8b0007e0f21b00fc27c4584046820013e09e43207f8af8516038f781f9ad04318f0b5846fc19358646fcd56a0ca8af86b0941fe2be6b0809f0ff358401f8d215013e1fe7c03493c0fd2ef80)⟩
private def x30 : Box := ⟨(78,⟨[73,127,281,283,743],[],140780101374083,48,744⟩),(unpack 60 0x4b95b128b96b13447c56a080ff4b5086fc04f95ec20ff013e28a1813e00fde8201fc8c78fa1023621284b50002c215246a082db5040ad420100082407e089080a89105f8a5a28202bd08047100861c402c968a0863c1fea3d840420aed4100b1081c59c202bc801c2ee004f803f2242a09f07a0009f2b506c93c09f2af57c007fc50ff6a183fc87c3df2d83027cab4230842105108625108c2904040110433622d8008c4118310641fe1b400b944200fc3fcd4005ca21680fc3fcd40398cf9482b216c210a200cf96f8abc27dac23a56c205042705480021512b40)⟩
private def x31 : Box := ⟨(78,⟨[31,73,127,283,1123],[1],70422079419339,47,1124⟩),(unpack 54 0x67c13524852c847fc13e2be98005590017df43fe2a4501f807c156440ab4125f90df95b4411e5b0520eaf635907bdcf80083390002710015a82b239a8228b2001fe56b0803f4b50800fd6820310427c3fc18f370000fd2f6090f793f95ac033e6d152124fe89cd9062bf319f0b1087fdae57e2c630b26d0050ff3503467c676209f46a400a96901cafc62c620ff9895faa0011984018948008d440370cf8b18863e2676309a23620805840136bb184132903449ac23156432715a803de30fb03f5c00b03f5b00cfb8d100e33e25fd16208dda2c40)⟩
private def x32 : Box := ⟨(75,⟨[71,73,127,991,1123,1531,131071],[],37779244385521005859441,76,131072⟩),(unpack 90 0x17f95bd182be23e0be3cf1ef7e12818f2af97a1813eb35082adac002a2030f07f831e17ef4301ef5d7a202debe900401255edc00b537b100801218b0814f413056a104188017e0ad600ff096b0815a8202002880156400a31e7b0849ac0512dc100b1080a4004b58541642506a0052c8047c1b78f7abd840be6be0bfb3f8405f4ad8003f16f420a96900525e4015f11f02f9ac015f11f02f87bde8407fa8d8130461001fea1f02608710057c23ea97a1015a4004f817cb8a1831e0abd628214f3c97ecc3e2ca16231ef42010030b18063c48b500157ab863e28c0b6d201579e7ae4b16226c27b1063c5360492db0404a200230841479002db504b25ac2056908495e80ab4863de8018f255a8018f24af415034800ad206862c4002b50007bd4ee282016101402fde4217e00be7a0817c49e83605f92d80a044842fcc3d424f31fb8b0382b484e43e3be0bf57a08c6fc5fc0be7a0822bf26c0804f82fb506401f9ac2506a082f8c7dc8d400af847e4d80)⟩
private def x33 : Box := ⟨(68,⟨[71,127,7927,12241,16381,82051,131071,524287],[],20769256026508799899395824065980121,115,524288⟩),(unpack 87 0x37e4ad628424f15f2a5163027c7bc5458d5fd3bc3fca924f8d182adec20dfac8f4101fea31ed81009f360402c41000fdec00a9b8b1837f7257a10c786fe5449ef4217f526db060bf0ad6008f8b2da008f8597d01413eb6a18a09f3588007ed420100080007e7b08080504fdb504007f2f61015e82a03d80504fadec0254d40015e8200fd72f4204abd08054502414f400256283205450063c12b14203ffa25f1822808dc860221523d0140bf1a80003f3d040840842ad3140001fa6280013eb7b1017e15fc0003f97908007f31401431e97b00a1bf93d000dfd8314100f20281e402be24af6001ff22282013ea7a0008dc4217e55e6de3beb67e01613e3de2c58c61eb3649e2af8c0055a624258c7858a10293142029ec00a2af98e058a262849147d0240b141142e28201cc202100b160127a40fec7bdf001ef0ff2af151612431eb58a085f850c78f7c508044067720281fe0c7be0017e2863c7be34015f1528a081fe0b14102720820c780fd2fa0)⟩
private def x34 : Box := ⟨(70,⟨[71,73,127,281,7927,16381,97927],[],604471865114100599865653,80,97928⟩),(unpack 56 0x58f781fbd0c87c16ce2c82405f790808f95fabf0641da80063cb58a14828c7bd08c15a44254d4293a8d625059102ac800944202a2108510142d04114412156401124055a5a8224ad211646d008f863e42c5040be91ac2914d61063c96c180984202610815b0058ad620100525ec202109f056a001288414d20715f057a08c3fc16284901facf4101ff2a790ac13ea3d04901f8f410a1e82a03c80213e08b08119c82a127a085f829e4201e40a37e031f3734228af89b8b05a8df818f98c0025a82020029bd06c0a71a0)⟩
private def x35 : Box := ⟨(70,⟨[73,127,7927,8191,24481,39901],[],151118774342042444718899,78,39902⟩),(unpack 76 0xc49ead830653080880944002610c853586418f5b588a5cb68020c21141e4009cd848496af2602fc31ead6304510052d00507910525e820a69029366a005a9e862c8d60254690031f654c50428790802e400451181410802fad0004202a2000be34804dab484164f4102b48095ab48448c7dabd80496b1402d86a08b2590812880255a44914d22123df6af442d2ad610a59002ac840f795ac04863d5ac22ca7a1c801fb501c09b0802a5a4202003deb598b100c7cabd8024af41029e820161080584028b202453d08515f0f4205b6d0050ff3484255a8016cd4091ef0863ede800daee42011e4404f857910a0f210a30fb7e029224f0c7c5841455f71c090af87bc571a051bf031f6f60)⟩
private def x36 : Box := ⟨(71,⟨[71,73,127,281,7927,12241,16381],[],75559754724046539186899,77,16382⟩),(unpack 77 0x1c1ef51ff7b29a1b10c0ad40122bc8c13eb15f0209f287bc63dec031e1fe1ef916344903f58f79f0009f5a861f1a105112050ff24d400ff036d01b433eec440956a158f7863ca7b0029a84188c2002b48048af2307f8957a1d80fc262825121fef211847710013e29e84061710ac63c2bd08157c95ec20a3de2bef81010802e20b187c8af81280afbd8804201388003de1fef610584fbd041658a080281000af210bf1431e7a0808047c27c29e8261e17e07e18f157bf04a0d2150348450d610430842879000fe487d618f57a004652101f82d0940d612926a081f81a80a0b4105f05902893485449a8255c9b801fe60f78c7b60003e1831e49e07f1620df84b7d0828f22007e1e40027ca4504098820818902105f002fe3020017e2402df0f792f1810ff10f8538b0c81f86fc0c7dcd09207e15f2e2c17207e1bf063e2c018ad80)⟩
private def x37 : Box := ⟨(71,⟨[71,73,127,281,7927,8191,24481],[],75561280842537500678849,77,24482⟩),(unpack 62 0x342afb97c2021a862197040209026b0a81a84ab15f93504509fb358400fcd6101308008c21027d56da0065bd0813e08f4100fc11224857c3fd48a082f8491432c28f7c58402ccd08b12b14113654480b12a33f342122ec48058c7a5634012a17f8a028485fe28007f84fa88a082f8b4a2840b518f8a2dac815f7a0a4a07fbd045013ef410901fbd041479000af2004adc504605dcc607e916400838800402af049f2b7361005f112403f03480017cabd0bc63e380053c82402f8f40015e424d95a8122ca55f16007f84bd8405790813e0b14100fc1121009f53c842fc01f8f4105f863c07e7e0031882a06b0007c335941a315a82d18af60)⟩
private def x38 : Box := ⟨(74,⟨[71,73,127,281,991,6121,8191],[],2361877304192871659297,72,8192⟩),(unpack 68 0x2848cfbd08a0ef41b0ff837b114127dbd8c292f430f780be31e98a1ac7bc92c504591a40b90af205c8544852b0c7927ac58c1524ff16305acc5840578a001a1ff1620027dec0004fbd040400519f15f8b1001fef60003fde82004fbc84004fc580147a0809dc8204be00a958f7a2c20a97b1006e8002bbd88042020018c202058c798785fab7816c0bf358011d884126b00b49e8207e09790c81f8df8b458010c4318f4847cd6103fb02fcd415592782fcf810bf18f51ef0f61256c7a0ad523d042bf251ef3d8403c84017208058a001988213e00be7a0010bf9ec0383721030cfb18018c41023104047205a1f8519f7b0940dfbbd88905ac2031040a4102885a71b10050d40)⟩
private def x39 : Box := ⟨(77,⟨[71,73,127,383,991,1123],[],72105806345196803,57,1124⟩),(unpack 77 0x29649ed61514f8f7827daca17f05faad0804165063dac2384c2106310c10c0013e6b00c7813e1bf6c0007c3fca7c77c56b200fc5fc2fc7bd742a077e5ac00bf85f95a852057a102cb501426dec40520882884a0d2000b1040adc018f08f82f87bda82b28d614856a0944b5845170003f11f25a8420a810100c7817e2bd8802f92f42025f05f0bf7b1142af93e8c0ad2101004f82b51004010a22145a00a1a8009f0ad8100fc5bd0013e0af800534840a7a0160b6080544414b200a96900148002bc82463c0be5bd04512f21015e425893f55f02053c880b6f805035002328857427c8fc47cd4006521023e05f590881844020509690012885405f9ac029f0efdab58408facb48402fcaf42005f4bd08040020005f350410c20)⟩
private def x40 : Box := ⟨(67,⟨[71,73,127,6121,63463,131071,143743,524287,1048447],[],680565483079050023076275763583981491967,130,1048448⟩),(unpack 85 0x147bc13e18f1b7dcf1004f8b15f9a1801f88a08080027c49e3de07f36402562800c7801fc60402c50027c031eb160001f93341501121031e1ef4c588027810058b121058c79668007e03fc3df3181015e83218f07fd5f40240c78cd9004f8b4d1000c08000fcb0bf9a18120bf14003f026280000bf3210433e1a48407e01fe4580087bc9550004f83dea23f36306aa2c002fc33ea8e004f885e18f30f58e0004f8b142015ec2a1b2f409007e18fb8a094131400a1fe4c604007e450404218e410455c91a0009f2d342009f2d341001fa628601c40a24f187a4dbe34002009f055c70004f8b4c8427c29716024f4aca18f9b086de349fd67861405fc504309dc420138800c7877162051e8012166840505fc5040c2e21029e800502fe68411c6810815314100b141003041101c40015f017e682125acd0097c3de0ee28219f582cd0819f58b16056a45cd88a308b003289a081731241008910c8289a08a0699080199d00a071210bf058c5840be121ff14109f02f8c796f80)⟩
private def x41 : Box := ⟨(68,⟨[71,73,127,6121,8191,63463,131071,143743,524287],[],5316922907786944632411342470831994751,123,524288⟩),(unpack 88 0x93c1fe48f3d6708b01f84cd0003e01f964cd0c9018f19b1813e169a180b3120007e25e68602a24007e04c500006442182afb24f9d200ba3bf360100e082902c505525918012162421216680044a6820225560013e162840957b0a9693e02403f0f78c7dc504a173140013e16242007e22820212c522822a4450004f8b4d0427c30f52e3802455cd0451a43e5ff365000bf1200027c5fe2c000bc10836f1e7927988fc684018f02fcd0036f0f3c93cc47e740018afc5040064840027e2816012784fcd807fc0771420ffa47861e771a1340b342063de2c68008b99a100c792b341b1216686282240901664402001016c262822d87be51e058231e98f007fd23cabe30f3b9d0187807e0c79c682407e0b9911362863e6840bf6049e3df33620059a0a43de157966c407bc2c8ffd50c582cd8820648801445041072000c78a49e33f56102916005112014abe41ef4e842d53140140c7dccd04018afcd841a0688405827e68160dbc31e79e3de13f580127cd8a18f9e01640f7bc50447c5063ce2820bf18f163181017c4a28207e2d2f61092bd06428f20)⟩
private def x42 : Box := ⟨(69,⟨[71,127,1123,6121,8191,63463,131071,149503],[],162259963199708493476537319447883,108,149504⟩),(unpack 91 0x1bf0957a6e346121ef58a088f807bc62c405f03d0017e1463d181015e45624f255f01249e2d5fc055e15f093cb33a3580fc26688013e0f7dcd0c018f50bf9a2161493e34002dc50640b8a0943de262c2031e0efacd84143de17e9b0007100c7807bd42fe700003fb98b1002e40504a282183904087108288900157180013e07bee684007eb98b11215e80a31e2e51412453d04b12f8202308814d20051e400c171084ad62800a5c6001c1830808f0410c139065601f9f002a42680a04f863cb9a20243deb34111f007bc66c405f022800bf0518f1df9d080589158c3c63c958c0282514128f7ac93e5f4048578a10408108077cee342038644023e2838b082fc03161017c112103f01e8202388463c959ec215279092151410a04fa28049eb01fa455f3812807be668401ec184055e23e71c1002722018f007bd6682b0518f0bf9b081ab16100d061011800c880040a02280480fc78a08a1bf0e2c228b18f8b0013e297362014e24223e0538c0003f249b001fe166283207f858b09409f3bd8402710940f20)⟩
private def x43 : Box := ⟨(69,⟨[71,73,127,6121,8191,63463,131071,143743],[],10141244981826641958338357561473,104,143744⟩),(unpack 54 0x3f15f1698a2813e2c57e28600fc3d04040027c3de31e07f16404abd00003f7c080af6009f018f57b0001f93141501e422c97b001f81fe1ef97c0815a832067d5b4001f83c8c516f4001082fc83501424f4111f5127c0007c07e1fe13161903fc30f58f0c807e2e28412f832bf82080af210ff9578f7858b0140c7927cc50417c128a1805fd42fe30231e0a61e8b09459e84506908a0f40580bf6a0ae41ef6d000af6100de4007e097a080af41101b884b602fdf41615f24b14118f90ff144bf1415a84f863c8a09203f1e82013e579097207e3d044a8f4190a3e0403904042020)⟩
private def x44 : Box := ⟨(70,⟨[71,73,127,6121,8191,63463,143743],[],77372149307067482191624063,87,143744⟩),(unpack 88 0x15f3c83def4407f8d4d82013081413e59ec4901f87b1020e21015e80020918f01fac7bdf425127a0027c231eb7c182a5e841231eaf81009c46016308088040601710014f2003f096b0014f4024f01f9698c18058a1aac26300006040a04c48240a3ff14328b4c50c1231eb1810050230e0b908585fcdfc20a22801617f38f000a17f12003f04bd80054500017104a8f7831eb8a11564a2c0548ef21081c405b128a0810e211883884039001258b0c82ae2c2509450003f12f41b00fc97c003fd20c7be0b413e53508e07e4b58ac249f44504bf2fe028348010c41103085641b40701fa4f621883908042a03d81407909521e82143d0404030a7b0c84b3e04a0d2128350013e52de82a09f0c797181007e262c2016282a04c48449ea2ca7e3060c7857b03815e86192db00190f78c79f0019093c63c7be340008fbd040171080181003fc6a690d8ff8af8d4f60)⟩
private def x45 : Box := ⟨(67,⟨[71,7933,8191,74167,131071,143743,524287,783487],[],680566811231652548706421289493861818179,130,783488⟩),(unpack 70 0xfc3fc4c50ec04f8b1435b0c7827c43f163008e082003f1bf98b101f8027de80a009f7a02890ff22c4001fcc50a431f61f00603905640f2115222820a22421422420a5c7801427c2ff161003fc17e28031e5483fd16128027e280900fc4489404f88a1031e01fa6283203d84207108a0890001f88908027c0bf1401409f22825009f4501201f88908f7caac57c8d082fc81141141121000fd121281141301e0825022422826681218f07f8b1622813e2284a027c450400c0865601f91420a1e84b22cf230a09f3d00b218fb3e040a13e8a016431eb4601258f412463ec93cfc02a43d06c63c51ec2503c88590f2105922820522802c8450002408417e403fc7fe3016a18f09f11412921fe45042fec291611404fa280027c2c50401f8448421882082f808908a04f9140)⟩
private def x46 : Box := ⟨(71,⟨[71,73,127,1123,6121,8191,63463],[],604474121674354803372643,80,63464⟩),(unpack 93 0x463c49e09f7c286ab6b1092b581412f42015e84a90ef41101c42013e57a0860e42015e420597e00502fde82053c80057e04815e82524ef41029e404fe790c787be2ca05f07f8d47b102be54bd01413e08a12407e1140518f04fac8b0815f2a62c003f0a95c48f437e54bd08e2be1ef2be0a4b2914100b141901ff5b8b0940f4100e41010808001f8791001f9a81201f87d0127b857c3de58d10c110429003f3d8152171410bf1422420bf2962ff1a00827d646080579082f80f21010a921e825a87b08a0f220a1e80142280007e3d04c08e21281e422457a0810e4100e81010808037e54ae282a1bf157a53bee742027c166840412f9c908057d631600513320003f11210a11214d82c706ca017f1410017f18200b1400108018104887cab0c7cd801aade43233e0971412b8af898a0d9746fc98b0007c7318840d4d4201308240d9fc2503d05520f4052c6c00f218f1ef7a08958c7bd842a6de43215631f1c0)⟩
private def x47 : Box := ⟨(71,⟨[71,1123,6121,7933,8191,74167],[],604475496306980127882001,80,74168⟩),(unpack 86 0x75c3fec42343fe43def420ff0c0fc31ef4301f87f831f2fa400fc915f7b05807e48dfc60001f8791801f827de42007e2bf2f4203f009f6a02804fb501409f0f41005c43200fd6f41b506c0ac83504548f8001082fc80ff19f7c05813e18f57e0ca8b15f7a088fa893d0417e14f41041c82013881427c57c2e28601f00fc3fc4c50a463c0ff162845b04f863d142914b15f8a10088208007e89008fa84a2820bf0545041038208013e0bf1201203f5c604007e44845009f8a084807f14138220832b04584a908908a909a00c7ad827c3de8a0a4a2e24418f243fcb1822403f228200608401371000dc3260001f91210a04fa2820060c2021501332017f29698a0847c49628208f8c7a46fd6340b04f858a0803f0890ad207e0c7c602c07e2be262c2907f858a0d9427c18f4505201f97141009f16282007e2242142242a009f45041207e8a08e0904192c22c252444845244d0013e2be15bd8403f0ff25e8363de03f15f4be0007fc863de82027d56f21b0df827d431f1601bf687fc927b5042be0ff91ef6a083fc13ea690d857c13ea3def60)⟩
private def x48 : Box := ⟨(68,⟨[71,7933,18541,131071,143743,391711],[],19807112361769218530021217553,95,391712⟩),(unpack 91 0x3f15f74b50c04f88f4505fb0afc86fdec402bd04026e41006630017e50cf83fde842be00fd6f42051e4651b2fc117f03b7b02453602d41ff19f3d84a1cf61019cc201390401410240fcb35040fe41b42206210058425c95b000221256a0002e2002f804fbd04033e07efa15073d02463c03fb3d04b207f8afbd0817c0c7827df021257b0000fc27de82003f97a101fa566a02a4348001fc8f415013e0ff7b082f8027de81231e03fb1e8259079105f8a1e8205f03d04047100a09f1e8218f51ef09f1f40b00fe4f415483d042fc50f4017f07f995b0400fc691ca962bed43003f35002fc29a862be0be04f9a8005f0691001f8c7b58004005f069080be1b005243fda82027d4d41007e1fe6902417c2bf6d62001fb4802fc15a8405f0ed2002f8348428d21503502463c47c07e6a00c788f84f88d81482facd421413e6a087fa407e6c008f9526a082fc5350405f0d210184003fcd5a8231f609f13504901f9a424a8d220bf146a10a1a436a25a820210505fbd000be0d210596a0063e541feda0)⟩
private def x49 : Box := ⟨(70,⟨[71,1123,7933,18541,97927],[],295151018745778686811,69,97928⟩),(unpack 74 0x34cea420ff18ad4201f81e48007f67a1808c017100081449b0012a7a08165e82024f598e028b93c880ad41005c405127b0d849e84500ff7a10e0302104817e2c02863c47db40503d045098b015784fa87f87bcfc205348410c40304ec4101fad2d411256a158a3684041628d81083080a1ff233e3d05203f0f41141e432296f80590b7a08a25e420bf58af41017e43d0414d4150350406208084040e61188201f8690aa4350447d47be463cd8003f3a5684e08c4451269096431e1fed410903f6b0941a420520808404004610a9609f6b02923484b21a4228690851a42086100c13085521a800d5682e612904516424a96422a568202a21254b40)⟩
private def x50 : Box := ⟨(71,⟨[71,73,127,1123,7933,24481],[],36894736889630540023,66,24482⟩),(unpack 60 0xfd72d44027c5b0029a8802a215096a00df8b01fbd8c0fc3fc25e8401fa4d61143484a0d42029024a5b78093c13e1bf162c401f857c61f3160924f03f0df8f3ee30010610a827c2be3d801fe165e8204f82c50803f593142b00fd27b096c96a1051ac202018f48ad6148b6b10a1a84020005c40286908525e81201f863d7141289b7a0003f35e422827c7a0a401f9e801fe007ed6208510a827c2be6c000fc4b48403f0c7a5ec202bd0545a5e4059578000fcb4106762084f803fb690a84f8af8b7b08c780fc3fc3df2f615827c57a09207e1e42013e57a1001f8f20003f1e422d813ef6004abd046fc15f29e8270cc41027c03f690c81fe2be3de07efc0)⟩
private def x51 : Box := ⟨(72,⟨[71,73,127,1123,7933,12241],[],18448121983005900103,65,12242⟩),(unpack 97 0x4857ca3ded4525f315f03f1ef5b19c55910655a1053b48402d8102b5844aad002fc2d5c0817d25b00f256a086a350408c410130840436518f4b5800be1ff10ff0c7b58427c33e03fb69100fc07e37fb697a1015f7957a100ff353d0863d613e23e092559e8418f5027edec25807f2f4011f2927a082fc29e8202f83c8424af605a40fc63cf4124a0ff7a105f8a1f0205f0b7c00a04f9ec2003f3d00b04f89ec22407f6f4150c7a41fef810bf2ca7e000ff353d0431f649e13e27b09723de07e31ef4112b67a108f854bd8ac17d21f000bf057a0804e400a90ff7a081427de821203f7a002bef257a081fe6a3d05609f11ec2480fecf215243d042fc28f4102fa43d00603f2d0c15ae0c0402be495a8403f06a00c787f8a3d8805f8af20283484017e5a8290ad4003f24b2201f82fcb8005348814d610c78a49ed810c7aad7c248bc1010829a81631e29ac007f81f96c2027d6d4103f09f06b0c80fc3500176b10457c9fc21fe6d0007ca4fe1fe31ebc11c0fe568400fe5702056b084f87f83580195a82e04c4118762084f83fc57c6c0143fc3de31ed61143fcb60)⟩
private def x52 : Box := ⟨(66,⟨[6121,8191,9343,36067,126943,131071,143743,1048573],[],10889038750032530594845286746008202732529,134,1048574⟩),(unpack 55 0x57e43fc58b0850890d8c78abc958b19643628871a183112596283205450420410404048b2cd0640ea9a0940ed3410100c3860c6062c5040298b08080104088054ce8028448640a8a0020488428264360354e00287b08088086e20020e0401477b0960c79be840172084ac6300590f79b14304862860522860162800792ce81436d1c004863020293415009d001219c00559ec209b7d0814f2101662c01431eef41059bd84062e4102462c0590f79b1410ab3d04127c0814f21015140)⟩
private def x53 : Box := ⟨(68,⟨[6121,8191,9343,36067,126943,131071,143743],[],10384626296912595112448333827027973,114,143744⟩),(unpack 92 0x981c8601f8224690afa87f9142051121902ec508a078a1090b12224a5a682142242006040ab4831f1605a418f18c092509a0c807f8b341480ff12face80a063cf1411648c588084109404f889002867d1a0091534150913410149a0d81433f3a0141fe09f4584013e07e8a0800fc890a81314152422820b645040b2891016514100a9d000b29a0007d637f22be2c5082fcb03f1ef22c80b2b8b08153161025630200e0820438800224231e0b28a0ac151412463c2c584244504144484256c9a0017c9b22842c0c5884858a08068b1004e20003022051e400161004859a081a2f24315f02566c001dacd080358e0006b18100b12201002f80f4000ed6642a0798b02c256302283c50404402002914002fa6c63c8a08127aa6304120c5041578c7c833c0015e2c4300c104102442a483df69b0007202457d43fc458450ff04f9161009f03f18f458400fe6d14001f84fd8af8f61007e1e4400fe6c63de800a13e79088f8509f3d8240fc3fc7bc87c31ef60)⟩
private def x54 : Box := ⟨(67,⟨[71,73,127,1123,12241,16381,131071,524287,16248703],[],42535301969905610163373298409520774201,126,16248704⟩),(unpack 96 0x3fe4f3c18f1ef9b101fe548dfa68e0504fc5140a7900308ff92fc10804401610002e20069ba080398404200604000b9040718300305020029e82a2e4f6018f000fe282902c5054247bde8218f097b100af22017e2bd8008f858b000af2112162801655ea8c0824f5b2bf46040a7a0009f524f0f792fcd903fc28f7863e2840b2c490011f58a109017d140000be990a89047e2c002bd08040020049628201532109017d34002cb3400951ef7a080800b279a18495e8002a240a03df279a081431e9a20054c880284fcd04005f80fea42017e017c5feb0221824c000a1ff5400bf82538100a99080bf055500f40f062011017e00bf14002fc00bf3400810210407220901ec2503c84130820014f419031ea3fefa0028e28402011ae3820824518100ea0821fe057b0817e0fa10108088200df89287fc50813e16d14100fc4bc8412af41b053d84a07a100800400ff0f7a55f001e787f947be53a1031e07e97c0003f487fbd0007f96518002bea3de98c08255e82053c840c2e20)⟩
private def x55 : Box := ⟨(69,⟨[71,73,127,12241,16381,126943,143743],[],618971743479085144928609773,90,143744⟩),(unpack 83 0x7e49e55f636f97e10b218f1bf79082cb48493c31e596d00c7ac5228603deb38a20549e462af2dc9f84283d00900fc8a18508a048a1e40143c803de2c9e8258c7807f31620b2228016445040a7a0c829f402af16e51400631002463d5143029e440987101362a28012ad2202b5042c8f2004abd000b6f4205cbd8802c220b269009b2bd00057908b0b14004b50409fb18f37800a7900b1b78f781fc58c063e55f0433e26db02056908615ec0056b001579447e2c60a9b8a180af4102847e34002bd0802f937161010017f15e8200b8844071080802ff15373600287fbc8853e143fdec20bf801fc584c04e201278287fc50001bf05f8a10084104080057b08084230e200a24f91ef8c1481efb57c0863c4abd0ca12f405c857a08b21e8018fb0b31612542282164450402c48014d60496c3de43f161143df36f8102cbd856007efa0)⟩
private def x56 : Box := ⟨(69,⟨[71,73,127,1123,12241,16381,126943,131071],[],633826639018675489044636346663,100,131072⟩),(unpack 78 0x57c93cdbe448f58c125691e127acd0c15f2af51ef30f98c1016c27e28824f031eaf1c000b1200108017ef610017de420017e28120b03f8a094276282a487a1050f62141e40183a040420220400a3d8430730808404408059413f14400c7abc504126de3181004e086a18f07bcdfc45496fc000b122125ac60017c48f400c060820c064806809c98015731410285f8c7c50453e02fd447f380051e820377205920c781fc50522ac67e2c32057a10c7a91f81df7d1160be05fbd08900bef600a34812a0f20497f831eafc000f80fc30f127cdcd1015f30f51ef4c6040c7a55e82053c840b2f41015e8205f0228004fa8f79e7da3c001f9b795793736101fe31e2c50015f0f7ad628009fb28f610a1e4217e1463ede82592af421253c8863c591e82b0c7942fdec205f03d00164f4116597e012287fbd042c8f41029e421647a0814f61061d02021009020)⟩
private def x57 : Box := ⟨(65,⟨[71,73,127,3967,12241,16381,131071,9199543,16777183],[],2722259174481220704142013848508802017941,132,16777184⟩),(unpack 59 0x2be93ffb54e102487d5162050ff22c401388804002a240052300a127b0808004fad927a7fa786a1278c1805dc820957a180af4001662c202002cbd0490afa0010280712202da284095450805450015f0b29b08103910002e23010040e2004f81628000a0c201a082a03d803fc28df863e2840903f18f8b0a85a6284504c50401668200b360285a668009f0ad800284f9e684001fa24061a2792094069c0d8029c08c0e92087fa411611411410109105813e18f547083fd449ec209f0ad6101a4360ada04807e3d8450d4110308087c59457e2820ff122beb1a0)⟩
private def x58 : Box := ⟨(66,⟨[71,73,127,3967,12241,16381,131071,524287,9199543],[],85070604273150966959858756657368181749,127,9199544⟩),(unpack 43 0x57e493d5fceb7f3a30287f84fc51003de07fb14000efabe80001fc484011f58b0a8017f141288f805fa6c031e0a1fe13f1c0007eb9468c0a13e8b100710d813e360401f8d21054bd0404121658a10108109c1067d2405093d040af94f4101fe93d8404710800fc890009f28afa2c605228402bc814044803fc1427dec248b7d0850f210511600151420102808909561180009f5228413e0a7a0815f15e8002a284020902a30001f)⟩
private def x59 : Box := ⟨(67,⟨[71,73,127,3967,12241,16381,131071,524287,1149943],[],10633826690051890881831940804759968949,124,1149944⟩),(unpack 67 0x51bfb1a55f345036f1bf01f8ffcd8c24a8c1283deb9458808fa88b0017f9292fa70402fd419f4d000a448024f2adf8202611009840053c8012af40016334401512348bfd8af8008fa4545012054d00003f98d0000fedec00256682a31e098a001413f1450c78957a0063c4927ac5080ad4101100814168028c787bcdf841656fa102a62c01618f18f0e895ac580e02810014f41063c957a09628c7be0448c7db68414d4102cbe0063c003f8a0a40b14152c18f7b08525e8405f9479012596283a0f785fa9161b302c7046408b0007c0afa8f78e28203fc31e43e31c1003f92284a097b0c815ec202bd04172fa101080589000a13f141b0284fc60140ff91ef18f450404fa8c7da2c200fd728b0807fcaa3021fe12af80)⟩
private def x60 : Box := ⟨(67,⟨[71,73,127,3967,12241,16381,131071,143743,1048573],[],2658456449020122452186611756714272871,122,1048574⟩),(unpack 41 0x57e50bd8fce43f382013eb1bf58c101427ee28601e40063cb03f8a05831e509f19f8e02825e832057a09564bd0001f893e43fe30403fc31e37e07f163009f51ef18f8c184f82dbd000598b1007902895a28216a31ef62015ec0093d84057908058a0482dbd0654b18f2bf7b00af84abd80027ca31f161902bd06540f410713908147a10309c400c24080247b0814f2101514000ff18f01fc5883fc255ec0009f518f8b0c815e832a07909425e8217f01feafa0)⟩
private def x61 : Box := ⟨(68,⟨[71,73,127,3967,12241,16381,131071,143743,524287],[],1329229492164506372078588823183942349,121,524288⟩),(unpack 67 0x93c13e61e298fdcd9807e54d831f14000f953636684501bf24f09f9a281613f142245ac504950f400059a180299b080a89016a4a280245acd044a88a00031e0ff9c0800c9040013f540141ef09f18f8c094f800bf1a150262820bf893c2cd840bf0c7863eb380141e8201c80007f8c781fcd84009fb59b0c80b161b500c7c604a0791020e2016423e31e8c049437f649e31f140583de31ff59a108f952690fcd8cabc0a13f181282628200b3412bf0abc0f7acd8017e14f16103460c401628400a040a03d0002c505407a0288f8918f1bf8a0817e2d8afc68405f121ff1a101427e3036001fc6052058b00a5c8c7c482c63c07e49e9de30f99c09642bf63de43f14101427e2c800c7ac50640af4000b141902bc8520d810100003f8b1482d62800162803de009f03f8c0a40b140)⟩
private def x62 : Box := ⟨(68,⟨[71,127,1123,3967,12241,16381,131071,149503,524287],[],21267677575000419819912964186450209679,125,524288⟩),(unpack 94 0x27c0c7adcd1824f2af4ef560f54fb9e1009f51142015e40013ea1fef6011f24abc2cd0c0be26d141017cabd231e8f002fc5b15f4581447c918f22c205f8b6f61017c4bd04057a08081203f18f11621ef027d658a1814fa863e2c200bfb58a201ef02fae2c40627100185020049e05f48c7cd8c02408406281002f8b262c205224000b3413012040005f97a082f81a8017e057a02429e82053d0405791008e2000b14058518f98a0da41ef18f58b0942463e28411f009f7c000b714100704100b1410109100a0ff93d01258b142482a2840877202a45a28217e02c4840a79008f952224205fb12f61122bd0160f78a7343482ae68828b98c0803820817c08900172b3620033e72610bf81278f784fcf0009524f9a01216e2c2a04c48801c1080905f8a0b815140081020025628202a28200e0c2010c0b280c7ccd0520b59a08a129a08058b0804104017c4500507fc91412c09f57a08901f9e820a3d8077cc3ec31e55e685e6df3a012780fcdbe4a9e31f3c154863c7bc79f738202d493e6c202bc80283fe5141004faa282003f4c50402c582c63c07e133414d80fc7bc31f160)⟩
private def x63 : Box := ⟨(69,⟨[127,1123,3967,12241,16381,131071,331711],[],1267659442463185238103043523399,101,331712⟩),(unpack 90 0x579101fe8df83fd2f810c3fc07e450c2fc03f1b1241631e62af8d1003fcb142001fca2422457a0d851e82503c88507a0808400c080504500007f28910a2df0200b888057a00058a026c2bd8463cb21f02503c8c042005f3d00507a08084005f45005045002c83df14201f81e82017e6d08017da42005f3d801fe04fa8c7be0413e01fadec2b287a08a0f220a4bd802898b0017e4b3d042fc14f4102f81e8200b886450f61b503d84a07908a08b0585f8c780fc4504a9089185f8c785228405fb031f3162016628014228360598a0017ec262c20434104059890059b2284203782100af4100dcc200b88402c48141223f1610131620112415e40300c08002c48400f7acd001648a0807fa8c78efc60401710093cb3645044fe49eb3661e8d0285f8f78bd8a094fa85f8f7927e91c00427cbd8b1001f8f42500ff97a0280ff93d8417e40f41141e4231e4ac0fde80007e22433601f8f791600213e3d04007e790cd863c07e7a028cf93fac57d3140)⟩
private def x64 : Box := ⟨(69,⟨[71,127,3967,12241,16381,143743,149503],[],39614238672621591321173610907,96,149504⟩),(unpack 67 0x3f58afa5e86007eb7a205027de440a13eda00509f6b0800fda8205690289360241ef6abd8416cf40005c42b0a31ef41242bd08057a0811f063d62c0021011c400a13e1ef8a2024f01fc93fc610047100906e2860597b080d200a262440509f7a002c9e82053d0401710922dec414690820e21005c40143c84144500147900483140018f3ac581412f4254ac7a0020e21029e42b057a08a25f02021010592782cc50c95831422804fbd005488a0c8ab18f7a01463c3de798a1016d14200463e34000ec18416af4016567a014131214ad863cf400c783de03f98b092031212c28c7c50802c50400c10403730051318100e60b01fa4d40)⟩
private def x65 : Box := ⟨(70,⟨[71,73,127,1123,3967,12241,16381,131071],[],19807238500642695265119560647,95,131072⟩),(unpack 89 0x7bc87d638a286fd21fe2c5941427edec612ad61301621141a42283d01202f60092be8a41b78c7dbf84a12f4114127cc6802d2f61015e420162801607ed400ffc7bce3feb1810bf1471bf8a1831e581fbd05651a800bf14ef60511f2463c6fde8005f90af947a08c7a87f927c8abdf82901f87a084adbc8449e15f54be04b15a82046101278af9427c2af8a0ac27c2a284481f8f79c7fe302a2af4d863e3022c27ca2bf14400bf8dfcc50497c08f9b7cbf001413ef420017de80053e80240fd716102ae3401207e450402720880e4100e40b481f84505250f2111f29279082fc2dbd0405f5a5ec20957a0814f400a13e3c8803fb942f1ef7e0ac1df903f7c0805fdb5840ad2018f04f8f780fc8b1037ea55e1c50404f863d5e82007f72f41015e832063cafa0482ec4880b58b0a826e3402fe95aa17927c70037e90ff1628801f987c93bc63e38320c78f7a179e7ac6841ef25493e28202bd88017108047cb140025f0202001fd86fcabe4afa003fca13e7a0809f00fde82007e3c8643de01fdbe0003e07e0dfac7141510f86fd639b094f86fc2be90cd8447e2be0ff2a66c3217f0ff15140)⟩
private def x66 : Box := ⟨(70,⟨[71,73,127,3967,12241,16381,143743],[],19343019358149175377388237,85,143744⟩),(unpack 52 0xff0f790f86f4401fa43fcd42003f3505493b5001427cf421203f18f7b102a5e84590c79279f40143df3b141092bc5840b649f1420284fbd0242d5ec2524d60051bc826c31e03f24f7b09656d7a0007c67c27d62be6b081fe84f83fcd411c0fc13e7a108f8f79807e7b1017c0de460ab7a0808240be59e8360a7a09425e82020505f863cef6002f83bc8ae417c63c3de7a08f7a9367f101f825e8202bc8402c501614f4200dc8202101000af40482f8c78ef412ac63c6f4113617a08591e83215f2db580300fcf4190477a09881c42b720c79e8007e1fe06f21903f15f10f8f1a0)⟩
private def x67 : Box := ⟨(68,⟨[71,1123,3967,18541,97927,131071,262111],[],5070617990668411171736460680809,103,262112⟩),(unpack 95 0xaf9c27caf6301f863d72f4403fe54d410a76d61095690a42b58540d22083080a07a002bf7257b0a4ae3d04a187f9e82003f3c882c0fe5e422457a158a0c7be89407a100be08900080a07a08208105851e82b0a7e001f863c09fb7a0580fd218f7a09437e31e97a1004dc4000fc3d080fc0d20181388556490fbd8242d5e822fea24f4105faacda01ef01f863d7314500b122007f22be7a0003f91141009f53d01215fb53d0414edf02095790a415ec32018f7d0942dec202f894501215fb52284915c8a102c0fe6284032286a022445002fe6c0a005fc50400c08412a8b101531809053d80014184042021025463e6c200b36003de26340016342201c104a01cd80a0c3fd141000fd122063cb03f98a0890b142b140c7c60a5408b0942fc17360281142017c11201409b00c7891634007e18f013f7140141e425813eaf411203f3e04147b058c780fcabe43df1612c887c7bd7162004e040007e228407e097900c05021558918f8c048c7855eb58b08efad893d28b0850f21017c93d0520af20507f8cd40)⟩
private def x68 : Box := ⟨(67,⟨[71,8191,12241,18541,126943,131071,143743,524287],[],42535311162164103719690987374828922101,126,524288⟩),(unpack 92 0x586fe5421f8a080ff8f780fe2881231e58b091f82a63c0033e31e03f8c1161ef18781fc606452dec0024c511231e5b3d840ecf64029e46020029f0002a3000327a1808c040020501e80053c88054504040a127b000a890a825160009c84013984042a022c000a0c0026720804d060029e42098720d8a1f02503d08507b0805f08900a08b004fd8f78a7b0024b14109f58c7858d002af19f18f01fc6887bcb1262ca07e364f63029e44020029f00053d08127b14829e425022c21c14180042020b093d84207108a089003a9ec231e0ecf8118139049028b0245b3d0c164f4201000a8a085089012795b27e12429e8018f0a7c0814f22021c402454500a1efd93d842d4f4109b3d840a79080a8a02c593d040fd20c79ec2143d042fd40f400ff18f254f6009b2c50427d62914101fa43d0404720c80f61281e822c85fc8b058353d8007fc7bc07f140)⟩
private def x69 : Box := ⟨(67,⟨[71,12241,18541,126943,131071,143743,1048447],[],10384607354033909895202597655396491,114,1048448⟩),(unpack 88 0x27c63c44fef8452e437ef4209511f7b100c21053481424f420d13908a49a820161005c8c7bd84026e211618f598a0127a831f2da00bf1497c31ef42019f18f03f7a1001fc8bfbd8a47bc6dea31e7c0b813622941bc090ad24143500915ac04857b0122b50450d41010240b58810c220a1e80146a0808010710850f410102c196b09215e422457a0850f410102c0cbd8002d6003de13ea7a0d8356a0017c09fb23f7b081447de83231e2c17de8012a791245abd06ca48c7bd8520f795f421257a080be089080881005f8519f3d040be07908915e42143d04260e210ab3e040271100bf29e8002fc5450001fdc9e8403fd497c57de82007e09f7a1000fe5ec40348540d4228360428790140f805906a0000fda40050ff7910255ec0007f72f4350348414d4009fb0ad409056908a18fb6b104ab5802e5ac2580fcd6114348003fb91e82a242bef410bf0a49e2bef40)⟩
private def x70 : Box := ⟨(64,⟨[1123,18541,126943,131071,262111,391711,1163263,16777183],[],178405966787591224847034310421500400006660327,148,16777184⟩),(unpack 73 0x524f2cc63e34320f79463ee2842c49f2b16301512100a23f340053a2c600a0882817e18f8a00a08f82fe240082044140c785fcd00280bf8900014900e347082041a0400220209102921160008208084081c88048a8a082863de2c200e08201624200b3402961ef98b1014f143d3033e1821000be0bf9a196120bf341316c268211226820513415009a0808063d61ef02fcc6054488a10018100288a080630200005f990bc815321b1124588a045040140812148a0aa411410a11410030215a4a18f8a08a0f402811f05fc505412f20007042041a040006042240f78ce80020820210209105850c7a28490bd8a10a0bfa62c202fc11f2ce00512f14100a73410019208002fcc8440408120b8a08a131410a13360)⟩
private def x71 : Box := ⟨(66,⟨[71,1123,18541,126943,131071,262111,391711,524287],[],340282689644398601952071380746043342351,129,524288⟩),(unpack 53 0x63c03fb90f7c50800fce891143de1dc58540c7ae62845a4a8b11256a344071c20c0140800460200102808a000182080619300508b080880400201256c60414450401c2840420032202c92c58aca1b1631870c10c05f02fc8a000be02fc9a0855f2b1ef58e10b54bd0002408002408400bf2f41015e8050228408340801034880a038a10a07181017e2c6740280e70048ad8b08508b0808804002000fad890c7c5045fd22ae2823de0be24f04f8c7a30690544800a4480602e20)⟩
private def x72 : Box := ⟨(65,⟨[71,1123,12241,18541,126943,131071,524221,1048573],[],42535323089018892387162080220928670089,126,1048574⟩),(unpack 87 0x3fb9063e2c412218f8a38587bc27e28003de15fb8b10929e4202bc880ad400b2bd0408c20029e400a3c880ab8a080c7d962c12063d4f80029e4405b7a082cb140016e2800abe4431f1a202893c27e68431e2d48b08148a028157863e670202af92ce041631e59c0802cd0014790a8c784bd0490af21029e44020029e40055f2218f9d0814890a8c7826282485450405448804002cc4807bc488c7bd8010fa931419b03dea67f14114b4c58855e0e13f18524f0c783de371840c7a4b58a0091514102cbc84057a1002e2001007bd60c7accd840598a0824b181004e081258af4124a6a080800172100840440803818201a0cf9ba88496f810108153120005c820ed18400009f8b08018208001fcd000303f8a080303f9b001c13f16400bb90c042060c08048d80033e0bc1000b09f8b0806304101207f3400027dec200b904001fc5000603f8a080631e07f360)⟩
private def x73 : Box := ⟨(67,⟨[71,1123,18541,126943,131071,262111,391711],[],649038960806578461705270931276273,110,391712⟩),(unpack 72 0xff195e8601fa4791003f39e4250f78edec2a172f222d2a7b10a39e8600b91001710008c062e20003020010002e41010a808a0001820050f61011008004003398402720802820092ebf04147b080880400202c957b15946be0c17e047c5e805011f7c113653d00054484c5b1161011020281bd08302e41009c40180c1040140809175ec2143d840440200102895bd04152f211ef05f12784f8c79f0401e4001610007c47c13e3de224f7b082fc07e31f67b080be0ff93d8817d259e80007e3c8450790aac4bd04950f42141e840220100080044020010050f41301d02021041020)⟩
private def x74 : Box := ⟨(62,⟨[1123,18541,126943,131071,783421,1048573,1163263,2096893],[],178406004959195616810053357835534683144006141,148,2096894⟩),(unpack 76 0x31e07fcaa2c4243dea8a10018118c0304018032401806082102042283c864b60bfbd801431ef16101318100b1210059a0001f9d12101f85cc50d6063e56288020003043003020003020001910006f08600c60c00210210200030421216246103880287a02891ec02c16686016280144c5014497160004e086006046006084005220010880e2000192080844040814038a000270e10019208084404084024080009cb800138210027081001910800c984040004e500009c104009ca0122d5141144ec58402c584020c2010e000fc5cc5040fd60c7a62c2a4ac8a1180302100b1200548c7c684020c4022010008004202009f18f03f07bd7160)⟩
private def x75 : Box := ⟨(68,⟨[71,1123,8191,18541,126943,131071,391711],[],20282544906420120406346449397713,105,391712⟩),(unpack 85 0xfcd35bd0542be7262843bea2be7262c2a2fe0ff19142047c27c7bc449f162017e07e31f68b1007c017c3fe516205f48b4500007e44856a131415584c50495b1ef22c42a4450809460805448805450002a68002a2420153400491620090220291400149a000481080a4d002a48a080683100281100a89085013e23f34000a9900028108054c800bf03f18fb2282a05fac31f14117f00bf2b8a0847c2a628213e007e450c90a8908f7927a855e98a0ac63c2cc588592d182054be840398804402001000840400a3d8403984042020164b7a000fec4bd0007e044854b25e4249ea31f62af97e0023e49e13e3de28b0817e03f1121502fc63d68a08bf805fb9450412a890817e2914107f817d2450409f0a8908c7807f64c505618f49628325588a1144918201184081000800400523820220100080a248b0863c2847e3420220030200019105a86fcabf53180)⟩
private def x76 : Box := ⟨(68,⟨[71,1123,12241,18541,126943,131071,262111],[],20282519304368085016081298380063,105,262112⟩),(unpack 69 0x792bc8c07e15f3c95e823de09f18f1093e2c601f0c780fee48a1001f9d122141dc50647bc06e30250b98a08b6262c36284508a045085168d00a17b3a028114214116100be09900a04d8052cd14102912248518fb8a08a1314200b1425011413880e442015341b092c700020820210a099058063d628290b45045098a085031f33c009fb0518f8b0120ff522840beb063e51421ef14b98b0941714105f81181010805f04c802a463ee38205ac50402c48431e47e059a0001fa5122242a283661e3df228c7c60092d5141b0f7aa431f141587bd5231f1e00c780fee43df141559218f8a08bf9255c5040be027c8b18c05020029120005c432507a0940f6101082081002be792c5040ff1a9141013e12282007e94486400fed180)⟩
private def x77 : Box := ⟨(68,⟨[71,12241,18541,126943,143743,262111],[],19807161080212986088563041173,95,262112⟩),(unpack 91 0x3f6a5a4601f9e5a861c4c4312a2bed410a33e1fed410af803f6a0813e2b581449a42524d410535052b535000c5842a12d60d0e27222c951bf7a096fc8a3fe2bef810af801fbd0809f0af60027cb57b0014f210287fbc8412af220ff518f91a824a8d4114350406308084040b2b1a822dc9a82254d410a35040440210a1e8200b900047102849e425b24f411409f3d892b28c7bd0004002bc8490af21141e820838856a91e8201cc4020010808047c1ab586c2fc3de26b0a417c31f6d614856a000fdb72d410353d0c047a1a9723d04254f4102762004a9e42916af40029e42050ff7908c78581fbd8540d209023d08a31eb93c856525e840597b080af41029e404857901449e422da4f410a09f3d880a79000856a06fde80d1c4e41015e42245790850f415a547d0007edb97b083cabd040d4f414813d04512f2150c7c96f80)⟩
private def x78 : Box := ⟨(65,⟨[71,3967,18541,131071,143743,262111,391711,1048573],[],2722261427340745527008399223271088088241,132,1048574⟩),(unpack 44 0x1fda628a381720a825e4255c8f41b143d08a07a10a0f410232040282280903d84507908508a0049e03f09f15f45840fc013ef2103f1609f7a08480fde823de31e951e823de31f651e8218fb90f612e547908b9522812007ee8a048143fe284285c60c02c480044020010008404017ea033e1ff14102f8027e2c2122c5014009f8a102f8013f122010a8c7a43d04b28f41241ec2143d0414450063c1ef03fc0fe2c23df66de31e04fac580a013ef80)⟩
private def x79 : Box := ⟨(65,⟨[71,3967,18541,131071,262111,391711,524287,1149943],[],10889046624790377273386241639152073528979,134,1149944⟩),(unpack 43 0x2c7bc03f18f4c50eca04fea28450f7861ff16190581fc48920c7ac0fe2c20522c4a02242501340005f918048b01fc50463d44914118fb0545057208a092a114112a13604831e03f0ff8b05a8c7891bf8a10028210480fee3001203fb8b008faa40afc50817e503fd142017c1140017c04fa2821a14106c49463e2820162c400e0c402001000c830808400c08023ea918f0f7c70166c057e28423e5908a102fc51ec2053c8017e508b08007e8900b21e821409f7a08007ef40)⟩
private def x80 : Box := ⟨(66,⟨[71,3967,18541,131071,143743,391711,524221],[],5192306562128566534523275483264687,113,524222⟩),(unpack 68 0x1fe607e4fef840bf087ecaf63003f19f09f7b0800fede8607e12d4101845206b0481ac0a0690941a8203484a0d41141ec16032fa109f506900007ef2103f009f21f7b0800fda8202011f05f242befa102f83484040007e6918098440362100c610956a000588200b98014d20003f96b08058412007ed80b00fc63d2f43011c445061fef419001fbc8920c7d81fbd840a7b1280f2128585fc68004200a04091607ef4118f5127a08c7d82bd05720f412543d042845040409063c0fc3fdec16a2457de84013904240fc57df0023f214f4105fa81fe7a080be0f405900ff7a105f941e8405f0690815a4005f03c846389c40590c787fb78000fc7915801fcbe04b618f04fbe82400fcf80)⟩
private def x81 : Box := ⟨(66,⟨[71,3967,18541,131071,143743,262111,783421],[],5192309839194244205041221510203887,113,783422⟩),(unpack 68 0x77c0ff303f3d0c23e04f8b58ac17e03f18f6b1140ff96b102fd836b000984409fb05a83603f90c7b5840fe41ac5250d620110080040a06a10418405167c00a1a83206a0941ac202f83c8013f601fb581205f07fb60817c0d4000b0840620808017e01f9a43211f00fdb0000fc9791ac2fc07e31e7b14807fabd0c106e41015e445077b0807208084024080a07a09811c4037eb604febd8807e12f82015ec001c8220371000fc0f4100e215163e00a027f5e82001fbc8403900905f07f9ec40be03c8403905407b0004e21141e43618f5027df0005f80fc790a8c7d85f87a08bfae417c7a0847e543d843fc63c2fd41ef7d058f78bf80fd2f4008f813e27b0817e01f9e42b60bf0f4111f4817c7a08f788fc8c782f8fc0)⟩
private def x82 : Box := ⟨(63,⟨[71,12241,18541,131071,524221,1048573,1149943,2031103],[],696898425972043657474650157059958021896229,140,2031104⟩),(unpack 81 0x2809f1bfb450800fc57e516107bc03f939f8d1804dc8890a7a0002e62011001810008004202000cbd8402c48402c50404000cc58005790808e41501e84103710017c08902849123055be08057a0808003a04042020050ff8dfc5880303f8b2817e0b1400c0ba04042021c1000bf07c08084017c448001410800644420204202111724781405f84d0040710ac81e8000534110102159022801df0a0ff8e0807b0149590fc50493c2a46fe30290b03f8a20a25e84043884057b0005890808402c5009003f8b10508a10084880418e200a1334150112024581fc5842894d06408f8b141281140242c0fe6c0003f94504580fe49fe38402bc86418f2df04503d08524f6101512014922c05097a08a5a62c0020)⟩
private def x83 : Box := ⟨(65,⟨[71,3967,12241,18541,131071,143743,524221,1048573],[],170141449002514150928327315507346328381,128,1048574⟩),(unpack 74 0x9f12e30a007f27a1831e01f9be80027d4f4050f7813f6fe1162be02458b144003f09f228213e021fef6000f9409f2e286050ff18f8b082407f14502a628614224202388418f951f802431eb59b0824b12101084a91405243d04057a0014f220593d0026d51800007f14200b121010002cc8402c5801203f8a085953341509228202002407f340001fcbd0093c61e03f91bf4bf8f008fa9222820bf0a7a080be0f210b2bd8000fe48a1a401fba280a013e33e8a09463c93c09fb8e028c7809fb460490a1ff1410007f12211f0a2342022017c1120017c09901564a28231e2458b0ac5063e3424823420420820a1360003fb4c50a40a1ff142161630017ea033e1ff14102f8027e2c201624202050027e2840be004fc4880be07b00003f8a0ac027d62805009f7b0001fc91219b007e61e37f1a0)⟩
private def x84 : Box := ⟨(65,⟨[71,3967,12241,18541,131071,524221,524287,1149943],[],680565853224305722387214176495576387639,130,1149944⟩),(unpack 69 0xc7927827c4b8c1a463c07f6450c2827f514214187fc506c0213f16148581fc4840fd6013f1a02401f87fc5024b0afa8f7c58890eb14118f2831ef8c0805891120b1411c320c20c240800fd208b0147be41fe3fe31f181000fe62441422840162c20162800102101080be18f2e66c0122c6854098b00b20ff228417e18f2ad1610a027e282000fe2801413f68a087bec03f915f8c02c7bc07e31e98a159463c91bf8a10028210007e8a080710a80f4128922c0001fa28207e03d805fe4b2a3820bf141fe8a100be08a10b0b16000706100e60017c04fa28200a08360121f8d081fc81f00a9b02bf14211f164450817e14f6101002fc51141180a0401647a082827de82001fbd0000fc44856e463c22824ad8890847d520c7c5040bf2ad14100be4a28202a2821254505214f60)⟩
private def x85 : Box := ⟨(67,⟨[71,3967,18541,131071,143743,262111,391711],[],2596158233466573645333609794712517,112,391712⟩),(unpack 66 0xfc6ff43fe5f8807f24f01fe607e5bf1c505fb1215f8a2000fc67c27e2c4001fdc50c0fc12f4103f01f43203d81412f21281e8201e42503c84504502c0331a109f503c80003fb8a181f825e8207e03d84c0720a80f6202f81120081c40a03c880172080854045000fe40f6018f001fdc6005027c1ff14103f004f8c7c604003f7a0808401408047d22857e2840bf28ef6101002fd419f07fc5042be0be06fc27e2c204f80ff58a08007ef420100072080800bf60afcbe800be003f97918a04fbbd8828efa100e61010008e405803f97b08a027de80a907a088faa463c7e000fd600fe51429582c488b518f027e3024ac03f8b00bfc8f7d9878b1e0548228223ea31f2118000fc807e2beed60)⟩
private def x86 : Box := ⟨(61,⟨[3967,18541,131071,783421,1048573,1149943,1163263,2096893],[],5708992450287112863436154986819906724952610889,153,2096894⟩),(unpack 64 0x281ff28b10a0d1211ef2893c61ff18000902204f849e10ff8c1482c0fe286095458ac038b19408a1801810000c8800405022842823402813a0180608248066c005718f8d0801811005890002cc80a128b1281314228262c205f81668050266c1602c504a04508040020b5031f28c0927c85ac7056038c18a08a10080040480c5084818d08284d054026c202012033a0240628224066c001f8b09f8a081f8013f141b018f01fc5047be45962c231f60a8b0ae41181254228225426c009f280ff8a0d80fc0c784fc58521607f161504a2c4a0228602a24051698e0145a53c0003023049628001624000b320)⟩
private def x87 : Box := ⟨(63,⟨[71,3967,18541,131071,783421,1048447,1048573,1149943],[],174224855976120415367044883140136616274027,138,1149944⟩),(unpack 91 0x47c0fc98922c0bf03f18f458e401feb143040e0820162445247bdb16102da2c216946040544840954d00a248a0a8b4a3040bf0a448405f00bf8a0830302005f851321017c017f34106032201bf5b013fb16201f964c608247bcb16000ba082a0918f8d1017c13121040e04202002f813321040722100191000fc08a0804810816d161071a0c200a0420153202804fec50418182080b904000f9202f87fa2c40be022420a2282a09450805450002a68000a042282243618f51ef027e3003df605f81f8c7a28418f902fac6fe2844a81fe8c18127aae304022009c400120400210050209001fdc5840a7a080880271000481007f800fd141080e08202cc5040958c0806e6017f5a928a0847d22a2c205f941fe8a0813e0be1160518fb02fc8a08bfae405f450423f2a11613083c10413e31e0be047e30018f08f81f8f7a6282ab05f88a108f9205f22840bf147a100be0f40017c1e4238172002fca1141017c112101fd861e13e31f1601205f3d042813ef41005c4209fb007ef60b1ef05fc0fd3160)⟩
private def x88 : Box := ⟨(64,⟨[71,3967,18541,131071,143743,783421,1048447,1048573],[],21778125935438084206004239025075727782227,135,1048574⟩),(unpack 74 0x248fc2bee07e67f1a3023e09f17b1d80bf03f18f7c19407fcbe0801720004dc420c3984042012040501ff2f6205fb037b0004e2204fd817a0d80fe47bc31ef6103f9167b1494b3d88097d100af22000fde40000fe24002bc8402c501407919425ec405f96af6002fcb2c580a12f4102fc16280504c500524f41b053d04a12f42015e442401fc50001710005890801810027ec01fbd812017c3fdf040be03d0001710850f41011c440a97a02c2a628002fc07e79100bf01fdbd84017c13ef42041c42a18f48fc0000fde412047c07efa0017e03f3c86408f80fdf0001f023e09f1458863c05f80fee28418f24f05f80fee3422822460b245804803f8a00003f890827c51141901f8228250945054128c080880400032205b017e450447d2017d1411ef11f918f017d1c0017e03fb4506408f80fd180)⟩
private def x89 : Box := ⟨(65,⟨[71,3967,18541,131071,143743,524287,783421,1048447],[],10889073352368434867303797127848874700913,134,1048448⟩),(unpack 78 0x2ca7cdbc37fa13eb18300fca8ef82beef4118f047c93c27c5ec402fc07e7911617e3de07e31ef810a93d0c2fd615ec2143d000a13ef412401fbd000a7908007ef2100fd23c86414f419503d04207208a0fa05582fc63cf4117f240bf6f4108f9497a0817e15e8209f02f87a0807e0f20017e03f3c85560bf18f3d044817ede8211f292f4115f24f11f1ef54be80a3be0ff30c7c50831e11f24f09f1458802fc07e891063d20be3deb8a112558afc50c17c488a10288908808200148908808200b1427e28491445004803f8a08041040420293201bf1463d21ff16107f8901fc50802080010210083080840064403beb2863e628217f496b141047ca919f8a080bf0b14101fe0be94504027c58a028c7ac17e3de8a08efad205f18f8a085fe4a5c5046fc23ea31e4c5841fe05f49142027eca45054168c080a890a40a9a0013f62a28321418f8b000bf01f912152c2fc63c8a08bf8905fb450423e2a514102fc2a282017c224204f8544847bc09f18f287fc680abc7bd45fcc3c3fcd180)⟩
private def x90 : Box := ⟨(68,⟨[71,3967,12241,18541,131071,143743,262111],[],81130151912671147842487746060427,107,262112⟩),(unpack 77 0x27c3fe31e37e2f4302f80fc87c67ec57e5fc403fcc07e8a280fc027c4f4390c780fecf430a09f77b100af2100e41101c40020241fea7a102f83cbd04524f22015e82d0cfb8dd4218271001f825e8202bc86416f61281e42282280283c8418f504fdbe80a90f4205f04bd0405790a80f200a09fb7a0a415ec201b984042020001fcbc88b00fe5ec21409f7a02921e8223ea48fa0003f1e432b00fcf4000f804f891422c03f9450a4b0b12216a04fc5844803f8a00bfc87bec58d0487bec03f21f8f0000fc890cd863c03f458049e07f981f96fc702c07e37fb2d60037fb21feb143037fb21feb182902beeaf61b013e27a1000fcf222403fb7b085027de812b007efa0003f1e432b00fcf4024f057dd427d1a15813e24508900fc8910c7893e403fb8d094013f1410007f12105114101516101049601fa300003f2243231eb00fd160b2af01f8dfecbe00abcdbc37fb21feb180)⟩
private def x91 : Box := ⟨(70,⟨[71,1123,3967,8191,18541,97927],[],1208943372288749864905399,81,97928⟩),(unpack 97 0x633e76220e29691032b508611845218f573501525b501c611c4520c7ab9e80b69063de80a392f41b5352f601ff0cf8e8dc8401f521f0cf857c7161b0dfb427cb14248af9c0fc8a149457c93dcfa0143fc618f8a0804f851410c7957827c7bc51c0950af9cf400ff0ff88df9b50807ed0ff96b18303f358c38aa0829ac80054420ab2002b48c08c2201310402730000fda816a49a420a6a02c835045164202a21285900713206415a420569080c201ef0607e7b20495e48003f3c880fd21a83628d419506912543504548f6105b97c02541e8007e1ef027edec0a3de0c3fdf0259207ef609050ff7a028027de8201610815a80b063c5b440a6d2100b1040ad8002b4840ad212456c048b2bc8eca9d1bf7c1025f1ff33b04040001fbd02d463c93d040a7a02cd83d04595b5042a5a82506900f7d831e27d0cac2bc840579100710007108007ef40901f9d680a1fe1ff0df9bd8463c07e19f0ff97a12cd09f57a149476a08c7c94ed8024e07e7a0aca33d074605c827086e2155a47a05c80fdad4050ff8ed40)⟩
private def x92 : Box := ⟨(70,⟨[71,1123,8191,12241,18541,126943],[],4835784776423697650496193,83,126944⟩),(unpack 74 0x176b10c87c33e31e6b7b183fc7bcd47b2027c0ff613e3de21f0455c8f220c7827d6cf61059b7b0824f911ef7d185acbe00165ac25009f79000f7ac8c7c6840171082f80f4011f2547a082fca33e3d0405fb49e8212a7b0240fc63ec7a08a90afbd082fc28fc001fea3d84147908a18f0f7bd84256f610534840a7a0013e31e23d8401fdc9e82a03fe4f610bf2ca7d0017c07e1fe1ff1ef318f6a1007c0fc3fc33e631ed41504fb56f421df509f2afd5be0641d5e84511f0cf42b02fc7bc4f62480be31f6f6208737202415e80902facf21240bf67a08a49e82053d0454863de8405d7b00f782ebf0c04208388004408610020e20483684042143d0005f863c5ec2017c9790a863c17eb7c01447c33d0560bf05e82482f87908905f18fb7a0855cbd0412af4107f92a7a0813e29e4031ea09f2af19fb7c0487fc431eda0)⟩
private def x93 : Box := ⟨(67,⟨[127,12241,20731,126943,131071,143743,262111],[],5192318401962078019468803437195861,113,262112⟩),(unpack 57 0x7e24f2300fc27ec77cf8105f2e45fcf6105f00bf3d04057b000fc57c7bd27c0c851122029e800be017e31e8a1012b142518f091ef8b09615ec22831f6f8200dd0200b88402c4800630808404001624201628617f02c5002071005fc059a005a562c520b58a080b7162015e464857a002184058958b0093c0f7dcc60c02c48808710018f16b340015e44021051e402c2c500017108058905828c7cc504a031f3181015e4408388002c50093c07e2be3de5ff28d080ff18f2a2c2a245fd7142009f02fbd04007e7a0880e200bf0a23e3de8a080c782fda28400a04016958a08c7d893d2a6df1c0)⟩
private def x94 : Box := ⟨(70,⟨[127,1123,3967,8191,20731,97927],[],2417900520024973452871433,82,97928⟩),(unpack 85 0x26b10c19d8861fe052f42098390428d2106310828d21051e80246d0287f8262c2a09f045081369042051e422ac7a10b91f0225479084a91601723d841479084a914000fe47bc5fcf3cd7e3806dea31e13f649e3befe030262100fe43581427c0f41901f83d04a0790a80f210a0bf3c842417cf211ef093e417c5fdf40a16d6007a772104f810ff3d0809f00fcf41901f877a0ca81e4217ea0c788f9e8205f2c2fcf41054bd8a40afc001080af22092bd8002c501427c57c07fa2c3649e07e2be04fa302907f807e8b0c807e1e2852a044842fd40c788fa28205f1617e8a0815316210102129231e7b0008402c48c0b58b10147161d0cf80c1841fe038a0807e0f2152c27c7c0810e2002873611bf10f8066c215f01e68201f827c4485404f971e1010016b141007bd666c40060400240fe64002d6680502fe38a085f818f11f0c5840be585f91410482fbd880a7b0a80f209053d86540f2051bf057d6f6015f046fcde0)⟩
private def x95 : Box := ⟨(69,⟨[73,1123,3967,8191,24481,36067,131071],[],79228357530323419485688188047,97,131072⟩),(unpack 48 0x13e00fc7910c786fc3fc51ff8a101fe3de31e2af58c18b2714fc58c50790c8a76b05831ea6c0941ac20200a08fbc84a0d6001df524fb8b18017d31410133880002fc48c04d84003171000905f9a0002fdac0123deb7142017f0f7ac51008710829a40026100047d5ec0005f4a6860508fc5801462ff181101c41600be7d002cabd6302016246013880057a0002cd0077ec57c27c97e1ff8d0847d427c7bc31ef82017c4bd0802fda5fc2a03d82c05f25f4160bf01f9ac2902f8d419286b0284f8b1bf7a0807e0f215857c27c7908efac57c27c49ef60)⟩
private def x96 : Box := ⟨(64,⟨[1123,24481,74167,126943,131071,524221,524287,1163263],[],2787594089126553656679671922921124532065841,142,1163264⟩),(unpack 60 0x5857e4a8a082fc85a2862922bf7160144a243631e00fe47fe2c602102863e668400b341010a808b001f808a0808401408640a8c00a0f163011012b1200059902807162010008401408001c20400c0840064809b058a08c79642282b144504b2831f1e01569448463c027ed628652c460c0a4504018c8840954d824148a0940f79338102c0bf34002912200b1200149a0145914390062c028b46064058a09404d84041609d8a0a415e242482bcd0120a8a1120b18190114208c20820212210059901408908a909a059436282b1ef51b1c0)⟩
private def x97 : Box := ⟨(67,⟨[71,1123,24481,74167,126943,131071,262111],[],162260090002128899609717892850621,108,262112⟩),(unpack 56 0x15e4402bc8403f0448821f92ae2c2b127858a20c781278f781fc5892063ec0fe280b01ef18f09f9a00a1ef057e30761203f8b2140f41010140f41011c4090a45080166820b226412558fc1009c409050c7cd864ab0c7a3820522400901fc5100272100c7adbf8003deb71e0009c8200604205b98b002407f1610149a0a8089001203f9b00ab1ec049e50f782bf1c258901fc510914f420a4bd84040144c60404048a7a085b2630201204059203f8b0891437f361901628402a2405124684057b0162407f3600c7aac7c00a1ef057e2c22ac7a0007d41fe13140)⟩
private def x98 : Box := ⟨(69,⟨[71,1123,8191,24481,74167,126943],[],38686262849233382666895331,86,126944⟩),(unpack 59 0x16b18857c1adec409f057a1007e0f2300fed22fef42901fead4104f863cad630a348018c4305348428d2101000984212a7a01823085228f2030e621144b48814d2014b97a0141a42b524f200ff2457d5a81201f8c7ade8024a79085f8a0afbd040be013ef41000fde8202bc853601fb58450d4250350006308084041207e0790813ea1e8455a4f21b2457d4f414943fc63cfe11431e13e7e0980e60480fc3c8003e1fe0c63da8203f12d2201f896a080af42061388801f8afc927be01407900e9c67108a0f4329697900419c42053d04b29314024f92857edfc0a09f16f60)⟩
private def x99 : Box := ⟨(62,⟨[71,127,24481,131071,143743,149503,524221,1048573,16248703],[],1427247719457012778651890177483923880243754849,151,16248704⟩),(unpack 89 0x2af36f09b59b12542c87e6c802c27e70e01624007e022400147be68a016e68205b34d0b4e0c60c200a04207e18f5a5f0120b18b094089084f9431eb7c000589000518f9a1058714101001c67c3241015140005baa102c93f4e6c201204005b4ea8200926101081f827c1180b00ffac704a06f8000b12300b142010002cd000420200059a000903f9a18067d31c1010802cc800481fcd840147bea82a02668202000903fab005031f1a001207f34100903fab00501ff1830007f144009c4000604000604000322000e610108080004fc604001fc504000fe6c02be5908c1040812004702004102004102004091000418804402001000840402428afce8802c58404c68404202001613f36205063e3000240fe68201207f540016e2824d8af4100dd04022005c40006040021003020)⟩
private def x100 : Box := ⟨(63,⟨[71,127,24481,126943,131071,143743,149503,524221,1048573],[],11150373494489472369604324406713677339648769,144,1048574⟩),(unpack 68 0x9f24f1efb03f9b280f3ca31f3654e987943df1c1067c5a740814f204d816688147bc63d31410952284053d0408710031e3bea97d080af200a2624404641041071009fcb36468059031f73410b23e80507a0247fc7bd23ca30f2afae2055e924f18f54d0416a4d0424a8a1010e201252240187ed8abc3df3a20b21341027c5228004966880df8b28c000282004fe1ef59270007e1bf248c005b5655421a2e42042548a00db30f093c7beb402893dc63e62c0b07fe4b14129a9b8a105a9e42254d4105350408c210509f6b0049e1ef7598b08058918495e800238800fc48f400093d6e6842a4e4d0802c4882c58a0807e0f2003f15f2d2fa002d9a68200922204a9340005041501121002fc0fe2c0582c50003e018fb03f8b0c815e4031e007f7314000b120)⟩
private def x101 : Box := ⟨(68,⟨[71,73,127,8191,24481,126943,131071,143743],[],81130883997851271127830144700033,107,143744⟩),(unpack 89 0xaf8700fe2860ff15f0cf6200fc27c63ecf61003fb97a0807fcabd0417c2e5e82a03d84044020010007e0f2200fc27c3d047bc01f8c787fa280a04f87f9278dfa3000ff1bf0c31f18100fc3fc4c50803f0ff0f7a62c23de00fc63ed334300f9415f0ff2af24f4d9000fc7bc63ed38204aa24160958a0dc82927c604a1fe25ec401cc2a03c840420220420522c002bd8403a00007f73140007f84f8f7a7040052415b0190fce040c7d813f1a10007f1410b901fa74004aa682a059cd0807382081207f14101207f340003b261002f241501160004f8f78c7a682003fb94d8805450027c0a8a080fc25e8201e4321631efe1281e8200a04202cc500a244d0960a18f9a10a099a104082058f79426740285ccd08020432584682c0959a0a40b734114114100820a4591a05828f78c7cd0461f6147bc63e74000fc3fc3de99b0804f859a0c803f1ef18f5cd04172a9a101ef2e566c2063c954d84127d966382031eab8c0063c4a87be6825851ef18f9a08830911028b9c0804ce04016642005aa0144863e34122be43e007f180)⟩
private def x102 : Box := ⟨(70,⟨[71,1123,3967,8191,24481,74167],[],1208955237570475166331139,81,74168⟩),(unpack 54 0x603f19f6b1007c97c11ff6b98457c9fc6de643eefa104f815f17a1027c6fc55e2be2f8124f03fc3de13eb163013e18f03f21f8b180af21005c43618f00fe5e825487b0a80f2328977f0140f21144a340102080a07fa48b102f849140003f1e4002a2420bf2168a02809f5bd055625e8217e296f62004fabd000be013ef6018f24f04f87bc0fd1812d8945042fc508a10a2512118f009fb03f8a1a415162b2823052a04504a02682020482e38228b98c059411614811611411410102400fde809003f4506ca08a08c7d94230005f904504009f03f8a08007e8c0c808b0187827c6fc55e2be318100fc57c49e1ff31a1900fc3fc31ef60)⟩
private def x103 : Box := ⟨(71,⟨[71,73,127,1123,3967,8191,24481],[],151121442252158982661507,78,24482⟩),(unpack 87 0xd01fae5ec81b8c4518f1bf0ff11b03722be55e01fbe052a1fe36f18f7e0017c0fc04f9a8403fc07e7a1a41fe01fbd84504f90fbbe800ff09f35e80b15f09f067de8290ff007ef61007e1bd84382e41902bd05641ac1200fcd41950af8d41d10cf99842b0af84f8f7b50490ff1ef03f6d0801fcb5040ad219056d00109f3504580fcf425857e4af22031388004711048c7abe8c062e21025624003630815ac0603908a07908a251604818f11f7e00581fcbd0c156f62501e4250228001b984057a0015a8002bd04c0720a40fa003fe457908311c400c630811842a027c7a000fc7157cabd88b7c3127a957c60803ed0473080ce4107ae740810e21003f1121009f5b4584054486431e16e2c043e194abdec2d04c6103fc36a0809f1b0200fc690801f8f41018b88070c3e562c24fe73e333f28ffc605a3fe119f39840ff0c57de8200fc3c8801f813ef21004f80fe284009fb03f8e08027d5141001fca2812007e4486d463c262423bf6a31e26300a027c57c1ff140)⟩
private def x104 : Box := ⟨(71,⟨[71,73,127,1123,3967,12241,16381],[],151118390037786354457657,78,16382⟩),(unpack 86 0x6007ef472c57c2d42093c27cada22ca6a1052c80915a8210a21007f2b41010282d00284f8f43003f1e860461000af2004abd0424af41051e820210903f6b04d8a6b0000fcf410f7d863c0fcfc006fd637d20c3c63d59bc93e5f800a69004eabd0543df64bd044a9a42256db40e04f95a4249ee04f95f0230f781f8f8101128b96a029726b0031e95bd180fe05f0a348850d20b48c7a87bdec02cb2f62242bc807bc31e52e2862d9878dbe62c20b27a08165e8092d87bde8092d88a069696c081fb896a08762bd8817c07918b15e8290a7a08a2de8204bd8405790890b1401572d6102b50142fc63ec3d00130e41013610c8b56a001f895bc8640fc5863e2c003f00f83a3204284f9a4402620892b60400fe5a4320ad41b506a0a41ac228690850f400509f3d04007e7a080af210c0b9001ef21f59bd040fc06f21903f087c31ef160)⟩
private def x105 : Box := ⟨(71,⟨[127,1123,3967,8191,12241,20731],[],302240651358927568868639,79,20732⟩),(unpack 71 0x1cc07e6b180fc310cfb10897c176b9883fc87cabc31e67d1007c0fc3fc57c33d85413e1fe114211f01f84f84509447c7bc13e31e458805f5c8bfa3020be031e17e8b08058b029691df18f8a105f8508fa286050c7c5840f7953142031e162841413221164c680040254450814790028890024f1ef2a66c00b05f45041258a0ca8dbc18f1ef8b0017c02fd1410017d1411010212a431e7b009b517f450443e592af11f46041bf142fd161007e1141141e800bf01f84485448bfae28417e1447c8a109507be3020a4c48c18f29316207be401fc5840a989003df2007f3610153320052628216166c205132002933400b05f2282122c5065561ef127c6009fd5722fe4702403f0ff11412813e2283200fec8a094b917f46042d417f1405031eb7a084f857c5bd8407e12f21901f8af8b8b0682e620a87f835043fd457c36003125f0cfb98457c171e82a1fe07a087fa8af90f86fcfc0)⟩
private def x106 : Box := ⟨(72,⟨[71,73,127,1123,3967,8191,12241],[],75563807630761737950227,77,12242⟩),(unpack 77 0x1257f637e524f7b2837c620cfb11017e09f05c97dae427067c46e2303f83fc3fe237e6f42507f93f8ff86fce38401f8dfe83fe628605f02bee09f58a1285fc1fe67a08c7823e13e27b080bf03f1e43218f08f81f9f400ef87f980fd1410c7847c27c48b0805f81f9121518f582fc8a08bfad205f450423f25114102fd422820ff02fa48a0813f652282a0947040440200104807e2bee7a00c7807e43e33e1ff31425837fa13eb1429282beef4118f501fe6f615809f17b0800fcf2192c03f7c01215f703f450431e507f9a2c23deb013e31611201fdc485569114111f24a450417e508a080be49141029121b1418f98a0800bf8c10005f89000840017e6417201f8dfebd0013e19f0af8bd047bcd7c27c9fc7fc57c5ec122be67e57e49e24fef160512f877a084f83fe37e77a080fc0de43203f0ff8df9e28033e176b105457c3b50427c2be4be76a080fc1b486407e2be4be43eef4001f807c33fa09fb6b10e03f96a10703f96b08195ec3a027209c0dc82a0ff15f0f800e03f97b01ae07f2d411ae07f2f60)⟩
private def x107 : Box := ⟨(73,⟨[71,73,127,1123,6121,7933],[],9224814529693580143,64,7934⟩),(unpack 90 0x63c2db50dc255e8a709f51a8421f09f51b040ff485a81615f485e816303f0f61284bd08507a0ac81e822827c79080beb888057b1004e2000502004310240af414857c57e0017c07e30545089fcffc46fc63c09f8c106fda1ff27a102be37ee13eaf82007e13e3d100579085f815ec1202c4842fd408a0817c08a0000fcf22000fdf00a013e7d0000fcf21950b7a085f815e8405f03d000be07a0980e405027c3fc450ca04f87f9162b0c7807e13e8b125600fe2872001fc6001409f8b025600fe3809003f4504014082431e01f87fa3c25009f45854013e8d01409f0ff2283231e49e01f87f8f7c604b6027c63e2832282bf71610bf01628405f0228005f022836284502d409f15f0f7c58015f21f0ff93d840ff04fa9e4360af90f84faa3001bf687fc893e2820af93f87fc87be30207f827d431f141903fc87c0fc7bc31f3812813e2be5cd8463c00fc3fd33615804f966824803f26429285cd042fca04d040bf20b9a0022bf63d04687fc9e82a0df8afd9f0030a7a087fc75cc41067f5cd882a0df8afdb60004fada84007eb42125c007331043fc04fab486c57c6fc09f57c0003f4b5040c781fa5ec001f)⟩
private def x108 : Box := ⟨(75,⟨[71,73,127,1123,3061,3967],[],2306871159164180737,62,3968⟩),(unpack 58 0x55e33f48f7b60814d2402f816de8619f2af50ff0c7be84318f01fb5880d9a840f27a100fc1fe2497df02053c85413e08a0803f089080ff01f8e2c2013e0c504c04810ad804fbd0057c3cb5041fe25b0209f0ad21504f83d0401f87a08099c4201e4006c7a08af8791bf7a0827c29e4409f15f143fde82a09f15f01ff161009f00fe284013e1fe03f8b0a80ff09f22820be1362bf160b0c7827c6fc07f180907f8df8a2bf14000f9637e957a1050ff3580287f9a8005690cac6fcad41143fc31ed6101521001fad84062081f84f8350463c07f637f27a0007f81fb582c28c7b5001463da82a3de2df48c7be843ff215f2bd8400fd2f43007e350016af8215f02bf9b8d004f82dec04fe0af80fd31a0)⟩
private def x109 : Box := ⟨(78,⟨[71,73,127,281,383,991],[],18042503635797241,55,992⟩),(unpack 63 0x10e61101fca59a8252c97db426147fdac40bad2337f05d7b19c0cf9b90830c79ac01b4c6104e620815927bd82c97c04f8f7bd180be31358861894461a964604a21505b002290409442a0b60704621051a40304c215486d001f9ccb8150c6a105f8c7846b1017ed26b0017d23501463c3358404c2205350140d6096d89a8008ec41067dc3720a90f867c77d00afcc4d7301cc1ef6b0823b104096f4001fa467c03f6b002fc8cf831ed8115cb6125f39950204a4101310002be6f62018820ea61035108df8c7b92d600188001620d81b58406c420290017c170161467da8001f)⟩
private def x110 : Box := ⟨(79,⟨[31,71,73,127,281,383],[],564397187396281,50,384⟩),(unpack 61 0x107fc6c6201f819f0b1040f785ac2063cabc0fdac401f72493c0fdac4329682a12d222c86a0a87fe46fcf3db427027c7bdb04180fc63db040362104f815e82047eb68c08389c86017c93d6f80002fb50404710011f03f1fc007e12d61101c4004b7b081f8b4bc8807e1fe25ec5201f845002fc07e0f22905f2c2bef4111f52431ef610ff05f1231ef8104f85b7b0d84abd06e429e82950d4101100584000b8800be24f410bf053c8457c2fec51ef7d00f781f8af9698c081fe4962c3609f148a0a407eb22c0007e6a0800fedec16a31e4ff26d048963de7a1144b4892a1a82a91ff1bf3504a07f9ac40362101fc8f78e7b001fcd86d00e09f368400fcd41001f9ec1631ea5be96b02449fd631efa0)⟩
private def x111 : Box := ⟨(80,⟨[31,71,73,127,281],[1],4420865697621,43,282⟩),(unpack 63 0x39b4548c64be19f7524817c29644007eb205037e13ed410ff803f6a0827f1bf56c081f80ff5a08af804fb586457c01fb5056457c5bd066c07e1e825915fb1ec223e2c8f600c67c548c013eb400559102ad0414d2202be3ff2d62055a08af82b6800d442036200cd5204818f56c0687bd3bd0be5bc270ad410cb57a100af22015e8201fe3c8922db404fe31e03fd316005f6897b00248afbd840e990012b6105590c82b580319f15308833fa6c6208e6c411496a0144b480c119f76308c1763000fc0b2005f2cb4109f05f063d700063c56c03454806233ed52080fc1a4001f285902403f5a00c4ea41d19f125f35200cf88dd482020)⟩
private abbrev G (x : Box) (rs : List Box) := checkWith OMA.ResidualRows.choices true (rs.map Prod.fst) x.1.1 x.1.2 x.2=true
private def ticket (x : Box) (rs : List (Ticket true)) (h : G x (rs.map Subtype.val)) : Ticket true := give x rs (useExact OMA.ResidualRows.choices_eq_reference h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a0 : G x0 [] := by decide +kernel
private def c0 := ticket x0 [] a0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a1 : G x1 [x0] := by decide +kernel
private def c1 := ticket x1 [c0] a1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a2 : G x2 [] := by decide +kernel
private def c2 := ticket x2 [] a2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a3 : G x3 [] := by decide +kernel
private def c3 := ticket x3 [] a3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a4 : G x4 [] := by decide +kernel
private def c4 := ticket x4 [] a4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a5 : G x5 [] := by decide +kernel
private def c5 := ticket x5 [] a5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a6 : G x6 [x5] := by decide +kernel
private def c6 := ticket x6 [c5] a6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a7 : G x7 [] := by decide +kernel
private def c7 := ticket x7 [] a7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a8 : G x8 [x4,x3] := by decide +kernel
private def c8 := ticket x8 [c4,c3] a8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a9 : G x9 [] := by decide +kernel
private def c9 := ticket x9 [] a9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a10 : G x10 [] := by decide +kernel
private def c10 := ticket x10 [] a10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a11 : G x11 [] := by decide +kernel
private def c11 := ticket x11 [] a11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a12 : G x12 [x10,x11] := by decide +kernel
private def c12 := ticket x12 [c10,c11] a12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a13 : G x13 [] := by decide +kernel
private def c13 := ticket x13 [] a13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a14 : G x14 [x13] := by decide +kernel
private def c14 := ticket x14 [c13] a14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a15 : G x15 [x14] := by decide +kernel
private def c15 := ticket x15 [c14] a15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a16 : G x16 [x9,x7,x6,x8] := by decide +kernel
private def c16 := ticket x16 [c9,c7,c6,c8] a16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a17 : G x17 [x12] := by decide +kernel
private def c17 := ticket x17 [c12] a17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a18 : G x18 [] := by decide +kernel
private def c18 := ticket x18 [] a18
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a19 : G x19 [x2,x1] := by decide +kernel
private def c19 := ticket x19 [c2,c1] a19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a20 : G x20 [] := by decide +kernel
private def c20 := ticket x20 [] a20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a21 : G x21 [] := by decide +kernel
private def c21 := ticket x21 [] a21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a22 : G x22 [x21] := by decide +kernel
private def c22 := ticket x22 [c21] a22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a23 : G x23 [x18,x15,x17,x16,x20,x19] := by decide +kernel
private def c23 := ticket x23 [c18,c15,c17,c16,c20,c19] a23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a24 : G x24 [] := by decide +kernel
private def c24 := ticket x24 [] a24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a25 : G x25 [x24] := by decide +kernel
private def c25 := ticket x25 [c24] a25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a26 : G x26 [x25] := by decide +kernel
private def c26 := ticket x26 [c25] a26
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a27 : G x27 [x22,x23] := by decide +kernel
private def c27 := ticket x27 [c22,c23] a27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a28 : G x28 [x26] := by decide +kernel
private def c28 := ticket x28 [c26] a28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a29 : G x29 [] := by decide +kernel
private def c29 := ticket x29 [] a29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a30 : G x30 [] := by decide +kernel
private def c30 := ticket x30 [] a30
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a31 : G x31 [x28,x27,x29] := by decide +kernel
private def c31 := ticket x31 [c28,c27,c29] a31
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a32 : G x32 [] := by decide +kernel
private def c32 := ticket x32 [] a32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a33 : G x33 [] := by decide +kernel
private def c33 := ticket x33 [] a33
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a34 : G x34 [] := by decide +kernel
private def c34 := ticket x34 [] a34
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a35 : G x35 [] := by decide +kernel
private def c35 := ticket x35 [] a35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a36 : G x36 [x34,x33] := by decide +kernel
private def c36 := ticket x36 [c34,c33] a36
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a37 : G x37 [x35] := by decide +kernel
private def c37 := ticket x37 [c35] a37
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a38 : G x38 [] := by decide +kernel
private def c38 := ticket x38 [] a38
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a39 : G x39 [x32] := by decide +kernel
private def c39 := ticket x39 [c32] a39
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a40 : G x40 [] := by decide +kernel
private def c40 := ticket x40 [] a40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a41 : G x41 [x40] := by decide +kernel
private def c41 := ticket x41 [c40] a41
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a42 : G x42 [] := by decide +kernel
private def c42 := ticket x42 [] a42
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a43 : G x43 [x41] := by decide +kernel
private def c43 := ticket x43 [c41] a43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a44 : G x44 [] := by decide +kernel
private def c44 := ticket x44 [] a44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a45 : G x45 [] := by decide +kernel
private def c45 := ticket x45 [] a45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a46 : G x46 [x44,x42,x43] := by decide +kernel
private def c46 := ticket x46 [c44,c42,c43] a46
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a47 : G x47 [x45] := by decide +kernel
private def c47 := ticket x47 [c45] a47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a48 : G x48 [] := by decide +kernel
private def c48 := ticket x48 [] a48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a49 : G x49 [] := by decide +kernel
private def c49 := ticket x49 [] a49
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a50 : G x50 [] := by decide +kernel
private def c50 := ticket x50 [] a50
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a51 : G x51 [x50,x48,x49] := by decide +kernel
private def c51 := ticket x51 [c50,c48,c49] a51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a52 : G x52 [] := by decide +kernel
private def c52 := ticket x52 [] a52
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a53 : G x53 [x52] := by decide +kernel
private def c53 := ticket x53 [c52] a53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a54 : G x54 [] := by decide +kernel
private def c54 := ticket x54 [] a54
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a55 : G x55 [] := by decide +kernel
private def c55 := ticket x55 [] a55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a56 : G x56 [x54] := by decide +kernel
private def c56 := ticket x56 [c54] a56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a57 : G x57 [] := by decide +kernel
private def c57 := ticket x57 [] a57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a58 : G x58 [x57] := by decide +kernel
private def c58 := ticket x58 [c57] a58
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a59 : G x59 [x58] := by decide +kernel
private def c59 := ticket x59 [c58] a59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a60 : G x60 [] := by decide +kernel
private def c60 := ticket x60 [] a60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a61 : G x61 [x59,x60] := by decide +kernel
private def c61 := ticket x61 [c59,c60] a61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a62 : G x62 [] := by decide +kernel
private def c62 := ticket x62 [] a62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a63 : G x63 [] := by decide +kernel
private def c63 := ticket x63 [] a63
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a64 : G x64 [] := by decide +kernel
private def c64 := ticket x64 [] a64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a65 : G x65 [x63,x62,x61] := by decide +kernel
private def c65 := ticket x65 [c63,c62,c61] a65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a66 : G x66 [x64] := by decide +kernel
private def c66 := ticket x66 [c64] a66
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a67 : G x67 [] := by decide +kernel
private def c67 := ticket x67 [] a67
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a68 : G x68 [] := by decide +kernel
private def c68 := ticket x68 [] a68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a69 : G x69 [] := by decide +kernel
private def c69 := ticket x69 [] a69
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a70 : G x70 [] := by decide +kernel
private def c70 := ticket x70 [] a70
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a71 : G x71 [x70] := by decide +kernel
private def c71 := ticket x71 [c70] a71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a72 : G x72 [] := by decide +kernel
private def c72 := ticket x72 [] a72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a73 : G x73 [x71] := by decide +kernel
private def c73 := ticket x73 [c71] a73
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a74 : G x74 [] := by decide +kernel
private def c74 := ticket x74 [] a74
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a75 : G x75 [x74] := by decide +kernel
private def c75 := ticket x75 [c74] a75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a76 : G x76 [x72,x73] := by decide +kernel
private def c76 := ticket x76 [c72,c73] a76
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a77 : G x77 [] := by decide +kernel
private def c77 := ticket x77 [] a77
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a78 : G x78 [] := by decide +kernel
private def c78 := ticket x78 [] a78
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a79 : G x79 [] := by decide +kernel
private def c79 := ticket x79 [] a79
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a80 : G x80 [] := by decide +kernel
private def c80 := ticket x80 [] a80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a81 : G x81 [] := by decide +kernel
private def c81 := ticket x81 [] a81
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a82 : G x82 [] := by decide +kernel
private def c82 := ticket x82 [] a82
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a83 : G x83 [x82] := by decide +kernel
private def c83 := ticket x83 [c82] a83
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a84 : G x84 [] := by decide +kernel
private def c84 := ticket x84 [] a84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a85 : G x85 [x81,x79,x78,x80] := by decide +kernel
private def c85 := ticket x85 [c81,c79,c78,c80] a85
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a86 : G x86 [] := by decide +kernel
private def c86 := ticket x86 [] a86
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a87 : G x87 [x86] := by decide +kernel
private def c87 := ticket x87 [c86] a87
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a88 : G x88 [x87] := by decide +kernel
private def c88 := ticket x88 [c87] a88
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a89 : G x89 [x88] := by decide +kernel
private def c89 := ticket x89 [c88] a89
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a90 : G x90 [x84,x83,x85] := by decide +kernel
private def c90 := ticket x90 [c84,c83,c85] a90
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a91 : G x91 [x67] := by decide +kernel
private def c91 := ticket x91 [c67] a91
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a92 : G x92 [x77,x75,x76,x69,x68] := by decide +kernel
private def c92 := ticket x92 [c77,c75,c76,c69,c68] a92
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a93 : G x93 [] := by decide +kernel
private def c93 := ticket x93 [] a93
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a94 : G x94 [] := by decide +kernel
private def c94 := ticket x94 [] a94
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a95 : G x95 [] := by decide +kernel
private def c95 := ticket x95 [] a95
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a96 : G x96 [] := by decide +kernel
private def c96 := ticket x96 [] a96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a97 : G x97 [x96] := by decide +kernel
private def c97 := ticket x97 [c96] a97
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a98 : G x98 [x97] := by decide +kernel
private def c98 := ticket x98 [c97] a98
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a99 : G x99 [] := by decide +kernel
private def c99 := ticket x99 [] a99
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a100 : G x100 [x99] := by decide +kernel
private def c100 := ticket x100 [c99] a100
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a101 : G x101 [x100] := by decide +kernel
private def c101 := ticket x101 [c100] a101
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a102 : G x102 [x98] := by decide +kernel
private def c102 := ticket x102 [c98] a102
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a103 : G x103 [x101,x102,x95] := by decide +kernel
private def c103 := ticket x103 [c101,c102,c95] a103
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a104 : G x104 [x66,x65,x55,x56] := by decide +kernel
private def c104 := ticket x104 [c66,c65,c55,c56] a104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a105 : G x105 [x93,x94] := by decide +kernel
private def c105 := ticket x105 [c93,c94] a105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a106 : G x106 [x103,x105,x89,x90,x92,x91,x104] := by decide +kernel
private def c106 := ticket x106 [c103,c105,c89,c90,c92,c91,c104] a106
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a107 : G x107 [x51,x47,x46] := by decide +kernel
private def c107 := ticket x107 [c51,c47,c46] a107
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a108 : G x108 [x106,x53,x107] := by decide +kernel
private def c108 := ticket x108 [c106,c53,c107] a108
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a109 : G x109 [x38,x37,x36,x39] := by decide +kernel
private def c109 := ticket x109 [c38,c37,c36,c39] a109
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a110 : G x110 [x108,x109] := by decide +kernel
private def c110 := ticket x110 [c108,c109] a110
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a111 : G x111 [x110,x31,x30] := by decide +kernel
private def c111 := ticket x111 [c110,c31,c30] a111
theorem certified : Closed true x111.1 := c111.property
end OMA.ElevenResidual281


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1.H3 := by
  refine ⟨0,?_⟩
  intro p S
  dsimp only
  intro pp large _ pr bal blocked total _ hm least
  exfalso
  apply OMA.ElevenResidual127.close_at_minimum (fuel:=80) (m:=281) ?_ pp large pr bal
    (fun r hr => (blocked r hr).2.2) total hm least (by decide +kernel) (by decide)
  exact OMA.ElevenResidual281.certified
