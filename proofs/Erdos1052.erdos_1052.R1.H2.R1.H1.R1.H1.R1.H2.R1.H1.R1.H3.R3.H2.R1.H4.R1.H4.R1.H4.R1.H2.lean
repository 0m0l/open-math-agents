import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1

/-!
For the 71, 73 and 127 residual equation, suppose 191 is the least ordinary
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

namespace OMA.ElevenResidual191
open ElevenCensusReplay ElevenGuidedFullChunks
private def x0 : Box := ⟨(75,⟨[47,73,127,191,1531,8191,8803,131071],[],309485538952444246081419287,89,131072⟩),(unpack 86 0x2be08f92790bc0fe30a059b8a1127943bf1ef98b002f813121009c860210288411442017c6a00098c202a2105591008002f8d201036201b781f861e55f2f81009c425916f420582fbe8802c22010a82d00037a0014f223056b000bb1409146a0941a8218ec4001f9691e61f318454849f6fc0027c56d0063c18782f85fc60c0bfe54abe2c76017c7fdac250b211435007bc39f11f17f5bf58b26819f1398820cf9b60c6013902c189ec0013904007e1fef80310390d221b003df22d3681221ac2506908a1a82286a000f7e9e840b14514032f800100c78753d000a7a08063d5e8002103f0350002fd6805067cd41011f5a082ac840ad405843e17eafa0005f88fac50c67c03fd5f00005f1ef7b080d880056a001fe23f18f57d0808fab68090f7d82fbf00b282fd16105f04a24448a7b08f79455f247ef60705f905fdb8003f00bf7a18a3b501449a42512d6001082f82d8013e05f0f40)⟩
private def x1 : Box := ⟨(75,⟨[47,73,127,191,1531,8803,262111],[],75558281106190574544137,77,262112⟩),(unpack 68 0xb255e86e0bfa84fb51020bf1ef368872ae00414445257000ab2128cb210153080a900017c7920c29e420861080fee46b08088040020280bf690812881641a44b525ac2056b058f7aea5b42118c4101318404c4101058c780be49e7b0040bf350802c21950eda1284f86d080c20005f590c805f5c000bf01fb50402f964059b7a55f82047c7bc03f8a2a42ae28231e0b58a08063cc63c8028c7c58404200604000b98405790002e810109818800b145040a790b828c7bf81602f8f4000bf617f45894063e5e80056c0063c0f781fbf845027db00b02f87a005243fe2861ef1463d3162002f9e4202000bfb37f58d08080a08f827dec014abd21ff1c0)⟩
private def x2 : Box := ⟨(71,⟨[31,47,71,127,191,9343,195967,524287,1048447,4194271],[],2722259131845699874174523839683176511817,132,4194272⟩),(unpack 96 0x1ff1579e7a6aca0a9be19f5af18fab395f855e26e68402cc48419f0c78b33400ff83de97b00bf82c927c5880be16f40083b90520af42501e40282280a092688016e686201c10463c1ef505fbd0042f157c9af8a742031e1fe58a080a8a00586b342051141003f05fbc80120aa8205266832031ea8b00cf80de084b02c488902cd8893c157aa630218f07be4b1400a1140242bd00059890831e0b3340016c7be682049e19f509f9a1059662c209166c249e0a98c00093c33ea13f5602831eb7c00284d08346e40019f1ce482018f4acd040b2aac20b517f4d8002fe0be8a08023eb1419002fbd04a04484040014f8d542004c843de15782fc63ee78000efac927d5054011f18f9a0028ef823f34002912002a536118f0b29f54e00093cb69a10f7852ff3a6cae4845886108208054c88006480020e482013e16682a02282021011c4202bc80629a4218a7c02c81142141e8210388450450050e8a0818504102a53419028c7c701630f50f7a380902fe0bef6048a2fe45000545000c3ca31e24faa307bc17fa863e7043de5047c63d1600431001628a000b714001ef2da6800b57902825140)⟩
private def x3 : Box := ⟨(71,⟨[31,47,71,127,191,8191,9343,195967,1048573,4194271],[],42535298939964058829374063386024549979,126,4194272⟩),(unpack 78 0x5af0c3d23c97c7feb080a224237e4945fdec2b005f7a112017dec21422805802fc5802c919a1585063c8fe68413e005f1df8a207fc03062501ef4c68804000b8805079000fc0f6214262c1250d2001f80e2c40ff8064c2a00f7cce84040002fbc856c25e83250d4001f8245fe7420017e243231e058b0c945bd8161ef505fe30002151217f7c0030f147bd3548592786be23bf33651642bed402463c47e58a185f8df96cd80217ad877c2fd1a00af9647a080fc4dbd0c2879148582fbd000ad6000fe43d040c7a88a0c82c17e2825097a009151410a112158a1ef7c01231e08fac5042c9a804d877c5f0008388061e79e18f47f5b8f00585141029e444d94f410b26a10080063100800420205246a0946fd36dc0016e28012579000c795140504a282a097a09215e82289790829a820a6e05a47855e51ef24f9b0079e5df4dfb359d080af40)⟩
private def x4 : Box := ⟨(73,⟨[31,47,71,127,191,8191,9343,131071,195967,524287],[],664614838221832061395074795552882601,120,524288⟩),(unpack 95 0xdbc1fe049e17eb5872887c54f2af1d59c1258a1a8b1e80482c508282680143d04a09f1ac00511f4584005fc50007e007e2242512450641571412808f8c7c504063c17f7161011041011c40a9031f69b105491610291200a1e8201388050df8b9a00a09f5a280282240127c878cdeab7e13f5840916284003f4c59002c585490f401409b10108102921140902bd80057a088184018f16c8fd161140df88fc588005f7a102417dec200a0400582fc5802823ef6000fd807e0e2812583de55eb3a100302105112112517f7a085047de8090f781ef81fd50d201f8890816c77e282031e3de07f316305abd801631e59b03831388047cf3c06de57eb542905f18f07bcf1610a922841524fe2ff181301c80a097a083fc15e8201c8005f30f2a7855e3fe33f581017ec31e1cd8152079a02c07e13361049278c58400ff58a18007ef410580fe3c0001fcc508003f7a08080001fccd80097b0808404018f01f807fcd01603f018f9a18587fd62820adb8c0800fcf60141e44007e3c8407bcafa00bf1567b024221f9bfdce045fca4ef6ff37f2bf99f007bc16734129f58284fcd0417e50f20)⟩
private def x5 : Box := ⟨(73,⟨[31,47,71,8191,9343,131071,195967,388111],[],20282421674885736322535435274329,105,388112⟩),(unpack 74 0x7e08a1ac51e84053d0c062e42010a415e800b903f8b00027edf02096d0014f41010804e20242bd0468af410027df0203200226de85618f16fcabe8920dfa927be0c06c60004f9e8420610008003fcaf42009f3680027c7c08084040548d4105360404c21009c8008a80001f912303dea3f6231f1a590a18f37f8c2004e2000ea08802cc488040a03d0004000b880003f18f4d80027c63c8c2801f88a180af410157abd8920af200100080009c900042020010808004200a0400550004f9ac4007e6a1082880007e7c0014c0011f57a081f84b50418f0af41b4a87b09523500255a800569000984001fc8dbc97ee300a12ef40)⟩
private def x6 : Box := ⟨(72,⟨[47,71,127,191,9343,131071,253951,262111,3135487],[],5316913061218227123067506362187574423,123,3135488⟩),(unpack 52 0xdbd631e85e30f584f9f082f8c7827cb268a053d84c0ee40050f7e98fcd0c024f518f9a316bcb60f3df2df59b000af6002cd66ca02dc50424af4001000a8a08018f59b080181000af2100b14000af356200a7361301628410208017e02c600c0b59c08407930820e2105f01f002be04c58402c5040166c000cfac60403980097a0016f62c000c7fe68402bd0009bd9b08cf80306100704109f01ec005f90c788a0817ea1e820212c2bd0810710852d000ff50890803f1a82240fcda021f05fb157a51600bfd80fd28a09215141b1ef48a55f180)⟩
private def x7 : Box := ⟨(69,⟨[71,8191,9343,131071,388111,770047,3135487,65011447],[],11150372647176139272937994022625887745408753,144,65011448⟩),(unpack 69 0x58a0c78ffc5882be3a462c802bc800dc5043011c42005f09f7a1014f4210308140d20029e84020503484040013e5b4c880903f8a080a8c00017ec13f34201002543bf3a2101020902a2c0655e15f1b3e0817c93c1fe918f7b1015a400c7827d4f412431ea7c0808020d2106d2d6102b484495a8214690829b0001388801f827c8a09200fc57e2c063de0ff15f16d082f813e1fe6b09603f09f6b09201fb50070f452411027c224600fc9448c00fd2f60004faa284003f228200a04202100302015f009f54600027cb714115f1ef00fc98a0827ec162822be09fb0b1e00813eb7a08204fdbf04007f2f41504bd0427c0af81015e420205303fc6fc63d16048ad7d0802e42005c820211073720831e3de09f57b00303040)⟩
private def x8 : Box := ⟨(71,⟨[71,8191,9343,131071,253951,388111,770047,3135487],[],43556149182820492281949616042846528532649,136,3135488⟩),(unpack 62 0x7bc3fea13e5c5042fc1595798fc78c03e12519f8d18871a0861247c000c29210b463c110b01f931405013e5c5085c95140003f5cc5880544880fc497161029ec012a790018fb4ac58427c59463e2c0118ee61051e4015827c8b08901f91211203f228214228213e017ec8b04821f12e6c290245834474bd8447c195e8231e23e531f400731821804820002e2100b12001cc64c007bd4d8f080c5c87605f80bef4115f9017c37ef4104faacd41481f86a0a5435000420200398c2005947bd142015143101122081c8001532190a3de5cd80034184042020015161010818f1df09f5450048a8a0b454a2c21ac63c8d0810e21011040)⟩
private def x9 : Box := ⟨(68,⟨[47,71,8191,9343,131071,776221,65011447,100335583],[],43556143168823898921264539447343453831347,136,100335584⟩),(unpack 50 0x18f03de5bef1430027d628c046c20000fde8410388060881082a5e80001fbd0c20ce2018274084147a0a80f4010c388427d40ff350007bc63c27d6304003f3d857253500006444496c8a08018108df80fc585fc60027c0c7d862c003fc13eaf81009f01fa2c2494790802e2002be24f1ef09f59c05829165283fc3d0ac3df2a3d8049431f14109f063d47bc8b0141a44286a08a0f20141fe3d0067e42be1f02283c847508a001fc81e8403f907a08517141b144c50007f208a024063c67e2c2283c842845005057ede8414b600ff142bed80)⟩
private def x10 : Box := ⟨(69,⟨[47,71,8191,9343,776221,3135487,8126431,67108351],[],87112287247725999115091430361832235637979,137,67108352⟩),(unpack 90 0x31e0be0ff91bf91fc68c3fd4067de86e037a104c104390822c404388802f8790828de80a05f87a08231c4207f946f811c0b90408c20021c4416c7b0050f4009f0d87b0186c3e0417c0790a921ec32a07a0840e21051e4209f0eaf40081c44e621880e62188217f621b00103720807e0f160b09f0d7c0840e241645fc11f8e04941e80083880cb6350417c91a8214690c805f35000ba8a19807608462072106c26280260c2205f3b0d6150358414d40b130d41043106421b00101bc905c20706105f00e282a01c5852018b0801810820e2000de10200b90460184000e0bf141033e33b000a37e31f1447004fac589cc7bc01fbe8420408643611610a26280301ef03fd9b08207060003fe6304017c31e49f31821253d0ad425e80b28d41010153c0bf659f27f8f00007ef211800fe2816002fc588a17b142101c42002fbc854b17f05fbe0050979a0140f211411400057c17e282009f57a08013eb140)⟩
private def x11 : Box := ⟨(69,⟨[47,71,8191,9343,131071,776221,3135487,65011447],[],1361129487591517162529857298961751027283,131,65011448⟩),(unpack 63 0x27ca0ffc50dc435c8403f15f0ef621cd1731010d020101c4413ea2da806a31e5b68018f0ff0716110c204413ea07f863df002027d6f62180b88000fd2f419007eb7d0481f83bd09207e1dec228c787bc7181304204410204222e4f61029e4212a7a0828f2070a3c842fec51e80903f1bf0f1600c781ef25f78b10027046007e3481c09f0c78bf8820ce201807e22401fe04f82f83081c4009f00fc4480430e21003f3508040a06a00384e0c4021010adc86a0000c8840a448848af410a4bd009148a08a08908018200309cc2022042003f3d05520f4103f243d003b4272601473d08296c013e0ed61083620807e0de8001f)⟩
private def x12 : Box := ⟨(71,⟨[47,71,1531,8191,9343,253951,776221,4194271],[],83076769140987767088702429276481607,117,4194272⟩),(unpack 48 0x47d2063c17e2842a43defa00bf0c783deaf143247bd661e31821ef07fc858a1a407e1e84501fe2bef420381fbd08031810080dc4213ea0d605009f3d09200fcf8200d160019e405009f1ef8b00a0f2118f07fa86fcf805940bfc50450d4102984040b04fa8f800a93d85404f9a820308490c7ab6009fc2fd6a36f7d086fc2fd6c7a1141a84b20d2101308040c2214348405f95a80503c8031e13e07eb3d0805791807e53e4bf044144002bd0431e058c001fe0b1400c7d84f81f8fc002fd831e38a082ff2b17a08549e83214d40)⟩
private def x13 : Box := ⟨(71,⟨[47,71,1531,9343,131071,253951,1048447,3104887],[],1329228639690681043078162437965180693,121,3104888⟩),(unpack 87 0x102be17f1441ef1427d68a101a7142101c4450690a893505725360414da805022401c67c2821a809f3484480fdb42146b0048c782fbd0c07e1ef1914200fc09f3d041807ef61501ec001f87bc643f1c0959463cfa118f503fe5ac062be2db58413e15a440a4d8001f863c27cd410c79ac0fda832b29a8213e28d4201000fc1a4202102308440c2009017d34130b645042fc2d8c7a2c023f201f8f78bfa34613e0be2cf6209f0ab7b0014f6230e3982407a002fd43bd8a40c785ec0a167b0c940ff3d09200fcf60285bd00a2c2fd141b18f120be8b08ab1161027ca228023e4805f89182417de42030800be128a1000bef22162bc842c7bcb1600831001423f31410b05fac506c481f9e8290ba8a0a80c787f8f7c5841207f716102a62c207e0228202011f05f0945081423f314203f04bd0807e0d612834840a79000af41b1431e7f00582fd6242503c8017e0af41017c18f11f7a0813e0be34802813ef220a13f63bef605013eb7b0001fe0bf121503fc63c6be17f180)⟩
private def x14 : Box := ⟨(71,⟨[47,1531,8191,9343,131071,253951,1163263,3104887],[],170141281897633158642631665648735240637,128,3104888⟩),(unpack 85 0x28c6fc08fc58c0988118549142504be0820720807e08a000790820e41007e262800508fc504054504074584042335c30400c78f7a84f9279e2c0a3de24f0ff362c00017e2460bf5a8f4008fa41ef05f8a08bf963de918a1807211cc438800400bf2d88a1ac505fe286001fbd0c07790013e1b1201703710a827c31e3e04a0791028f4009f0a3d0413e28fa001100801040816a06fc2fe2c4001f9c50cc03f1de40006042a1645056463c5bd0490af6006346442a027c31e4d85641714228263401fe5098a0827c0b14100fc11610100a07f9ec203fc13e7c0804e41000fd140518f0bf2cf612453d08501fef42101b90540790ac8b3e00017210398b900001fc5807135c82d04f81fef611c07e09f7a083007f1613023c106540890dca80f7c584a0b8a08a13140582f927a0960be93f004d9514190b6790288f802fe28068b8e610a1e420be584f8f410a93d04042020)⟩
private def x15 : Box := ⟨(72,⟨[47,71,1531,9343,131071,253951,388111,1048447],[],166153633474902600419953673663841629,118,1048448⟩),(unpack 81 0x60b14602638854d0ff24f33f7f005027de42a0cf84f8a7df80007f82fc494146fcf161063180524c7c67e30428228613e49e0c7957abe04760c78bd082a5a82a12d61010494b3d05645b50423ea4b5840ad610100591e400a4a642a2463d63df340500cfbc68403410806c60101b90407e038b002fb44a284043c8c07e4adec402bc8804000608002bd0940cf2300b1040420202834840405034500037308084041607e90f4200dc84a256f60015e42030c1012287bdf036147b1140f21144dc500a18f22143484057900a1914004f826e0075262820c63c58a0ac51bf3d84013e7a08609c822403f450019f509fb3d81457e1fe0c785fc58003e05da82085f85112111f05f18f0cfa514124ea3be8a09579463de2fe8b0ac29e840267111209e82143c864b51ec00534481520f601df15f9849eb180)⟩
private def x16 : Box := ⟨(72,⟨[47,71,1531,8191,9343,131071,253951,776221],[],2596149654630901918374686830607207,112,776222⟩),(unpack 53 0x80af85fc50cabc93d427cb19f8a085fa8afac45180a31efc1503bd0400c10400c085405f8f40007e18f77c0e82dbd8c1479194b6bd00928f412417d6d405592d6018310027dc1ac005f01fa85f857d657ef620af82f9233ef8100dc4462c2f8108320822b24f41009c4000b90400c1002be09f29ec400fc3e08c007ef410832082206710c81f8b3d040a790c85b3f00009f7b00cf83fc0fc3d85a09f03fde82a03c85448c79e8290c7ad9ec21527b0017c907fe2820a0cfc5040ad8a0b41067e14418620060e4000f8a027de4223e1ef03f25e820c781fc8fe0)⟩
private def x17 : Box := ⟨(71,⟨[47,127,1531,9343,131071,507901,1048447,1735807],[],2658458219586327532714703451391929151,122,1735808⟩),(unpack 40 0x1f898a2002e21015e82063c57eaf42015f1df34509404f88f9e845017eda0001f85fbd08005f7b0000fc2fdf40013e23eaf4200b0814027c47df802067c6e42283481602f41008f8bf00583deb1635018f919f8a1014dec201c8055e16bb1411278518f78b09229e8014b25f8a08af84abd0407e16f63015e820211202fbd000621141a40b20d40025e82a097b080802fc127ac17e2c0007e228202204000fcdbc49f31c0)⟩
private def x18 : Box := ⟨(72,⟨[47,71,127,191,1531,9343,131071,507901,1048447],[],20769216805676084766995462919740473,115,1048448⟩),(unpack 62 0xff02f83de17f34642f00fd3bc2af99e10abca2cdfe68437e92cb18290ff002fc58c057908058b00031f316100b1211943c8850d40043085641a8001f80dfc50ac03f0fa1181cc000cf9c106c03de2bf1c004f82bd04107208e07e0c7bf00b01f8c7cbe0402c410c308428d21051e80021220007e4a2c4027ec7bc43f16102b500042512d40013e05f22c200fc0c7c6064063c9fd62c4001fbd0063c2487d62c49057b02403fc17e2840b57a00a027ee302001fbd05207b088c310003e027c17cb8c0890b142b007e924f8b11425e8013e057a10418823062000fc25e8203085425a8250f792fa005f0585fc50404004f80c782fcd8401f894d040420bf720f40)⟩
private def x19 : Box := ⟨(69,⟨[127,191,1531,9343,524287,770047,1048447,8126431,37224163],[],11417981852006690608662244479992272543358051983,154,37224164⟩),(unpack 43 0x43e3be0abcffcc3d670231e07e6de490fd957ce93487d6027e30274803f8a08e9007f3602ac230201f827c7b02431e2bf0642bf61f025487a08a9116059015f450aca057d14200ff18c7c58427c01f9714201f84bd0007e173142015121081c4013e02c50640fc171601201fa28614d450007fa833e9a001fea0cfa282a027cb8a10165142005c4002003f01ef4c5880a45003fc058c10058a00080501fe8a08480fd142053a282a31e03fc8a0009f2b53419007e0ff2682001f932103f01ef0c7ccd0457c0fc07bd3380)⟩
private def x20 : Box := ⟨(68,⟨[127,191,1531,8191,9343,770047,1048573,37224163,65011447],[],1427247709710623276497221531881924475908191477,151,65011448⟩),(unpack 87 0x2929a3682c27e2c601f83790a827c15f77c01c007f1221c481fc504185d9a0a8027c9a114b0c7a38092c07e4d08166c9a002cd93401c240fe6807001fc48470903f9a005063d16300fc1e400838802c98e08028108054c804fe5031f182027c2bd040579000b312200b1210059a000599a02562bd0a416f630c4610140f22144bd0402c4805098a0140f2114262800ab7b0806e61005c42016240b618f493fa38431e59087d143021a0800af809f58b20f782af01f927c704037a003050220916280a027c18f8b003029118144c80027c78a02809f0f7863e6c007f803f460404f8ef40280ff97a18a07fcbd882827cfa12c01f8cfc780009f58b08007e8c0802e201409f3d04283fc27d1c0142be0ff98b00a90dfa28207f809f58b18007e8b1a416e28229698a08153141141e80902dcd0452c99a08144c8404000b88004f807e8b0807bc3738103f018f5ccd040958a0d8166242503d8004f803f4d8400fc38901578c78f79467f279f380)⟩
private def x21 : Box := ⟨(69,⟨[127,191,1531,8191,131071,770047,1048573,8126431,42454591],[],2854495472776329798531040071734886158907435409,152,42454592⟩),(unpack 77 0x47e79e1b7d957ace0ac3de0c796fc8ce9437f650ff8dbe6c602a24629617e8c00a25f020202453c803de2c59b10a0c7ae668202ae684058e6c4020504bd00014100a12783df334205cac50433e49e4963c00b18f959a0826d536102cbd800614910104080007e94d080fc2d29a10284c8542c99a082459a08144d04040163dea8a02804d0427d4b0f79278c7cf00013e18c084f80b14201f831e9458057c27c1ef24f2c70057c61e04f853c0008902431e5ac5812b1514103fd431e7a0040e20902f85a68a52415f8a098007f1221e8b03f8a082ed1a48231e0d659a0d8f78618f54d807a1607f34029624f98c0e849ea3de4705228f4029b7863e571e2122bd08147900088206849e4dc60d2058a08df942628209f02f8790804e211253d0408710028f21504bc880c7893d5f4002bd04057a080584201f8690803f33780605890860c78b3404817ec7b04d98782f8c789fd1e0)⟩
private def x22 : Box := ⟨(69,⟨[191,8191,9343,131071,770047,1048573,8126431,55220107],[],178405968019982656889930847525963188587526527,148,55220108⟩),(unpack 41 0x2fc03fb0c7c5840a44857231e2a2862a43de8b181fe25628800fc13e45000a0bf8a0009f2847e2c0027c508fcd800480238800400238800440801431e8b0817318100502100a990256c22842a47c10090040020003f34800472000ff51f0201cc20210100a91ec20a3d840579100840400162804ad8f410a96b0815ac203184042020)⟩
private def x23 : Box := ⟨(70,⟨[127,191,1531,8191,9343,131071,524287,770047,1163263,8126431],[],365375463476474439902899662555755984682768345829,159,8126432⟩),(unpack 57 0x23e6de5948f157a778f7d60455e283debaa08a5831e75659052d546d02c27e6c4102be3ce0401c48401c50402c484040101c105404484a009f8b08f7c863c01fc60001a486051340010008438139100007fcd08037e04fce00004fc504016680504c58401c10402c4800915f51efac18014884016642241670000f784faeac401387fe8820185460006b3420b0b356050099000a1fe18fac08009fb9b0802810801810142457d3421403fd3810029208001faa800287fa68200d2410050410007e9b005249a08058a08239a0801491efb9b0013633a10165341501161008200525140)⟩
private def x24 : Box := ⟨(71,⟨[71,127,191,1531,9343,131071,253951,524287,770047,1048447],[],89202996592071093538050477142721604106366301,147,1048448⟩),(unpack 92 0x287f82af18faa191f803f30f24a7ea8a05f1618f0bf9a148a112195087c57c8a0940bf1e2822be00be38a0827c5962c401f84c508a07a0040e40901f967c058290fca6c29015f58a0863d407fa342284f8ef4000f877c049eb34224f016f8f7ace041fea21f0cf9342030ba488016240007e132203f0253410ff031e27f51ef9b0a890df8c7dcd08057a048057ed6744009f2e7040200059a00027c2ff7382003020001910483de03f5987cf00027c28b084f803f114101f8922840120820162423de0958b004a91400ff157827c231e9d0013e1bf6ac6041c3b041003f1122081b88143fc04f863e2c1205f0b4d10a00ff8a098007f1211e9601fcd00a098b09831f622c0902f87b04d817c93c37e8d002fc01fd8c7c584054485720b14225463c460814448ac04f81f863e282900fc7a084f8c7a8b7a081fa41e832507a0ca81e8000ff09f02fcd8427c00fcb9a1482d624360f78a49f1e2011c4002a28037e13e007eb9d0014f23003f1e420238800a7a0004f951604a822822ac7b08731cc20238840a4480049e30f51dfaa0987a47824f57f36f51dfac00284fd863e6c202a6680013e093eea8201fe063d6a840502fe68000b320)⟩
private def x25 : Box := ⟨(71,⟨[71,127,191,1531,8191,9343,131071,253951,770047,1048573],[],1393796821910854797436973947681185527028887,141,1048574⟩),(unpack 91 0x287f86de2af18faa114f807e61e18f3cf954fac282fcb28c7927cd8ac480fd18303be1fe358b1002f8de420597914815e80056a0830b18000fd2890c811f03f6c5800ef83fc6b362005f0e242052244a09b8a0016de820197e0011f01fa766832047c07ed9b0242bbd007bc31e51cfca6c01fe17e0c783de336502f827c17cb22821257a13811c849007e790002e2251609f7c02ac04fbd81c08e4128c0ff7d1002e215004fbd0000c0854009f8a0027c17c93d618f8b0027c17c93d631e8b0d80fc31f27c08ffc96a7c08c78ffaa47c095c4bd08530f410a622c02b898b0027c17cb3d0007e01f024f5987aaa8231e79e483de26df564485063e682254450810448c00ff58a0a424f01fa300009f0ff58b0802704100c7dac504b0f78b180007f857d670200524100c7817d3410149a08048100e51162021c4402388560427d180011020061e0c202204201124048558f7cd01661e6de518f0cfcd855231f6228216e44bf1610950ffc5840544900271000b714200b121041c4019f006482282240070c104009f2cd04001fc680037e5b9a024291201879427c63d63df3a0)⟩
private def x26 : Box := ⟨(71,⟨[71,127,8191,9343,131071,253951,524287,770047,1169683],[],2787593919081167149374996265011225515327419,142,1169684⟩),(unpack 48 0x9b18f0afd66c4051957cf08054cd1001c10828790802e2001080881000b59a0b80704100302100599000720480b14018f059a7045022c4482c58e40af400100007f7142010005890808004424a31efe0005020282d341502e2c2d01c10400c0840166403be287f8c7897d3a202f809f18f4600027ec33e9b080c29220068208284f9e40052af18f8d0a807be6282500f7ccd0001408401720840e22b292d8002ca2820284fc58401408063c250bc53c0)⟩
private def x27 : Box := ⟨(68,⟨[47,71,127,191,9343,131071,1048447,1048573,3135487,16252861],[],1427247719157384790181272663009002368283663313,151,16252862⟩),(unpack 94 0x512785f9bfd50c29b7849e33eab3805b9a1002cc80cde0dbdb3d6e7c005063e6a8a0136480011223001f9e40013884480fcfc05009f0c7a6800256700010fa56b020037eb54100b12050133410059a0801488012a8a10148a000a31f3380024f2d9aa8ca01fe4cc8ad404febf02400fc63c49f36128114110102100b121504a2421257a0808dc42283c8024118f9c1808abc5fe6702003f4c58404000ff2af2cd50802a64400604013e0f78ab9c0482cb34005114002912202a62c002a66c0162a6820b1556001ef24556100c78aebb08849655f58208173801828aa082f803fc9aa08016a40024f2d9b97de8087c28c789b0824a9a10144c840526ac004955600a49e0cfa7000a22802c525fd9b081830415e8a46040fd2e1e8403f4b8f81027c12282042042a027c450007e97118007bc0d0fc7feac6140cfc50640af422893d00a13714006067c648224f1418f4e040fc31e26e2c403f5849f318103fca266840513610287bf66c000fc2664206526836050c7cf8037eb0b3361b240f7acd8522d91801691e49bfed584247bc19b08284d043fc147bd180)⟩
private def x28 : Box := ⟨(69,⟨[47,71,127,191,1531,9343,1048447,1048573,4194271,8126431],[],11150374389681261603615302615251036809720199,144,8126432⟩),(unpack 57 0x8fc47dfbc31e0be2af4df578c0be2c4d0805f12f410ff5127a4f83b2407e3def81008fabd04026e220535000402ac27cf6103f04bd880fc12f400100ab04f8f7c6840fc02ff316203f026280002fa24002f9226837218f30f527f27000bf05f045040240800be018f9550887c15223f38124f0ff0a6cd08a488a19b81cc41307210088040a03d80044006040a04c580260e2104c2080d0b98b18e2562840474188003f79000182080181001037f33c20007f1200059a0808030af21061630038958908712b34018f0a2282b19f28c79161141e4215d28a02c27c522800505fc5041205f890840e20)⟩
private def x29 : Box := ⟨(70,⟨[47,71,127,191,1531,9343,131071,253951,1048573,2096893],[],21778072466215013030574091209644963538901,135,2096894⟩),(unpack 91 0x4ef01f957921efac3157863c3a2c2d0833e821031ea1e80a18f48f400c3ca91e19f18fd59097c9087cf3611801fda688031408542cd1401bf081ff98a100eb1630027c628208204000b984003f7900027062005c42020010a80f40515f04c6083018318081404488014080a07a0802e200410419043e01207e0f41041c80081222007bdd4c3eac20290fb8f7d58c93c12511faa1940890808810241573425011411806040485460063ec1413f3414a807fc5045009f8a08003f89000a99d0000dd50802d6a8431e00abc0feac017e0166820032200031f6b541502e66c12083de31e9b002097c67cd441b04127c9e7d6804857e79b080233e9220063d51602df028c7c60541231f181015e82020012f88ffa48200f7a8c7aa8201427e6820420800147bd5401656c58059417f1602d2a26c013e1417f4d0c4948a0804484ae027d14215c31e13e8b081ac0fd381014ba7002b831e13e9c00929141008909425142144a28202ca6c205aa6c0284a68003f5a4f6000a33f34192c4fe3de0be9b0001fc9160)⟩
private def x30 : Box := ⟨(70,⟨[47,71,127,191,1531,9343,253951,1048447,1048573,4194271],[],348449242556042876079266496503276290522279,139,4194272⟩),(unpack 56 0x23f07bc1b7a88fd5880a911f9a102ca17f3429063c18facd10abc28dbc67e2c218f0578a10e067c60822c0f79ce0018f0579b0029b79e78ff92fcd9057c12b144000fce2c2018c1840fc04484057900013eb16007f82cc504001f9cd840064c207e02664202007f8166682083c1042844854045800373100af22005c42020003021003020005c42016240024f5d4d0c031e3def141016534300b1400013eb3410019102808a0808003de49efb341026c3543012334001363580b04867000127ae987d500049e55fb1602923de7b04a9649e4580043a0b6f6005942fe68210204233e548c79ec001f)⟩
private def x31 : Box := ⟨(65,⟨[47,191,1531,9343,131071,524287,2096893,2147483647,4727500831,33285860863],[],1606938044309643778394991466311758444562192056938344381014687,201,33285860864⟩),(unpack 75 0xaf8043e3deb5442c92c505520f783fe302017c22832017d6fa005957a2fc82fd798009f58a080800a9ea43e31f3565004fa77a1792f8f7d6840a0bf4d84002fc50402c480c3c055e59a101523df3a100c78b3614816300b1258d00f781b7857d66c2503de61e55f336300c604205228202000c6042502242021010280892001820802e200101425e812a07b00003f4c84162cd06416b140027786fe56b02036f0ff52af9c080800a31e0bf9b100589000181048287bd3411ef50b98b000a2be17f340016c27e6c217e057b000fc07bd243f543242d554418f50b4ce052054d0801668400324001c32411010205a894504507900bfd941ef458049e513655f562b0c782fc2cc84a9079a08a92e2c05940c7cd0093cabca13340161666820a2282020161628360c7858c000fc01ff267f54200fe45c5000f7809f59a0d831e0b34229222816a4831f140)⟩
private def x32 : Box := ⟨(66,⟨[47,191,1531,9343,131071,524287,1163263,2096893,65011447,2147483647,4261412863],[],3291009114768881737929457319771988777150031050907001932387829897,212,4261412864⟩),(unpack 63 0x50c7927cdd90058f782fd5840284fce840400187a4784fa957de8d3bc123de31e0bf5a3580f7966a88481ef18f59c00f7a42d670028224028224018f0481fcd84b0599b08058901278c781427e740000fee70402af09f5ce0004049e092af45f1ef5bb32c093c63c0bf5635049342b902c50005448490a8d00a129c0800c8805090f7d58ac01ef59e048a2d380b9054ef24f2afac14a859343b02cc50005448804002a30050228200604050266841868c9064058a00049e59a0803de59a0802e205802be0bf54214013f3410003f9a0093e401fe07f58195a826c0b01b7c81fd58c2fca17140240b3610059a085129a0120524fab0d8a1336048283fe680b0518f09f9b09216e3c0059668000abd6b742002af518fbd033780a6df23df7a15803deb540)⟩
private def x33 : Box := ⟨(67,⟨[47,127,191,1531,9343,131071,524287,1163263,2096893,2080366303],[],1461501637708071917762890198159209955992898786271,161,2080366304⟩),(unpack 85 0x1b3c1e78c7c93f53beb0a1ef09decdf649eb58202c93c7bc17eb46a3ef1e2179e7cdaa47d71837e2d431f3600289900148a00058a00058a0820e200089200031f207f3620100054d807bc0509f9e08080042f09f52afab1802cd080544800509f8a08080024f515f9b0863c1653620ff8d0c1881fe148a002cb141503fc97d00a1314000c3d4abc2febc600c79668560958b0008240b59a09408a00015f59a007bc513f927ccd1431e49514204308018f4951a01418f91bf8a00a25e442967c01215e821409f7902c3cf54f1bf18f59f181e796d3a205027e28024f141ef8b000abd493c2fe7080915f54d1017c12f4001000b3141081c40004fac4801605f8a1280f40000fdec12054580002fc480524f402c063d66841448dfcd08c3d6063e40fe6c6902f8450063eca1161284bd01650f4016162c201624048ab4d041ef52e63001631ef18f9a1162cbd0428790802e400ff48a7a001aa49f341242bc88040a496fa00b1a244053c864b15fc0a12d40)⟩
private def x34 : Box := ⟨(67,⟨[47,127,191,1531,9343,131071,524287,1163263,2096893,65011447,2147483647],[],98079714642201750146883404573569612069304429530743931913,187,2147483648⟩),(unpack 54 0xaf82af0ffc96e9203f02887d3546016b342242da68038d149000594d08507a00061ea49f3620255341005e0420957c05807bd628001f02a6284092c48156251610a262800510f8f7cd584024f36fb5ab1009df2a49f5e1900b341482dc700018f2af51bfab0ac0b14090287beeb0004f831e724f1efac1816b3340016628413e0b58a0801810480b180300a084018c0800fc27c063ee282180c1064058e001fe033ea55f56100306201004f80b141025628004f831e74d080918b087f8166282101c10402c48564171410102813e5be0009f03dfaaab0013e0e31f340027c0c7bacd0241fe07bd5340)⟩
private def x35 : Box := ⟨(68,⟨[47,127,191,1531,9343,131071,524287,1163263,2096893,65011447],[],45671926200331038025773336458645271383202495479,156,65011448⟩),(unpack 66 0xa3e05bf18f555100fc06b9a28017eb1410100af81f85bd88057a0027c15f045857c048c782bd00e03316300fc3bd84042a06a00af8c5ac50ac27c147fe2c2903f07b08a1a82a06a000fc071230030221806042a907b048c78062c001f83d05407a0a80f40901f83c58002c4856c1314001f8262821fe3031eb141b09f018f58c010fe80957ccd84016642a3de2be049f336001f807cabcb7c049f2b544487f81ef2957d50890a55f73a1024b322010582493d6740581f928a080282081f808908018100f7c87f849e54d08915714300b14102102015f143de98b1014890027d61634201fa446805098a08058a08084040918f03f59e822927a084f829e8203f03c8162be0f7953411427c0c7c50162be12b340)⟩
private def x36 : Box := ⟨(69,⟨[47,127,191,1531,9343,131071,524287,1163263,2096893,8126431],[],5708990862856542135953738122010499956597945567,153,8126432⟩),(unpack 64 0xbf052df0bf8cfd59803e001f8f78afaa84001fca6c2007fd4c3eac00127c63d57412af00b685f7625853e12b7a11411f13541002f89aa082549a0a804d807bec2ff12b5a12c82fe5cd04017e2cd042417c4d0401418404001c6484fa009f4d840fdf4027e2821b801fcd05c261b24173042483231f6109b034bfc087fa7c0028c79ce85c0349045c0704101fb826680029c50800c18000c10460410427ce3de1f400521f05fbd58802242e003f98a08c1ab341900b32228262422822840060400205b00f7cce00afc02be55e0be75810ff804f8f78c7aac52072cd09418f249a0a5628c78f7cd8405f963deb361005f4a2c202bd026c127e987acf000fc33e027c63ee6c23401fdcd58463c703ff2b5611efb0c2aac2b5026a444a82682a4826840a13600102863e417580)⟩
private def x37 : Box := ⟨(70,⟨[47,127,191,1531,9343,253951,524287,1048447,1163263,4194271],[],2854496463416353657967987600681324381510376053,152,4194272⟩),(unpack 47 0x1df1463c02fea4411f1ef2c831f36111f2418f2cd0a40ab9b100f7855ef343067c063d6688915f9cabc17e2c0301408547becd945800f7cc3d6b36101447e2801c91df8a080a5e8202630029314004831eb54300192000ef949ac04817f5138025f50067e682095acd18901fed5a90c8059a11418f26280b20c788d0005890c80b1600153341900af966c2100e48200b34150112101048291619502be4604a0b8b0582a62833606fcb1614a83c508507b00018108058b00c784ad6700149268201628219f9063cb1a051df3cf4a77855e23f580)⟩
private def x38 : Box := ⟨(68,⟨[47,71,127,9343,524287,1169683,2096893,8126431,67108351],[],713623850590277259513824430327651425175597857,150,67108352⟩),(unpack 51 0x2d93381231f182015122005c40016e6c0021003020071b98341699b1a922e28362898a1016b141021020285cc58800c084057a0802e410100b236000f78a31e9a08c7921b7a8f7cd100509f8a0805840503d040405037b100800ff82ee00093f566c404ac500091f6267f383009c4000610002009f12c4580055cd0e4058a09404c84017eaf60024b342030a042056b0035f0c796d58100bf2a280202044052240103244052c7e01417160004f241501160)⟩
private def x39 : Box := ⟨(69,⟨[47,127,1531,9343,253951,524287,1735807,2096893,4194271],[],44601498617347970036609850765416144260851553,146,4194272⟩),(unpack 35 0x23e2418f05f9a102f80f7a53430027ed6686004fac504001fa682016240004fac504001fa682016242a3de588b00009fb5ab007f80b16219f016286103884104100207108c410409702c488a60f41021041010a8911404b8166c003f187898f100730180e412923d0023e063ca9a087bc2ad3415c85468017e2969a080be08a0802702118f07f82c50431e0ff0b1c0)⟩
private def x40 : Box := ⟨(70,⟨[47,127,1531,9343,131071,253951,524287,1735807,2096893],[],1393797164101798806197427335924135432453953,141,2096894⟩),(unpack 81 0x488f79b78abc47e74831e1644d05200fec7bd362016c7fe68202466c6059a68208204001624407e03d8407e04480016681604c5840fe40f4101fc8f78468001410401c10402c50404acd804d92782f97fa7840505fbcd0c0208207e03d0407e046000be01fef600057c17ce68219f00ff18f19a08e0d04103f1c09f79080fc7027e2800a5a6841fe054485427c031f182007043101c42504c48002c50405ace824058a094129a0802cc8404244001f83d84039055259e80007e31e94d8402410003e166c8a085f8291420166243602c60402c50c042020101c421020400060840200039c0017c26e2443de0598d0580b1421ff504c60ce01831020e600407262010a804d81404505404504144480607208a0f20181c829107a0141316200e41010808003905208f8fc0)⟩
private def x41 : Box := ⟨(71,⟨[47,71,127,9343,131071,253951,524287,1048447,1169683],[],21778085002557117000290882191409187258923,135,1169684⟩),(unpack 91 0x63c424f94d14007f28a1001820824f1ef263020238840a4480057b00027c7bc5fe2c20482fc484067c2832380dc84524d40482bd041258a08080a58f60283deb7b0068d04150b3d80287f831e9a208f80c792f80fe6c5600e68c02a24615f093ca3df1a001463e2800af828f7cd00044021480628600bf57a000b31601426282a03d04206e2004e1c080a36f063cc3ee708a09f044840ad41585f8ad80119c4089404488001fc4800509f8908017c13f121504bd0540d20481457e704008fa84fcd000284fcc800579100af41029120013e1628007e09450807e128a08054d0542c99908b14736212077c67005a4a8e000fc129a0140f4109f0358493c27cb37816038b02d8abc1c68003e003fb09f8b080182100800208207e03d0407e128c00284fdbd84057a0004fd9bf86fe6c2007e31e25f09f9a182407f1400ff018f1df03f8a0000fc47c27e300143c882fec28c7bd84512f405122be7a00ef9631e2a682a23e4831e9a1047c2fc5228202f804fc5040903f8908287fa6280511f24f60)⟩
private def x42 : Box := ⟨(71,⟨[71,127,191,1531,131071,253951,524287,1048447,1756483],[],21778091222657844522206510659124189937623,135,1756484⟩),(unpack 72 0x63cc0fc5cd889b031eb34324f0a1fe1ef4d8804c501600fd23df36314067ee6c4015788cfce90073820812314101233e00063d62c46039800b98d081fe15f0000e082700c104700c900024f5d9b08098a0805890802cd0002c48402c48547bc2e62c0284c50027ca17141081c8201c82a316f6102262c023e2c83de2ff3620bf02c17e686027f36f318f9b10057cb140007f8f782fc580073ed99b100720808404063e037e55eb33640ff8919f4584700fcf210e01fcc58033e027c63ee282e10ce42482a28321628a19409f1e8011f87fa447be380507fa48a0a80ff4a282013e5450400fc98a08018105c843d8033e25b1410c7b813e7b028cf807f8c7c6010bc17c1255f36118fb05f07c002fc2916101049631e1b7ace005883df334117f1362cd05447c93c90f7a6820bf05fb08a100bf21160017d2228202fd445042040852a063d160)⟩
private def x43 : Box := ⟨(71,⟨[47,127,191,1531,9343,131071,253951,524287,1048447,1163263],[],89203035749584347388025738634652331241578453,147,1163264⟩),(unpack 68 0x123d6655e0dbd6b081ef007e4cd88504cd1007bc07e15f9a08063c4be0ffaa0c814baa19404d00a00ff2a812a02be1ef9b0003810004080287c00a08a00c3d3679e0f7ad58c07e12794c3cb550c6fc92cabd674321fe002fcd0c40682000379220031ea9a1808004acd0404004ac484042053c82c098b0804820867d654c70004dcd840a918f9b08018100c78487bee740509f018f27f9b0803f17141007041b0c7894600480fed1420142fe2825802fc50448b8a0c851e82512b8c0063c54be000f781f95792ab082c89a0031e2973411603f18f4cd040ff2a51400b3615424d81ef2aa842c962ac20a4a6820153410c112210608a20127ac8b15615944a682482a68238c24820c424420627288023e49e2c83deaa0863c7bc52d5412c63c07e49e93cfad0859587be74001f)⟩
private def x44 : Box := ⟨(71,⟨[127,191,1531,9343,131071,253951,524287,1048447,1708543],[],2787595631969691595133133658347157365658939,142,1708544⟩),(unpack 63 0x2cc0fc2684488c7824f9b10f785924f0c7ce0521659a1800ff05f9c080959a180281100814128a00058a00024f95ab00018208098b0880e21080e08031e51243e23f3a14816283205450420710808e2011f1640c7cd8417c093c99a09578bf81ef45f2df59c08f7c813f87f82fcd8ac27c15e80b01bf03f99c158027d1634801fa28602200be04fbc8020710810e2124f9b05f07bdfc0283448402c50405f858a00a09f1d32150133403b003f7a104c3b908a04482450f41281e842c87c01641e801907f9b1419141fe4584a027c8c10208208080a0448808408040410404408060282092007e9a012057c93d6743a0df813f71813801fcc5047003f99b0091031f34111f0b22642a23e49e483df360)⟩
private def x45 : Box := ⟨(71,⟨[47,71,127,191,1531,9343,131071,253951,1048447,1048573],[],10889041426045931655485670564248453825479,134,1048574⟩),(unpack 49 0x12af0917fab2817cdbde3d631e91e30f5578417c63c09f30f594faa8a24545874508a000fc0bf20f785fd34102fd4228202104aa2460c792a8b1050890831f62a28201ac58801418405448404000a08200b88540d40120df8c7acd0418fb0a9a148a1f4000d66c4038a4c20032210151200029208085407a001489080ff50df8c7a682240fc19f4d8814d4d8004408427c148b0043e31e4aa6c043e0bf6157a53600bfd807e94d849054d06c7bd249e2a700142242a31e07f927918000f89b0b341501fe1578c7cd040be027c8a08305040)⟩
private def x46 : Box := ⟨(68,⟨[47,127,191,8191,9343,253951,1048573,1163263,3135487,33554167],[],730750839881924480870921690074944203564547215819,160,33554168⟩),(unpack 69 0x55eb2582ffab128c784ae68649658a1343fc51ef4684311d0420607eb458406d29b00303f2d3601492282081c1080400202565268404f828c7cc8c01f8c3d37363003f2af266c4061e55e49e2d608122cd00abc141ef9ac00058a0c80f796300061e2af2cd588016683203de2af59c00c78093c5aa0942d3341025628200a042016300007e4c50004f85b9a0804f94bab0009f0518faa00a9063c9fe6c20127827e6882450afce804850afd68002c508144481448f4002d62840220420205123d040a7908080b0a99a092b07bd668215218f24f9b0815714101316100b1210059a0063ca493412c3de50bfcd0472833e9b181081100a890a82514000a990a8b253400611f367040220447063c651803831e291ef9c0008691080ff898f460063a0c2d0f79ad1c0)⟩
private def x47 : Box := ⟨(70,⟨[47,127,191,1531,8191,9343,253951,1048573,1163263,4194271],[],44601507245992333679882238899323443628703711,146,4194272⟩),(unpack 69 0x77d0bc29de36f15785fd68417e28b9a088f9218f16685607bd418f9b100579b203be1579666c202fc79e31e31a000b14200b16002cb360003de738101df0b3561005f863c6740003de75810059a10044880024080afd4903ff36218063c0fe70a01534250366682018cf8c906c03de31a1242a28204388008381016055509406cd50405957ad586403de31eb3420149a100800412a031f7140020722000b1440210205243e84040a03c8401710480b160041336090822c025f0a6de33f181067c2bc508683de716101253630059a0a803990800c88440408417c045814045054045824058a0ca81e284503d8000c08400c084027100d03de73610300fe3040120c12027e005489a080a8a0925962826a893e51c0)⟩
private def x48 : Box := ⟨(71,⟨[47,127,1531,8191,9343,131071,253951,1048573,1735807],[],10889045538733689638358115963867577775169,134,1735808⟩),(unpack 63 0x1c0fc266c606c49e3df18300b121005fe62c600b88c044928d204943c800471089147be30001204002bc88057a0849e31e58c584057a0003deb14000b121008f8b340093c07e918f8d1005891028f8101902021010012f61015e420162802457d005f850c7dc6000b849082894c889063c19a105489a0a80c7cdc5841fe1431f14114262802922682a31e0f7a6e2c215f5483df14100fc2628605ac48030f03f093e6382093c7bc18f59b0061e07e093e6780a24f4819f9a008f8f7823670018f782cd845fc136f15792785fce8417e288a082f8591415164c60403741806f430100084017cd20010802f8f2001902021010002e41007140)⟩
private def x49 : Box := ⟨(72,⟨[47,71,127,191,1531,8191,9343,131071,253951,1048573],[],85070717280646733874085316274221858887,127,1048574⟩),(unpack 96 0x19f0ff017c24f0bfab28649e05ab187bc2cb34314133450027d457e6c4001f83fe70200cb5220015105401540002930801490540c79733800007e0ffac080d09f9b0a8099b000448002240122c5002da5f402822820238840a79015787bcc3cb3cf59e005095489631e12792356216560a7eac4a095cd0c2be12b1421882084181f845840cac9c00607e09b01c151400af895268401f84dcd8801f84cd841278f78abc5ac0024f059ab0d802d504a1699a0824b12102918002837f3400153341048b341024b3a0054934100c7a847e682181e50404204430c78ad1801863c5624f9c001039108081d1000bea55e4824f19faa000fc103df29a2001fc9142031e2cc58404c58c4acfc2011015a40053d0004205945000579100af4100502000b14000b1210059a00b29f00013e1ff1ef8b080f3121090a3060a3d04147b0849bc052431ef80050c7a282a07be4fc018f043fc7b085fd8a31e7b00bf96147fe68362fe2178a4bf3800c0fc134102e124111f1ef040c7ce0003e181f85cd040818f99a088f890b34150bf1ef018f4d04a17e31e1180)⟩
private def x50 : Box := ⟨(72,⟨[71,127,191,1531,8191,9343,131071,253951,524287,770047],[],696899075571444552915093903913152175775453,140,770048⟩),(unpack 78 0x3dee13e02f831f58503f817c59b055092063c1ef7aa28055e13e15fab1079e337863c27e7c2a584cd04053cd0c02c5000902fcd80040043e18f04fcd8541ef04f831f3412925c501479eb057c43f5c200a7c0fc3fe68403be15f84fce86414b9a1480b141280e2829296f40005990803de59d080282000a7c03f0ffab00013ea2bf34204fe1ef1ff04fcd881463ff1a0902be5127cd0520a8a08018100055e07e0ffab08019f09f9a0d8059a124007e9a08003f4f816c027d1410050410050202bf48b2ce80512b9a001363341004d241902a28003f00f922031f3430b36268217e31e1419f9a12401f8c79e6c228945002ff201f8f79e6c405fa968b0d8151401458e68231e090cd0560a99a0aa463c5c7842c88b08288b0801f88900b36134200c795e70023e2c9b7893c7be7020a0c7dcd04120cd0e41437e49f3810070420007f1410079900007ef410007f180005e08000a0832057d008f8b21321511f24dbc49e3df380)⟩
private def x51 : Box := ⟨(73,⟨[71,127,191,1531,8191,9343,131071,253951,770047],[],1329232034308393213860145118824522019,121,770048⟩),(unpack 94 0xff8df923cd855a1fe0bf07be6861c27c0be4d0833e0b87fe0c217eb15b14101662860c3c7bccfcb1a0019c8405fa87b087f80be1ec001388424a8a00cf81ff0e082d007fc484d15787bc1ff3600607e136101173410bf05132105f5863c55e99a100905f9b1005890802cd0000f7ace08404084a026400027e2420013f34008f8a18f24f39a1893c2463c66c6482c508ea08a086e1061021021010d2400c420823a84584187f88b08088108043920031e16c2fe6845c851ef9b180ff0b142b140c7c504040240fc24f18f9f080882005031f73631062044a0945040544802403f4d8400c08402f84600057c58a1058b160018f0ff166c004fe33fb99d080959a08027f95ac0095114158a3d84903fcf81021c420a2280ab908a0895114102be262c401fe2c50802c500144cd0404001624200b34007bc2d85fcd06431f62a2c01ef11f54863e34005f8b1ef19a083de0be48c788fcd06c18f05f4a2805384f831f1809343fc0be8a094e13e22c20607e458404b8a085f82912105f241ef78a10098b08080abc47ca0c79c58493c7bc246302b9005f8a112a1f0201f83c80b900bf1a0)⟩
private def x52 : Box := ⟨(73,⟨[47,71,1531,8191,9343,131071,253951,388111],[],1298076499616029422602993323439837,111,388112⟩),(unpack 85 0x467c3fc0bf22cc0807fc50c509f07bee2820be24450c7fc1c50430581fa2c401388091e524f366700003f3d0409f0e890087c2c0fd36000c784fa3021831eaf8204abd05640f211496b00255e84056902849f02020029e826039000fe17e28b89088f82f867e431e8c083b2a28431e5a88a09403fd1430b01f8c7c60401fe359b08080003f44880ba89128c7c1fe4c784a0d41103084489ac2046109253506d25368004c2002c0fd340004f9e82003f3c84003f450005ae6100b1045584fb5000be03f1c0fc4c58c1ff10ff0c7bd8c52457df4004b7c10715e82017e3e0404200b880292f41005c44016100017ed1400bf0c78cfaadf8001f02e208223e3de49e4be26c600709f017de832703f0f6128c57c7b088f8c7823de7f082feca3d0417c24f61019cc0384f817cf419381f87b09462be3d8447c63c11f020bf1479085f8a5bd040579094047dec401fa4d400c3184042020)⟩
private def x53 : Box := ⟨(73,⟨[47,71,127,191,1531,8191,9343,131071,253951,524287],[],42535399205318498724116077958771545453,126,524288⟩),(unpack 86 0xff8af817e157ad51c1fe30f19f0ff02f849e17f58706f82fc13e07f063dc0fc36f99c205089200589081ef1b79e7cc6840871082a5140001fa62c401624206398004017e0ab8b08058a10063c0fe62840903f7a080b3141501121285a30000c781fccd000abc1feb163059d7c002cebd80063c07f31420901fbd040a448640b71c000c780fe6680a26c49f16002f891063d3420b25a6440be9164e042924d8047c3de5913412c51341169dea31e79e6df3e011f0b22642a23e3de489b016649e187ace042805fcc8823e2c916105f05a282a0c3c98b028bf9212788fcd8007e24f703f0b5e31f35a2063c4127caa841ef488af91610bf18fb148a105f945a2c520545000be128a08038211849e1630001624200324002fdc845044a88908c792ab468077cb18f0aaa0d8ef9b7863d23c61eaac016607e22c001f3427c05f15422cc0fc12fcd841ef59b127c6042fc517142905ac5042be1ef0b1409016284016244023880162cd0067d402bf18119c398091e31ee13e05f187ce8061e33e2be093d66c0384f80be4d02433e1fe02f934148f7e87f817d1a0)⟩
private def x54 : Box := ⟨(73,⟨[47,71,127,191,1531,8191,9343,131071,507901],[],162259661056107567026716502384569,108,507902⟩),(unpack 73 0x2be05f849eb34718f157bc796bc9df2b5e32af027c127d8cfd50ca2479a15828734215f9054584a0460418f093c17e630050926842802fe68207e00f7c7040be0450450264013e05458407e0450430720880e21281120928b4581201fd914102da28018f01f8b1d50c95819a0850714190a3e0087d62af2466c05848cd04485d9a08c78f7922c58063d413e5a2802fea0f3c61e3de17f56300b3344007bdf674607e5877db1612a423e7a00084040038c10402a64400324050114000dc80a02282703720802e2100b1200157acc60017e031e59a105a43343005f90f7c5080b6f41017c93c806fe02fa178f7cc7000a7900f78929e6c2b6248a000be4914005fa8b450009f017cb9a2009f049f73410f78515f98c0002cc804858a0003f08a1028890010810007c0ff02fc59b0803f08a0831e55bd0015f03deb140027c05f2241615f02fcb160)⟩
private def x55 : Box := ⟨(73,⟨[47,127,191,8191,9343,131071,253951,434803],[],324519214695107034602417963051357,109,434804⟩),(unpack 57 0x384f82c510530f2178c7bc7005903dfb34202c8f7ecd8c0a7b080c61010808067c1431e9a20c1463e286053d08184e2090a3d81c20dc84ab12f410593c84a4b9e820a6a0813e5350020710a827c1ef24f7c00642f2af48f518f9e01c0cafe0c6185790830b14003f3897a0830b14118f0c2c680724fa0382628013fa0b8b000c79673c104aa2c402bd803fc0afa00a55e36f18f79d080f79e7957c8ce081562ff1401ef031e2a682b62463d162d0ff507b08c0fc1e820984105404504638304007fa83d08040183984287c00607e11605384f855e8d08171c84007e97b102d5e80016101811c42a17e031ef40)⟩
private def x56 : Box := ⟨(72,⟨[31,47,71,1531,9343,131071,262111,776221],[],10141210831607926522158149672807,104,776222⟩),(unpack 81 0x79e03f093e4dbe30609f1457cf6100fc07fbd84009f7a0242df1ef57d0d80fc43f27b1805840061710240dfabd86c057d5e84901fed6107fa86d80480ff3d845027da821409f7c0000fc89125431e5c50e407e5957a2c65091ef8c10028118080040021009c420903f7c0280d1652826280503d00a0d41081c401012231411210a1e40005221029120328228217e50b8c02405ec200b88440c410101448f7a2c320ea8a2240863e308292d401413340141e4400b880425a8205690815b400060422097a0140f4114112100b140283484507a0140c9b0860760c2021101c420be097a0145b506c25ac290ad41141ec2146a0009f15e8403772000f5c8320b6f412893c4c58492ade840b27a108184002610054b580509f5b58402c20518fb24f40)⟩
private def x57 : Box := ⟨(70,⟨[31,47,71,127,191,9343,524221,524287,3135487,4194271],[],21778073381167443569840273083373041886491,135,4194272⟩),(unpack 66 0xabc19f54f24f26ace00a082301418c130792102a5e400a94481460f20043080136b16101ce0842af48dbd6e34002bc8402c50024abcf3cc7c07f5470147bc93e68450c7964d00031eb3142144bd080400a6b0049e2cb34103de4ac5800b649f1600298f7c5800a79080af41015e40a1368b080a31f141025f02056a080801231e59a0816c93cabe6c201463e682040e4822d258a0ac54a282485450448a8e00292795fa17b37cd60447c165140149b450920b8b0940c7a6282052e68000e084485448004202024518f268229364d04a0b8b0840e202ca55f24d84dbca91ef0ffa6c45094589614f4114114000e4101081081012fd95237e8f0367927879e9de3df0fedae08abe41ef50c7cd8428d40)⟩
private def x58 : Box := ⟨(71,⟨[31,71,127,191,1531,131071,524221,524287,1756483],[],1329228095733688995096340966246799909,121,1756484⟩),(unpack 89 0x7f8f3c7bc2fd670c0a3f23fe31eb366050f79a6940e54484026e41063c02fbd001a55f2aaa20a13120015334100302000f78a66841579618f05f9c001c3021500c785fc50140c8902874a244021021c40006042340c1044960bf140029ec2056a0014f41905f03c840a790da43de57c05830f0f78a0fcf9120af4204abe040a7a0140f2102b48408c21053600a0f7ae6303250d60285ca6820511f98a08005f890140f20905b7a0840dc820461000ff863c62c4072c488057a000c5c824ad8f4004abc85425a800d19f149840117f8d0004e400063ce30403390c042053c800ad2105abd8027c0d81010006e4000afaa282d009f03f8a09a0c3c27c0fe70002a2840060820007f34000dc820569080af4004abd8005790002e21500ff3d84b027dac2056a0a81a80007eb18f8c0003f0f7ca28605979004f85abd8807e0d4002b506c15b40007f2d6000c7962804fe061f2b140)⟩
private def x59 : Box := ⟨(71,⟨[31,47,127,1531,9343,131071,524221,524287,1735807],[],42535298775028157843782150547056324321,126,1735808⟩),(unpack 53 0x27cdbc3de79b280a3ff334300f2100c781fbd840a4484057b00043f233420027ed668807e079e13f71c307f801fbd88106821481516000b141501161010080dc82020000fde84081c100406e200af82566c42039c90804acd0802a740a026680501c6004e03920a407e031f3610059a0a804d04040004fac504001fa682016283231e16b1800027d628200c784facf00004fdad58000ff98a084f803fdec012a3de6de85f3e100df8927c58806200027da802be136b18201080af2001f84bd84057c0001fc9140007e31e94604147a000f78b140)⟩
private def x60 : Box := ⟨(72,⟨[31,47,71,127,191,1531,9343,131071,524221,524287],[],332307213122286549437541007478729383,119,524288⟩),(unpack 84 0x3de10fdf253e1ff589030f2c6688007f243f7180018f0f7ac506c2a514319f5055e1fefe108737408080003f7a1808012da000e41103084206e404856c005863d6280055e30f959a0a80f2002f80fca009f89082f890c7a2c20284fc504043e03f8a08057c0fdf40510f82af1d51d42c63e628431e136b1622802fe2c6010412463ca1df8f00005f8c100af4104abd0002c5043431910000bef61025f022061024151620082100800420052201411810108080136b14104dac68003e900fc44852a58c7a2823de9558c7987c68147be40c7da6c44aac63d161149b4500950f41041c420597c007bd42be2e6802809f448050448093e4207be30217e31e058a09218f0f7ac504256b14258597a08a0f800f7924ff6b1c03bf18f06cf523f09fac10f78bfa805fc5802fe0f7ad79878674605f83de49eb161058c7ac502c0be25e8290a7b0814f2148515f7d0017eb127966c207e03d0463c0fc4dbf012058a02c0abd427e6832b03deb160)⟩
private def x61 : Box := ⟨(71,⟨[31,71,127,191,1531,9343,131071,262111,770047,1048573],[],5444519503030200524674895733408775438487,133,1048574⟩),(unpack 86 0xf784ef509fab181b7961aa31206fd62821ef282be8b09249e2af03f7e1058c78bd802c31e31800abc53ffb18f9d0803fe1922821f067cb3620a26300007e3c86400fedec0043e3cf19f2d58c127a81ef9a0000fc890c800fee2c001fe49e318f9d000800d05f8a00c7827f00bf3412809f22829007eb8a0812b12109f02a28203f03d84040b5ee5e187c6fa47cb37ad611631e2c9344481ec4283c800171085089002f920afbd8418f521f07fbf04003f7910900fde820a3c48402c4804803f8a0093d6437e4708a34891002e22000fdec0a031f2f405026246031e95890d8ff859468420720025447e2c416b2f80015141009c4050abee5f80486b101184004610828f201641bf127cd04141fe31f161000fe6284001fcc50412759a0c8149909404d04504cd00001fccd012148a10b21ec0a9b0f410b215f7a08283fdf0200b908003f7a08018100003f8a00f78c7927936b1605b094500036f959a000589000c3020003f112050063e6682021240dfac5044a86fd1c0)⟩
private def x62 : Box := ⟨(71,⟨[31,127,191,1531,9343,131071,262111,524287,770047,1163263],[],44601507962530508319694202915282181090864709,146,1163264⟩),(unpack 62 0x243de007f543b18f030f36f91ab2813631eb54701bf013eab102f804f912000ff0b360008208165e8033e02dce046024c00143fc93eac806140800234880001ff560000bfbab1003de13e49f361025628202bc841071001c70800166cc3eb060be02282009f2c48000e484008e440003241002d5000166b02009ab080c291005f80b140902863e6c250134100490404200a17f5404d803f18f1ef9d026c0f796684149b8c08058b0808404031e2963de736258a4c5049058a0860820810810802488545827c9a02c2463c6742485b4d054908b08288b0804100b2063d73404d82af2927d5064b6114017f3cf2953cc1e55f3581905fb045042922bf1810013f1405241340)⟩
private def x63 : Box := ⟨(72,⟨[31,71,127,191,1531,9343,131071,262111,524287,770047],[],2722262347671735532461952634086216837853,132,770048⟩),(unpack 54 0x55e09f02f83de23f56401f807c91278a31f34311f00ff8c7acd0c0be173161015e4005f0fa1ef9b101f825f0202bc8005f128b004f82f81e801413e7a04960cfac600b01f818f9a10504c8d203dee3345026d6704025668204fe24f2aac201fe92cd0c12a8a09229140187ac07e31e3df1c10256282245450048a8a02808a100410001c1009007f71601459c508057a05824628290545065615f0028224049e903dee33a011f1ef012facd049049fa33620a2628055e018f359b12c81e82283c840401ef0b199d092151415243d84147a080814488a01210dbee70223e0127acd0417e0c3c3deb360)⟩
private def x64 : Box := ⟨(73,⟨[31,47,71,127,191,1531,9343,131071,262111,524287],[],166153923514501803170081532428607853,118,524288⟩),(unpack 71 0x6fc23e1b7a91fd521603f13141245ac5042fc7bc63d45c5040bf721e822556fc1005c8001f057c17e18788fad59801f848afd59049e2957973601b79612781fce0418f05890001f88b0c801f91203cf42f0436f04fd60447cc3cdbc4ef15780feb0000fc18f05fce14027ec4bf1600916282013880057c18b10080007e790001fadec0007e3d0004f817cb9b0801f831f182504dc50804720581662429063c58a08a5a62c2053d04044020010028c7ae280027c0be0afcd8240ff02f855f3a2003f2e2c431e1258a080af21015e48022143480507900088040020015e8200e280016280122c484057901409f1f036007e7b0a401f9e40027c17cb5e3de23f3a0187857c23e293fd58818f04f859b105491400a0c7cc488297314052e431ef802c13e05f268006fc30f523f9a09603f262801ef07faa785f90bc67c0027c0be264031e61e1bf08f95360)⟩
private def x65 : Box := ⟨(73,⟨[31,47,71,1531,9343,131071,262111,388111],[],5070611948228898690503505609437,103,388112⟩),(unpack 56 0x41fe0bf1146007e1142021a046162c506415f3abd0831e0ff1ef56c01413e350001f9231f140504bd00046811015a62840ab7b0018f48f7ac506c1463d141482dc7016da4bd0003e027c0be450d7a03f1f04480fec6fdf80a97063df036052f6249657b1028f81011c42021011021054a300283d8804202000e4049657a0aa41ec2143d840390000fc7a1008dc42141feda0301388404ca2033104042020013104041238a55f18200314205f026240060c08553618f3d805fe4abc2927c60004f817cf41b027c0be3def80083fcdbc2fcc3dfc0107f85f8fc0)⟩
private def x66 : Box := ⟨(70,⟨[31,1531,8191,9343,131071,524287,770047,776221,1163263],[],44601505745792900147138582336417596993924337,146,1163264⟩),(unpack 70 0x504c8ca2be2d3343b027c527080a134000a9900054d8c02a640a04a682502556000692080481014099b10a0b9d0a8099a0a40a5582c02cd85202682280ff4580092cd0805b4e840266c202101000b69a0802cd040266c202101001fe247bd66c204f8518f4e840166840072610108082c02cd84a04504031e13e59a005f9278c7861e1ef59b0831f224f5ace047bc0ff48b3444816284285c58640a8b05941141481ec2283d04280ff8b02c29878df957ce840027e684000fe28200322005813f3c04807e0c7c58850458050b8b0c80b142001feb321016b3400030200c7827ca21f30f9c0920a2bf3420a063c3fe7416281ef15f9b094013f1422400fe2c41407f9cd0000c0864003f8a00a009f9a02891140)⟩
private def x67 : Box := ⟨(70,⟨[31,71,1531,8191,9343,131071,770047,776221,1048573],[],5444519232432373407816852810482944154491,133,1048574⟩),(unpack 68 0x3f4c8861e1fe51cf9278f7cd90001fc49001711004f95e42020004f9624202bc80017108027cb121055bd800903f8a08054c8427c0c7a916001207f34000f781f863e68a001fbd080579000589002c0fd14202ba2441202fc5040400262000ae9a10157c80bf340009c80063c03fb8c080b3734305927817e6c01207e7a0007f8714000f781f863e68204d96a863de029ea82902be2cd8450b8c000a8900058a0003de07e61e31f5400027ee3060220100080057908058a00007f31410007f336007bc0fc927fb9d08b037eb341900f787f987cd8ca1613f1422c481fc50848579a000a890c8151e02c240fe6c201532190153e028584fc504b0903f9b080599a0a8063c27d3412826242020280c784fa682280c784faac0ab4863d160)⟩
private def x68 : Box := ⟨(69,⟨[31,71,1531,9343,131071,770047,1048447,1048573,3104887],[],2787593881649603955899462317868566002848209,142,3104888⟩),(unpack 81 0x1fa646018f08facd8893c4863d62c60f7857c3fcc93e28602bd080fc017ef430a1e4003f06b005f81f835806fc093d5ec2020009f03f3d0804207e06b0000fedec407e03d80057901609f03f0dfc508480fedf002407eb8b10af85262c40ff02c5806fc3fc0b14101f8262c5236cb1a00100507be62c22be01ef58a080b3142b242c5849088a0480b1212a4228202a24206240840400f782be1fe649f34300b14203f011f05fc5880400be00bf7a0d82f80bf3f0057c0dbc7bd6302053c80013e07e8a100840fc12f60000fee2c407e00bf468002fe58a01604f81f86fe6842403fb8c00900fc93ee6c41fe141df99b115784f80bf967002be13e02cd8407e0b99c128129a0802cd0404000b3200a14f8c7ccd843fc018f59a0803deb734224f07bc0c7ace843084902c3de24b3422a422821020420acc8b01563fe4a7820a6270031eb213f8dfa2c40d17102547bc0ff2af8b113601fbd805013ef611224f03f7e0018f2a6280007f229fb9b02813140)⟩
private def x69 : Box := ⟨(70,⟨[31,1531,9343,131071,388111,524287,770047,1048447,1163263],[],2854497322562410360021499598173115875923957739,152,1163264⟩),(unpack 66 0x580fc4d0c28ff87f831f3410432044019458412a8a0a801ff1610013f14000ca2c20954505400ff8a09401ff1c01579220c7ce0d52031f734300b141018a042009f545807bd522e383231e058c08a089085027c9c00c78a2e6682b04acd845026840312410289a000c490402244200b8e88017e1ef02cd04583de59a08f7920c7966c249f62a46fe3400a2be5cd0410408805450438382084807f141028990a804c84a07fc63c27d3a00a48afc60093cabc92bf13cf18f9e085f8c78f781ff2cd049b3493d668249e28631f73620c780cc60890a8a106083085089083029100508a08308208088108144c80b12b14150c7c847041841841444840064401ef01b99b0831e2e5668325851ef9b094909b08144d0402a6420013e07f520)⟩
private def x70 : Box := ⟨(71,⟨[31,71,1531,9343,131071,388111,524287,770047,1048447],[],174224839870202297813586842760657931345363,138,1048448⟩),(unpack 68 0x1ef10ff05f9363003f09a1819f03f2463e68003f0007e99100463c47e66c62493ca31f16004adc5096569184141122063d6c27c8b00013e59a08480fc990892d62c402a28018f15371e10100219c44046720804811029314110104101f923e80003f448404682081f8089080800868200219c420434100907b0810e210110405031e4c5041658a092031440a04fbd002813ef400a112201852211a017c27e6820c2c480c28f4105f004fbd041207ef200a1332130a22820be004fc504061820007bec2fd668231e157920be6df3812831e26684292458560a8c002c59a081463c9b0816d1805b1a98a0007c18f04f817c9a0c831e07e13412af1221ef4d8847c7bc2863d341145927cce00143fc31e9a0962a6282482c5042923bf1c0)⟩
private def x71 : Box := ⟨(66,⟨[47,71,9343,776221,1048447,1048573,3135487,33554167,260046847],[],187072210314698923490813795934617929824167557585031,168,260046848⟩),(unpack 47 0xa930f097c7be7c7201ef58e1001810808000644201534002899281529b000a956000598b004f815140305228217e0a458142c69a2242ad34407bc09f0c7ace054908b0808018f007f237e23f56212153420030200a09a08b0b1601200fc3fe6c0015f2dcd040166420203282beb8b10027cb1200863cb98c0824b1c028922c2280ff4ce0162429b112156aa100a918fac018a0afae6c4004f9664012c4ce040166c0051321305228217e0ab8d02c242ab080a95484c0a4d042fc0a3df73a0)⟩
private def x72 : Box := ⟨(69,⟨[31,47,71,9343,131071,776221,1048447,1048573,3135487],[],87112309975154312718059908018049531158319,137,3135488⟩),(unpack 88 0x1f932248a3de2feb9b24ac07e2bf26c801f2a418f450831e0a8a18a171420100080b0a8b0850b9a0808018f054d82c7bc5187a3825b098a10b20f7a3020153202e416682145a6820202a4f3c4be3de9b0a80c79ae68818f16299b2122ae34048a26461473cf29f9ac0812783de23eb5410495341005c800526682016280e49431f1610bf142beb8f0805890162463cb54201657542005fcb34000502100302072450c7ce08206e430901fbd00042053c8001710a8027de8017e282beb9f0802cc8013659a0884863e30230ad4105f0350404051244845124d00a2cc9a08a2cc49f5a0280c79aeac054831ef41b0a31e7b0940f221493d0448a8a08028100a25140004f962840233e78208b604fa2820200a58c7c508918f29160502624451698a0831e24f4966c20c3e6d46df3a1000fd12106fc903f4700a031e99a00027c17de44002fbd000f7827c17dec0283fe463d16102ca2820c7942af8c0890f61011c42012080a31e5a5140)⟩
private def x73 : Box := ⟨(70,⟨[31,47,71,1531,9343,131071,776221,1048447,1048573],[],42535321170829683800746014630465325547,126,1048574⟩),(unpack 65 0x10bc0fc93ca7f261f3a45827ca37e8b09203f057e2c21463c0ff8b0c80b12109f50b450416af42009c416031eafa00a08fcc50c01f92f41018f357a082ade82a031f2f61015ec200b884a49a82056a0808404161ef01f93fca2c80a979081f81a420200903fb458815c7bcbfe300021f754d0401917f9b08005f8902431e10fac58b409dc84b6013ef624a83c8c00c100506f409283d04a07a08a0f204a82244281c5024a08a09408a08208202c027df02001fbc844803f8a00c7850dfa284b147bc57df4248a792013f603f1ef7b0013f601f8f7c5801bf15df412287a0941fe1ec0b147bc57d1811404fbc8429613f14024f9581f8df9f00013e05f7a08b15e83614d60093c0fc95cd04cfcb09f53cf18f8c087f851e4001f)⟩
private def x74 : Box := ⟨(70,⟨[31,47,1531,9343,131071,388111,1048447,1048573,1163263],[],348449500391359119023211370028035291681681,139,1163264⟩),(unpack 77 0x4f817c9a22cd03f230448c795781fd90fc7015249e70c7c606c0331624831eb58b102b5142029a244053450414b99a084f816b36100a99000a69a0006830818f251c014918f458804c60402c48401668005b4584014081216b1415496458429231f161016e2c2006040003f5c588013e58908591ef15f7d00013eb1210b1ef17d102b5e8200b888057908018100058900495e8202bc88017100018100abc57e62927ce0c002fa64616598c18088024080012440012082020011c82022005c400060400c7827c93c59b087f818f2cc688144508044013880014081404488a098a014099a000fc4914101516150114205262800a266802402fc504284480060c885656d24f458047c49e25f147be70121c524f9c10cf87fc10e4c40be0266400706442a9b063d16017f930f0f3ca49f3a0)⟩
private def x75 : Box := ⟨(72,⟨[31,47,71,1531,8191,9343,131071,524287,776221],[],166153915256492874201897974275019129,118,776222⟩),(unpack 86 0xc3c6fc17f4acd8d449e1fe0bf136500f818f03f24c3e6c8507f928b12831e03fe3041201fc68401fe1cd0145813f14158900fe682051321902936001514116027e2c02af127a8afae340157a8df817e49f3412e431e05f8b112ab22c0256c8a01879b78abe4418f9c085f92795787bc2cd0418f1ef59579668255e9b28f7863e6c418f2c83fdf0248a7a0850f400f796457ecc3e34258b28a0891463e2c2300c080584f817c7be2c2127c81f8c791c11ef063c07f28d0940ff4a2c52007e19f8b0941b161901e2c250224401628020398404000a08201040031e13e05f4504581f88b08f7831ea1fe450522ade80063c27c17c8a08b03f116124f07bd43fc8a0a451e4200b98400c0880fc07b00085407b002be08f95362007e25363292787fa47bd1631228afc60c001fc508053890005399028013f14228027e2c228132200399048a09b014009f9b00501ff181000fdf40063cb68a08501ff182010a825e80004fbe04017208003f8a00b09f2be04287a0001f8890157849e20cfccd8417c93cabc3de6ccd0004f80be31f160093c3fc0bf54d84584f80bf140)⟩
private def x76 : Box := ⟨(72,⟨[31,71,1531,8191,9343,131071,388111,524287,770047],[],1361132859721881050154266099337924678739,131,770048⟩),(unpack 76 0x93cc57c11f54d8c18f09f017c9a1850ff063c7be68407f8a18f4d10001fc4885079009003f9a0031e00fd73422c01fa2c2146fcd2af9c0018f007ebab0003f02bf33420070424800fe2824800fe6c1231e19f81ff1a0001feb3419031e07fa70252c09f8b096490f80fe742051e68221f003f18f4f0810248009f02a68001f822821ef01f81fe31f1c02cb217f8b0922847e28200fc0ff4589c06e400027c3fe283600fc98a114793c800fe419f5a242014c511417316000b140901624250911f8a08080042021005c4005f01f807c10ff02fc9b0957857e13e02f9b7ce8433e09af26354818f5cd0463c52d3341583de92cd8455929b10144d08016640022010000c8800a268200522200a9908009f2d484092ce8001552005f0c785ccd0004739108058908148a100ce81010802810091457e2c20481fc5080903f8b0807bd4738001207f360)⟩
private def x77 : Box := ⟨(73,⟨[31,47,71,1531,8191,9343,131071,388111,524287],[],83077064655700768079416589726188739,117,524288⟩),(unpack 77 0xcf93f847ea31f336402f80feda43e1df2a6c65315f08f9b78f3e74801f009f02fa28407fc27c0be31f18150027e28431e007e98a002f813121029120b013e05f1ef8c0004f817d142009f02fa2c3200fcabc3df1a1301204404ac5094248b1801810008800c080006440053d040171000c7a56380503c82c04f817d160021fe17e83e49f1e1009f05f22c3200fc24f8c0b809022285cc5080fc2e5f0202bc85407a100842879000842844807bca157dcc7002071080af2100dcc4021010063c25f8052af315f08f9382004f817e2842c13e05f8b0a891142b0509f4504a4971619016284502300902c7002fc1489082fcb518f4682c0c784f817e2c007bc43fc2fcabe342063c13e0be8b0c818f03f22c20522465124488512f8002a6282b02c5049058b080418404018f07bd43fd14100e205b031f2f6028f798af847d160690f83be959c0862be08faa74224f087f817f1c0)⟩
private def x78 : Box := ⟨(74,⟨[31,47,71,1531,8191,9343,131071,388111],[],158457227922303562894782036797,98,388112⟩),(unpack 77 0xff96f84a7e47bee288715f255e88084f84518ad0ff1141011c4416a7b0806e4200fc1e4002101005a9e8202bd08097b0006e41010157a86fc1ffb8a0a405e445243bef6100fc35080620a81a800ff01f8de01521ef7b08af813e56b0803f1b0203181601f88a10709f24f2c5880b88218b2927c8f7cd00b190c7be056953500099dc8004e720d8593d066c29f4028224401fe3de58b0804e219053d802a4f61009c4000fc22821c0c08801f8f78c63e2c4007f2d40003f3501458df40900fc7a0aa41e8217e2879082fcab3f8000fc790c863c07e3d80130e42021c800427c7b0801f8f41011cc40be03c80047108084063001fe4abd05409f0f42003f350409f15ac0007e6a086130824e2be53d04a30ff350003e71bf08bfca30200bf54486415f08faa3000518f98908f789fc47ea31f3180)⟩
private def x79 : Box := ⟨(74,⟨[31,47,71,127,191,1531,9343,131071,262111],[],316914063317423096834522947219,99,262112⟩),(unpack 72 0x22f863c25f563f9d2017c1bf0a4ff1632c00fe2841463cabd318300dc8202bc8811984125157adec00ab7b1002e2104dac50005790816b1400bf0a6a02849e8120f7879e03f9b104927a479b781fce8c057a0006f0414a8c3cf3c49f1a1015e82245791015ac049e4ad5f400112200b1410059a080881000b312100b3340284a28202a2420b655e3df16018f00fc6b009fc3bea8f3545f9e300fc03f12f41015e4217e3de31e15ec004f817c1ef11f9b1a17820c3c27e705631e0c3d233434d807e31e3df1c02c831e3df71404d855e524f9a0c96c3c802fc01ef59a0c82fd83d0005448c2fc067ed628405f172f4009f05f06a00098412057a02813e1b78c7c604abc01fa1798fdc78520e31432403fb7b00a0f2024f483dee31a0057c23e293fcd8804f858b1028f2004abc88292f2050350004f817c8a0037e187a91fc50401f879001fe0bf0634001f)⟩
private def x80 : Box := ⟨(74,⟨[47,71,127,191,1531,8191,9343,131071,253951],[],81129990263574146839643321232019,107,253952⟩),(unpack 63 0xdfcb7c9347be68e12af0917f9b202fc130e21518f07f9278f8023f0f7836f511f9b102a5142092a285201ff58a1807fcf60c860171080fc0f141141e42a097a000c610100345e0840b37d080270200063cde70001ef77f0141ac12a07a012780f7abf0024a8a0840e217286b011f88f81578c782fcd8c0be588a100be4b5040fc0d20017d2224372290f87be3400bf05f07a0808e2002f80c7ca68437e1528b092787f8a6c504a12f42180b88c10720808540d400430803018205815e829707a08a63484298f40017d219f7d013616282a07f855e31f14102f813e3d0402720027c0fe05f01f807c63cc7c9fc3be1acd8923fe2be11f1668230f9d0ff16380b1ff1bf0b140)⟩
private def x81 : Box := ⟨(74,⟨[31,47,71,127,191,8191,9343,131071,195967],[],1267654620888620281248771752023,101,195968⟩),(unpack 50 0x16f868f7ccd9407e01f027c2be040579085f863c61e33eaf8003fc0c9fe6c200fc0c785fcd0ec0c3cdbe466c8509448640b71412826282031e2c5842c0bf8b0814f404987831e3deb1c05807e49e55f3180482af2927cd056e40c7bd000457f316200cf98c190007f2fa005abd8000fc63cdec000a242a069005f807fd62800abc4efb39c08bf80c3c7bce6c205f0228121bf061ea47f344283fc266c4007e2282022040007e07fc5042c03f8a102f964927c5040be48f80504bd00a09f171415013e3d0400fc7a0808e202827c0afc502d42be262c25027c7a0801f8f410119f97c082f81dbd040be0d80)⟩
private def x82 : Box := ⟨(70,⟨[47,71,8191,9343,195967,253951,776221,1048573],[],2658456357113857532754718422157981937,122,1048574⟩),(unpack 72 0x63d44bc50417c7bc3fd27fe24f8b18af940dfbd0c412f429b057a0814f21482bd000fc0d219296d415096a0952350007e013ef63043080003f7a1050890080e200007f1419016241613e03defa2481f86b08b61ec32287b0240fc1e82481f8458091571c2104ec50c31e0b712214348090af410c0b90802f8d60015e82a06a0063c0b7323240c7ac70050790122d628208f8538b1005f91ec000604402bc81448f409053c865458c7bd080b2f211a13984042020289690815a80013411401710008001711005f95ec0017e2c580007e4504018c900003f94d801ef09f50bfbd84b147bde8419f480bef61501bd08507a0280de82301730808540d6018f19f480bef414b86b08a63484298f40)⟩
private def x83 : Box := ⟨(71,⟨[71,8191,9343,195967,253951,388111,524287,770047],[],10889047510888906204194203231255067045673,134,770048⟩),(unpack 80 0xb1303df1830ea4c50814450c301811827c0fc5a28403f1722ff14204abc84914f41027d46b004f8151210ff03f1218f8a0827c2dbd8463c07e25ec2106108082407e0c7dbe01207e2d1405884f8450521fe07e11419283d043fd417e18f3d0407e24f2100fc93f01418f21047c27c23de8e0862102014322441427c7b0007f847341010910a811f09f1360062dc50405a70411a13a00751314149421f458cabc37e2262c4a21f0c3cabe6304503c880a7900a4b580a0ff131440291220534800fc24f1c63e30402bd0004c20007e4bd0405790001f9a8202103f486a0009f58f7ac5840a448804c200ff0518f450005790cac18f57c00380fc63e28802f83c88283def4218f141ef7b0814f20050ff6e005935000579001951415013e3d0014cb9b0a823e09f22c2017e07e7b00a4ff23f04097b1008004202015222820be1c4488a1ad14002fc9c3de67f1c0)⟩
private def x84 : Box := ⟨(72,⟨[47,71,8191,9343,195967,253951,388111,524287],[],664615579324091375717491986682615673,120,524288⟩),(unpack 72 0xfa0b14501f863dc162c618f5958f7a38207f920be8b19a030431481efb8c0a4a368401f8d41010080e2128112012162840a6a004859b0009f29ec3a01f87b09c25e82a03d09407f8f61003f3bd80a90fa0027c55c58403f07a08e0dc82a18790956622c001f1643c50417c038912e418f0c5802ff721ef0c604955914191457d6f612d897b082bf22bd84287e01c4c208a047410429289082f8c3c1ef946840b8e400c2208493a88a08a60c7a28016444892288a08a251400bf59445041068100611c444847b082a5f00a598f800c23888908f61054bd014b31f0030840855660f7a2c0130410c084104084089650714050c7849e78b0010e2150c3d8008710a861ec071308208611c42a598f40)⟩
private def x85 : Box := ⟨(73,⟨[47,71,8191,9343,195967,253951,388111],[],1267656034431697478132190931079,101,388112⟩),(unpack 46 0x1a0b6f25685b7c228089080a7141092bc488005f79085f807fb504007ed214801fbd0142e5e8008390818af4001000af424851ff7a00c05c40a307b18088a30c78cfbe80042512ef4002318404004630808003e370af420c2bd0408710810dc42a18f12f4051b87a08131cc202390404720808e2152c1ef7b0342dbd06da15e825187a08098820a69085f8a1fe6d108184005f06c00c78cf8ff8b6f40)⟩
private def x86 : Box := ⟨(74,⟨[47,71,127,191,8191,9343,195967,253951],[],79228706290751062781143939273,97,253952⟩),(unpack 73 0x3067d628825f0d58c20239c8229279082f818f936f7d080d88005ac50c040020501e8030b05f8a20c78455e61f68d0020e4051893f4fe0044bd007bc6160bf3452c0f7aa6c217e1563de9c09408f927863e70c43e005f98c18063cb16007f816303250c7adec015f02927ce0a4a0f78c7dc58003f04500097c080af2100b140005f8c7a302005f94504005f94d8000bf731410017ee66c02818f7c0002fc63dec2005f9790800bf31402a4132151ef90dbc31e9c00c210401842082548448552157ea300b0898a0007c1833eb18150347be70418f00e6c4ab01ef99c0850f14000599080824018f59a2141617f364002910008430f063c87d6300a02282018f319f8a000589080a31f1402c813410f7ac8b8d01408a04a811414ad833efc092bf0419f24f9e09740f341b340e6825185cd085184d824a71180)⟩
private def x87 : Box := ⟨(70,⟨[71,1531,9343,253951,388111,524221,524287,770047],[],5444520380527367101578840735662997656359,133,770048⟩),(unpack 54 0x120831f1421525c58417c248a087f80c7aa2862df96be50bc7bd67464893d46fdec0049e17ea8a04857e11f18f03f8b09419f93d0001f879180840fc0d6003f04bc8427c0af41903f00ff7c08082401f8f60509f0af968a00c79433f3673f1c105f0b9450ec143ff18119c1410403f09f59ec200fd27a08929e800951bf8a100382180a8909207eb22c402bd04017100a23e90f7c60402c48543fc917f2300000fe2c20200030410003f9a00142bf141386fcd09f8e102082100448854584f863d3412411f28f7ce0400be5cd0801668005266c207e02240a03c865407f9e82003f3c840a7900671d0160be123ff160)⟩
private def x88 : Box := ⟨(71,⟨[47,71,1531,9343,253951,388111,524221,524287],[],332307583673186511698903462484966359,119,524288⟩),(unpack 95 0x7417e451803e9083de23f1621ef18f54ad1610bf515f2c8a1803f0f61704bd8009f148a114067d141012805890003f031f33405027c3d0008c20103fc31e7f014057ee28424f0ff0abc27d63c800604000fc1320021c40a04f87904800fd142282628448b2cd89431eb262c2254d8c08080054cc82ca0f402813341b2857c45000be248a080be48afa3402a479088f863d497b09215e82027ca2bef600e05f24f458c04710a871ef3d8004710a871e800418f0bf8a182a5122140cfa28230f0dbc7bc51c304ba2820a3d0404005aa6820522820205093c8017e40c7914105fa83d85448f40011b888152f40504bd00002fc48541617f1400c78e05f450831f219f13f08507bc3fdf80013a8806720802e21482dc604042050bf450416a8a0a825140029e80ab182ff1820a922449b148a08b25a28202a28201628200522118f1251ef8b005fd863d44504a044841528b080b71c01213d842a4f4105f01e441497b002fc55be054031ef800302fbd06431e702fbe000c17cf4190c79c17cf80)⟩
private def x89 : Box := ⟨(72,⟨[47,71,1531,9343,253951,262111,388111,524287],[],166154108790305214342636570178220669,118,524288⟩),(unpack 51 0x1a25f0efadc50c3de6d08fac588b1817d14258a4c5056037eb16200d6240a009f18f8b21415f3bd00a15f1de809003f458803fc34d0405f87bc31eb3420ff0a266c803f127c0802e4001f813343281120480b32008102004f8b2c6883de07e0c7ca384020005c82143d0003f07a0027c58b38100fc1140005fb3d0001408126be21f1e781fdce84057c759a0054914105f48224495168a0047e5418f450450ff2514159491bf8e002705fa2c201208401204490a45015608a0002810ad8c7833e2af8b00abc3fe17f5b8b0819f08f962c2062c584024085463c7bd6228070ff85fcb14130f1867c23eb1c0)⟩
private def x90 : Box := ⟨(73,⟨[47,71,1531,9343,253951,262111,388111],[],316914416703647457103907917187,99,388112⟩),(unpack 77 0x2414fdabd11219f2b58c315b4424ad61018801fe14da820163080d210bf05b0a82d801318860d4d409146a000a88541ad81c231c880ca7a08915e82a03e040420060412147a09449ec0023904147a00c0b084905a82482dc02847f231ef631c2fe55eaf830e05f97c080af201ef00be31e7c00017cf420104815ec32b60c78cfbf0093ce0bf987ac710a044880241040a4482438b141014a282125b8a0a81316100b1410100f7c80c7ac586e41467e282515f24f142007e1e8220620d85f83504a0d214a83d0052463de340005f2286020010282c2fe2852054480a24fa05802fa284283c8247bec163032284504b22f62801823eaf61009c82103880a57e23f918f7b100fc3d08fabd841817cf41011c42a31f61279ec001f)⟩
private def x91 : Box := ⟨(74,⟨[47,71,127,191,1531,9343,253951,262111],[],19807202078736176936416371469,95,262112⟩),(unpack 66 0x7be18f07fe630801f344be08057a100af6101512102da28828c7893edf00056a0808404005b1ef8d088f815f052057a1008002c4800be25a8402f8b410a350005f12f6003f09b7a082fc5b506c25b80a04c584204080702e4151c4c6046088200b067d62842c19f58b09b7817f0d6708b00be4cd1005acc856043eb141140afa284001fbd08057c07ef8000af80fe300004fbd84003f7908003f8a00a099a012067d62c0a904586451b14000bf07bd66c8005f134002417e2c0005f2281200be458404000bf166820820425a92f800063d6280a2c19f24f9b082479b0802fc19b100a4d8000c0805833eb14151bfac19f24f9b0819f48f3610e0bf066c461e1ca1ef9d00087020)⟩
private def x92 : Box := ⟨(75,⟨[31,127,191,1531,8191,9343,106783],[],2417867450349492114087931,82,106784⟩),(unpack 76 0x146b1e8a00b8881a2e40000fde42160be7a2852d0404c401526a0814f601205fb79191f83de31e0bed6002b484057a004817ee28007bc47c17cfa30956a180b9c82020106a200956e048a3508027d6de82007e97a0815b4050b20005f24f6d00a11f1ef6a03851e8a218c41087be574000be97a0598f3c0be18f8f01c51ec2083908951ffb3d101427cafdec20b57a01231ee6b1008407e250005444020512b4012ead4092d5640143c8447e418f1bf57b09490ff3d840ad405702fc7a094c3df6dc02a415f7b1805840017c09f7a05805f027e28060b9886a6047cfa34805f3d012017cf41501e42143c85651ef0c7be816205f8f7be88017102402f9e82a9031ef600217e6b0802f9a4200be6a0922b480219842a308f9a8120d88b0949114190a22829146de2bf1a0)⟩
private def x93 : Box := ⟨(75,⟨[31,47,191,1531,8191,9343,144271],[],1208936666957476282144667,81,144272⟩),(unpack 69 0x1a3de93e8c39497dfc4063d2af4212569029235000958a24a8350020408164033f14301ef5ac50824af411411f6a02891e80283c8010ee20015e28202025f0ecaf63380be3d08125ac01817cd80054bd0c63c02fcb1632802fe2800017e240509790014f41002f9e82021509b7c05854be0147fc4ae2c43854508b3017d142015e4048845864288a09426e2c01805f45040a7904867c11f2c508ba05f893e3040497b00302f9f02143c84407201461e820c4c210a3485449ac02ca7a10b29ec2017e5451002c488152f40054bc84013e7a085ab504165b80028cfc586416b14229631f2f40592c63cf40083d7102402f9e80a2431f71c2280bf6c00148a0814f1a0)⟩
private def x94 : Box := ⟨(75,⟨[31,47,71,127,191,1531,8191,9343,131071],[],9903602262526229674342463539,94,131072⟩),(unpack 71 0xe1ef15faa69009f017c450cb005f8a080790849e15e82093c30f58a0004e2105f01bd0003f07a0802e21482bd04a12f410830801fe05f94c7e348063d258a1050f230b09f3d8806d4001fe6ad40050ff3d0802c42003f5b080da80063c03f7b0001f9a42003f3d00165b003de0c7a4abd6380080bf19f8c18c781fe55e1ef58b114b4bd08549ac2b631e1b021413eda0b1257a0a451e82283d04127a02c963d06ca91e829147a08b61ec20a3c841498a008f81762c243e0be0f78df4000bc8404c2000fcbd7b0013e02f9f4007f02f80fc03e1c54505437e1733432827c3d05404f8f41063c07e1ef7c01413e09a0a809f02bf341003f01ff3410148f15784fce842fc018f59a0c82f81e8031ea21f1b3ee67c0a7fe583fe55e31f54348df845fd71a0290f966aa823de527f59a7ff58030f545f583fe55e31f580)⟩
private def x95 : Box := ⟨(75,⟨[31,47,71,127,191,8191,9343,195967],[],9671511019894715697971113,84,195968⟩),(unpack 67 0x6857f28b1807c03fea8a1c8b53d89a255ec820204624a7a1280f82005c4000b88402c4800472080ce4101080800a6dec0b20c79278abe3400839040425172f40029e840200100629ec204620342562c83104108014080504484a173140582a286011c080504480107101c15162b0855e98e10125ec22457a0a921e8202390406770808401408020710020dcc0b30a8b08621cc001ff545040d1ef99b180af41015e4000c6fe68202417e68431eb5e0dbcf3ed6740006042024f758b0006a5bf36200dbe567400060c16025f54d824718f53d06497c1b24f18f8b12741b45845128a0d8a4a2c05123df714124f2923df7160)⟩
private def x96 : Box := ⟨(75,⟨[47,127,191,1531,8191,9343,140863],[],4835745856898595330457067,83,140864⟩),(unpack 58 0x718f25f060c57c1081884020010a82d814098c10408102c81141141e402457a1a817f96c1802f9a82005f690811841600be7b09402fde82023880202fdb002457b08c780bf162c40017e242301721036f1ef577f2015a40053c880b2f2105350004d84002a24603171000b3121029e80053c8007bd5b40096c0815a8202bd80a07902892e2c2052282005f22812395a82ae12f2329811f7a10a02fdec22405f7a0850f2050c11f7a08102fdf02002fbd05407a01408fcbd064047d5e825017e7b08017da82046105ae83bf2f60)⟩
private def x97 : Box := ⟨(73,⟨[71,127,191,8191,13723,48991,63487,131071],[],20282536781936244373538383838429,105,131072⟩),(unpack 96 0xff8169c10c37e16714201f847c2af98b1002f827de42013880c02f8f2102cbd8c0a790b82f8360012af4203f04be0412d404856c00c785abe02c07e17f217987ccf08a0ff05f91410103a863c17e24f8a080b31830bf0163c1602c6040fc0b8b0580b160302bc8c21fe013f144481f847c4585ca2be0bf3d0403905416f41063c5ac504b0a31f1410102c13e17f01fc588a02fc891803f08a081f825ec02384f8fa20607e3d86450f21285bd800c4e41d70472101f88f923c8407e17e0f61017c1e83203d865459ec0a03c84b617e1e82482f87a08a0f6100e41081c4228224017e3817c8a0817c6116111f022280a9047c2bf14271457c17ef420100409f1f04007e3d04496f810b218f7b0004e41081c4407e17e18f0fc05b0bf07b008f8a0bf22820bf00be450405f00bf8b085f8063c17e28004f847c03f8b0a80bf03fe284600be7910080209f0f81011c821038880beb25e8231e48af411efb2927863df42b90d810a34844a8f405b0bf0c78f8011f502fc460061390419581f85fc8c003fc15e82a0ff013ef41007e0bf3d0431f613e05f3d025c6fc2bd81487c031ef34118f527f1df83def380)⟩
private def x98 : Box := ⟨(73,⟨[31,47,71,191,1531,16381,18541,4194271],[],9903521155471848113474473669,94,4194272⟩),(unpack 80 0x5f0ff02af98b20321ef42f7c088184037e03f0abe5ec6019f77b2057e31f6ad611b2ad600a35005a178d18351231ed40000fde80a2d2f8102b480076f63505900058440ab2101510008012af220a348016dac20b2d4000cf9bd8c02c20063e08ffc191449a80a097b0808058af80001fb48002722282c8002711815a400ab205096b0015a8002a2001f8590807e2d0641682a0b4205348440c2002510007e4b4880ad2203f0590832906c92e0027c5ab5800ad2303f05908b65a0d925c0a4a5a0809840050422924325a584a94a082ad040544013f615ac004f81ef58b0849e16e288928d420130800d482007eb21001fb50057c7bc15e82286a0c81a82506908a25ec0b287a081fa41e801fe49e0b3160)⟩
private def x99 : Box := ⟨(72,⟨[47,71,191,1531,16381,18541,253951,1048573],[],20282433009476825491114610116687,105,1048574⟩),(unpack 78 0x347bd42fc459418f51ef02fe28491d4f4104639041c4e81029e4201390417c06fa017f07fec05f8a102feca22c60433e782004f817c1e8203f247a09815e84103904042a1245006058c000bf235816d9162c22be924f753f0095b1e82a0afc8f4105f8a15f7a08b027dec00c87a10591e420be00ff7b0095b3d05463c19f93e0417ea0f41000fde400c823ef4513605f7b082f825e8202e7200953505439a8205f06b0095b3d05463c19f93d8423ea25e84022005c4000604002bd0403c8403f0d202d463c17ef420356a08098420161080584360ad6011f3640bef4205f8a3d84419882e04c419706b094c3484530f400abde417cfc005348642db5824e55e163c404390a428f40021c42a31e07c001b11410b2224217eb288a0a40b1411640c7c5041493e5ec261e67e2957ebf04042020)⟩
private def x100 : Box := ⟨(73,⟨[47,71,191,1531,16381,18541,253951,524287],[],10141226176183800656949974483653,104,524288⟩),(unpack 80 0xabc67c423e4c59831e7649e0be46885959e4417e1d4f4300f21306fc03f7c0801810a8c3c37e1c6800d487df4005f0c7a0817e090fbe064146fde80166c6fdfc0488c788c14829142015120281121005e0802cd88a085f8f78a67e31e8d0007c49fa3de0bf2c588928f2224aed4102b4886b9b2040c5840031014959e8211f164f41029e420a0ff7908007ef41000fdf41218f730f163042447a158593d0417e4b1e820200a1e42a0c7c8f6012231e45042cd912111f0c79648a081489083df36a30f8d00762bd08b1935042cdb48a415b42506a008f8596b0815a82031015661e820c4c410a3485449a80180be790c863dc0be7a05867c93c17eaf41b51efd30f4be08ab33508245a840b2d4105f4869002cb4842fd62b50410c2104308406208818400c4c410a3485449ac05598f4112231e7a0850f2111f063d64f410f7ad64fc0)⟩
private def x101 : Box := ⟨(74,⟨[31,47,71,191,1531,16381,18541,131071],[],309485109896058362485688869,89,131072⟩),(unpack 74 0x43eb2047cabe2c80cf9af8afe49fe28c1579b791fcc0fe38e07e48d42059691282c81425b02056a0013510c8b6b400236100b1ef1666842be0223e8a10165e436057b080af4007f850bf15f8a0a827c3482c485fd6280063c53f20bf161051e82016104800fde4250690829a42056a0815a806005f7a1886e61085223e6a0850bf3506451ac40210316101525b0a54920524b21526d6821656822556800beb12f410a3486c27c31e3de0bed61481fac7bdb4321568033e0ff95f89cc008fc33ea2bf1a300b10401720025a8007e0e13ef4101f8384fc580735a8019ac4002fe13d003fc60cf8afbd0003e09f1bf52df04017c7bdc5fde840902fc511449a41a147a104e36200bf98ead6001048b02fbd00017d64001f84f8d6103f059084f81f85b028df8c780bf7b096017df4202bc841867ce40)⟩
private def x102 : Box := ⟨(74,⟨[47,71,191,1531,16381,18541,253951],[],19342890775822785338850619,85,253952⟩),(unpack 55 0x63e33e96927bd10e24b5841918f3600211f25e8c0afd805f8b100589081897f6083600fc6f434819f0c50c50d4003962423342e41051e820a3d024a17141281e842927a0140f2002f85a01278c3c07e6de6fc0027d40c7c5083fc03f0f40007e348404c2214590851a8007eb0d60240be3d082c9ac0a487b0805dc800c782fcaf420a348415644480fd68008a20b093c17c7b0941a8220610015a4404a2101510482b500105f9ac161ef05fab50463e405f35852a2d045168210a2000fb4c23e17c10e20bf3d04099842a0c63dac0188c40)⟩
private def x103 : Box := ⟨(70,⟨[47,127,191,1531,16381,131071,524287,8126431,42457087],[],174224576904311090397289299349232809122977,138,42457088⟩),(unpack 58 0xef81463e6869016686503be2be1ff14212fa83be2be1ff18109f680ff7b080fce04fbd0403f3813f1600ff19f502bef60481df0c584505fc1ff1410ff143d80506f211435840440210c783fe4af400102417c1e281631e17e16f8f3d67462815f0ff8a1580d62862809f450440710140f2150ff90f78fa00818cfc10c93c31e07bd62829501fe8a19425e82020284bd040409507a0a54b3d8010720805f91ec0a9018f8b0067c03fc27e3026809f03f8a087007e17f341011121b9024580500ff8a10c780b16102562441497a0031e1662c2283c8052ff01ff1e02c83d0828d6101068a07fbd046007ef220c01fbd8408c7817f16151727b006007f140)⟩
private def x104 : Box := ⟨(71,⟨[47,127,191,1531,16381,20731,131071,524287,8126431],[],85070596195242344700337177272876619301,127,8126432⟩),(unpack 56 0xbfc13e0a55f36502f81e4803de17eaf430c79497b11491e80506a088184015f1ef293182029141029120101c82021501ec01bf02f96f61027c53c80a0d21144bd00a12f42143504087100a13160183084467310860984004a21530b6104530808017e058a08058909407f9f001df0292fcd89c067c4be3241018b88863ec51ec2952dac2286a02c0fc922844857b100af2003f04be00903f0fc0501bf5ccd0801711141a400060403fe01fe1ef59a0867c04f863c97e7023807e98b0831cb3819020f7957cf04a2c18f9d0007c028f7cd0831e03f10fa634049e61e0ffca3df3a0)⟩
private def x105 : Box := ⟨(72,⟨[127,191,1531,16381,20731,131071,253951,770047],[],83076814891220010746338814057862283,117,770048⟩),(unpack 51 0xc0fc1141043be31eb8a088f8a2ff2448447c17cabc17e3cf18f8d1031e0b1430166248021005020301c8000e08202bc8402c501407a000b31240108081d40f60282e2c202bc8402c501640f4002462869057c0040e20180ec10410720806e8101002fc3de05f0c7c584dbc0be31e157cc68493c7bc17e58c58c63ee4162c410388172a0f7be04951b020c6310088040013880c0ce05c817c7a0840e2104027e2c018fb02fa514155c87d0980e42081c441817100208a0040e21041040)⟩
private def x106 : Box := ⟨(70,⟨[31,47,1531,16381,20731,131071,1048573,3104887],[],83076771417292165587013924192846489,117,3104888⟩),(unpack 49 0x1bf17f505fa28804ac58001f92f420e0b90005790ac963d080a7d080880400200535880400320404202003fc2fd418f8b1003f0f41010003f25e8409f057a0802e42005cc2012782fc5040c796b1439053d0404c22053481564b6000f7aa5181011c42a127b0028f410956c000183000af215b09f0c78f611493d080a7d08088040020301cc4503c88507a00a08a02459f80047e40bef61017ea3d8440c20)⟩
private def x107 : Box := ⟨(71,⟨[31,47,1531,16381,20731,131071,388111,1048573],[],10384599771758740230527410863071617,114,1048574⟩),(unpack 55 0x31e11f18a28311c440497b0809842a24d8051c2fcd4000f8148910316e2c404be09f19f8b18007f3163144a28204388407e91a80005fac585448f410108080005facd094488a0810e21005c400017e28003fe03fd8a106847ce2840302f8c7cd0e4058a0a8483fe28402002a6240013c184042a03d00400bf8b00c780dbd04605880019f0bfbcd0463c037141180b900067c07ef14100cf80fde6802418f58a10495e82a2433ef61029ec120f796b16000bf53c85619f0bf53e8000bf589082fda23ea7a08182fb50404c21181610adc831ed4007fc45fe4f80)⟩
private def x108 : Box := ⟨(73,⟨[31,47,1531,16381,20731,131071,388111],[],9903554422780998776935331029,94,388112⟩),(unpack 97 0x493fa6f9e791fa9f8255e21fe05f893e2ca910f8efa91410e17ea7a10305f1e82023904182e21009f0bd0400fc790a80f41101c400c17c7a0808e410384fbd08003f7a1003fd5e800060432b003f8a08a131400181fbc840303f8a01b7c93f91fa88f90be3c609f073e31eb1a100fc0ff19f7e0802e410007f140284bd102417da820a3e00166f80901f83d08a023ef415005fbc88a02fcf81144a2805005fc50021d8832023ed81280bf6a092017de8201388063c1fe15e825077a10072080840400310406602c17ea3d0d205f2de86021f57a0d80af81fbd09200fda842837a0000fdb40b015f03f8c004f80fc350010ee4130433e720800fedf40482f96f4209f00fc6a080c600a1e42007e3c8402beaf61004fabd0802c41000fdec0004fac5006fd60bf56d0007d609f1df18f05f7b0aa41e44149790ac09f05f3d8803880900fcf81101c4201ba04040143c8417e08fa9e8202f82fc7a08017cf41010a803fdf42001fbc88003f7b0804810802820820810a407f622c0000fe280027c0be7a0c863c0fc3d04c3e431e07e47e6defc0)⟩
private def x109 : Box := ⟨(74,⟨[31,47,127,191,1531,16381,20731,131071],[],618973746256608772573104923,90,131072⟩),(unpack 83 0xb1514404f9afa815f8b10495e4202150360003f0d401ff15f1498b19447e42af43f8b1013e15e8609f02f8da00af82bd0a407e0f40907f857b1003f1b820318001f8d4101883270da01ef15f01f92f810430855613e36000ff05f4b50802f9682020007e96a0815a42a069084ad8415642056b026c77c63c36f59c1817c511f90abd363013e162880ff02c51404202000b121007bcb340901f8228008388403760483fc1638200fc3d8403905407a0808013e02f8f81025ec20239001fe058a1480fc1140907f81ef58c0803f2de8201b906c247bdfc00ff00fc98b0ac27c03f1ef7e0015f0bf53e8804f8af4301000af6152c18f7b04803f1ec210610002f9a8202003fc17c4987cd0802f898a0808401fe98d08027cb141000fc9b0802810003f129a08f7803f33f4987cf80288fc8abe2c227f0af85fa893e34207f82fd4fc001f807e4b7cb14ffe6c250ff02fcf40)⟩
private def x110 : Box := ⟨(73,⟨[71,73,127,191,16381,23311,131071,195967],[],316914632750700651498780579629,99,195968⟩),(unpack 84 0x513b144027c2bd040579085f851e420bf18f0ff2b580c1fea1e8400fc6a128cf83fd2d612986910118821469080c410108081c21882286908a1a82021010284b5042fc15a816209f08b0803f5893e3029df229f05fd63c0a15f12f42d118e822140891004fad927c584b01f827c63e286144c50544847d163005c8620610008002c48001721802e21010008019f01870000be8a080607f1630100080008bfcf054079004f9601fbd002898a0c851142281e805127b080720808047ca3fe918f450120a8908bf927c96a8b0003f2514150b915f8a088f84aa2820bf48f16c93e38202bc81601f9314155818f98a0890b12108f8f7a9231f16102fec57a0805f91e82053c8060ff15ec200fc3c840b2f2090df82ecd84a15f079b0804f8b141003f2628231eb027cb1424943c84518f49ec216a7a024a31e3c50463ca58e282b1218a0922912192c3deaf80)⟩
private def x111 : Box := ⟨(73,⟨[71,127,191,1531,16381,23311,131071,149503],[],5070626082399249862243718380967,103,149504⟩),(unpack 55 0x10faacd8b1883fc0bf3d11467c1fe92280027ec17cf615120ff7a10c7809f53d002fc28f21041c44009fb7c1005884021503484165ac0001fbd80007e17ef41000fc2fe2c0009fb7c1000fe5ec40d05f7a00033eb161500f7cc505424f60001f85fbd04003f0bf8b0013eb05f3d8004f80bef41b027c31e0bef80027d43d06403f0c7916006fc91e6c4027c0be5cd10a9e03f18f0dbe674255e03fe449e9a0a5603f22c21c4410428458400c10800c08404acc80016680480fc63c4d042a6c9a085099c01603f1ef4c5815609f1ef22c22407e31e8a0854da282016244b02c68001668004f80be2646027c05f268224f1523df160007e26281207f87bc17d160)⟩
private def x112 : Box := ⟨(68,⟨[73,191,36067,48991,253951,524287,33554167,197096191],[],5575186302559625887793609454240411572837683,143,197096192⟩),(unpack 62 0x67e1279e78c79630609f16a2bf9a18058a1280ee28201d7200907bd62c01e7835d9f180539b1480b7361282628400fc3c807018108503fe6282ab248a18915e8202bc8063c929e452a07a1940f20281e40106108418420204802fbd08512f61902bd00507a080814b4914112522820017e284058c5840400b1c50002ccd054497141013e53c8063c0539b1a40b7343003020144a2812b058b00c030605b01c584507910a0f40525cda00063242003040500e2c01578af31e2016e283602c58402c4854128a00c78066304016244283c81520f40081c4009f0a79000af20)⟩
private def x113 : Box := ⟨(66,⟨[47,73,191,36067,131071,16777183,25083391,33548287,65011447],[],730750823126641999855257906163889898242293520093,160,65011448⟩),(unpack 59 0xf7817c0c7ce688500cfdcd8c03acd1001c50c6208118c050220256282a097b0242d62841fe0958a0827c151410102a45bd8031e13ea1ec004fa879085f8f781f815f7b09200fde84a0979048a1e832a0d41283500504f84c8c00fc09f79b10003f39a00003f39a0013e01f91410210410ff007e230007fa827c8a085f80fc057e28405f180ff8e0c8007f16015f05f180ff8b0d84f800fe2832a0b8a12c81e80b20b8a0099c20445907f8f2003f9b0af8f40011020e2004620401ef03acd8418f049e4fe63df5810a09909425142902bd0404002a2420162401ef10f83ad58027c0d8b080fc0f14100fc0f360141e80902f87c0240be1e80902f9af40)⟩
private def x114 : Box := ⟨(67,⟨[47,73,191,36067,131071,8126431,16777183,25083391,33548287],[],91343854295872855645341402132540227102821131989,157,33548288⟩),(unpack 52 0x11f817d25cd0c05f038c10165121283a240016282025664001f02fc097d668a4be024f19f59b2040e410410a068b1a7060839001164d5900c78a19f9a003029108054d8400dcd000fc1ef249b100881048149a080a61e6df3a00235e540185b8b10125f0020672100fc1a82a06a0481f818f3d80602e410c0610019f018f759a1020e210c420802afd0b3558418f30b7342122228013e58863d16101f923d06407e59f00017c0cfdce8804001d6684a162be4bf33612805fbf0001d6b00017c3d0403904407108017eb140282fc3e000bf061e4beb380)⟩
private def x115 : Box := ⟨(68,⟨[47,73,191,16381,48991,131071,8126431,16777183,18466303],[],44601492047715859730345003654957993338693163,146,18466304⟩),(unpack 78 0xa17f009fb9a30025f59a102459a195796a31e460008fc63d5160052628401388417c05f8c78f7be0400bf6f6017f0a7ed48b0817c0f2025f036f0ff8cd84224f6000be0e286023f0c501406f60005f1f8002fc9de53e59e08033e19209e782af502fe6ca6a168b180be0f201a81ef18f8d0810e22010808560af40502fcb7b00447c4be04057a0a80f410830816165e829057a08a0f4100be1ec005224018f16c8b0808810808140f7c9736428922c051368a080fc49141003f1e40902c50402c480a24f21009c421847101423e17fcc60a4047e3140500f787fc585c24b1c20059a1020810829312090c3c24f02fce84a044840412207a00003f99a12c802bf343907f8a458401f87a08084611dc429296f4148cfa96fe001316100b1210059a01640c7be80016682a01c4807bc11f007f33810c782fc166c36902f83df180)⟩
private def x116 : Box := ⟨(68,⟨[47,73,191,16381,36067,131071,8126431,16777183,25083391],[],44601492684878165264483921588400071221857407,146,25083392⟩),(unpack 66 0x5fc0fc7bc09fb9a2007c3be0bf58b34224f08f8a0cfcd05205f08a086083101fe07e48afc58409f0a1ff16109f07bcb7d607f1c101bf2cc5841ef0af8b160010808242fe284ff362282fc0c7c589c6fc251e151ef0ff128a0004104404084a09f00ff9a01bf817e5987acd884be02f80ff9d0833e003f9a0819f001fd6006fe0bf2837f3e0017eb2c48811f24b1414828f7c58c03f098a08831c4203f5c8f4192d47b0daa43e00004fc58e4005f891003f25e841257a0828de832017b0808024af41051bd06402f41281e8204610003f49e8292d4f411523d06428f61281e8002bd08040042042a127a0814f61081c400060820007f3401403fe2c2b0af92fa1015e82242c58063c3be0bfb2c5802c03f99a08f78a7d2166823df217f29140)⟩
private def x117 : Box := ⟨(69,⟨[47,73,191,16381,36067,48991,131071,524287,16252861],[],5444518356597161267566387553087618717213,133,16252862⟩),(unpack 89 0x57c55e5924f9c205807f3344011f96286005f690800bef4000c7abd840fc0d2101f84bd0027c07a0021f867cafc64c603dea39fb9d180c3041013e1628037e0b22bf1600057d6280005fbd0003fe1840024b1601ef12166c231f21449f18050027ee68a048f4ace80053f2b182005fd81fc510017e07ef62103080002fc4880402038800fc12f4100b14190162c00320000bfb03f9b0180e42019d420215035000fc0d2101fc83d0001df2cd84079e23e09f9b084f8591a028262c20584fc5040903f8a080a11f9b0890b14018f000fe66c2b00c7acd064a08a01af813e3de28c7ce883be1499a100410804413ea0790040488027c031efa0017c25345003b2430027f566c002000318faa000720880e2000be1f020210100055ea9b1002e23005c400200030400063cd3230151212429360481f400063cd540015e8249e057e005fc48b34190bf8a13fcf0402f8b8b08098b0a80890803f0f6001fe18f2a6c2007f231e8b080a7180)⟩
private def x118 : Box := ⟨(69,⟨[47,73,191,16381,48991,131071,524287,8126431,18466303],[],1393796709568036836126982159713401317346507,141,18466304⟩),(unpack 88 0xf788f857c2957cd0d23be03f03fc63e68817f50bf0b9a2002cc884040800596a8005f817c78b080184098083081f80f41188204005f85acd0431e0539b10a0f61101c445097a01409f2e38079eb01ff19c08508a087f863ca3e02423e031eb342282fc5987cf0b40119f921d8c780f79670220324840200149909cf8a5ca70209fb288b00408208204885449653f38068063df560005f11f3f84040505f8b4d05aa0bf1ec0288f84cd080bf02cd0837e001fce0400c08031e0bf0a7cb3c0b0bf82fc2cd85211f05f037f3a1005f1142903f05c580020822020421012200efc8bf80fd7181047d44c5056c17e11421403fe2c404f802fc484147a00003f8a10f7d800fe340000bf3215481fe4580902f8f41141ec2022081c405027c44805009fb9a08f798791fa809fb9c0063c2fc1fe2a704488f80fc8b1050bf1e3400437820a8089092151611c0a0860438800141052054e845044803814900911f01f89b081039208980920964031f3c0582f827c2be3df141245fc07eb8b08513141901628259015f8a0850f80)⟩
private def x119 : Box := ⟨(70,⟨[47,73,191,16381,36067,48991,253951,524287,4194271],[],2722259031738801187058083327598860598783,132,4194272⟩),(unpack 66 0x63c5b9b282a17863c9fe78401ef481fcd080a98a128b93d0040c2000c78a13f581b00b360025e820210100061e31eb3a102e4c3e6c202a2420166681230f54f5063ccfe7c801f0187ca87fcd0c2893d613f38303de54c51030f0824f9a209063d62800a2afb8a14815e82503d0012af2104abd840a7a0808059463de800f79449e55f1410a93c85463d2b3d8007bc0bef41010289b3d00c09840085e31e284fd60c0a4cd894122bf140101c400928bfce05404482c063c59a002c07f14000c7a84fc5041463cafe13f3a000c3e543feac002bd84097a0808402710142de800a18f4509407b000af41009c4201fa4d800289a08038208058a080248841258a0c829141281121000fd120)⟩
private def x120 : Box := ⟨(73,⟨[31,47,73,191,16381,36067,48991,131071],[],19807161826869018962593966529,95,131072⟩),(unpack 98 0x2d47be28815f16fad5ec205fc3fcaf2205f07f893c6f6501308001f8d219056a04807e1e480be03d08042020019cc2a127901425ec32057c00c7a84be05640f41145bd84097a080af2100b1404807e6b0941a82a0690017c13e3de18f7b0801f8c7dbd0004f87bc5ec200fc3c8463ec03f96b0a42b5040c5842013ead60017e07f6d4100be96908c781fe0bf2d60d0ff23f1bf92a38627f0bf03fb0f7a2c0b2df0bf03f18f127a68609f23f13f82fa17c863d36303f847c57c1493e68805f01f817e1fe1ef2a70402fc0fec8b100a714119f006082700c1080fc60fe1081021901f8228038166c00522429019f58a181fe0d62c5a013841240e07f3411216244144c50028790008004f81b9c0801f88900a1a82086108080a1b716114358005f81fac9b080a4c85202cd0821f04cd84006482005aa014031f7341141f4002f84f92783fc63e282047c0fc63d31610496283231e1443f181041c8204f83e040420c0c08003e927f05f587bd3412af290fa6c63d3613bf24f28dfcad3c0181f83fc450020c21504f83d02487c147bee6c4509f07a0143fc13341013e1628200fc77c57d714107bc07e17f6fa0)⟩
private def x121 : Box := ⟨(75,⟨[71,73,127,191,1531,16381,23311],[],18889824618811867778207,75,23312⟩),(unpack 97 0x24f1b79d463df0a52f5a86046100a2d0540d60516d7b087bc925f77c0802f8f2318f120beef800130824582fb600cfec49e0c7ac59837eab4bd8542be487be2c4b04f817c8a1c803f1e825907a0c8a1e425482bef4100dc82001fbc84001fc5001498900a0f2105f04bd0858af4101102c9e4002204002bd0448af4101102a5e40022040027c05f7a0803f49ec2013e579000fc03e1bf930f17f5bf0428d215027c3d0400fc790827f03fb24f7c0690fcac7b0cb94690cab90f83bef810c457c23ef42009f02fbd08027108a0f2207bc27d56f6018f24f09f52df012581f8f41292b7a0814f2105f8c7d8af4112a3c88143fe5ec200b90063c50ff93e05214f40041fe0bf7b0d809f02fbd06e403f1e829516f4111f2897a082fec2bd02c9fe447e18f7b0a4a3486d237ea3d8160f7ab588525a440261048a49f67d0125b60429682206102c1ef2bd0891af819156d4157097c10c41c8720b6f412c8b7b0004e21029e400837108525e82503c80057a0804e2018f58a7d5b00b0463c7fdec4496d40718620dea4b60)⟩
private def x122 : Box := ⟨(75,⟨[31,47,71,73,127,191,16381,48991],[],37780498744439077316749,76,48992⟩),(unpack 85 0x12fdc867e288033f2a55f1a3039b90940d41101c4208388087c1ab1410df81c63e68401f8132300fc0bfb1ff4e00903f047c63c7fe6c0ab09f05fc7be2c031c0c90c09f047d47fd36000fc1120907f82fea8b00c781abe0857e41716304fa822c2289b18f9b182be0b338417f00fc7bc4ce900be48abc93e38005f10be479e3df3c0081021029142009e084020015736018f0922c2021041020081021017c9127c6841218f8c1480b140010808001f845080204002000b161003020013e0b36100b142015e42016280095c600292b9b0847c09f2a30003fc598b00a0f21504f8228200fc2242005fb98902a41e436a37f21180181c832b0d804bf07531f1ef9c1087c16e302380c10540ff099a0801f84c84005f94c8417c04cd880064440bf582cd82c2fc63c0b3a00059a0802cc8000cfccd06c5be063e62c001bd0ac05a8230390743fe41ec2283c8641fea1160018f8f79c500355de8224f0ea71811c0a08321bf18f0318081f04bf7291e33f3a0)⟩
private def x123 : Box := ⟨(75,⟨[31,47,71,191,1531,16381,18541],[],2361202019486067570139,72,18542⟩),(unpack 58 0x18f25f53c9807e18f50bf1b02a18f02fda860200a348009442a0b40386a49ef8518f485b8a2c8ea2286023904147a081f80f40031e2dc5080c78b714109f017f1bf58f080791000bef41000bf1609005fb7a0a46fc02fdc7003fc077d662c05187908a323f3e8125b1e80b2c8f4059647a101ab504054420510a82c84a0d400f257e1009ac0063cb6f4109f015f57b080fc5b58406202da42282283c801729856595a0021dc84143c8414790a455bd0140d215096a0815a420b2d400ec57d007a1640007da29a432d14f6128cb80b31f0f78afd5180)⟩
private def x124 : Box := ⟨(75,⟨[31,47,73,191,1531,16381,36067],[],4722527801945358957659,73,36068⟩),(unpack 52 0x92b5e8603dea7a2007c123def81702bd08057905982be2c50560bf03f18f22822fe02fa48a100c7aca2c4a04c50002c48423e18f29e7987c702c2fc1463e284905f0b8a082fc0be114102fc17ec24f8d02c2fc7bc5470024d4102b4880ad41015e4403fc17d2f4201fe0be31f2f819007e3d04a07b0808404031e03fc17e5f000df88f84fa9f013a0af405018fb7b00928f7be84031f731430df892c50415f0a99a12c13e15f1ef05f4d8400fd28b001fe21f50bf26c2003f2244007e97a005f815141b0bf051bf8c0057c25628404f83fcaf4090af82dcd04a09f04d0400fc4484003f448447c31e00fe62c01bf02ff2f8057f24a61fb1a0)⟩
private def x125 : Box := ⟨(76,⟨[47,73,127,191,1531,8191,8803],[],2361205292951486187497,72,8804⟩),(unpack 98 0x347bd0bd72fe601f851ef04fbd11c48b484c4290063c02fd91412831e97a08595e4234cee4005b3d840a7a0c815e40a05f8c78f42283505416416a0bf1ac019279457df081417e7b01801fb59002c2102b58004c200926d102ac841144002610042980063ca13f14402912302d6282017f124f8b1002e20002f9e84338c422a46c007f952b4101f835040400cf86ee4202b4842be595e8033e18f017e5e84283d01ab0b1410ca3d086118c09083fcf61041c420438800b58a00a0f20000fde84283c8004123de598faa3460a0bf4580b259f412b6063dec01601fc50404006cafe5f82021503500317f2b50802f8d2190af82f9780a047c13ef42280bf3d849017cf41141e4123de08f80fdec2502fc7b0c82be0be6e0007e4e18f56a0ae890ff79195c17f97a10a08fcbe85402fcf42005c43255e51df425b1ef09f1f420438802417da820861048e17f57b094611f18f7c08017da84060bed810104802fb600a0bfc87fbd06c49e17f509f7c0a411f24f03f7d08a3de17e6d05b43bea13ef414b85fc07ef4114c47cd40)⟩
private def x126 : Box := ⟨(76,⟨[31,71,127,191,1531,8191,13723],[],2361301451398249581167,72,13724⟩),(unpack 84 0x33e275e48187bc5ac8056911624f597b00a1a82310c21055a085f8559082104420800a5a4602102308418584005691013e05f35042cad0240ff02f9e820b2d4090367b0010c78f7bd880cee420c1390c610e200c13905409f15f11614807e1fe4504a027c89085f801fae30205f1698a08049eb1a102c17e2c2063c2cce04144482741fe43e146000ff12f610c0b88540ff9118050e31e7b0867c57c93d880579100af21b027c57c0be8a10311e0805013e79082f80f42029e40203901415f25140015e42a19f15f251400231044398832a0d600ce3fe2e640e119f7b1807c0cc610110081408f8f60506bd0642dac2512d21928b7b00118cfa0c619f1c2e61501e836a1bf1ac0d04730a839e82ba0ff0f61061cc2043885404f8bf916091a11ff8a0ca8067e28231f2a07bdec0046c400616300f2d57b0835398fc5840d4f60067ec3ff3b160)⟩
private def x127 : Box := ⟨(76,⟨[31,47,71,191,1531,8191,18541],[],1180673081106793203529,71,18542⟩),(unpack 80 0x25f1ef027d5ec41a8d4228cf9b5ac404621851a42017c6a0023e1358240ad814d1dec41c37b12863c77cc7d1828f22063c13ea7b08bf8b63d080beb935081463db84056900c787bc56d00f792a49ed6124fb12dc22456a1162b504595b405857a1051a802c57d00a4b48418f525e800bf156f42017d26a0a84b48ec5fc2b580a25a8202bc84057d01425e8049e0be9b1e8218f144bef4136f5947fcf810a3484152f40005f1e80053c8831e50bf19f3d849b15ec20be247a0806e41005c42b02c500142fcf40503488495a4414690050bf76b081184202051223ed41050bf6a0010e42051e4200be3c8140d215017e6a0802f9a416346f612863d08384e81029e425817c7a0482fe16c0944b505405f9a8200be6a0063cc7c455f2f610c7fddae41513fd8ff867dfc04ff19f24f81febf8431f315f8c7be05c09882b067c4f60)⟩
private def x128 : Box := ⟨(76,⟨[31,47,71,127,191,1531,8191,9343],[],75559065411313178920909,77,9344⟩),(unpack 79 0x67c55e5b45241b787bec17e2845a42f610a5a00098400bf04f81fc0be03f56927857f718300fc8e2bc8d23ab50893ab5854725e8650c7b1020e200c1398ac255ec2503d0010710850f4100e60284bd85520f4203fc537a0a405ec201e4217e2cd425126a10098400138800be0d21017c93d0008c2090e57a09431f02016408082ca3fe318f7d0a4fa17d08a31e82a067a0804e41009c42a583def8049c31eaf4190ff84a7ec7be3445382ff31421408fcc586418f047d6302500bf45840840824385fd628250c23e8a080417f141000bf14190017e2c0503bf231f14118f01df5b8a0ac0bf96282280bf450431e5b05fbe8063e4f7ce6be3deb1602b4b7d048abc518f4606c35f18f93d89649b02494d4153572f622863d84107100255e82053d0404092d4f21b48d7c63d516018f0cf96cf40)⟩
private def x129 : Box := ⟨(77,⟨[47,71,73,191,1531,7873],[],144132194637818581,58,7874⟩),(unpack 92 0x4a8348c0f7adb50c288fad0405f16432296804fe49afe8f7bd8c07e05f9a4200beb2111f017cb6004f80be2fe451c03f063d3142007f222c20a9448402782080a79a0013e596282053c8043e55e17e163443de09f2ad16017f141ef0bf8a10905e820348063c17d25bd84a49a4220a22292b602926c0063c9fc17e2c58c03884027208580fd160243fca45085488a08288a08038202403f1e42b590c78cfbd86ca49e8490a31ef82015e820210a1e82023880097a09615f4090a7a08a2de8204bd04057e00efa4a08fc50817f6a31e3d8405f959e803de23e31ea49e0bf7c02c0fd23d040ad2103f58bc00c781f82fc7a09602f9e822fe3deb24f05f3e8031e07eb4bd0c929a440362002f84b580b03f49ec2487f94f411523f016495e8249423ef2105f946b080be1a8018f03f0bf0f412c0be3c845fc7bd60be3d801fe17f0bf0be8809f017c47de820569082f81a4214690808428790007e1a401aad2190a7c33eaf802d8afd7020ea610352084f801fb50808c210bf1ef02f863dac003f0b4101f82fcbc04a8b60)⟩
private def x130 : Box := ⟨(77,⟨[31,47,71,73,127,191,1531,8191],[],590368380073409189899,70,8192⟩),(unpack 93 0x93f255f18f55c59c23e0ff06f87bc63e31f625f8a402fc0f78d9ec609f049e8402bc8d744b60ce05f4b50411d84231e28dbc2b20d6111f28b4202f85b0482d0421442286a0067d423f27a1033e15f0200b908040000fe2807017d2f420c0b908292f42005c8003102c50f4205348406308084040b202bef40041c4231e0849efa004308412da8228690a811f96c000af4190162813a2ff2af217ac702429a437214abdf00a0c796f61905691241df56a0c941dfb7c09c21b908900bef40018b90640bfd82fbd82e411fabd000fe05f01f831e25fb93cf8d10918f8f7bd85c09882b0a7a0096abd0425ab140063c9fe07e33ef802c3ff233ef6000f87fd44be79f2f810d4ed4219c62187f8bfa8c7d1084f88f86b0805f1a40a13e04509207e23e47e22c0903f04504a0bf089088f942fc3be2af8d02ac3686452c89252d84c2e310402f8d209506b094c2fe3beda10466105a5ab8033f1ef1a9df402bf51bfc8c7bd8419fb4b504395a8207bdcaf60)⟩
private def x131 : Box := ⟨(72,⟨[71,73,127,191,7927,72031,131071,262111],[],633828236712457584352459798199,100,262112⟩),(unpack 55 0x43e07bd7628860ff0afa0307f857c2007e49e40a4be09f2c93e30008e7200413e3586da03f3604a0d600af8b1c50c63c07e099a11522e2820518f98c2014f412c569082ad001a2e4005cbe080ad4102377100058422c57a0012f41010808120ff1514105f01ef9458412a8908525e8004f8a7a0810e41010a54360430c6101001fe0dec00af8b1cd0c04f8a8a1003f13141003f1e40480fc450428790a541ec2183904042081c08009f0ab9a1803f13142b007e4c584a07a0001f8f81055bd8004f8518f9c0481fe28f7c6803de0ff07160)⟩
private def x132 : Box := ⟨(72,⟨[127,191,7927,8191,72031,131071,331711],[],1267657488187364353479134446423,101,331712⟩),(unpack 43 0xfa10dc84620d23007e1e44b207a10a0f23008fabd8405791060b08018f2cb141010850f40007e4bc8400be7a0815ac0901f87908a25e83202feaf41005fabd84057c100840400161080af2011f591ff0f609b01f87b00427c350401f8d421846102863c27c6c00c43fc6b08413e3506403f1a437203f1b00ae2be13141938af858b094c3fc157c684084f8fa1003f1e82a027c7b0940f41494b7a1008002c20)⟩
private def x133 : Box := ⟨(72,⟨[71,73,127,191,7927,8191,131071,144061],[],39614140948266158972063940389,96,144062⟩),(unpack 36 0x27c2ae28a02bc8417c24f2114969088184401611008001710142f0002c48c93c0ff28efbe043fc63c2b58450d41007f26a001fe36f1ef52af8b180f7a8c7bd8009f0f7a8c7be8827c93c0be6de3dede102885522d0428d2102b48012af4190f79497cfa10a969080af41015e4043e0c3c63d5f0023e13bc63d6634001f897a0854b60003f0450407f8af20504f83d0401fa5ac2027cad20)⟩
private def x134 : Box := ⟨(73,⟨[71,73,127,191,7927,8191,144061],[],302234216174944564183259,79,144062⟩),(unpack 83 0x1c2af91ff7c3015a86a03c800420205035040400b37a1480b1210104829e845097b08082541ac250b600572d4205350142e5ec320a7a1145cbd840405907a081184005d792182b50802c210b56a082db508156820ab412cab4002900406e2105abd040b2f423056b000c4070b2d63086630488b3d800ad4101000f7aebd840a98a2a45abd0002c4840a7a000af2102b5040ad6036f90518f8d04d851ef7d00063d5e2c40957a0814f41005c400b1c504037b0021b089cc254159886b184184010611941a40a9d1ac0a90d40083650a81a8010a21518ba09d096fe051ac63da82ba26de845136f61b0c78b2fa148f796afc1143582da2cbd052e15e82298d41013104042a90d60)⟩
private def x135 : Box := ⟨(73,⟨[71,73,127,191,7927,8191,72031,131071],[],19807207964990939233496488919,95,131072⟩),(unpack 67 0x1849ea33f14802f827c15ec401f86b0007e0f4103fc2bd0013e0a8a1807e13143021c4000fc17f7e0120b14105f048c7c50009f058c0483fc2be802be15cbd8809f0790813e07e35007bc1fe2562c4a31e09f17163013e2e242027c0fc7a00a1312102d62c0480fc7a08b613e3d8009f0a8b081081083de08fcac50448af4001f807d487c6b18f7b0ae8df89b8c101fe1662c4a04f8450c08e820810d0211628c7c58493c3dea2af4c605201fade800c472083df207e24f7e00903f11410a11210bf1278f7a97180027c162820439024e2be16284530ff08a10109f1ec56340fcfa12a43d8000fc7a0a8027de820be03c80084f88b0801f88a0a81314105f0262405187f8f4116213e7b08901f9e82a247a085f829e4205f487a0828f20b2df1855ea3ff360)⟩
private def x136 : Box := ⟨(75,⟨[71,73,127,191,2251,7927,8191],[],4722507969608708907869,73,8192⟩),(unpack 97 0x3819f543f7b2804fab50d427c2de4002100fc590281a8408a20950ff0c7ad8033e18c781fbf1c02c42101c42512d40503488a0d40950b4001f807c70d8c604630880e2002511008140d219506b0025b420569080af42083080040183dfaf6200c7bbf89425a84106208080c40e42010140f20059bd047bc1671e1015141010286b690ce82b7b09425e836512f800daec415031f6d8050b1ff7a16a835065c2d84a62c854e635846118820215586c05a831e3ded600833fac6121f182be33ef61004fbbc882be027dde8201f8224808340840df92b141015e4201621000fda82020000fde805022420bf6038a09212e2c22822429287a09403fde813603f0f40480fc3d04a079085f941ec00af809f78a081fe0d141013e00fe2c019f0631e07f1440421fb7b11a63b98407f813efe1000fde42007e22440220413600fcf6006310540ff1ac02bf7067c760c2a02be19f8a0da887c18f7b0020f40b05be63de07f160385bead60)⟩
private def x137 : Box := ⟨(78,⟨[31,71,73,191,751,761],[],4507481853907561,53,762⟩),(unpack 61 0x1431e0ff6a081f8b35843de48c7b60414d415b097a0b544bd0415f02fc93df04005f18f7b10084254f6107d172080ce6103328057c033162509f031f6f63051e42a05fd6f61015e4201628004f8ad43007f26a1a89350014d2000b085459a8203620815a4202bd02407eb3508a49a4203104040512d219056a0956350424d60027d6ade000fd367b081fe593e0427c5ab5007bc3fc61e29f2af9ce8807e02fe99a082be924f05f4581207e0f141293fac49e71410bf0b631e8b1012b143029e40095450a4148a0008012a8a080800fc2e5ec40957a1014f205093c8012af415093c800610818e40)⟩
private def x138 : Box := ⟨(79,⟨[31,47,71,73,127,191,383],[],18030582032940977,55,384⟩),(unpack 74 0x49e85f2af622af36fa927877df0a518fc8c7b58c5168267e4be53cf1ff6d00a3591092d8542505417e2c8028dac05a56820ab2102b500a5cb50493ad080548418a801bf682da00cfa4be001f807ee463ea6b10a3350c0ad2230ab63017c590017c2c824447c980523f063c13ef81029e402d2d4315f1497a15a41628628b7a080af41902bd0c0ad4100b1081144002150350004050b604da8450417ec251412431e54506c2a47be342506a00efca808fc50417ea0f41017c4bd0424af4004fd817c7a0851a4217e28c7bb6000ad22512b420a348811440928d4128350414d4008ca4090c7857b05847f2b6033f14631ef802db568206a410151080588007e2cabcf6104b5840ad21918f1278af60)⟩
private def x139 : Box := ⟨(79,⟨[31,71,73,127,191,751],[1],2256702478763181,52,752⟩),(unpack 55 0x7355f31f0b21403e2e63e57fa632849ac602621829ac4b24d410298067ec49e8231cc4309f2c0be7a0850f2105f05fac7a0805f91ec36147b09425e4206ec42013611122b504282fda4202002cbc8004d842059790020bf350814d40500bf3d85640f42029e80098710804dc8402000662c0017e6b0809842240be7a0850f2005350467c14f610498fbd82414f8001310814d411ff0c78a7b0962af93cf7c04927853e001b7c9b8033f2a0c7b6012a18f3500257e4bee6308ff94b3d007fd459e800348047e449e16a00ff9833e2c40)⟩
private def x140 : Box := ⟨(80,⟨[31,47,71,73,127,191],[1],141231713051757,48,192⟩),(unpack 72 0x1c11b0a00be0be1578da8232c93dac433e1463da84d1efadb58807e0f2d4202888042a06a000d880a1e5a820357a0805dc8203100dff443f5b7b11c6cbd8810c420623e6b1041842a9b1a8002611002f9a40a0af82fcf8021f043be2bef80539b2f61063ac584094f8c7fe2c20cf874e8008918f7a180c411076209435e8003620c83be76d0025b580249a83612493df0007e0690ae9655ed61d0a6913451ef6a09ef9c9fea31efa20cf827c57a10b6cbe0814d6109f02bd0340d5e82701d820860e401cd97a10319420c6308088040a07f863cf800c757a0831d630007f92af43007e348547fc0cfb60001f8d215076b04831fb57b048cf8524f7a0007c2af0c781fb58067cc4be26208b83610008002c20)⟩
private abbrev G (x : Box) (rs : List Box) := checkWith OMA.ResidualRows.choices true (rs.map Prod.fst) x.1.1 x.1.2 x.2=true
private def ticket (x : Box) (rs : List (Ticket true)) (h : G x (rs.map Subtype.val)) : Ticket true := give x rs (useExact OMA.ResidualRows.choices_eq_reference h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a0 : G x0 [] := by decide +kernel
private def c0 := ticket x0 [] a0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a1 : G x1 [] := by decide +kernel
private def c1 := ticket x1 [] a1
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
private theorem a4 : G x4 [x3,x2] := by decide +kernel
private def c4 := ticket x4 [c3,c2] a4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a5 : G x5 [] := by decide +kernel
private def c5 := ticket x5 [] a5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a6 : G x6 [] := by decide +kernel
private def c6 := ticket x6 [] a6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a7 : G x7 [] := by decide +kernel
private def c7 := ticket x7 [] a7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a8 : G x8 [x7] := by decide +kernel
private def c8 := ticket x8 [c7] a8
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
private theorem a11 : G x11 [x9] := by decide +kernel
private def c11 := ticket x11 [c9] a11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a12 : G x12 [] := by decide +kernel
private def c12 := ticket x12 [] a12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a13 : G x13 [] := by decide +kernel
private def c13 := ticket x13 [] a13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a14 : G x14 [] := by decide +kernel
private def c14 := ticket x14 [] a14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a15 : G x15 [x13] := by decide +kernel
private def c15 := ticket x15 [c13] a15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a16 : G x16 [x12,x10,x11] := by decide +kernel
private def c16 := ticket x16 [c12,c10,c11] a16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a17 : G x17 [] := by decide +kernel
private def c17 := ticket x17 [] a17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a18 : G x18 [x17] := by decide +kernel
private def c18 := ticket x18 [c17] a18
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a19 : G x19 [] := by decide +kernel
private def c19 := ticket x19 [] a19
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
private theorem a22 : G x22 [] := by decide +kernel
private def c22 := ticket x22 [] a22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a23 : G x23 [] := by decide +kernel
private def c23 := ticket x23 [] a23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a24 : G x24 [x19] := by decide +kernel
private def c24 := ticket x24 [c19] a24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a25 : G x25 [x22,x21,x20] := by decide +kernel
private def c25 := ticket x25 [c22,c21,c20] a25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a26 : G x26 [] := by decide +kernel
private def c26 := ticket x26 [] a26
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a27 : G x27 [] := by decide +kernel
private def c27 := ticket x27 [] a27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a28 : G x28 [] := by decide +kernel
private def c28 := ticket x28 [] a28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a29 : G x29 [] := by decide +kernel
private def c29 := ticket x29 [] a29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a30 : G x30 [x28] := by decide +kernel
private def c30 := ticket x30 [c28] a30
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a31 : G x31 [] := by decide +kernel
private def c31 := ticket x31 [] a31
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
private theorem a34 : G x34 [x31,x32] := by decide +kernel
private def c34 := ticket x34 [c31,c32] a34
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a35 : G x35 [x34,x33] := by decide +kernel
private def c35 := ticket x35 [c34,c33] a35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a36 : G x36 [x35] := by decide +kernel
private def c36 := ticket x36 [c35] a36
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a37 : G x37 [] := by decide +kernel
private def c37 := ticket x37 [] a37
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a38 : G x38 [] := by decide +kernel
private def c38 := ticket x38 [] a38
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a39 : G x39 [] := by decide +kernel
private def c39 := ticket x39 [] a39
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a40 : G x40 [x39] := by decide +kernel
private def c40 := ticket x40 [c39] a40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a41 : G x41 [x38] := by decide +kernel
private def c41 := ticket x41 [c38] a41
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a42 : G x42 [] := by decide +kernel
private def c42 := ticket x42 [] a42
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a43 : G x43 [x37,x36] := by decide +kernel
private def c43 := ticket x43 [c37,c36] a43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a44 : G x44 [] := by decide +kernel
private def c44 := ticket x44 [] a44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a45 : G x45 [x30,x27,x29] := by decide +kernel
private def c45 := ticket x45 [c30,c27,c29] a45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a46 : G x46 [] := by decide +kernel
private def c46 := ticket x46 [] a46
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a47 : G x47 [] := by decide +kernel
private def c47 := ticket x47 [] a47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a48 : G x48 [] := by decide +kernel
private def c48 := ticket x48 [] a48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a49 : G x49 [x48,x47,x46] := by decide +kernel
private def c49 := ticket x49 [c48,c47,c46] a49
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a50 : G x50 [x26,x23,x25,x24] := by decide +kernel
private def c50 := ticket x50 [c26,c23,c25,c24] a50
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a51 : G x51 [] := by decide +kernel
private def c51 := ticket x51 [] a51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a52 : G x52 [x14,x15,x16,x8] := by decide +kernel
private def c52 := ticket x52 [c14,c15,c16,c8] a52
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a53 : G x53 [x49,x42,x40,x44,x41,x43,x45,x50] := by decide +kernel
private def c53 := ticket x53 [c49,c42,c40,c44,c41,c43,c45,c50] a53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a54 : G x54 [x18] := by decide +kernel
private def c54 := ticket x54 [c18] a54
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a55 : G x55 [] := by decide +kernel
private def c55 := ticket x55 [] a55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a56 : G x56 [] := by decide +kernel
private def c56 := ticket x56 [] a56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a57 : G x57 [] := by decide +kernel
private def c57 := ticket x57 [] a57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a58 : G x58 [] := by decide +kernel
private def c58 := ticket x58 [] a58
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a59 : G x59 [] := by decide +kernel
private def c59 := ticket x59 [] a59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a60 : G x60 [x57,x58,x59] := by decide +kernel
private def c60 := ticket x60 [c57,c58,c59] a60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a61 : G x61 [] := by decide +kernel
private def c61 := ticket x61 [] a61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a62 : G x62 [] := by decide +kernel
private def c62 := ticket x62 [] a62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a63 : G x63 [x62,x61] := by decide +kernel
private def c63 := ticket x63 [c62,c61] a63
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a64 : G x64 [x63] := by decide +kernel
private def c64 := ticket x64 [c63] a64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a65 : G x65 [x56] := by decide +kernel
private def c65 := ticket x65 [c56] a65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a66 : G x66 [] := by decide +kernel
private def c66 := ticket x66 [] a66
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
private theorem a70 : G x70 [x69,x68] := by decide +kernel
private def c70 := ticket x70 [c69,c68] a70
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a71 : G x71 [] := by decide +kernel
private def c71 := ticket x71 [] a71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a72 : G x72 [x71] := by decide +kernel
private def c72 := ticket x72 [c71] a72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a73 : G x73 [x72] := by decide +kernel
private def c73 := ticket x73 [c72] a73
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a74 : G x74 [] := by decide +kernel
private def c74 := ticket x74 [] a74
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a75 : G x75 [x73] := by decide +kernel
private def c75 := ticket x75 [c73] a75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a76 : G x76 [x70,x66,x67] := by decide +kernel
private def c76 := ticket x76 [c70,c66,c67] a76
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a77 : G x77 [x74,x75,x76] := by decide +kernel
private def c77 := ticket x77 [c74,c75,c76] a77
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a78 : G x78 [x77] := by decide +kernel
private def c78 := ticket x78 [c77] a78
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a79 : G x79 [x64,x60,x65] := by decide +kernel
private def c79 := ticket x79 [c64,c60,c65] a79
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a80 : G x80 [x51,x53,x54,x55,x52,x6] := by decide +kernel
private def c80 := ticket x80 [c51,c53,c54,c55,c52,c6] a80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a81 : G x81 [x4,x5] := by decide +kernel
private def c81 := ticket x81 [c4,c5] a81
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a82 : G x82 [] := by decide +kernel
private def c82 := ticket x82 [] a82
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a83 : G x83 [] := by decide +kernel
private def c83 := ticket x83 [] a83
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a84 : G x84 [x82,x83] := by decide +kernel
private def c84 := ticket x84 [c82,c83] a84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a85 : G x85 [x84] := by decide +kernel
private def c85 := ticket x85 [c84] a85
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a86 : G x86 [x85] := by decide +kernel
private def c86 := ticket x86 [c85] a86
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a87 : G x87 [] := by decide +kernel
private def c87 := ticket x87 [] a87
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a88 : G x88 [x87] := by decide +kernel
private def c88 := ticket x88 [c87] a88
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a89 : G x89 [] := by decide +kernel
private def c89 := ticket x89 [] a89
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a90 : G x90 [x89,x88] := by decide +kernel
private def c90 := ticket x90 [c89,c88] a90
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a91 : G x91 [x90] := by decide +kernel
private def c91 := ticket x91 [c90] a91
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a92 : G x92 [] := by decide +kernel
private def c92 := ticket x92 [] a92
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a93 : G x93 [] := by decide +kernel
private def c93 := ticket x93 [] a93
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a94 : G x94 [x78,x79,x80,x81] := by decide +kernel
private def c94 := ticket x94 [c78,c79,c80,c81] a94
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a95 : G x95 [x86] := by decide +kernel
private def c95 := ticket x95 [c86] a95
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a96 : G x96 [] := by decide +kernel
private def c96 := ticket x96 [] a96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a97 : G x97 [] := by decide +kernel
private def c97 := ticket x97 [] a97
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a98 : G x98 [] := by decide +kernel
private def c98 := ticket x98 [] a98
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
private theorem a101 : G x101 [x98] := by decide +kernel
private def c101 := ticket x101 [c98] a101
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a102 : G x102 [x100] := by decide +kernel
private def c102 := ticket x102 [c100] a102
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a103 : G x103 [] := by decide +kernel
private def c103 := ticket x103 [] a103
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a104 : G x104 [x103] := by decide +kernel
private def c104 := ticket x104 [c103] a104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a105 : G x105 [] := by decide +kernel
private def c105 := ticket x105 [] a105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a106 : G x106 [] := by decide +kernel
private def c106 := ticket x106 [] a106
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a107 : G x107 [x106] := by decide +kernel
private def c107 := ticket x107 [c106] a107
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a108 : G x108 [x107] := by decide +kernel
private def c108 := ticket x108 [c107] a108
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a109 : G x109 [x108,x105,x104] := by decide +kernel
private def c109 := ticket x109 [c108,c105,c104] a109
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a110 : G x110 [] := by decide +kernel
private def c110 := ticket x110 [] a110
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a111 : G x111 [] := by decide +kernel
private def c111 := ticket x111 [] a111
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a112 : G x112 [] := by decide +kernel
private def c112 := ticket x112 [] a112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a113 : G x113 [] := by decide +kernel
private def c113 := ticket x113 [] a113
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a114 : G x114 [x113] := by decide +kernel
private def c114 := ticket x114 [c113] a114
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a115 : G x115 [] := by decide +kernel
private def c115 := ticket x115 [] a115
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a116 : G x116 [x114] := by decide +kernel
private def c116 := ticket x116 [c114] a116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a117 : G x117 [] := by decide +kernel
private def c117 := ticket x117 [] a117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a118 : G x118 [] := by decide +kernel
private def c118 := ticket x118 [] a118
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a119 : G x119 [x112] := by decide +kernel
private def c119 := ticket x119 [c112] a119
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a120 : G x120 [x118,x116,x115,x117,x119] := by decide +kernel
private def c120 := ticket x120 [c118,c116,c115,c117,c119] a120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a121 : G x121 [x110,x111] := by decide +kernel
private def c121 := ticket x121 [c110,c111] a121
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a122 : G x122 [] := by decide +kernel
private def c122 := ticket x122 [] a122
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a123 : G x123 [x102,x101] := by decide +kernel
private def c123 := ticket x123 [c102,c101] a123
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a124 : G x124 [x120] := by decide +kernel
private def c124 := ticket x124 [c120] a124
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a125 : G x125 [x1,x0] := by decide +kernel
private def c125 := ticket x125 [c1,c0] a125
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a126 : G x126 [x97] := by decide +kernel
private def c126 := ticket x126 [c97] a126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a127 : G x127 [] := by decide +kernel
private def c127 := ticket x127 [] a127
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a128 : G x128 [x91,x95,x93,x96,x94,x92] := by decide +kernel
private def c128 := ticket x128 [c91,c95,c93,c96,c94,c92] a128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a129 : G x129 [] := by decide +kernel
private def c129 := ticket x129 [] a129
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a130 : G x130 [x127,x122,x124,x121,x109,x123,x126,x128,x125] := by decide +kernel
private def c130 := ticket x130 [c127,c122,c124,c121,c109,c123,c126,c128,c125] a130
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a131 : G x131 [] := by decide +kernel
private def c131 := ticket x131 [] a131
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a132 : G x132 [] := by decide +kernel
private def c132 := ticket x132 [] a132
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a133 : G x133 [] := by decide +kernel
private def c133 := ticket x133 [] a133
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a134 : G x134 [] := by decide +kernel
private def c134 := ticket x134 [] a134
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a135 : G x135 [x132,x131,x133] := by decide +kernel
private def c135 := ticket x135 [c132,c131,c133] a135
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a136 : G x136 [x134,x135] := by decide +kernel
private def c136 := ticket x136 [c134,c135] a136
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a137 : G x137 [] := by decide +kernel
private def c137 := ticket x137 [] a137
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a138 : G x138 [x130,x129] := by decide +kernel
private def c138 := ticket x138 [c130,c129] a138
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a139 : G x139 [x137] := by decide +kernel
private def c139 := ticket x139 [c137] a139
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a140 : G x140 [x139,x136,x138] := by decide +kernel
private def c140 := ticket x140 [c139,c136,c138] a140
theorem certified : Closed true x140.1 := c140.property
end OMA.ElevenResidual191


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1.H2 := by
  refine ⟨0,?_⟩
  intro p S
  dsimp only
  intro pp large _ pr bal blocked total _ hm least
  exfalso
  apply OMA.ElevenResidual127.close_at_minimum (fuel:=80) (m:=191) ?_ pp large pr bal
    (fun r hr => (blocked r hr).2.2) total hm least (by decide +kernel) (by decide)
  exact OMA.ElevenResidual191.certified
