import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Forall2
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
One of the exact valuation-14 cofactor classifications below 10^21.
The compressed search data are untrusted and every chunk is checked by
the kernel against the independently proved search calculus.

Research by Maurizio Parton with Codex. The preceding valuation-15
proof and #179416 supply the certificate calculus. The coordinate
and divisor-sum helpers come from #15985, and the structural and
repeated-prime inputs from #97491 and #149992. The valuation split
began with #170337.
-/

namespace OddHighExponent

open Finset

abbrev Coordinates := List (ℕ × ℕ)

def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e + p ^ (e + 1)

theorem powerSum_eq_sum (p e : ℕ) : powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum, sum_range_succ, ih]

def number (fs : Coordinates) : ℕ := (fs.map fun (p, e) => p ^ e).prod

def divisorSum (fs : Coordinates) : ℕ := (fs.map fun (p, e) => powerSum p e).prod

def index (p e : ℕ) : ℚ := (powerSum p e : ℚ) / (p : ℚ) ^ e

def limitingIndex (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

structure Slot where
  prime : ℕ
  exponent : ℕ
  fixed : Bool

def Slot.Fits (s : Slot) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.prime = x.1 ∧ s.exponent ≤ x.2 ∧ (s.fixed = true → s.exponent = x.2)

def Slot.upper (s : Slot) : ℚ :=
  if s.fixed then index s.prime s.exponent else limitingIndex s.prime

def Slot.minimum (s : Slot) : ℕ × ℕ := (s.prime, s.exponent)

def TailFits : ℕ → Coordinates → Prop
  | _, [] => True
  | p, (q, e) :: qs => p ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < e ∧ TailFits (q + 2) qs

def tailUpper : ℕ → ℕ → ℚ
  | _, 0 => 1
  | p, r + 1 => limitingIndex p * tailUpper (p + 2) r

theorem index_le_limitingIndex {p e : ℕ} (hp : 1 < p) :
    index p e ≤ limitingIndex p := by
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp
  have hpow : (0 : ℚ) < (p : ℚ) ^ e := pow_pos (by linarith) _
  unfold index limitingIndex
  rw [powerSum_eq_sum]
  push_cast
  rw [div_le_div_iff₀ hpow (sub_pos.mpr hpq), geom_sum_mul, pow_succ]
  linarith

theorem limitingIndex_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) :
    limitingIndex q ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold limitingIndex
  rw [div_le_div_iff₀ (sub_pos.mpr (hp'.trans_le hpq')) (sub_pos.mpr hp')]
  nlinarith

theorem slot_index_le {s : Slot} {x : ℕ × ℕ} (h : s.Fits x) :
    index x.1 x.2 ≤ s.upper := by
  obtain ⟨hp, hs, _, he⟩ := h
  cases hf : s.fixed
  · simpa [Slot.upper, hf, hs] using (index_le_limitingIndex (e := x.2) hp.one_lt)
  · simp [Slot.upper, hf, hs, he hf]

theorem index_nonneg (p e : ℕ) : 0 ≤ index p e := by unfold index; positivity

theorem limitingIndex_nonneg {p : ℕ} (hp : 1 < p) : 0 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  exact div_nonneg (by positivity) (sub_nonneg.mpr hp'.le)

theorem coordinate_index_eq (xs : Coordinates) :
    (xs.map fun x => index x.1 x.2).prod = (divisorSum xs : ℚ) / (number xs : ℚ) := by
  induction xs with
  | nil => simp [divisorSum, number]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    simp only [List.map_cons, List.prod_cons, ih]
    simp only [index, divisorSum, number, List.map_cons, List.prod_cons, Nat.cast_mul,
      Nat.cast_pow, div_mul_div_comm]

theorem coordinate_prod_nonneg (xs : Coordinates) :
    0 ≤ (xs.map fun x => index x.1 x.2).prod := by
  induction xs with
  | nil => norm_num
  | cons x xs ih => exact mul_nonneg (index_nonneg _ _) ih

theorem slot_prod_upper {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ (ss.map Slot.upper).prod := by
  induction h with
  | nil => simp
  | cons h₁ _ ih =>
    simp only [List.map_cons, List.prod_cons]
    refine mul_le_mul (slot_index_le h₁) ih ?_ ((index_nonneg _ _).trans (slot_index_le h₁))
    exact coordinate_prod_nonneg _

theorem tailUpper_nonneg {p : ℕ} (hp : 1 < p) (r : ℕ) : 0 ≤ tailUpper p r := by
  induction r generalizing p with
  | zero => simp [tailUpper]
  | succ r ih => exact mul_nonneg (limitingIndex_nonneg hp) (ih (by omega))

theorem tailUpper_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) (r : ℕ) :
    tailUpper q r ≤ tailUpper p r := by
  induction r generalizing p q with
  | zero => simp [tailUpper]
  | succ r ih =>
    exact mul_le_mul (limitingIndex_antitone hp hpq) (ih (by omega) (by omega))
      (tailUpper_nonneg (show 1 < q + 2 by omega) r) (limitingIndex_nonneg hp)

theorem tail_prod_upper {p : ℕ} {xs : Coordinates} (hp : 1 < p) (h : TailFits p xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ tailUpper p xs.length := by
  induction xs generalizing p with
  | nil => simp [tailUpper]
  | cons x xs ih =>
    rcases x with ⟨q, e⟩
    obtain ⟨hpq, _, hq, _, _, ht⟩ := h
    simp only [List.map_cons, List.prod_cons, List.length_cons, tailUpper]
    exact mul_le_mul ((index_le_limitingIndex hq.one_lt).trans (limitingIndex_antitone hp hpq))
      ((ih (show 1 < q + 2 by omega) ht).trans
        (tailUpper_antitone (show 1 < p + 2 by omega) (by omega) xs.length))
      (coordinate_prod_nonneg xs) (limitingIndex_nonneg hp)

theorem tailFits_of_sorted {xs : Coordinates} {p : ℕ}
    (hp : 2 < p)
    (hlo : ∀ x ∈ xs, p ≤ x.1)
    (hlocal : ∀ x ∈ xs, x.1.Prime ∧ Odd x.1 ∧ 0 < x.2)
    (horder : xs.Pairwise (fun x y => x.1 < y.1)) : TailFits p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    have hq := hlo (q, e) (by simp)
    obtain ⟨hprime, hodd, he⟩ := hlocal (q, e) (by simp)
    change p ≤ q at hq
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp horder
    refine ⟨hq, by omega, hprime, hodd, he, ih (by omega) ?_ ?_ htail⟩
    · intro z hz
      have hlt := horder z hz
      have hzodd := (hlocal z (List.mem_cons_of_mem _ hz)).2.1
      obtain ⟨a, ha⟩ := hodd
      obtain ⟨b, hb⟩ := hzodd
      change q < z.1 at hlt
      omega
    · intro z hz
      exact hlocal z (List.mem_cons_of_mem _ hz)

def PrimeCoordinates (xs : Coordinates) : Prop :=
  (∀ x ∈ xs, x.1.Prime) ∧ xs.Pairwise (fun x y => x.1 < y.1)

theorem number_cons (x : ℕ × ℕ) (xs : Coordinates) :
    number (x :: xs) = x.1 ^ x.2 * number xs := rfl

theorem number_append (xs ys : Coordinates) : number (xs ++ ys) = number xs * number ys := by
  simp [number, List.prod_append]

theorem divisorSum_append (xs ys : Coordinates) :
    divisorSum (xs ++ ys) = divisorSum xs * divisorSum ys := by
  simp [divisorSum, List.prod_append]

theorem number_pos {xs : Coordinates} (h : ∀ x ∈ xs, Nat.Prime x.1) : 0 < number xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [number_cons]
    exact Nat.mul_pos (pow_pos (h x (by simp)).pos _)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem divisorSum_eq {xs : Coordinates} (hs : PrimeCoordinates xs) :
    divisorSum xs = ∑ d ∈ (number xs).divisors, d := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨hp, hlt⟩ := hs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hlt
    have hp' : ∀ y ∈ xs, Nat.Prime y.1 := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    have hcop : (x.1 ^ x.2).Coprime (number xs) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro m hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      exact Nat.coprime_pow_primes _ _ (hp x (by simp)) (hp' y hy) (horder y hy).ne
    rw [number_cons, hcop.sum_divisors_mul, ← ih ⟨hp', htail⟩,
      ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow (hp x (by simp))]
    change powerSum x.1 x.2 * divisorSum xs = _
    rw [powerSum_eq_sum]

theorem deficient_iff_divisorSum_lt {xs : Coordinates} (hs : PrimeCoordinates xs) :
    (number xs).Deficient ↔ divisorSum xs < 2 * number xs := by
  rw [divisorSum_eq hs, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient
  omega

theorem slot_fits_split {s : Slot} {x : ℕ × ℕ} (h : s.Fits x) (hf : s.fixed = false) :
    ({s with fixed := true} : Slot).Fits x ∨ ({s with exponent := s.exponent + 1} : Slot).Fits x := by
  obtain ⟨hp, hq, he, _⟩ := h
  by_cases eq : s.exponent = x.2
  · exact Or.inl ⟨hp, hq, he, fun _ => eq⟩
  · exact Or.inr ⟨hp, hq, by dsimp; omega, by simp [hf]⟩

theorem minimum_dvd {ss : List Slot} {xs : Coordinates} (h : List.Forall₂ Slot.Fits ss xs) :
    number (ss.map Slot.minimum) ∣ number xs := by
  induction h with
  | nil => exact dvd_rfl
  | @cons s x ss xs hfit _ ih =>
    simp only [List.map_cons, number_cons, Slot.minimum, hfit.2.1]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ hfit.2.2.1) ih

theorem exists_fit_of_mem {s : Slot} {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hm : s ∈ ss) : ∃ x ∈ xs, s.Fits x := by
  induction h with
  | nil => simp at hm
  | @cons t x ts xs hfit ht ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨x, by simp, hfit⟩
    · obtain ⟨y, hy, hsy⟩ := ih hm
      exact ⟨y, List.mem_cons_of_mem _ hy, hsy⟩

theorem minimum_valid {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hxs : PrimeCoordinates xs) :
    PrimeCoordinates (ss.map Slot.minimum) := by
  induction h with
  | nil => simp [PrimeCoordinates]
  | @cons s x ss xs hfit ht ih =>
    obtain ⟨hp, hpw⟩ := hxs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hpw
    obtain ⟨htp, htw⟩ := ih ⟨fun y hy => hp y (List.mem_cons_of_mem _ hy), htail⟩
    constructor
    · simp only [List.map_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨by simpa only [Slot.minimum, hfit.2.1] using hfit.1, htp⟩
    · simp only [List.map_cons, List.pairwise_cons]
      refine ⟨?_, htw⟩
      intro y hy
      obtain ⟨t, htmem, rfl⟩ := List.mem_map.mp hy
      obtain ⟨z, hzmem, hzfit⟩ := exists_fit_of_mem ht htmem
      simpa only [Slot.minimum, hfit.2.1, hzfit.2.1] using horder z hzmem


end OddHighExponent

namespace OddHighExponent

open Finset

def LastRepeated : Coordinates → Prop
  | [] => True
  | [x] => 2 ≤ x.2
  | _ :: y :: ys => LastRepeated (y :: ys)

def tailMinimum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, 1 => p * p
  | p, r + 2 => p * tailMinimum (p + 2) (r + 1)

theorem tailMinimum_mono {p q : ℕ} (h : p ≤ q) (r : ℕ) :
    tailMinimum p r ≤ tailMinimum q r := by
  induction r using Nat.twoStepInduction generalizing p q with
  | zero => simp [tailMinimum]
  | one => exact Nat.mul_le_mul h h
  | more r ih₁ ih₂ =>
    exact Nat.mul_le_mul h (ih₂ (by omega))

theorem tailMinimum_le_number {p : ℕ} {xs : Coordinates}
    (h : TailFits p xs) (rep : LastRepeated xs) : tailMinimum p xs.length ≤ number xs := by
  induction xs generalizing p with
  | nil => simp [tailMinimum,number]
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨hpq,hq,hprime,hodd,he,ht⟩ := h
    cases xs with
    | nil =>
      have hx : p^2 ≤ q^e :=
        (Nat.pow_le_pow_left hpq 2).trans (Nat.pow_le_pow_right (by omega) rep)
      simpa [tailMinimum, number, pow_two] using hx
    | cons y ys =>
      have first : p ≤ q^e := hpq.trans (Nat.le_self_pow he.ne' q)
      have rest := (tailMinimum_mono (p:=p+2) (q:=q+2) (by omega) (y::ys).length).trans (ih ht rep)
      exact Nat.mul_le_mul first rest

theorem powerSum_ge_pow (p e : ℕ) : p^e ≤ powerSum p e := by
  cases e with
  | zero => simp [powerSum]
  | succ e => rw [powerSum]; omega

theorem index_one_le {p : ℕ} (hp : 0<p) (e : ℕ) : (1:ℚ) ≤ index p e := by
  have pos : (0:ℚ)<(p:ℚ)^e := pow_pos (by exact_mod_cast hp) _
  rw [index,le_div_iff₀ pos,one_mul]
  exact_mod_cast powerSum_ge_pow p e

theorem coordinate_one_le {xs : Coordinates} (h : ∀ x ∈ xs, 0<x.1) :
    (1:ℚ) ≤ (xs.map fun x => index x.1 x.2).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simpa only [List.map_cons,List.prod_cons,one_mul] using
      mul_le_mul (index_one_le (h x (by simp)) x.2)
        (ih (fun y hy => h y (by simp [hy]))) (by norm_num : (0:ℚ)≤1)
        (index_nonneg x.1 x.2)

theorem tail_primes {p : ℕ} {xs : Coordinates} (h : TailFits p xs) :
    ∀ x ∈ xs, x.1.Prime := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨_,_,hq,_,_,ht⟩ := h
    simpa using And.intro hq (ih ht)

theorem powerSum_succ_mul (p e : ℕ) : powerSum p (e+1)=p*powerSum p e+1 := by
  induction e with
  | zero => simp [powerSum,Nat.add_comm]
  | succ e ih =>
    calc
      powerSum p (e+1+1)=powerSum p (e+1)+p^(e+1+1) := rfl
      _=p*powerSum p e+1+p^(e+1)*p := by rw [ih,pow_succ]
      _=p*(powerSum p e+p^(e+1))+1 := by ring
      _=p*powerSum p (e+1)+1 := rfl

theorem index_mono_exponent {p : ℕ} (hp : 0<p) : Monotone (index p) := by
  apply monotone_nat_of_le_succ
  intro e
  have hpow : (0:ℚ)<(p:ℚ)^e := pow_pos (by exact_mod_cast hp) _
  have hpq : (0:ℚ)<p := by exact_mod_cast hp
  rw [index,index,powerSum_succ_mul]
  push_cast
  rw [pow_succ,div_le_div_iff₀ hpow (mul_pos hpow hpq)]
  nlinarith

theorem index_antitone_base {p q e : ℕ} (hp : 0<p) (hpq : p≤q) :
    index q e ≤ index p e := by
  have hpq' : (p:ℚ)≤q := by exact_mod_cast hpq
  have pp : (0:ℚ)<p := by exact_mod_cast hp
  have qq : (0:ℚ)<q := lt_of_lt_of_le pp hpq'
  have asSum (p e : ℕ) (hp : (0:ℚ)<p) :
      index p e = ∑ j ∈ range (e+1), (1/(p:ℚ))^j := by
    induction e with
    | zero => simp [index,powerSum]
    | succ e ih =>
      rw [sum_range_succ,←ih]
      dsimp [index]
      rw [powerSum_succ_mul]
      push_cast
      have hp0 : (p:ℚ)≠0 := ne_of_gt hp
      rw [one_div_pow,pow_succ]
      field_simp
  rw [asSum p e pp,asSum q e qq]
  apply sum_le_sum
  intro j hj
  exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le pp hpq') _

def tailNum : ℕ → ℕ → ℕ
  | _,0 => 1
  | p,r+1 => p*tailNum (p+2) r

def tailDen : ℕ → ℕ → ℕ
  | _,0 => 1
  | p,r+1 => (p-1)*tailDen (p+2) r

theorem tailDen_pos {p : ℕ} (hp : 1<p) (r : ℕ) : 0<tailDen p r := by
  induction r generalizing p with
  | zero => simp [tailDen]
  | succ r ih => exact Nat.mul_pos (by omega) (ih (by omega))

theorem tailUpper_eq {p : ℕ} (hp : 1<p) (r : ℕ) :
    tailUpper p r = (tailNum p r:ℚ)/(tailDen p r:ℚ) := by
  induction r generalizing p with
  | zero => simp [tailUpper,tailNum,tailDen]
  | succ r ih =>
    rw [tailUpper,ih (by omega)]
    simp only [limitingIndex,tailNum,tailDen,Nat.cast_mul,Nat.cast_sub (by omega : 1≤p),Nat.cast_one,
      div_mul_div_comm]

end OddHighExponent


/-
Exception classification for the valuation-15 odd primitive-abundant slice.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

The sound search calculus is adapted from the verified OddHighExponent.Core
module (itself extending H4, PR #149992). Here the rejected predicate excludes
the listed cofactor values, and a new terminal rule recognizes those values.
The generator remains untrusted; each finite certificate is checked in Lean.
-/

namespace OddValuation14
open OddHighExponent Finset

def Window (n s : ℕ) : Prop :=
  0<n ∧ n<209075158128769 ∧ 19131876*n<14348906*s ∧ 4782968*s<6377292*n

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def witnessRows : List (ℕ × ℕ × List ℕ) := List.flatten [
  [
    (9360569923621, 12480761180160, [3, 23, 321, 10797, 1050847, 206716617, 18253404027, 2938798048347]),
    (33699049391825, 44932071038400, [1, 59, 543, 46197, 1865205, 2867211675, 355616883495, 14358040331175]),
    (39871682863727, 53162250148224, [1, 13, 221, 9477, 242757, 41961491, 3068494407, 18829490482179]),
    (47436901706971, 63249207091200, [3, 133, 25029, 1676943, 6045227693, 2916055430001]),
    (50339598372025, 67119471936000, [5, 9, 337, 45495, 5137263, 577085877, 81218756781, 19736157897783]),
    (63154692669523, 84206263357440, [3, 87, 9153, 110403, 6209217, 625340079, 73070952687, 4204161351117]),
    (80418288192767, 107224404148224, [1, 3, 21, 213, 13041, 374831, 33572637, 2205032991, 311233799061, 88782824158227]),
    (91716367450975, 122288504284800, [1, 45, 491, 20131, 1073817, 684788355, 186795045725, 41622870396285]),
    (102616614739025, 136822175498880, [1, 3, 27, 729, 13635, 284435, 18202725, 7670358645, 1315019462175, 91788358459815]),
    (106768072137419, 142357450752000, [3, 21, 381, 30861, 3281553, 638136387, 1099638565641, 80073681007131]),
    (112920577756217, 150560783493120, [1, 27, 189, 8357, 108093, 11311893, 75989270907, 18998413627347]),
    (117145934240027, 156194606776320, [3, 177, 10269, 82863, 11407473, 1484212653, 599100348033, 120677417891163]),
    (127216262487425, 169621703422416, [1, 615, 18225, 1307025, 87060425, 14315426217, 1180972225215, 58242253371075]),
    (139622610527375, 186163507550592, [3, 477, 34821, 147850125, 67677535125, 99466025452875]),
    (147142590235361, 196190152704000, [27, 567, 54621, 124258779, 35178137757, 134251499726631]),
    (162021879464459, 216029207347200, [3, 51, 279, 14229, 192321, 65439171, 23356936701, 141115830501303])
  ],
  [
    (162430392512975, 216573883384320, [1, 3, 27, 405, 12535, 116085, 25132675, 7555878189, 642392594775, 82623527996715]),
    (171564910738475, 228753255060000, [9, 327, 25665, 295245, 34565535, 5927618313, 892018935531, 177027214674825]),
    (174421353520271, 232561828961280, [1, 11, 13, 299, 20007, 938223, 77413239, 5056709229, 524676392487, 57295936577133]),
    (179991861445475, 239989177209600, [225, 56295, 3794445, 1460236725, 2520577719045, 82784900311515]),
    (192434881909175, 256579883461440, [3, 9, 159, 12879, 1572525, 62887185, 2829923325, 165256194515085])
  ]
]

def exceptionCofactors : List (ℕ × ℕ) :=
  witnessRows.map fun entry => (entry.1,entry.2.1)

/-- A cofactor in the necessary window outside the three certified exceptions. -/
def Admissible (n s : ℕ) : Prop := Window n s ∧ (n,s) ∉ exceptionCofactors

theorem admissible_bounds {n s : ℕ} (h : Admissible n s) :
    (19131876:ℚ)/14348906 < (s:ℚ)/n ∧ (s:ℚ)/n < (6377292:ℚ)/4782968 := by
  have h := h.1
  have np : (0:ℚ)<n := by exact_mod_cast h.1
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) np]
    exact_mod_cast (by simpa [Nat.mul_comm] using h.2.2.1 : 19131876*n < s*14348906)
  · rw [div_lt_div_iff₀ np (by norm_num)]
    exact_mod_cast (by simpa [Nat.mul_comm] using h.2.2.2 : s*4782968 < 6377292*n)

inductive State where
  | search (n s p r : ℕ)
  | power (n s p e r : ℕ)
  deriving DecidableEq

def State.Closed : State → Prop
  | .search n s p r => ∀ xs, 1<p → TailFits p xs → xs.length=r → LastRepeated xs →
      ¬Admissible (n*number xs) (s*divisorSum xs)
  | .power n s p e r => ∀ a xs, 1<p → e≤a → TailFits (p+2) xs → xs.length=r →
      LastRepeated ((p,a)::xs) → ¬Admissible (n*p^a*number xs) (s*powerSum p a*divisorSum xs)

theorem prefix_ratio (n s : ℕ) (xs : Coordinates) :
    (s*divisorSum xs:ℕ)/((n*number xs:ℕ):ℚ) =
      (s:ℚ)/n * (xs.map fun x => index x.1 x.2).prod := by
  rw [coordinate_index_eq]
  push_cast
  rw [div_mul_div_comm]

theorem power_ratio (n s p a : ℕ) (xs : Coordinates) :
    (s*powerSum p a*divisorSum xs:ℕ)/((n*p^a*number xs:ℕ):ℚ) =
      (s:ℚ)/n * index p a * (xs.map fun x => index x.1 x.2).prod := by
  rw [coordinate_index_eq]
  simp only [index,Nat.cast_mul,Nat.cast_pow,div_mul_div_comm]

theorem ratio_high {n s : ℕ} (hn : 0<n) (h : 6377292*n ≤ 4782968*s) :
    (6377292:ℚ)/4782968 ≤ (s:ℚ)/n := by
  rw [div_le_div_iff₀ (by norm_num) (by exact_mod_cast hn)]
  exact_mod_cast (by simpa [Nat.mul_comm] using h : 6377292*n ≤ s*4782968)

theorem ratio_low {n s : ℕ} (hn : 0<n) (h : 14348906*s≤19131876*n) :
    (s:ℚ)/n ≤ (19131876:ℚ)/14348906 := by
  rw [div_le_div_iff₀ (by exact_mod_cast hn) (by norm_num)]
  exact_mod_cast (by simpa [Nat.mul_comm] using h : s*14348906 ≤ 19131876*n)

theorem close_search_size {n s p r : ℕ} (h : 209075158128769≤n*tailMinimum p r) :
    (State.search n s p r).Closed := by
  intro xs hp ht hr hl ha
  have bound := Nat.mul_le_mul_left n (tailMinimum_le_number ht hl)
  rw [hr] at bound
  exact ha.1.2.1.not_ge (h.trans bound)

theorem close_power_size {n s p e r : ℕ} (h : 209075158128769≤n*p^e*tailMinimum (p+2) r) :
    (State.power n s p e r).Closed := by
  intro a xs hp he ht hr hl ha
  have hl' : LastRepeated xs := by cases xs <;> simp_all [LastRepeated]
  have bound := Nat.mul_le_mul
    (Nat.mul_le_mul_left n (Nat.pow_le_pow_right (show 0<p by omega) he)) (tailMinimum_le_number ht hl')
  rw [hr] at bound
  exact ha.1.2.1.not_ge (h.trans bound)

theorem close_search_high {n s p r : ℕ} (h : 6377292*n≤4782968*s) :
    (State.search n s p r).Closed := by
  intro xs hp ht hr hl ha
  have np : 0<n := Nat.pos_of_mul_pos_right ha.1.1
  have one := coordinate_one_le (fun x hx => (tail_primes ht x hx).pos)
  have bound : (s:ℚ)/n ≤ (s*divisorSum xs:ℕ)/((n*number xs:ℕ):ℚ) := by
    rw [prefix_ratio]
    simpa using mul_le_mul_of_nonneg_left one (show 0≤(s:ℚ)/n by positivity)
  exact (admissible_bounds ha).2.not_ge ((ratio_high np h).trans bound)

theorem close_power_high {n s p e r : ℕ}
    (h : 6377292*(n*p^e)≤4782968*(s*powerSum p e)) :
    (State.power n s p e r).Closed := by
  intro a xs hp he ht hr hl ha
  have np : 0<n := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right ha.1.1)
  have one := coordinate_one_le (fun x hx => (tail_primes ht x hx).pos)
  have npp : 0<n*p^e := Nat.mul_pos np (pow_pos (by omega) _)
  have hhigh := ratio_high npp h
  have bound : (s*powerSum p e:ℕ)/((n*p^e:ℕ):ℚ) ≤
      (s*powerSum p a*divisorSum xs:ℕ)/((n*p^a*number xs:ℕ):ℚ) := by
    rw [power_ratio]
    push_cast
    change (s:ℚ)*powerSum p e / ((n:ℚ)*(p:ℚ)^e) ≤ _
    rw [←div_mul_div_comm]
    change (s:ℚ)/n*index p e ≤ _
    have m := mul_le_mul_of_nonneg_left (index_mono_exponent (by omega : 0<p) he)
      (show 0≤(s:ℚ)/n by positivity)
    have htail : (s:ℚ)/n*index p a ≤ (s:ℚ)/n*index p a*(xs.map fun x => index x.1 x.2).prod := by
      simpa using (mul_le_mul_of_nonneg_left one (mul_nonneg (show 0≤(s:ℚ)/n by positivity) (index_nonneg p a)))
    exact m.trans htail
  exact (admissible_bounds ha).2.not_ge (hhigh.trans bound)

theorem close_search_low {n s p r : ℕ} (h : 14348906*(s*tailNum p r)≤19131876*(n*tailDen p r)) :
    (State.search n s p r).Closed := by
  intro xs hp ht hr hl ha
  have np : 0<n := Nat.pos_of_mul_pos_right ha.1.1
  have dp : 0<n*tailDen p r := Nat.mul_pos np (tailDen_pos hp r)
  have low := ratio_low dp h
  have bound : (s*divisorSum xs:ℕ)/((n*number xs:ℕ):ℚ) ≤
      (s*tailNum p r:ℕ)/((n*tailDen p r:ℕ):ℚ) := by
    rw [prefix_ratio]
    have tail := tail_prod_upper hp ht
    rw [hr,tailUpper_eq hp] at tail
    simpa only [div_mul_div_comm,Nat.cast_mul] using
      mul_le_mul_of_nonneg_left tail (show 0≤(s:ℚ)/n by positivity)
  exact (admissible_bounds ha).1.not_ge (bound.trans low)

theorem close_power_low {n s p e r : ℕ}
    (h : 14348906*(s*p*tailNum (p+2) r)≤19131876*(n*(p-1)*tailDen (p+2) r)) :
    (State.power n s p e r).Closed := by
  intro a xs hp he ht hr hl ha
  have np : 0<n := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right ha.1.1)
  have dp : 0<n*(p-1)*tailDen (p+2) r :=
    Nat.mul_pos (Nat.mul_pos np (by omega)) (tailDen_pos (by omega) r)
  have low := ratio_low dp h
  have bound : (s*powerSum p a*divisorSum xs:ℕ)/((n*p^a*number xs:ℕ):ℚ) ≤
      (s*p*tailNum (p+2) r:ℕ)/((n*(p-1)*tailDen (p+2) r:ℕ):ℚ) := by
    rw [power_ratio]
    have tail := tail_prod_upper (show 1<p+2 by omega) ht
    rw [hr] at tail
    have m := mul_le_mul (index_le_limitingIndex (e:=a) hp) tail
      (coordinate_prod_nonneg xs) (limitingIndex_nonneg hp)
    have full := mul_le_mul_of_nonneg_left m (show 0≤(s:ℚ)/n by positivity)
    rw [tailUpper_eq (by omega)] at full
    simpa only [limitingIndex,mul_assoc,div_mul_div_comm,Nat.cast_mul,
      Nat.cast_sub (by omega : 1≤p),Nat.cast_one] using full
  exact (admissible_bounds ha).1.not_ge (bound.trans low)

theorem close_power_split {n s p e r : ℕ}
    (fix : (State.search (n*p^e) (s*powerSum p e) (p+2) r).Closed)
    (more : (State.power n s p (e+1) r).Closed) :
    (State.power n s p e r).Closed := by
  intro a xs hp he ht hr hl ha
  by_cases eq : e=a
  · subst a
    have hl' : LastRepeated xs := by cases xs <;> simp_all [LastRepeated]
    exact fix xs (by omega) ht hr hl' ha
  · exact more a xs hp (by omega) ht hr hl ha

theorem close_search_split {n s p r : ℕ} (po : Odd p)
    (skip : (State.search n s (p+2) (r+1)).Closed)
    (take : p.Prime → (State.power n s p (if r=0 then 2 else 1) r).Closed) :
    (State.search n s p (r+1)).Closed := by
  intro xs hp ht hr hl ha
  cases xs with
  | nil => simp at hr
  | cons x xs =>
    rcases x with ⟨q,a⟩
    obtain ⟨hpq,hq,hprime,ho,he,hrest⟩ := ht
    have hr' : xs.length=r := by simpa using hr
    by_cases eq : q=p
    · subst q
      have emin : (if r=0 then 2 else 1)≤a := by
        split
        next h => have : xs=[] := List.eq_nil_iff_length_eq_zero.mpr (hr'.trans h); simpa [this,LastRepeated] using hl
        next _ => omega
      have closed := take hprime a xs hp emin hrest hr' hl
      apply closed
      simpa only [number_cons,divisorSum,List.map_cons,List.prod_cons,mul_assoc] using ha
    · have next : p+2≤q := by
        obtain ⟨u,hu⟩ := po
        obtain ⟨v,hv⟩ := ho
        omega
      exact skip ((q,a)::xs) (by omega) ⟨next,hq,hprime,ho,he,hrest⟩ hr hl ha

theorem close_search_jump {n s p r B : ℕ} (po : Odd B) (_pb : p≤B)
    (bound : 6377292*(n*B^(if r=0 then 2 else 1)) ≤
      4782968*(s*powerSum B (if r=0 then 2 else 1)))
    (after : (State.search n s (B+2) (r+1)).Closed) :
    (State.search n s p (r+1)).Closed := by
  intro xs hp ht hr hl ha
  cases xs with
  | nil => simp at hr
  | cons x xs =>
    rcases x with ⟨q,a⟩
    obtain ⟨hpq,hq,hprime,ho,he,hrest⟩ := ht
    have hr' : xs.length=r := by simpa using hr
    by_cases small : q≤B
    · have emin : (if r=0 then 2 else 1)≤a := by
        split
        next h => have : xs=[] := List.eq_nil_iff_length_eq_zero.mpr (hr'.trans h); simpa [this,LastRepeated] using hl
        next _ => omega
      have ha' : Admissible (n*q^a*number xs) (s*powerSum q a*divisorSum xs) := by
        simpa only [number_cons,divisorSum,List.map_cons,List.prod_cons,mul_assoc] using ha
      have np : 0<n := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right ha'.1.1)
      have bp : 0<B := by omega
      have high := ratio_high (Nat.mul_pos np (pow_pos bp _)) bound
      have mono := (index_antitone_base hprime.pos small (e:=if r=0 then 2 else 1)).trans
        (index_mono_exponent hprime.pos emin)
      have one := coordinate_one_le (fun x hx => (tail_primes hrest x hx).pos)
      have lower : (s*powerSum B (if r=0 then 2 else 1):ℕ)/((n*B^(if r=0 then 2 else 1):ℕ):ℚ) ≤
          (s*powerSum q a*divisorSum xs:ℕ)/((n*q^a*number xs:ℕ):ℚ) := by
        rw [power_ratio]
        push_cast
        rw [←div_mul_div_comm]
        change (s:ℚ)/n*index B (if r=0 then 2 else 1) ≤ _
        have m := mul_le_mul_of_nonneg_left mono (show 0≤(s:ℚ)/n by positivity)
        have t : (s:ℚ)/n*index q a ≤ (s:ℚ)/n*index q a*(xs.map fun x => index x.1 x.2).prod := by
          simpa using (mul_le_mul_of_nonneg_left one (mul_nonneg (show 0≤(s:ℚ)/n by positivity) (index_nonneg q a)))
        exact m.trans t
      exact (admissible_bounds ha').2.not_ge (high.trans lower)
    · have next : B+2≤q := by
        obtain ⟨u,hu⟩ := po
        obtain ⟨v,hv⟩ := ho
        omega
      exact after ((q,a)::xs) (by omega) ⟨next,hq,hprime,ho,he,hrest⟩ hr hl ha

/-- A terminal factorization at an exceptional cofactor is not rejected. -/
theorem close_search_exception {n s p r : ℕ} (hr : r=0)
    (hn : (n,s) ∈ exceptionCofactors) : (State.search n s p r).Closed := by
  intro xs _hp _ht hlen _hl ha
  have hx : xs=[] := List.eq_nil_iff_length_eq_zero.mpr (hlen.trans hr)
  subst xs
  exact ha.2 (by simpa [number,divisorSum] using hn)

inductive Certificate where
  | done
  | exponent (fixed higher : Certificate)
  | prime (skip take : Certificate)
  | jump (bound : ℕ) (rest : Certificate)
  | automatic
  | solved (index : ℕ)

def checkBounds : State → Bool
  | .search n s p r =>
      decide (209075158128769≤n*tailMinimum p r) ||
      decide (6377292*n≤4782968*s) ||
      decide (14348906*(s*tailNum p r)≤19131876*(n*tailDen p r)) ||
      decide (r=0 ∧ (n,s) ∈ exceptionCofactors)
  | .power n s p e r =>
      decide (209075158128769≤n*p^e*tailMinimum (p+2) r) ||
      decide (6377292*(n*p^e)≤4782968*(s*powerSum p e)) ||
      decide (14348906*(s*p*tailNum (p+2) r)≤19131876*(n*(p-1)*tailDen (p+2) r))

/-- A transparent square-root bounded primality test for kernel certificates. -/
def primeSqrt (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ ∀ m ≤ Nat.sqrt n, 2 ≤ m → ¬ m ∣ n)

theorem primeSqrt_iff (n : ℕ) : primeSqrt n = true ↔ n.Prime := by
  rw [primeSqrt, decide_eq_true_eq, Nat.prime_def_le_sqrt]
  constructor
  · intro h
    exact ⟨h.1, fun m lo hi => h.2 m hi lo⟩
  · intro h
    exact ⟨h.1, fun m hi lo => h.2 m lo hi⟩

/-- All states available to a certificate chunk have already been closed. -/
private def KnownClosed : List State → Prop
  | [] => True
  | head :: tail => head.Closed ∧ KnownClosed tail

private theorem closed_at {states : List State} (known : KnownClosed states)
    {index : ℕ} {st : State} (matchState : states[index]? = some st) : st.Closed := by
  induction states generalizing index with
  | nil => simp at matchState
  | cons head tail ih =>
    cases index with
    | zero =>
      have equal : head = st := by simpa using matchState
      exact equal ▸ known.1
    | succ next =>
      exact ih (index := next) known.2 (by simpa using matchState)

theorem checkBounds_sound {st : State} (h : checkBounds st = true) : st.Closed := by
  cases st with
  | search n s p r =>
    simp only [checkBounds,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with ((h|h)|h)|h
    · exact close_search_size h
    · exact close_search_high h
    · exact close_search_low h
    · exact close_search_exception h.1 h.2
  | power n s p e r =>
    simp only [checkBounds,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with (h|h)|h
    · exact close_power_size h
    · exact close_power_high h
    · exact close_power_low h

/-- Bisect the interval of odd possible first primes. The result is checked before use. -/
private def bisectOdd (test : ℕ → Bool) (start : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => start + 2 * lo
  | fuel + 1, lo, hi =>
      if lo + 1 < hi then
        let mid := (lo + hi) / 2
        if test (start + 2 * mid) then bisectOdd test start fuel mid hi
        else bisectOdd test start fuel lo mid
      else start + 2 * lo

private def overWindow (n s r q : ℕ) : Bool :=
  decide (6377292 * (n * q^(if r = 0 then 2 else 1)) ≤
    4782968 * (s * powerSum q (if r = 0 then 2 else 1)))

/-- Compute short pieces of the search from the arithmetic state. -/
private def autoClose : ℕ → State → Bool
  | 0, st => checkBounds st
  | fuel + 1, .power n s p e r => checkBounds (.power n s p e r) ||
      (autoClose fuel (.search (n*p^e) (s*powerSum p e) (p+2) r) &&
        autoClose fuel (.power n s p (e+1) r))
  | _ + 1, .search n s p 0 => checkBounds (.search n s p 0)
  | fuel + 1, .search n s p (r+1) => checkBounds (.search n s p (r+1)) ||
      if overWindow n s r p then
        let b := bisectOdd (overWindow n s r) p 64 0 ((Nat.sqrt (209075158128769/n)+2-p)/2+1)
        decide (Odd b) && decide (p≤b) && overWindow n s r b &&
          autoClose fuel (.search n s (b+2) (r+1))
      else
        decide (Odd p) && autoClose fuel (.search n s (p+2) (r+1)) &&
          (if primeSqrt p then autoClose fuel (.power n s p (if r=0 then 2 else 1) r)
           else true)

private theorem autoClose_sound {fuel : ℕ} {st : State} (h : autoClose fuel st = true) :
    st.Closed := by
  induction fuel generalizing st with
  | zero => exact checkBounds_sound h
  | succ fuel ih =>
    cases st with
    | power n s p e r =>
      simp only [autoClose, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with bounded | branch
      · exact checkBounds_sound bounded
      · exact close_power_split (ih branch.1) (ih branch.2)
    | search n s p r =>
      cases r with
      | zero => exact checkBounds_sound h
      | succ r =>
        simp only [autoClose, Bool.or_eq_true] at h
        rcases h with bounded | branch
        · exact checkBounds_sound bounded
        · by_cases upper : overWindow n s r p = true
          · rw [if_pos upper] at branch
            simp only [Bool.and_eq_true, overWindow, decide_eq_true_eq] at branch
            exact close_search_jump branch.1.1.1 branch.1.1.2 branch.1.2 (ih branch.2)
          · simp only [if_neg upper, Bool.and_eq_true, decide_eq_true_eq] at branch
            apply close_search_split branch.1.1 (ih branch.1.2)
            intro prime
            exact ih (by simpa only [if_pos ((primeSqrt_iff p).mpr prime)] using branch.2)

def checkCertificate (available : List State) : State → Certificate → Bool
  | st, .automatic => autoClose 16 st
  | st, .done => checkBounds st
  | st, .solved index => decide (available[index]? = some st)
  | .power n s p e r, .exponent fixed higher =>
      checkCertificate available (.search (n*p^e) (s*powerSum p e) (p+2) r) fixed &&
      checkCertificate available (.power n s p (e+1) r) higher
  | .search n s p (r+1), .prime skip take =>
      decide (Odd p) && checkCertificate available (.search n s (p+2) (r+1)) skip &&
      (if primeSqrt p = true then checkCertificate available (.power n s p (if r=0 then 2 else 1) r) take else true)
  | .search n s p (r+1), .jump B rest =>
      decide (Odd B) && decide (p≤B) &&
      decide (6377292*(n*B^(if r=0 then 2 else 1)) ≤
        4782968*(s*powerSum B (if r=0 then 2 else 1))) &&
      checkCertificate available (.search n s (B+2) (r+1)) rest
  | _, _ => false

theorem checkCertificate_sound (cert : Certificate) (st : State) (available : List State)
    (known : KnownClosed available) (h : checkCertificate available st cert = true) : st.Closed := by
  induction cert generalizing st with
  | done => exact checkBounds_sound h
  | automatic => exact autoClose_sound h
  | solved index =>
    simp only [checkCertificate,decide_eq_true_eq] at h
    exact closed_at known h
  | exponent fixed higher ih₁ ih₂ =>
    cases st with
    | search n s p r => simp [checkCertificate] at h
    | power n s p e r =>
      simp only [checkCertificate,Bool.and_eq_true] at h
      exact close_power_split (ih₁ _ h.1) (ih₂ _ h.2)
  | prime skip take ih₁ ih₂ =>
    cases st with
    | power n s p e r => simp [checkCertificate] at h
    | search n s p r =>
      cases r with
      | zero => simp [checkCertificate] at h
      | succ r =>
        simp only [checkCertificate,Bool.and_eq_true,decide_eq_true_eq] at h
        apply close_search_split h.1.1 (ih₁ _ h.1.2)
        intro pp
        exact ih₂ _ (by simpa only [if_pos ((primeSqrt_iff p).mpr pp)] using h.2)
  | jump B rest ih =>
    cases st with
    | power n s p e r => simp [checkCertificate] at h
    | search n s p r =>
      cases r with
      | zero => simp [checkCertificate] at h
      | succ r =>
        simp only [checkCertificate,Bool.and_eq_true,decide_eq_true_eq] at h
        exact close_search_jump h.1.1.1 h.1.1.2 h.1.2 (ih _ h.2)

end OddValuation14



namespace OddHighExponent
theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

end OddHighExponent

namespace OddHighExponent
open Finset
def primeCoordinates (n : ℕ) : List (ℕ × ℕ) :=
  n.primeFactors.sort.map (fun p => (p, n.factorization p))

theorem mem_primeCoordinates {n p a : ℕ} :
    (p, a) ∈ primeCoordinates n ↔ p ∈ n.primeFactors ∧ a = n.factorization p := by
  simp only [primeCoordinates, List.mem_map, Finset.mem_sort, Prod.mk.injEq]
  constructor
  · rintro ⟨q, hq, rfl, rfl⟩
    exact ⟨hq, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨p, hp, rfl, rfl⟩

theorem primeCoordinates_pairwise (n : ℕ) :
    (primeCoordinates n).Pairwise (fun x y => x.1 < y.1) := by
  simpa only [primeCoordinates, List.pairwise_map] using n.primeFactors.sortedLT_sort.pairwise

theorem primeCoordinates_length (n : ℕ) :
    (primeCoordinates n).length = n.primeFactors.card := by
  simp [primeCoordinates, Finset.length_sort]

theorem primeCoordinates_prime_pos {n : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : x.1.Prime ∧ 0 < x.2 := by
  obtain ⟨p, a⟩ := x
  obtain ⟨hp, rfl⟩ := mem_primeCoordinates.mp hx
  exact ⟨Nat.prime_of_mem_primeFactors hp, by
    rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp⟩

theorem primeCoordinates_odd {n : ℕ} (hn : Odd n) {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : Odd x.1 := by
  obtain ⟨p, a⟩ := x
  exact hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hx).1)

theorem primeCoordinates_prod_map (n : ℕ) (f : ℕ × ℕ → ℕ) :
    ((primeCoordinates n).map f).prod =
      ∏ p ∈ n.primeFactors, f (p, n.factorization p) := by
  rw [primeCoordinates, List.map_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _),
    Finset.sort_toFinset]
  rfl

theorem primeCoordinates_prod {n : ℕ} (hn : n ≠ 0) :
    ((primeCoordinates n).map (fun x => x.1 ^ x.2)).prod = n := by
  rw [primeCoordinates_prod_map]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

theorem primeCoordinates_three {n : ℕ} (hodd : Odd n) (hthree : 3 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n = (3, n.factorization 3) :: xs ∧
      ∀ x ∈ xs, 5 ≤ x.1 := by
  have hp : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, hthree, hodd.pos.ne'⟩
  let tail := n.primeFactors.erase 3
  have htail (p : ℕ) (hp' : p ∈ tail) : 5 ≤ p := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp'
    have hmin := (Nat.prime_of_mem_primeFactors hmem).one_lt
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hmem)
    omega
  have hlo : ∀ p ∈ tail, 3 ≤ p := fun p hp' => (show 3 ≤ 5 by decide).trans (htail p hp')
  have hn3 : 3 ∉ tail := Finset.notMem_erase _ _
  refine ⟨tail.sort.map (fun p => (p, n.factorization p)), ?_, ?_⟩
  · rw [primeCoordinates, ← Finset.insert_erase hp, Finset.sort_insert (· ≤ ·) hlo hn3]
    rfl
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact htail p ((Finset.mem_sort (· ≤ ·)).mp hp)

end OddHighExponent

namespace OddHighExponent
open Finset

theorem lastRepeated_of_max {xs : Coordinates} {q e : ℕ}
    (ho : xs.Pairwise (fun x y => x.1<y.1)) (mem : (q,e)∈xs)
    (max : ∀ x∈xs, x.1≤q) (rep : 2≤e) : LastRepeated xs := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    cases xs with
    | nil =>
      have h : (q,e)=x := by simpa using mem
      simpa [LastRepeated,←h] using rep
    | cons y ys =>
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp ho
      have rest : (q,e)∈y::ys := by
        rcases List.mem_cons.mp mem with eq|h
        · have a := head y (by simp)
          have b := max y (by simp)
          rw [←eq] at a
          omega
        · exact h
      exact ih tail rest (fun z hz => max z (by simp [hz]))

theorem powerSum_three (a : ℕ) : 2*powerSum 3 a+1=3^(a+1) := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [powerSum_succ_mul,pow_succ]
    omega

end OddHighExponent


namespace OddValuation14
/-- Gamma-coded positive integer and the unused high bits. -/
def readPositive : ℕ → ℕ → ℕ × ℕ
  | 0, code => (1, code)
  | fuel+1, code =>
      if code % 2 = 0 then (1, code / 2)
      else
        let result := readPositive fuel (code / 2)
        (2 * result.1 + result.2 % 2, result.2 / 2)

/-- Prefix decoding is untrusted data preparation: the existing logical
certificate checker verifies the resulting tree independently. -/
def decodeAux : ℕ → ℕ → Certificate × ℕ
  | 0, code => (.done, code)
  | fuel+1, code =>
      if code % 2 = 0 then (.done, code / 2)
      else if code / 2 % 2 = 0 then
        let left := decodeAux fuel (code / 4)
        let right := decodeAux fuel left.2
        (.prime left.1 right.1, right.2)
      else if code / 4 % 2 = 0 then
        let left := decodeAux fuel (code / 8)
        let right := decodeAux fuel left.2
        (.exponent left.1 right.1, right.2)
      else if code / 8 % 2 = 0 then
        let bound := readPositive fuel (code / 16)
        let rest := decodeAux fuel bound.2
        (.jump bound.1 rest.1, rest.2)
      else if code / 16 % 2 = 0 then (.automatic, code / 32)
      else
        let index := readPositive fuel (code / 32)
        (.solved (index.1 - 1), index.2)

def decode (fuel code : ℕ) : Certificate × ℕ :=
  decodeAux fuel code
end OddValuation14



namespace OddValuation14
private def dictionary : Array (Array (ℕ × ℕ)) := #[
  #[(0x5555,2), (0xaaaa,2), (0x55555555,4), (0xaaaaaaaa,4), (0xaaaaaaaaaaaaaaaa,8), (0x5555555555555555,8), (0x555555,3), (0xaaaaaa,3), (0xf3de,2), (0x79ef,2), (0xf79e,2), (0x7bcf,2), (0xe7bc,2), (0xe3de,2), (0xf1ef,2), (0xe78f,2)],
  #[(0xc78f,2), (0x3de0,2), (0x78f7,2), (0x3c7b,2), (0xc79e,2), (0x7bc,2), (0xe3cf,2), (0xc7bc,2), (0x79ea,2), (0x78f3,2), (0x79e,2), (0x1ef0,2), (0xf555,2), (0xc1ef,2), (0xd555,2), (0x83de,2)],
  #[(0x783d,2), (0xf3d,2), (0x3cf,2), (0x1e3c,2), (0xaaaaaaaaaa,5), (0xe3de0f,3), (0xfdd8,2), (0xf55555,3), (0xf78f,2), (0xd55555,3), (0x55555555555555,7), (0x3c7bc1ef,4), (0xaaaaaaaaaaaa,6), (0x1e7bcf,3), (0x1e78,2), (0x79e3,2)],
  #[(0x78f783de,4), (0x7aaa,2), (0x3cf79e,3), (0x1ef1,2), (0x78f1,2), (0xf1ef07bc,4), (0xfbb0,2), (0x7eec,2), (0x3d55,2), (0xaaaaaaaaaaaaaa,7), (0xe3cf1e,3), (0x3de7,2), (0x3c78,2), (0xe3c79e,3), (0x879e,2), (0x78f,2)],
  #[(0x79e3de0f,4), (0x7bc78f,3), (0x7aaaaa,3), (0xf3c0,2), (0x1e7b,2), (0x3dea,2), (0xfeec,2), (0xc3cf,2), (0xf3c7bc,3), (0xaaaaaaaaaaaaaaaaab,9), (0xf3de78,3), (0x3c079e,3), (0x79e0,2), (0x1e78f,3), (0xf3d5,2), (0x1e3cf1,3)],
  #[(0xc7bd,2), (0x555555555555,6), (0x7f76,2), (0x78f3c78f,4), (0x3de0f79e,4), (0xaaab,2), (0xf5555555,4), (0xf760,2), (0x7bd5,2), (0x3de3cf,3), (0xf03c,2), (0x1ef07bcf,4), (0xaaac,2), (0x78f1e78f,4), (0xf781,2), (0x1ef3de,3)],
  #[(0x3de0f78f,4), (0x7aaaaaaa,4), (0x3c79e3,3), (0xf555555555,5), (0x783de7bc,4), (0x1ef07bc78f,5), (0x3de,2), (0xf01e,2), (0x7bc0,2), (0xdd8f,2), (0x3cf1,2), (0xf3c7bc1ef,5), (0x783de3c79e,5), (0xe7bcf79e,4), (0xfbb1,2), (0x781e,2)],
  #[(0x3c0,2), (0x3f76,2), (0x3c78f783de,5), (0xf763,2), (0xbd55,2), (0x78f3de,3), (0x3fbb,2), (0x555555555555555556,9), (0xab1e,2), (0x79e03c,3), (0xe079ef,3), (0xf761,2), (0x3c7bc1,3), (0xe3de0f79ef,5), (0x7aaaaaaaaa,5), (0xaaaaaaaaaaaaaaaaaa,9)],
  #[(0x3d5555,3), (0xf1e,2), (0x1e78f1ef07bc,6), (0xf3de7bcf,4), (0xc7bc1ef3de,5), (0x7bc0f0,3), (0xaab0,2), (0x1ef1e3cf1e,5), (0xf3d555,3), (0x3de0f79ef03c,6), (0xeaaaaa,3), (0x5555555556,5), (0xeec0,2), (0xbf76,2), (0xf03cf,3), (0xe1e7bcf79e,5)],
  #[(0x78f3c78f783de7bc,8), (0xf781e079ef,5), (0xf01e78f783de,6), (0x3def,2), (0xc7879e,3), (0xf555555555555555,8), (0x3de078,3), (0xf3de78f,4), (0x5555555558,5), (0x3cf7,2), (0x1ef07bcf781e,6), (0x3c0f3de,4), (0x7bd555,3), (0x555555555555555555555555,12), (0x1fbb,2), (0x79ef3de7,4)],
  #[(0xf3de7bc,4), (0x560f,2), (0xf3c079e3de0f,6), (0x781,2), (0x3de0f1,3), (0x78f78f,3), (0xac0f,2), (0xab0f,2), (0x78f783,3), (0x79e3de,3), (0x1e3cf1e3de0f79ef,8), (0xeaaaaaaa,4), (0x1fdd,2), (0x3d555555,4), (0xeecf,2), (0x1e7a,2)],
  #[(0x79ef3c079e,5), (0xf767,2), (0x7bc0f03cf79e,6), (0x1e7bcf1ef0,5), (0x79e7,2), (0xf781e079ef3c7bc1,8), (0x1ef1e7bc,4), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,16), (0x55555555555555555555555555555555,16), (0xbd5555,3), (0x79eaaaaa,4), (0x1e78f783de3c79e,8), (0x3c79e3c7bc1ef3de,8), (0x3cf1ef07bc78f,7), (0xe7bcf1ef,4), (0x79ef3c,3)],
  #[(0xfbb3,2), (0x7aaaaaaaaaaa,6), (0xaaaaaaaaaaaaab,7), (0x79ef3c7bc,5), (0xf3de78f78,5), (0xeec1,2), (0xbdea,2), (0x3c7bc79e,4), (0xaaaaac,3), (0xf3d55555,4), (0x3cf555,3), (0x7bde,2), (0x3cf5,2), (0x781e7bcf1ef,6), (0x78f0,2), (0x7bc79e,3)],
  #[(0x3c0f3de78f783,7), (0x1ef,2), (0xf1e78f,3), (0x81ef,2), (0x3c7bc1ef3de078,7), (0xd5555555,4), (0xaaaaaaaaaaab,6), (0xfdd9,2), (0x9fbb,2), (0xbeec,2), (0xeec3,2), (0x3cf1ef07bc,5), (0xe3c7bc,3), (0x5555555555,5), (0xd5555555555555,7), (0xe3c78f,3)],
  #[(0x3c78f1ef,4), (0x555555555555555557,9), (0x63cf,2), (0x561e,2), (0x1ef7,2), (0x79e3c3cf,4), (0xadea,2), (0x1e78f0,3), (0x7dd8,2), (0x6f55,2), (0xf1e7,2), (0xf3c7bc1ef1e3cf1e,8), (0xbd555555,4), (0x3cf78f,3), (0xd555555555555555,8), (0x3de7bc,3)],
  #[(0xb1ef,2), (0x3de0f78f1e78f1ef07bc,10), (0x1e7bde,3), (0xaaaaaaaaaaaaaaaaaaaaaaaa,12), (0x7aaaac,3), (0x78f1e,3), (0xaacf,2), (0xdd87,2), (0xbfbb,2), (0x3c79ea,3), (0xf03cf79e3de0f,7), (0xfbb7,2), (0x55555558,4), (0xaaaaaaaaab,5), (0x3de1,2), (0x7aac,2)]
]

private def inflate : ℕ → ℕ → ℕ
  | 0, _ => 0
  | count + 1, word =>
      let token := word % 512
      let index := token - 256
      let row := dictionary[index / 16]?.getD #[]
      let entry := if token < 256 then (token,1) else row[index % 16]?.getD (0,1)
      entry.1 + 256 ^ entry.2 * inflate count (word / 512)

private def s0 : State := .search 1771 2304 113 4
private def z0 : Certificate := (decode 4096 (inflate 61 0x13fb64e331600f46206b0785075a5899c5bf81ea2ab28ab1757f4000f904360eb0781ed8f01d31e238568d2b0f4cffe0781f18ae03e31861ebac7bb92c59be81ec34e11f02)).1
private def s1 : State := .search 1771 2304 107 4
private def z1 : Certificate := (decode 4096 (inflate 77 0xf3886e98552a7c36c2b3d6202c12eb19a2ed15c3c91871da7ead57661e6d206c078c5a006186d707abda89867a3c85c08d576005825d632e03ddd1d8ac658f24583c2823cab15a2b199495beb1c2c44aaa0f37d44ced5)).1
private def s2 : State := .search 1771 2304 101 4
private def z2 : Certificate := (decode 4096 (inflate 100 0x7b0a8c1e5ea7dba9e783d4ac339b1e2155564c9ba34f73c0df152b30f35303745483c0faee630f03603c62d802c4663c608c2b07abd9515a36f52b0cf811798ae93ff74787b105709cd801280f44a06ba0fda6d83d811e2ec0f8ac658f03d357604609a39e02b0f540580f7fb4a8ced5)).1
private def s3 : State := .search 1771 2304 89 4
private def z3 : Certificate := (decode 4096 (inflate 87 0x67d00787a9ceec1e9daa95ca7bdc3c3dc94251a5ec780aff58819ed17903cd4c0557220f5567e5530bae6304d31e1ec7b0f07956999300e283c85c18ac63b73be9ee783ab88f571ecf68b075b6b3a74fd5e9a9f8a5874a00568d2a982eb1ec14b31c)).1
private def s4 : State := .search 1771 2304 71 4
private def z4 : Certificate := (decode 4096 (inflate 69 0x183ddd16feb7b8e83243c3cc5a017733f6b294a07df1cef6a903cfb768d2b14f577baaaa1068298a6e1e96d32d4e77b54802e36a9789fae0f4e0d3768d728be8fe2b8daa581e961ef07822b0fb00)).1
private def s5 : State := .search 118349 155520 103 3
private def z5 : Certificate := (decode 4096 (inflate 80 0x78516aaa59342ab40fb0aacf326f783ecdfd6cc9b137e559a64d15c803cf5395711eaf28c13dd0f3955b864d6c95ff9d504604a3050a9caac0710b970559628b87b110240c3e376155cfe3727d0ccdd555b34c68e561e9be0105)).1
private def s6 : State := .search 131747 172800 101 3
private def z6 : Certificate := (decode 4096 (inflate 68 0xde01d0f045eeb13cf19d624f5047254acdbc8d5fdd1523dc7755222af85076e92d77351cbb80e6d3fb64ae777f56596e47a9ce9e2b533c4731715a9c6248c078cea03a79749cc1b4aa83cdf05)).1
private def s7 : State := .search 136213 178560 97 3
private def z7 : Certificate := (decode 4096 (inflate 70 0x3a3aa01b0dab056451a2b90909560ad0a33de3fbc8d5fd5e07b9c5f0f8993c150146f5d51e14580c11bd26ede43010533cdc0325aeccdd5c28ae1e772cd3c563350cc61e06c078c5a006186d72b12a)).1
private def s8 : State := .search 149611 195840 83 3
private def z8 : Certificate := (decode 4096 (inflate 69 0x1aab83de9231935b3a931822b10f57ede4243068299e6fbdb942e01e11be33b7539039d7b8a8231a4c78b5d3e1b38829b66e78b5d3e1b31823003d301e1e62d05404ac3d075656e0c8743e1bff95)).1
private def s9 : State := .search 158543 207360 73 3
private def z9 : Certificate := (decode 4096 (inflate 75 0x5981f09cdc9e047dbb03f55707bdfd6a1fb4db3a931a4b064ddbc84860d056ecda9760974380f018236a4d0adecf2157f562bed3799ac66297f8a6f4787a9cde37b45e100281347549158018687a02b0e5aaaa105)).1
private def s10 : State := .search 2233 2880 83 4
private def z10 : Certificate := (decode 4096 (inflate 91 0x7bf243cda5fd85260f52ad67a962b361fe754922f67892f7314397f551f4dfe48a0063ea958010aa1ea6390247ced00f367c08c6de3c4860de201c78b0f09c15806d52dca4b12173a0715f01e07a02b173af4ac3d33ee63f582b730c6d67a95b5eb36db54cfec)).1
private def s11 : State := .search 2233 2880 73 4
private def z11 : Certificate := (decode 4096 (inflate 112 0xb36f346ef80414d9760f7c6bce394c150146dedc8f6c394c14d7370f68aba1ec44152b6e8664ac4d58298dbc78b5d3dd5048a6f4f52cbc48a367ba854501dbb1958010e98ac0f4b79cab001dbc849e0a586faee2b92b131efebcc6c5615bd3d41229a28c4b22f928e62c79678921e48c740522fcc00f44bd8609c62cfa55)).1
private def s12 : State := .search 2233 2880 47 4
private def z12 : Certificate := (decode 4096 (inflate 145 0x128d03c25d212ab4a8d5a8e1685f8c07c241f0656519ef1f3db0e525619cda610b812528c1e95cee48c1bed85576607ee960f098b01ebe3924118926845a9c0f600b9f8caa5715dee6b7d41d5683b9b7bda0fda2a95ed7bdbbf2df2fe9e64d6abedc1ef3955825fada3ff74df4461b7a30ac1bd5c3d1a79b3e045e17f6b09a373f1a58ae53d5cff9807ed154af6bdcd8108dd2adcb26ea7ca72b24fb755f1e30becfb06)).1
private def s13 : State := .search 112189 147456 103 3
private def z13 : Certificate := (decode 4096 (inflate 77 0x1f2aa9564d5a90bbe04a2a342346ef813f28d6407d9a48b94fb7501bc8d4e5661fb4d7735952e23f1941b91ed87ee365dacdbc0f411603cc849e04619d553118b8d4ac7b8bc0d5206c192c1ba60f8021d1e55479624f05)).1
private def s14 : State := .search 126511 165888 97 3
private def z14 : Certificate := (decode 4096 (inflate 80 0x9fdcb0b4582332a587c483e630458eb23fbc03a1efead43deddf15c860603046854acb72b46220a5c07bba29f1af39e0f046f4980717c3d5208acb28f224879cac1e1419e42bad66b131e48c078c5b00588cb3e00580f3d4b7ee)).1
private def s15 : State := .search 140833 184320 79 3
private def z15 : Certificate := (decode 4096 (inflate 76 0x1c42c98eda524932678ceb132177c020aa8a3596e585a2c0608ad03d5c3d30de01fd9053dcdf772bc9c02ee37d76ee5780829f66f799ad4e317f63a03d7932ac14c16ba7bab8400985863b1593960f07a5581fed05)).1
private def s16 : State := .search 145607 190464 79 3
private def z16 : Certificate := (decode 4096 (inflate 74 0x3218ece415d1468ae431c7b94c14ba0f7751ecb72c2d5a0abd9b1e2d74f92c61554975dcd9fbb1e42cab052e97d773b407ac7b772bbba29bd1e1ea7378de8f0f5395653640e3a8544c00f8dc9e3f382c1edad95)).1
private def s17 : State := .search 2387 3072 79 4
private def z17 : Certificate := (decode 4096 (inflate 61 0x122d855272ae67b750183a6e7317158548a05e2a6509590b01ca51fcc2b5159f7e604b6f3632b456140783ab213455545dea56e618dad56407be3858843d4ac7bc074cad27)).1
private def s18 : State := .search 2387 3072 71 4
private def z18 : Certificate := (decode 4096 (inflate 113 0x12bd55c1eff37f498f16ba7c9630aaa4baee6de3c5ae9f0d98c11658d07ec2c1af8230a4c1ea503e26c38f662940f89b7a0778a1ea6c7e2a6c18ad4be4005cf0159c7a048367eec790b2ac14ba5f5dcb7763d82968bebb8d52ad61e9cab59edde9ced00f3a83abfb2da6dfbe14b1ec091f4b80de245002b005d4abbf2ac3e55)).1
private def s19 : State := .search 2387 3072 65 4
private def z19 : Certificate := (decode 4096 (inflate 73 0x38a753e57f5791eaf28c1646850456a1eafebc4eb60a5d6faec01ebaa7260acd9b42b7b3c855fd58af6ef4e7680a44ce1b0458c33247a967c29754962c5ce80a40f7174bff3aa06c00f44bd8601eca8ced5)).1
private def s20 : State := .search 2387 3072 43 4
private def z20 : Certificate := (decode 4096 (inflate 143 0x5ab1e017997fee8f2abca8d1b1e49d05468556a4e5b67e32a8f0ab16c9faead9e2c2ab54c9ae47b61b56045c27f15c784bf2b03d547bc0d615480e9e2b1c2b01f0d1ccebc780dee903fe4ab3abf5b8fe83aac87736f66506d877e3265938315c57367842edf1a79b3e54cca303f56ab5bda79dbf85c18cdf800de8790bee9785eee65c9d783c85954bc6fed37b9a3da8a0a8cf085dbe34f367ca999461fc00cf29)).1
private def s21 : State := .search 116809 153216 101 3
private def z21 : Certificate := (decode 4096 (inflate 78 0x714ea7cafeaf23ec57990c76720a5c47e328372c2d15554950f5dc128c1579c07b94c152146b2dcb0b27829c2ec00986f03caaa4c570f547bd241f15a99e0f52c604a25d0e9c66247a983b0e29802c07a30aa60bac7b05)).1
private def s22 : State := .search 122507 160512 97 3
private def z22 : Certificate := (decode 4096 (inflate 65 0x16cea7ca0f045907ed365b96168b0782302a52bd55c1eff37f49bb79090c1a0a679b87a61bc03c1e08bdc6803d754e4c14b0038be1f82ab8ae1e48c38ec8eac60a0d0957222b0f4df2a)).1
private def s23 : State := .search 133903 175104 73 3
private def z23 : Certificate := (decode 4096 (inflate 82 0x3a92d0f53a0a75bb457218ed4d5a0a5847f69bc0faee6a34f367c0aee839b07a61bc8d41e08af37b7506cfddc4d8eaaa4aaef6efa5d803d196ac14f33785eec7b052c68a68e75eca8b192fccb1594d9038dab8b0043a62b0e5aaaa105)).1
private def s24 : State := .search 150997 196992 61 3
private def z24 : Certificate := (decode 4096 (inflate 82 0x1ef1fd94469d052e33f1928c1644790bce97c1fda8be1f120fb0c115eef6ecfbe35e73c1e08ac77b767dbd9e42afebac6ccb7a3c3d411698dd06487b2a2df62cd0ba69e23998a503e26d58123e996ad5ab2f3272c59e84b007954b7de)).1
private def s25 : State := .search 2849 3648 67 4
private def z25 : Certificate := (decode 4096 (inflate 74 0x1e183a69efbca9e0652940f1e1ea58b1b8e065b4ce0ac0f19ff615a4509a12c07a6f814f87932a1c72046c9bc8e654efe0f265272b488aa59c5301e2e1863dfd9a190bbe005603aae62ab003c5d5788e20dabb9)).1
private def s26 : State := .search 2849 3648 59 4
private def z26 : Certificate := (decode 4096 (inflate 115 0x455ef1fde7378304685483dbdb950a08fa9352ad723871560aa5b73be7680a44ce2c3dbb85f199f40523c939558cef78f917938453abcca871881e9b7f2747ceeb90b2a98dbcb75ed44de0fbccd6a718bfb2a4d0bbccd633ee2b05ddd14a55ac3d3956b3dba83a3ec327512b29f8b8f91545018301f54ad1585557e5f633f583e55)).1
private def s27 : State := .power 77 96 37 1 4
private def z27 : Certificate := (decode 4096 (inflate 99 0x59ab056e7bc61ba894987f00fcb4b7c92c5fa7dba836787b132177c14b04f7734df5035737ced081e3cdb1faee95c9736aff347b2a2d33f18f3885931db455524e3260fb56047ae037a2332d23aa06bd2fb77a796d99ea72ab6cbf5bafa80b96e6c740deaf8e3ef1e3f03f2aa3e02ab)).1
private def s28 : State := .search 135751 177408 71 3
private def z28 : Certificate := (decode 4096 (inflate 74 0xf135dae2a08e2a96f39bad82a628d65b96cafd045a6b27df1af38e53e13bf698140aed6e01052f97d771ad1576ee9777453453473c13e14bb007b2be2a6c81cf2c63a02901ec4409003c8703e04609095ab12a)).1
private def s29 : State := .search 148379 193536 61 3
private def z29 : Certificate := (decode 4096 (inflate 82 0x3a9b33c472eed39b3c28372d94ee4904596b27df1af3875704774983d30de07a03492ddeddf4bb04ba1d3882964bebb0f52ad723a74158b369968a3139764983d4a07c4dbd2458c31e12eb1a3ef356478f00fb92c3c2705601b54b7de)).1
private def s30 : State := .search 3157 4032 61 4
private def z30 : Certificate := (decode 4096 (inflate 71 0x1e33e8079b1e58ae27da6799f40baa48d8933cf290890774bb9e9fe82ada190bbe005691154b7d540cea5b1881ab2d4e173af756b0e73df901e7a9624e60f2ff0787ad396e3c8173aa986d68e20dad27)).1
private def s31 : State := .search 3157 4032 53 4
private def z31 : Certificate := (decode 4096 (inflate 107 0x7a57aacdc63e6b8d62f3d78993f84eeee8ed2ec12e78baa08af17da7df9289fb8aee77751f61549cab99edd40e3e45e49cb924c3c9950e3124584b699562b4561555a2354ceb3ef23f970bdd8f7c217ed51f61fe754b15e4fb487a5b798e663b16ac7c8aa25bcf4ff40f781ab03d2d8c41d8109fa5f9be55)).1
private def s32 : State := .search 155617 202752 59 3
private def z32 : Certificate := (decode 4096 (inflate 76 0xc863b5321835ddc7fb4f3c67589cbc82057711cd83d30de01fd9053dcde9760974381e55bbb5ddd17c95898f7f5e6374192a2ce56f718d52ad72a2cf60036d9107a398b8ac280f07566fc3dc885ce0b14e47965df2a)).1
private def s33 : State := .search 3311 4224 59 4
private def z33 : Certificate := (decode 4096 (inflate 87 0x46f074d903be545633f15c747d84b1f126b563c3d245623dbb3e1e4ca112460b8e8e7b9496079cad096faa60f2efc1f5168dba752d8c40d596ac7ff67f21801607931a87f29ee173c1f4f3c939829c6175cc557220f5540ebd2cba956036b3d4b127)).1
private def s34 : State := .search 3619 4608 53 4
private def z34 : Certificate := (decode 4096 (inflate 100 0x91e0e9b2071fb973fb9f52ad72a2cf601f3ccfa03118b63f161fa0a7408b39e07cf33f2460b8e8e7b9496079caf1b7a06ac8ce52941eeb28eaf289e4272655cc74a43fc97b0dbd0760b8daa583d37a0ec0944f2137e58ceb01e389405611859b7a02ab01c53e9cc2b4e0c15833aacf729)).1
private def s35 : State := .search 77 96 43 5
private def z35 : Certificate := (decode 4096 (inflate 114 0x7a6747c2e3719ea960deee65c711e1e8d7c61501822b8dedd5eb9d01eb9ddfd5caf6ea0d9fb0b04a8ace7ed51f61fe75708a77bc7c8bc9397249a799f40baa48c1c7d855601b6c055766563de58b07e954ac787d2c6f5e7a7418aeef5dc5769c88cb54adafbc4056159c018ea05543de202c07bf99bd550072d5745bc69cad27)).1
private def s36 : State := .search 77 96 31 5
private def z36 : Certificate := (decode 4096 (inflate 87 0x62da980de37a3cd29560a8de037a5b798700db2f92fb7502eb12c9a120f2a95de73685621b9461e57e84b94ffde3fcb80e9a3186ac674f47e769fcaa591fa3e8ab74f7f9df96d99e32a5679cd9fd01589f5b3dcdab8fdc7fbb2fcaa560faa95b1c)).1
private def s37 : State := .search 77 96 19 5
private def z37 : Certificate := (decode 4096 (inflate 107 0x48e513c3c3d9e07a7a548f6c755392a5158e2c28c01929ee525888bdf72583c1e956075530715046eec53dca69bb9bcf38a4eeaa29937ac7b517efee7d600f467bc7b9bc2ef3358cb1e924b7b9aeac78b73be5a1eb0b78795390408bc8fd75e66b538c52556f737fbf25628b83cdf06bb85ddcc7752a95b1c)).1
private def s38 : State := .search 847 1064 43 5
private def z38 : Certificate := (decode 4096 (inflate 40 0x849e956f76ec7f947a9b5391e581e9be0c6099b9e02b0f5573335c3dca501eaba16212552c1efe807bc69cad27)).1
private def s39 : State := .power 7 8 11 2 5
private def z39 : Certificate := (decode 4096 (inflate 63 0x7a15383daee17cf552cfd14a87513aa5a1f3b5de3d87c6ded588315c1ebb9683e30d0936bd5adf3b6bd560756ead62e1778f4ae07ed45154edbdc58aa588c2b231076fc18f6bb)).1
private def s40 : State := .search 1547 2016 127 4
private def z40 : Certificate := (decode 4096 (inflate 55 0x5981f5dc5a0e6cf0a0eb4b1338b7f03d138f185de5547d874d158cf57a723ab2061aaa61b551f063003e25c890961ea8f8016242587aa3e00601eaf4df06)).1
private def s41 : State := .search 1547 2016 107 4
private def z41 : Certificate := (decode 4096 (inflate 111 0x468010b2a9b6ed2385c00d3769107a62ab38f5e75427654a7f2e9396232c780aae441eaa81d58f79cde0007885555932679c420084a353dcf01558c64d19a8400bc8fc63c67501d3cba4e60da5540eac7bce5580097b1e02bfd621d1e3cdd332a40faec18c57607d760c5f07e31e316c016232cf801635fa733f080327)).1
private def s42 : State := .search 1547 2016 97 4
private def z42 : Certificate := (decode 4096 (inflate 100 0xe8ced00f361b61ecb39b60554f2a9465aa5a27e31e7508020d8f863d7c0ab779900d8ef6a9455ea5669dba1b315927dba80d4d54e326e950999528d4e0ad815530dacf582a3e981e8bbd4c77601c5e385e27bba201e552b84f5791c3a005751cdba5002b46a7056c0aa986d6ca958fa55)).1
private def s43 : State := .power 91 112 17 1 4
private def z43 : Certificate := (decode 4096 (inflate 72 0x91792b85f3b5743d882b84ff6bca9c620ead23dcd9f2ba7b8fbcddb7383b719a84a8be5f5d8f32562f71d66f32d157671e173f16dbbdfcaaa92b3abccb44783d83d19461ead28c7b94c150f1e8115c9ebb)).1
private def s44 : State := .search 122759 161280 101 3
private def z44 : Certificate := (decode 4096 (inflate 87 0x780fb93a7e2236fab30a8d15af38756ab2cf5ddf15af38dab02465183d898e408f376000f67b2bff3aa72f8a959b781e823a2a41e07d76b7189ce9abb5b8c4e5603ca9c81cf2c61c52f8ea81ac2d50d0f41d573f99e29607885405810a557c20105)).1
private def s45 : State := .search 126217 165760 103 3
private def z45 : Certificate := (decode 4096 (inflate 79 0x7bc1f669235aa41ec4f05649f6ea7a57118c491689f6ea0d9e1ec4c9e045b47e33e2f743d258326f8c2a920f8ad4e40e7e34e5603d9ecaf272a2b4fe5d0e03c9161d28dd8cc12f8bd85607887600b03c85c00c10b2a9623905)).1
private def s46 : State := .search 136591 179200 101 3
private def z46 : Certificate := (decode 4096 (inflate 71 0x60abce79cb72a5bc8d4e567ac43af321218298aed15c803cf5045b07ed36c95ff9d504785480135a9c81cfc6822b2cb723d4e74f15a9c82a258c3c464f0240cf479615874b5a8187c0106cf2aa79eb05)).1
private def s47 : State := .search 143507 188160 97 3
private def z47 : Certificate := (decode 4096 (inflate 78 0x355229515d4736a0dcad14e82bc28c0faee69eb052e83fb4de07d76b6783d4115a07d8a3ed92bff3aa9201937aea8f08e414b6df5d80261628bf9208acb28f34b2a43c7ec4c7922c07b3d1e58cc13473a7b91f9c30f4b7ee)).1
private def s48 : State := .search 1729 2240 103 4
private def z48 : Certificate := (decode 4096 (inflate 62 0x3455d8298d8140aec1501db8cf79011361c7b4278fa0f5d7588120d81403c43a5480edf05801ec995743582c3de06c0b5ce2048089b7ab81e56e29600171b54b2ef801601f06)).1
private def s49 : State := .search 1729 2240 97 4
private def z49 : Certificate := (decode 4096 (inflate 83 0x6f6e50b807846faeddcaf01053ecdef335a99e239052c64ac5178e41501db8cd42545801c5e67ab8ec564e583c1e95607fb157172eb5d3e1b31823aa4da2ae8f60a58c958bdc60b5c8f939801c5fc907581ed871e30bbcb2ed7540d6ed5)).1
private def s50 : State := .search 1729 2240 83 4
private def z50 : Certificate := (decode 4096 (inflate 77 0x1d18ad79c19c812328c1faa801ef1fde01ee9053c5d81f65b91ed871e82bf780cfb2dc8f6c38f414df37b5eab010576cdbb79093c155b368d7c5efb9bb8026b1963f5a2b879230e3b23ab182834255c88ac3d37c150f1e)).1
private def s51 : State := .search 1729 2240 67 4
private def z51 : Certificate := (decode 4096 (inflate 129 0x166b5386180f3d2bcaf73603de02f9a946c79802b02e6d3fcd472045c27f161f5b3c7055ac7bdcf657fe754b16bac4f3c675547849e045711cd879539039f8d24d3e09eebda8a061f5beea0e2120831821c0f8015a2b31585391e5b8f675c36e9d485de555d5187f07d3cf346ef801745fda6f6168b0755ae5fadd7d41d6078b83de0ef1a900f080743cb1789fb4ca53f00)).1
private def s52 : State := .search 1729 2240 59 4
private def z52 : Certificate := (decode 4096 (inflate 119 0x73b060173a1dab52e61f3f1663db0e3c6fbb03e120f801659fda6f03e120ffe33fb584b0ae93edd41e12fcc07bc7e84ac1e07b10580f620c163f089ddcdee760c007b2ac9b5eab52c9a13228015de76e77c4774ae73d5e607b61f54ba4f77442c83d81196ec0fb942fba84a307a5793c583eb7062b4543dc930b8238836a98dab9d2fe783e55)).1
private def s53 : State := .search 85813 112896 127 3
private def z53 : Certificate := (decode 4096 (inflate 82 0x1f15c88f24f022e33ddd10b263b69047554b038990bbe0a71bb60b227a822ff58819ecae236f8e4150e8fb96168b04d35cad0f17570a7f9a3d4b1837d91547a715af3bfba878f9ed87292b455ee8783ac264aaf84e11e3d2c3d6e905)).1
private def s54 : State := .search 89999 118272 113 3
private def z54 : Certificate := (decode 4096 (inflate 76 0xb303e1370a542a08be4fb75015dcd469ef0182352a40faee6a34f780d25c326b64ae236f93c14b187c483e8504580f32181822c3a59a1ec15030fcd1eb853fad9e382c1be83fbbd38abdfd8617042a02c07a95a7105)).1
private def s55 : State := .search 98371 129024 101 3
private def z55 : Certificate := (decode 4096 (inflate 77 0x19d6272fbaa4b47aeefd55c2950a83d25232607d77351a79d41d5f374548f71dd566e3107a4b064d35c863ab106bb80e6d3fb64ae777f56596e47a9ce9e2b533c4731715a9c6248c078cea03a79749cc1b4aa83cdf05)).1
private def s56 : State := .search 110929 145152 79 3
private def z56 : Certificate := (decode 4096 (inflate 77 0xfb96cb49ab822ff58875e6431da9909573a62bb03ecb72b4569eebdce982ec00ede435b0566db9c1dba9c81df00829f66e78b5d3e1b38829b66f799ad4cab0547eee8b39566ec7b2a3003eb7fcff3ab0cf1752cdb7ee)).1
private def s57 : State := .search 123487 161280 71 3
private def z57 : Certificate := (decode 4096 (inflate 69 0x166de7367e55ce9711f8c9460b6ae79641175ac40c3ed92b88eea923babdaf5542822c71a0fbccd6a655829e66e0fd85803d048a68a312c8be4a398b1e59e24879231d00f3a86ad611ac9ff01f2a)).1
private def s58 : State := .search 127673 166656 67 3
private def z58 : Certificate := (decode 4096 (inflate 78 0x3a382dab8fabe131db9c128c1644790b2ae74c97695eab376382a028dbb95cee03494ddcd9fbb1e42cab052e97d760fd85803d188238a4c1ea55ac7b2a47ced01489c6621522f27f65c0f89f54c6c097ca4ac00c41624f02)).1
private def s59 : State := .search 2093 2688 71 4
private def z59 : Certificate := (decode 4096 (inflate 101 0x16685eec7be10be33074d9039e72ab59def1f2299baa58ad27b75018300b9e48b0f7bc284ab96cc7e138478f4b2ed7540d6078cfa02903d953a66c78cfa01e750754b1591aa507a06b0f7bde02b1864711f1856558ac01c781e48b096c260c60e5de1ebb92b00211cb80e98b2eaae03cad27)).1
private def s60 : State := .search 2093 2688 53 4
private def z60 : Certificate := (decode 4096 (inflate 105 0xf99f7e62ab5ec98f1b39a39e72be2fb753db2d2458ab053fdd80f272b64e801e89b57161bb743ec9fa0f50a92297eb69fa553783daa808d7c61501a486ee6c0a0576371c829b66e1ea55ae474e829866f32d14638473abcca87a91ed44ad158548a05e2a6509590b01ca51e3c9c1629c67ba62cfb00)).1
private def s61 : State := .search 2093 2688 37 4
private def z61 : Certificate := (decode 4096 (inflate 153 0x13ff7e483ef59359954b92fb7506c07bc056c5ffba05c71e2d0bfb4deb4724df76afc6a0eeea9469e14580c5c1f4263a1f0dffe0c115ccf6ea7ad4e186484aacea3446385937f177dad4d51802fda8990fced864bd80f741b1e02ae5bd5e65a47540d5a57bddeaf8e796366a43cdabaa58af73deddf969687b93022cb3ddcd7757f507b15e42634ae01c9a171b9a39e48bf2ffdd79b571fb8b6cfe2c3f35c30f4069209933f6045737aec3f00)).1
private def s62 : State := .search 81809 107520 127 3
private def z62 : Certificate := (decode 4096 (inflate 74 0x714ea4b7c907822f758875e6431db483c1163ac40506e5b2b0c115c87abd06e568ad3dfd905305773407ba414c33ac483cf5499107b127a9cb05c78403af6a283c207bfb6607c275a589039e02b09dc0587ee)).1
private def s63 : State := .search 97643 127680 73 3
private def z63 : Certificate := (decode 4096 (inflate 76 0xf62789e0d7c9208b24fb77a7aae8542a3057851acb72d95fa08ae03d5fb79007d8608f6930f325628bc720ad59b42b7bf9822f31b3b407ae08acbccd63329c5d2ec01e93e62451b3db1e48ac00c3638607bdd11f05)).1
private def s64 : State := .search 108199 141120 61 3
private def z64 : Certificate := (decode 4096 (inflate 82 0xf784e6fd6b318924115ca7b9b781f5dcd70ec77721cdbd789b0c11dd260f4c3781e80d24b77b77d2ec12e78baa08b2c687a956b91d3a0a619be83247a9caeee3158548bc924566c07b0231b78f12183788071e2c3c2705601b54b7de)).1
private def s65 : State := .search 113477 147840 59 3
private def z65 : Certificate := (decode 4096 (inflate 79 0x4fee5b2d2772123d955ddc7fb47d7735c30f516490457a1ee747b2dcad127f0adddd14de8f34a55f095ddd17c95898f7f5e63741921eca8b7d80f4b6f30e07ca8f5378d5281e3ce0e9b7e0ffe42241002c42a62b173de167de)).1
private def s66 : State := .search 2639 3360 53 4
private def z66 : Certificate := (decode 4096 (inflate 101 0x11967ec2c12a2b39ddcde7860e9a783d709a77b87e82ce7a963624d6ac7df95623bdc3f41632c4f213425581e7d0161b6dab02479e61fa0784e2045723bba3be78456331d290ff25ec780aae35a72dca4b71df3c22c6638a0f284ac1e43a0060a719f72569ff28b118564c580f533aacf729)).1
private def s67 : State := .search 2639 3360 43 4
private def z67 : Certificate := (decode 4096 (inflate 86 0xf4cfd9cd21b998fc115ed7bdbeab90ec16d7bf75cac14ba8f77653e35e77c1a0a5e6faeed140aed6e01052f97d775f85eee08af67b75036d9146f97395633ed3a0b3c490f395693dba83ca52a4351303c306036ae6341272c793ec7a962b0fa55)).1
private def s68 : State := .power 91 112 29 1 4
private def z68 : Certificate := (decode 4096 (inflate 120 0x7dbdeeaa6ad5e9c7cb7458aa56c0e187a587bc0dbdcf1e0067b01558764d09be45bbadaa33c26511875451546d9691d5c242f5ddf96d99e32a5679db9df15dab9efeac33d5c1eea962b81edd9f2e4fad9868f3673486cca9255ebb82155ae27803d61a4965fadd7d40563e878ba9b3b1479f147267baf36bdfba87be6b74fb753f0174bdcdf55)).1
private def s69 : State := .search 104377 136192 61 3
private def z69 : Certificate := (decode 4096 (inflate 85 0x1ef7fe83dc77858e0a5967bba28f19d627883c894b29211934d7218eac41aee03b743ed9d4ab415bb363c5ae9f0d0f5fd5aaffbaf3243cd4c115e2f6ecfa956b0f654fd3707ec3fcea922b36193eea3e996ad5ab2f3272c59e84b007954b7de)).1
private def s70 : State := .search 115661 150528 53 3
private def z70 : Certificate := (decode 4096 (inflate 76 0xf03e13d0886da719d35dda891dd566e2574ce9a2ed0bb2dcb0b4583c115aefb4c2f763c85956ee57ed37a17bb822c31b32d11e32a6e9b87a5b79871ea58b5b883f41678c758036d03c0f4d099c15b3374479e967de)).1
private def s71 : State := .power 2821 3584 43 1 3
private def z71 : Certificate := (decode 4096 (inflate 79 0x3cb3250f71de078ca964deee8be43f41e89ca73a6abb07ad7aa07c1a0aadfda7b7a3c8921d554935dcd9fefc951672b7b88f26543d487a72f4931e33e8079d41d52c5cdc7032da67056078cfa0dab02304cb9260e5aae8bc2)).1
private def s72 : State := .search 2821 3584 53 4
private def z72 : Certificate := (decode 4096 (inflate 67 0x605e794a507a48ad47b7579e5dfce20459cf457cb588123fcf4e834f8792741b3caa9eab161eebc944f23107d33763f6ac544394588c2b284de07c659f002c7aab94559c78c07b6b3d4df00)).1
private def s73 : State := .power 91 112 31 1 4
private def z73 : Certificate := (decode 4096 (inflate 104 0xd1b9d54f9b9b3c3df48cc7906c7ae03cad4583b029c7cfda3e5db39a437328780c117c5fb4ba954d9b9b3c3caa5ba78bf5c7e3c5c140aed6cf12782971bebbafc2e9b2071b1e08bfb8bc3074d9039e08cc933cf294a90d45e336f2efc3dd611dee1fa07bc9161ce8449f43218020dad1c8123e02ab)).1
private def s74 : State := .search 3367 4256 43 4
private def z74 : Certificate := (decode 4096 (inflate 93 0x1d12b72cf16ba7c3663045963478f0c1d34f7de54dba752d84f7523fb5ecea5b1881ab41edd8fda9c2e781ac675279f4c5607a67f751e636f5ab1f632ba1ddd14e78f079637dbb9bdedfcc1d61cfa1440f5785bc1d59a5acc1979090f49d06d68e16251384f2b1ed27)).1
private def s75 : State := .power 91 112 37 1 4
private def z75 : Certificate := (decode 4096 (inflate 78 0x29b382b44daba1ff8f7728f89c79792fc2737eb593c1eb6edca94662f87c4d5a0a9db739d3d4ab587a72ad67da6799f40622045fcf1e61fa0784e2045723bba3be78472e48b19d07ac2b079b1d0fec41b1f0cf5ba408deab)).1
private def s76 : State := .search 3731 4704 43 4
private def z76 : Certificate := (decode 4096 (inflate 64 0x3af4b2e3a3ec3272a64db9df19ca422fcab21dce29d2d696d7ced8b4658f07564cdcf018a2b1ed562c3d879090f44a0ead6f9dab319949be5b0041b5a4e638bd60b6de6f2aaa100)).1
private def s77 : State := .search 91 112 41 5
private def z77 : Certificate := (decode 4096 (inflate 37 0x1818e23cceaa5bb60f67a59d422d1967c18b3d9e7e20b714fb400c750759edb6d52cbabec1e1e96dabe9)).1
private def s78 : State := .search 36673 46848 37 4
private def z78 : Certificate := (decode 4096 (inflate 51 0x4fc7b0d80b76e71784e00ae2f5d87ab319ea98a6da5ace636d1883b0e2089e03f26f4260bb0fe8fb49e9d1268e15a34ac3d33caa6176baeb102)).1
private def s79 : State := .search 43771 55632 43 4
private def z79 : Certificate := (decode 4096 (inflate 59 0x7b9b4581e99fdd41c5f9889b739d5a8fb48f4bb9e079be0460d7afae3cc3a4deb2552d67b5eb17587a0ec186671033685957c4563dcc74d18561edac7b98ac2b1ec)).1
private def s80 : State := .search 48503 61488 43 4
private def z80 : Certificate := (decode 4096 (inflate 66 0x27f4407f30b79e8d2ac477b73aa963ab5581e7c7a56a3ed3cc2b91ddd1d0f7d224aa58bac3d07558061918c35c7db3157b7cec0f8c2b230cf37c00ad228c61b96aba2aa980f54f4711f06)).1
private def s81 : State := .search 1183 1464 43 5
private def z81 : Certificate := (decode 4096 (inflate 67 0x5dc4ffba3e70e1e037b94a19b1eea0552c5391e59d5b028950802eddd47897203d4e2c3dfcd5500c3238581efa4c0f67a96e3c56003c6191c2b4b600836b470b00fffbd7d25603af4ad1c)).1
private def s82 : State := .search 1183 1464 29 5
private def z82 : Certificate := (decode 4096 (inflate 53 0x1d10f4a270689bdd68b555bda6eb427adee1bedd69585ebbb37b75a58bae00c30c98aae2b3161bd26ef537f056e837d2c2d50df6d17fabf2b07d6f1e)).1
private def s83 : State := .power 7 8 13 1 5
private def z83 : Certificate := (decode 4096 (inflate 103 0x6ffe908e51ebf6bc78c3733075589dba9e78c31e1456449a133840dba191c7df15d74581ab57ad80fba954b67f52a1dad51eb87b7da12acd3d777d9479a894e2c076eb6ef6e558835dc2eee62bf601a15de4e5a0f3db58debb079e99e6f811d75d303db0faa6dbb09dea562f3b03eef61bcf14ab)).1
private def s84 : State := .search 65569 86400 137 3
private def z84 : Certificate := (decode 4096 (inflate 93 0x1b33c58db546d9c6206f5a94571da9e0ab82fb14f56b2f18eb3e64c0f84dc2950a9caf53edd8f83e139b8c709d3269ae4479952e93f18f78fda2b4f75eca90f1fb4569eebda8982176f8d3de58b01e579c158fe579c1588318d80f0a2c05560170baaaa007aa3e0105)).1
private def s85 : State := .search 70091 92160 131 3
private def z85 : Certificate := (decode 4096 (inflate 77 0x12fc27363507a49c64d5dcd70c3df35a87ed35dcd70ead7711cd87990c76a6ad0530ceb132173a7a0304d35cad15a7bdd20a83885901f669cab03d891ed44c07b8ec463103560f2be1e83ac3dfad40b9f8cacac279eb05)).1
private def s86 : State := .search 83657 109440 79 3
private def z86 : Certificate := (decode 4096 (inflate 78 0x1f82daf7eeb95bb98e6c3d9ef536718924116dac9f7c6bce0ac41a0a5b6faec001e986f2030458e347992b145e63045d63617bb1e42cab772bbba29bd89fb8ad4bb04bb2a58de8f6a25801c5f00607ba1e02c36f2cdb7ee)).1
private def s87 : State := .search 92701 120960 67 3
private def z87 : Certificate := (decode 4096 (inflate 74 0x2455dcd70e47189641163ac4f4d7218eac41aee03b743ed9d4b0c11778d07eeef8eabfadb1a1ed15747be14bbba8fb0b007a08fc9307a940f89b0e3d98a503e26de81de287a981ac5ce80e498d81ba604e0df51)).1
private def s88 : State := .search 97223 126720 59 3
private def z88 : Certificate := (decode 4096 (inflate 85 0x789aed7bf75c0edde55279c53a9b39a43479958299aec1ef5e241f61a49ef6280f5d51ef01a486ee6c0a0576371c829b66e1ea55ae46f582a166d9f405203d4e953666d2dbcc38f52c6042a871883ab37e0f8323e994258b9d3caaa8165df2a)).1
private def s89 : State := .power 2261 2880 47 1 3
private def z89 : Certificate := (decode 4096 (inflate 75 0x7d713c4f051182e03d6dd5e27b9b3ecb72c2d160f045fe35e140aed6cf142822b4df69d85825cf5829a66f32d11e32a6e9bcb6f30e03f1a72cc9373b074da89584fc5c7d9a48ac8d42374abb372eb87b6b1ecf5c2)).1
private def s90 : State := .search 2261 2880 53 4
private def z90 : Certificate := (decode 4096 (inflate 111 0x4ffdf92fcce5560b7b9be5b799ae54ed373de52940f1e1ea58b1b8f9f06038f408e937b563f82c171d1e13615607be501d315ac6636f3cf294a90d44d937e5dab1f246849ba52177c08c30f90c18c10e2a960f4de83b781f19ca3dffb4f70b9e0fa79e49cc14e30bae84acc0c630cf367957c6deae484aa8f2aa3cb729)).1
private def s91 : State := .search 2261 2880 31 4
private def z91 : Certificate := (decode 4096 (inflate 146 0x2670f9fe4caa5660d1b03c781ae5bedd4f693b9632ba6e6db39a4378455933c265a471b1e72af4bdeddfd0880f6ee0b9b4ff35c30f6b60a71bb0bdd52c5783dba836d2f9db0dcca0e21b60f01e08ae5bec579fa0f71de15883414d1f83c42edfc391e96231ccebb28c9f94973b3af57a7cecf18b48a801ee3bc2df07a4b95fadb8bed7bf750780e539d4e5183f1e2b33d761e9c27ad5dc8481d014e953ba8cbf8023d8f29)).1
private def s92 : State := .search 79373 103680 71 3
private def z92 : Certificate := (decode 4096 (inflate 83 0x48e5f84e6fd67739822f758bca0dcb65a47549208bed64fbe35e7058608ad77b750140aed6cf12782971bebb07de66b538c5fd95260f52ad7237ac17c5799ac9e04636f1e2d63da8f8a9a78bf2b0f00f89b0dab02400f21d61600f57b2a)).1
private def s93 : State := .search 84847 110592 59 3
private def z93 : Certificate := (decode 4096 (inflate 84 0x8d62789e0a2305c1cadc251fced77e0b6bdf8cca73a5731db9df2bd55c1eff35be34f16bd550a08b1c6e8abb1b8e414db370f52ad7237bd241757c1d3640e79caad67579950f523da895a2b0a9140bc54ca12b2160394a3f9856e6165df2a)).1
private def s94 : State := .power 2737 3456 37 1 3
private def z94 : Certificate := (decode 4096 (inflate 92 0x7cbe2f564f66506c0dfcfc7b053e07ddcde3c6ce690dcca0d81bf03af655053e7e327aae84407b51829711eee8a6f4791243aaa926bb9d1f61549caac66f7378f26543d48f654a9b739d3c3c9950e39022ee7a9f8f9251c3d2d8c40d61ce84405573f2a961efc2)).1
private def s95 : State := .search 2737 3456 43 4
private def z95 : Certificate := (decode 4096 (inflate 79 0x4f2385977fbf2513f715dceee8bbc71e07eb18ee6cf8ce51ef035703dbabd86796fcc093422d58a88728b118565fa3a55478f675f281ae2e3598cb1e0eabba8f39258844e0c6de5bc1d630d99405bd99ba16238636f3d9ebb9)).1
private def s96 : State := .search 2737 3456 29 4
private def z96 : Certificate := (decode 4096 (inflate 129 0x1e874e0e56e86bc6181e915324f022b905fced9287b8ef03c65e0d054b51a61b2d277212074053b706dbb03f14f97b9bcf10e98ab53e76d287ab278a5bcd82eaa48f7ae7e552b93e760fa3e791c2b3dd7987c4e5e3103a4b07aeefa5d825d0e9c414eb373ce3e45e4e114ee7141e4c9e6cfee990fced77c672908bf2ac877367c6729038844e3c5697470b03d33c916f1e)).1
private def s97 : State := .search 62951 79632 41 4
private def z97 : Certificate := (decode 4096 (inflate 55 0x3cd8e8759b60f2eb61dcd9e563dd8557231ebb51f69324dc3d4e2c3dd5bab603dd6d7107c617171992a97fe81e99fd880f557398569c1603cb36aa3cb729)).1
private def s98 : State := .power 3451 4320 31 1 3
private def z98 : Certificate := (decode 4096 (inflate 78 0x2470a1e1e5e9711ec08c6c1df7d6b278a5d0f9c7adbb56a47b8eeaae14a8549208c8a93c3d7547849e0a7b9bc2a956b91bd60a7e9bc2c3d2dbcc9e04b1b7433cb09eeb07f6bc944f2137e585c7da3ca12c62d382b6bef1d6)).1
private def s99 : State := .search 3451 4320 41 4
private def z99 : Certificate := (decode 4096 (inflate 56 0x3fc0f4cdabbd51f0033ac618798b418acef5d87daedd4f3c619ba5797cedc780d41d74260bb4be760796dabe36abdcdfb693973b312ba23e008ff116dabe9)).1
private def s100 : State := .search 100079 125424 31 4
private def z100 : Certificate := (decode 4096 (inflate 63 0x62d2f60bb11edd4f3dd0fc575df960797f5c676ab21dee2c553b4dbd55c3d33ff9099c206dd16ce36f1928c021d7a675bc0557158c2a9eb5785954b07b6b470add13d2afff27)).1
private def s101 : State := .search 3689 4608 41 4
private def z101 : Certificate := (decode 4096 (inflate 45 0xfac3addd472b0bd7607f32aaa0ea7adcdbdedd69aa6d4e45eba66e7e417cedccba1635f788e20daa8ff240628b7ae1ec7be9)).1
private def s102 : State := .power 119 144 31 1 4
private def z102 : Certificate := (decode 4096 (inflate 90 0x6d9cf07a9c709bc65aa5dec83e31a73d33cdf0630bbc3d3166dce2f1c65e31ef7447c00c10e9c163b21e5bd703cf52dc78b01e678f4c137e5acfd1e4552c714cf1ecea5b58811733c7986796045fec9eeb31967c18aeaf5d87ab30031b79eabdc52b1f4ab)).1
private def s103 : State := .search 119 144 37 5
private def z103 : Certificate := (decode 4096 (inflate 38 0x27f382c0f4b6d531b7bccb08cc7906d55e95bf3f60f4c5607a5badd55502cbbcde567a961eead779bcb6d5)).1
private def s104 : State := .search 119 144 23 5
private def z104 : Certificate := (decode 4096 (inflate 81 0x1e1ec37945717aecf10e96c18be3e76079e710bace204b78e1585eea63b3dd87f8abc1eebd334d9eeadc52cd9e1e96de639022bb1ddcdeb563efcab11ec53dcf1e0f2c6fb77451e30cdd2bcbe76accc56e8f9c27a0eb57d7d98f1e)).1
private def s105 : State := .search 46529 58944 43 4
private def z105 : Certificate := (decode 4096 (inflate 74 0x1e2e17edc47ac99b0f29c5623bba213830b9f0cf6b1980fe4f6ea05ce9e552cae31967954ae87774743df48cb57c6f52c558b11af54057fe88487a84b085957c4561e9be0056914630dcb55d1554c07aaf4ad27)).1
private def s106 : State := .search 58667 73680 37 4
private def z106 : Certificate := (decode 4096 (inflate 84 0x3c3d82eee8807954b1b883e32c780ab81ff747d675a61866d20eb03dd40aa58a7279bd03565a9c71e364dc7b3a939c26f598cb3e0c59ec8f213809f3deaa1e83b02116ac52b5be768ac243d61587aab87a67c00add10f4c74e7a6f5707bb9)).1
private def s107 : State := .search 62713 78592 37 4
private def z107 : Certificate := (decode 4096 (inflate 67 0x1e7caa5edc6791c3e4df9f45aa90ef7168cb3e0c769b3c6187b94cfb106176ead61081e43a0c81b73be8914b0b36afcfe4985de5976e2a3b448a41deb57e7c0586de5bc05600f3d799671e)).1
private def s108 : State := .search 2023 2456 23 5
private def z108 : Certificate := (decode 4096 (inflate 96 0xc0ca2b3064dbb9bda5acd855617b4c2c3d599032780de922f3d0f3881e0f2eb09dedce9e553a24db4aa81d59632b9fa03f084cf0f2eb69dedde5713e31e6cf2a9673d23c4185ce9eae07966deeb21feeea5ba3d56008707a84c5abc3be99c40b9d54b755d1556075e96dad27)).1
private def s109 : State := .power 7 8 17 2 5
private def z109 : Certificate := (decode 4096 (inflate 45 0x1d1a2add1f3486670b7d9db49cd56e86cca0ec5abc3a88c781b02503d71ca4b175c0186191c2c6bd66db6a98db71e811e75cab)).1
private def s110 : State := .search 88711 115200 41 3
private def z110 : Certificate := (decode 4096 (inflate 77 0x1d100c31e1230f4b1688fd8a3e13d0886d83d22bceeb6eac73dcdbdf1c8dfa08c0a94cb7bf9822f31b83ddc11618d1e3c3074d3df7953c06787a5b798e408aec7d74f33e8175491b1269e67e06b03c42727fc90954c7de)).1
private def s111 : State := .power 3059 3840 31 1 3
private def z111 : Certificate := (decode 4096 (inflate 95 0x7a950ea2754ae0f5d8f211a8886d83d22bcc8255057d3f9daef8aed7bf7507806196780edd5c67d8a3ed9d4968f73a5701db9dfb0b04b9eb052e17d77239950f532781173b1e5d84b1f126944f33f748138780deb5385cebdd5ab2d4e173af756b08cc7906d547d4742bb)).1
private def s112 : State := .search 3059 3840 41 4
private def z112 : Certificate := (decode 4096 (inflate 69 0x7970bbcf4cdb9c78b6cf9e67d071e8134780dee78f332bdcc67a8914f527a0eaf2f9dab39c37ebd5780f1b05d61eaa8f2121e8941d5adf3b71f92636f5155aef37c00b14558c3662c7ae1edb71e)).1
private def s113 : State := .search 70357 88480 37 4
private def z113 : Certificate := (decode 4096 (inflate 73 0x13b41b3e70d19b4239458cf512a0552bbbd77157a9587aeb1eaf7307b8d4c59126f6e01f7da8a620b1099c686b067f6686331e60cd9e30cce15cdebb07cb6006173f1954c783b02b3ba585393cdeaa80dabb9)).1
private def s114 : State := .power 133 160 23 1 4
private def z114 : Certificate := (decode 4096 (inflate 97 0x3a843f6c3d5ec08ae8f5dc2e5f171ea3c7a6c9b9edae477731e48b8f40feaa1e8571eac5e1f3b4fcd1d8b82143c1f3bd763d4f41d66cfbccd6a655829e4fced73a7a956b0f4e55acf6ea7b9d8300b9e58beb8fbfcb5881206dcefa2452c2def68f24e56992a98eb781ab1f555)).1
private def s115 : State := .search 3857 4800 37 4
private def z115 : Certificate := (decode 4096 (inflate 80 0xe887a62bdf442caa6a9b44ae9a12dc78b1cb5797ced598941d6a7d6cc35ea5717aef4b938015c5ebb8d2aa219cf116e3c583c43a62ad4f9da42555e95a32d52d8f9dae3a83a954b6f40f4b14e2cbab4c567a981ea636aa795738)).1
private def s116 : State := .power 133 160 29 1 4
private def z116 : Certificate := (decode 4096 (inflate 127 0x4a03d145723ed23d86d701ff75e427009bed4530d4e2ceaf4d7598aac6ff75e427005aecf1e02b1f40f4df00301e2155573b7506cf2a98daa568d2a9bde6552dd1e1f09dcdbcbab8cc954c093564aa5757aef033163ab2ac561e60e9b2086ce55673d8a7b9d8301c7a04743f3b5df19ca422fcab21dcdb108b539e0eab3bb7506d6acc4a0eace7aa96ebdf61587cab)).1
private def s117 : State := .search 4123 5120 37 4
private def z117 : Certificate := (decode 4096 (inflate 57 0x186cc563e8895d0be3e766bef155c0bdeb85f3b71e02af4f9d83d932a95d9ebb3c43a62ad4f9da425547ce13d5c91c70cebd2b7e7ec1efb1efff584f3d9ebe9)).1
private def s118 : State := .search 58121 73152 37 4
private def z118 : Certificate := (decode 4096 (inflate 88 0xe88f03d4557a3feebcda405a12694728ae07774743df48cb57c6f52c58cac1f39dee1aaa7c49a121e8c554077b8b4665261866ea3b38479e9bd07d3cba385ecf48a32cf832efb514f541e8f12e40796f07586db74af2f9da471c9f7da00601ebafff27)).1
private def s119 : State := .search 73283 91440 31 4
private def z119 : Certificate := (decode 4096 (inflate 72 0x9e461b9267862153363cc5a00649bc862d802b3bd760fa245202ab90c3602b03d37a06ac8d74a84ab7bb753ded1e585db57940f5c729354db265531ca50e8fbac9ce536895d3425b8f2061b5cac1587bb9)).1
private def s120 : State := .search 2527 3048 23 5
private def z120 : Certificate := (decode 4096 (inflate 67 0x787b0fdb0f50fe681ab13e76a54383c1e7249a9cf19b1e99fc15a7a0fd5c3dbb5c1598cca4bdd9874b60ccbe2c3662ab03f9ab83c895d0accf5dc6954de5580daabd2dc79007a6f2dd5780)).1
private def s121 : State := .search 4669 5760 31 4
private def z121 : Certificate := (decode 4096 (inflate 65 0x159dd356af0e9c15d9ebb1e44ae85667aec0ebd2b470ad158c2a96a7d6dc5e13425cfa1e30d8e16c7ced71d41d4aa5b7a3d555fcaa982ea63aaf00608c33fd28fe615a9c9e6f3795738)).1
private def s122 : State := .search 161 192 29 5
private def z122 : Certificate := (decode 4096 (inflate 43 0x46eb319949595ebb9fc6154be3eb65c750752a96de8e615a38568d2b0f4de55d1554df305617ba13d2cdbcde563d4acf5)).1
private def s123 : State := .search 7 8 19 6
private def z123 : Certificate := (decode 4096 (inflate 84 0x1ea9dea87793f27f75939ca6d0e0f49de7c573aabe100307aaaa0755ffeb1742c1fb4c6f2b0f57aeb3d2df91358487a31077adee1a3c93a2f5c1ec9c0167c573aa9671e2b468f5785baa98eb7aaf44b6d55e959ea561f2b07aeb3db6dad1c)).1
private def s124 : State := .search 7 8 11 6
private def z124 : Certificate := (decode 4096 (inflate 79 0xfd9f0bbcc3afcae17b75deeb2eb69fc9f6f43b6d1c2ef674b938015c5ebb0f56774ac2f9d81fb6b0e9aeb42560f213f41e3cdb71e8ff9a48d36eaf39d8300730baef7745c3d805b5183f1e8115c4eee77b54d2ee63ba9be55)).1
private def s125 : State := .search 539 684 41 5
private def z125 : Certificate := (decode 4096 (inflate 37 0x10b0f5663107bc71def0360c343e23b9b796f07586bde1267baf4b99e03ab1efc88d2a982eb3d69cadad)).1
private def s126 : State := .search 637 798 53 5
private def z126 : Certificate := (decode 4096 (inflate 70 0x2e173ab09f691e9b26f1874498f74258730f937d7ab11edd9f2a986db8f15a7e7abc2c5d4ab03ab1ea636b49cc00f8cc78c7502aa3cb11c2b469587a6f69cde5b6f557a25976ba962ed7569cdf00)).1
private def s127 : State := .search 637 798 43 5
private def z127 : Certificate := (decode 4096 (inflate 73 0xfbadab56ad2f9da2b09a2754c316bac1e8f7580aae2a3d4f473c6c175ce0c0f67a961effd004a2b361560f212075cdc4f7292c6d1607a67d0958075f5c4f2eb31deddaea553029c587a960f4b783ab0fa55)).1
private def s128 : State := .search 637 798 37 5
private def z128 : Certificate := (decode 4096 (inflate 81 0x10954f019e3d2b31fb4de1e620b99e07dd479272cf647909a24a4b109a24a4c128a2d7232d52b511abe36f49161081e620ac077745e121ea12b1be768ac265d6343a3eb34255c862d42564cdcfb947d123c83714ddea56a2c0d6ed5)).1
private def s129 : State := .search 19159 24624 53 4
private def z129 : Certificate := (decode 4096 (inflate 34 0x2503d9d5f9583c8487a33d52c4243d19ea98251139498e20638f160f0f69c15806d69c23cdf02)).1
private def s130 : State := .search 24157 30780 53 4
private def z130 : Certificate := (decode 4096 (inflate 95 0x42e30ab45ec53d088e1fa6e0f90bbe005cec79f92b1b743e43002b91f8ae363c0582e7c33dac660e74224e5fcf03fcfc92ba1ddd109e49cb0798b400b1136ae84adad2c0f6741eb0ad2e23c3cc5a01e38cc78ad815530dad272c53dd55c1e62106d68e18230acff8f4b729)).1
private def s131 : State := .search 24157 30780 37 4
private def z131 : Certificate := (decode 4096 (inflate 68 0x945d6d4e173af6a2cbd71e21c1ea0981eebd2c17d76036b49e04b3774436c3d768bed3932abe66c1e98b0fbc838bf9156cbb9b3eb07e9be66e8769b83e42ef80173b0079f40580f533f583f00)).1
private def s132 : State := .search 25823 32832 53 4
private def z132 : Certificate := (decode 4096 (inflate 67 0x4f2134258dc7ca7b9496f3c0f8ce520ead07da7cf4e834f879425844ab83d37c0ba7e7a7418e13799c3c3d0758c5a71e38c2a982eba12c07b3ae44659f009f2a98f0158730c6d67a961ed27)).1
private def s133 : State := .search 25823 32832 41 4
private def z133 : Certificate := (decode 4096 (inflate 99 0x42c3c3dee3d4cb37843d4b45f5dc8ab05733f6a8f9c2d76002e7ae0f6a2561e44a7d4e2d17d772173f1954b7b8c85de552b19f18f08449d93363c462b91a552c5d5d603cfa9c5a2faeebf31586341f2177c00d5379e42684af47b753dce8449cacc7e2b8e8f002b6070c7a6f491631c)).1
private def s134 : State := .search 30821 38988 43 4
private def z134 : Certificate := (decode 4096 (inflate 89 0xfc6faec036de433dbb3e1e4c9ef036c49bcb58832466dcf1e6657b98e903ec3470f50982e7fb5f957220f4b6b106364de670f90bbe045ccf512283c1e58df6ee8e87a315591bdeab212aa3e048078c336907567b700589daa966de80ac3e55c7a98dad27)).1
private def s135 : State := .search 833 1026 41 5
private def z135 : Certificate := (decode 4096 (inflate 93 0x132e4a666d6a70c31eebd811926f448a0f079637dbba8f198a41d5715da72225867a9be0480845a9c2e781abdbe7691ca079569f7aa02ab03f1966de83b02eb5ce615a62c176bae84c0badab14ab5bfdd1e3d86f226555079be005691158f67abc470ac01753795738)).1
private def s136 : State := .search 833 1026 23 5
private def z136 : Certificate := (decode 4096 (inflate 92 0xf68f50bc06f4d1d4aa5b5c651f9aab0ef70c97ca4fcfb591fe0c657754275802f6780ef52dc436c7970bbcd33707965df512bb3d765f552c62d2173aa9698d03cfa11617275dc74784d8589268ce51ef037849ba52177c08c30f90c18c1eaaa81ef1d61f958fb00)).1
private def s137 : State := .search 21413 27360 59 4
private def z137 : Certificate := (decode 4096 (inflate 86 0xfc67949a42ef2a958cfc570b9f8d5549ec51f21802266d347561a30ac1efb0ac079f3de02b5b8c8c792778f019e1e0f5096d71c0ce0ad212aa3ec2b0b131e0f470f509830dc31e9638a603cea10041b3caa87564c557222aa1fccab03af4b729)).1
private def s138 : State := .search 21413 27360 31 4
private def z138 : Certificate := (decode 4096 (inflate 68 0x91bd4bbd891ca3f3076eec51f75b5385cf74c5abd77a9f68f2409e93c0917c586fb43ecbbdb9f8cbfb881fcdd6b307cd7736f3d58bc067d60fd371e666e85753f15c2e780ac07a597540d6356)).1
private def s139 : State := .search 26999 34200 43 4
private def z139 : Certificate := (decode 4096 (inflate 103 0x3c2160780af31a0fd049caca7d707a5b1883b124de78472e06b2b8d8a8f58fe796b106303c5c71e303dd54c7eb0071f076a49bcf83c591f5de78472e06af07b763f6a70b9e06b19d49e7d38d096756ab004265cf1d5adfd1090f44a0eab8ac6154b171b54c6d693983db428e95a62c07aaf4ad27)).1
private def s140 : State := .search 26999 34200 31 4
private def z140 : Certificate := (decode 4096 (inflate 98 0x245b697b0d8ef2ebbb24f98ecf2e690d6faee42e7552d31b2d8c2a95acf6ea0d9f09c0167b181969ee525613f15c2e75ee29810998e98b7de2f0f9d90a01b555b36c1cc556f3bddb602bbb8e065b1883afae3e78472e06e893796b106303c5c2e75ee29581e0f4c55607f34915b1c)).1
private def s141 : State := .search 28861 36480 43 4
private def z141 : Certificate := (decode 4096 (inflate 84 0x9da05d55c57b75038fab1ca6f62a3c247b022ba1f5d19ca422c65acf457cb0231c528b5507f28c0f54f7f407141e4ca9d023c4de89141e0f2c6fb7751e331483aae2bb4e444954b175d8581751e49cb1090f49d06d68e16242554f2b1ed27)).1
private def s142 : State := .search 28861 36480 37 4
private def z142 : Certificate := (decode 4096 (inflate 92 0xdf8fcefda6f42e70570bbba2908ce159cf8c7860e0c5cec79e11cb83aacc7736787a5b58831773d3f90bbe0c60784224e60e52f6a2597781d5e6f6ea0d9fbf939ba6f239953a0c7c9bf96123d811d26f3387c85df8bb151e0c56973c714c171b54b07a6f4916ed5)).1
private def s143 : State := .search 931 1140 37 5
private def z143 : Certificate := (decode 4096 (inflate 94 0x6c3a3efc3d037a49ad58fb19673d1ae907a0eaf6f9da4728a2f23db802c64caa9eab1607b3a96d62045ccf03eea3ce4958debb07cb6006173f1954c783b02b3ba585393cdeaad99573155d9bda3cab26f1928c9c03c6f54f37a02b007d60b11c4f2a9803df4a795738)).1
private def s144 : State := .search 32683 41040 37 4
private def z144 : Certificate := (decode 4096 (inflate 94 0x23543dd3abaf6d91408fd37e760c06d5cc7622be5ac418ae07ed453a5062b512294255c57388f3d37a06b079e52941e922b51f691ecebe503d37dd79090f6e95637fba3e77015842154b394982121e8cf55778c940f61b07587aab87a67c00add10f4c74e7a6f5707bb9)).1
private def s145 : State := .search 34937 43776 37 4
private def z145 : Certificate := (decode 4096 (inflate 73 0x10896d32fcf4933c71e07922bd1ff75e796137e55a0ef7168cb3e0c769b3c6191c2b4b6008f8315a89141e6657b98cf6db69075637ced1584d0960f7563da4e60e7faa0ead2f9da2b9c30bb5d55c03f99671e)).1
private def s146 : State := .search 1127 1368 29 5
private def z146 : Certificate := (decode 4096 (inflate 74 0x2173b8fdbe02bcc683f40f0bf353aee3a3efeac5613e31e794845f96571b151e1338814f87999f615b021e93c7ef12c5607cec1f553787cac01c5e31550bb750750752abe0552b46954de563deb81e7a9bcb71e)).1
private def s147 : State := .search 49 57 19 6
private def z147 : Certificate := (decode 4096 (inflate 53 0x3c79b5a8aab1e1f1fd781fadd2eea61c70ac3d47aae66e1868f24e8bd707b270059f15ceaa5bd72471c33af4ad456f5701e6f2b3d4acf07b3d4b71e)).1
private def s148 : State := .search 49 57 13 6
private def z148 : Certificate := (decode 4096 (inflate 96 0x7cbdaa583dadd79488487a0eb1f43cd9f2f61baa6ef36b09fb514553c24deaae730ad3881183f68f9da0db9d8c0c6154f0ebbbc3d316849ab30047879ebe37a96239022c9fa02bd6ea79e7502a96dbd0b0f07da7736e762347a55a8ee714fa0f310836b6720470b73e96ed5)).1
private def s149 : State := .search 343 400 23 6
private def z149 : Certificate := (decode 4096 (inflate 41 0x1e03f19a3577bde1bd1c2c07a9c587bab5de552b01d6ebd2b0f5d7426007a9c583d9e9bd1c301ecf4b36ae87d374)).1
private def s150 : State := .search 343 400 17 6
private def z150 : Certificate := (decode 4096 (inflate 39 0x429a3b15ec5a62babdc5a62b08461ab09e80aaf5399dc960f07e4f9db38837c701bd1c301eeb0636dca4ced5)).1
private def s151 : State := .search 46189 60480 89 3
private def z151 : Certificate := (decode 4096 (inflate 72 0x8ae43f41e92525c326ede401f66f9b7a4c1e986f23507822bcdedd40c3ed92bff62a08b5c6803d75480c118d26c958a2e1e80c11801e9858a2ef582960071799c5bbb1f07c4a0eac1e07b10580f620c195)).1
private def s152 : State := .search 55913 72576 43 3
private def z152 : Certificate := (decode 4096 (inflate 99 0x3c61b9941b037f3f8abc5c33d1e0f1e1c9dc1600fc06f62789e0a2305c199bfc115ca7b9c53e35e73c1e08ac77da617799ac659fe10bbb9bd9f4052266ea9cb724d28d03c25d278118a6f0a1e4ca871c811b0fced73a78793279b05d52474499e7948458556079f3de02abe8954df51)).1
private def s153 : State := .power 2431 3024 29 1 3
private def z153 : Certificate := (decode 4096 (inflate 111 0x50726557cf028f9c3d4dfcfc92ce7a35d2d69fa6cf1864260c61866ea3bff7bc915b0c8481d014ac083e5ec3884f0f2e17042a0fb75620e4cf7407aea901822fb1a7ba3ec3fcea962bc9edd4f1e989d771d1f612c7c49a507a5590f62bcf2c26fcab41dee2c553b7ed79090f6e95637fbaf4df2d8019d62e7e32a98ffd)).1
private def s154 : State := .power 2431 3024 31 1 3
private def z154 : Certificate := (decode 4096 (inflate 88 0x783dd7a719bcf2315571ec51f3c939e26fed89ca4bfd9db6e95e5f3b48e393efb408c2ec9968a313959dc43d185723ed33ccfa7a48c8ebbbc3d18552d2e3cf1e6657b02384de5a552b3bd7775b562956b76ef4c3d3155eda4e583db5a9c9e6f37a0eab)).1
private def s155 : State := .search 2431 3024 37 4
private def z155 : Certificate := (decode 4096 (inflate 79 0x59bdbad75ebb6d272e7643d938020dad1cd0dd4795655bba2f09c016bb30e96c1997ae99b9f905f3b605ef0188670c0f55eee50e8ff2405b357a716daa6747f9202d9d8a3c3d1c2b484aa8fffbd4ac07559e9607a5badd5738)).1
private def s156 : State := .search 2431 3024 19 4
private def z156 : Certificate := (decode 4096 (inflate 126 0xf30cd4c1dfb736f0f37f3f8abc5c30da49a1fe763c78288c1704c806c78ff3a9d2a8298ff10ba007b8ef03c485ce8078b8215cadc2ea8c7b8ee5b673486e6506c0df81f73b82b8cf80de3c4d76bdfba83cf5b7615489fab5697cedcb3c4380fc66149b5eab19dce8e552b29f8ae363c0582e7557c2a278fda7aba0f1e0f07b513aa7ddcc77a9c1f6b27e3f0fb00)).1
private def s157 : State := .search 41327 51576 31 4
private def z157 : Certificate := (decode 4096 (inflate 86 0x3163fcde154a90c09f3c0a3efc1f022f762343c993cd871e812466d09973c756fdbdc5aeb07a3c66531f7a965dfdd31d1e339481afcfad98b4658f075737cec0fbad1602ad2f9da2b1c47c03c759dd2e7d1136f5540fe6553021df4ac1587bb9)).1
private def s158 : State := .search 41327 51576 19 4
private def z158 : Certificate := (decode 4096 (inflate 88 0xf7cbd8f07d33753cf3884811b36852ad97b15e42954b8c6c8a13802cf601f2173af714b5b8c8b38603d33cf53964dcdbd6a73aa99dd773a0392d5b763c0f035793dba8187e829d022ce7a35d290c08fd36845a9cf038e87a31550f515587a6f4915b1c)).1
private def s159 : State := .power 2717 3360 23 1 3
private def z159 : Certificate := (decode 4096 (inflate 119 0x3c619099c2966cf170c31efec314dc7b3af940da126944f2137e704987b3aa12ae478830b9d3d5c1edd204576f3b61bd4d9cd21b9941b1f6ead13ec5030fb64ae7701a4a6dee6fd85803d12bfb4a4cf63c67d00f3a83aa58d4931e5d6c37b9be3394845f95643abd39f6ee8a7483d07559ded258840f21d062b7b6705685959e6d68e4096ebb)).1
private def s160 : State := .power 2717 3360 29 1 3
private def z160 : Certificate := (decode 4096 (inflate 89 0x187f941d588f6ea0d9f198a41d5adf3b73fd49e83acfd10e96c19978c7bdd11f062b52ad74f73dfde526e78f24e689bca27909bf3824cf1866d20ebb3eb6dbded1e55936ee8bc243d4255b5ed375a2c055a5f3b07ab3002c7674b802b01d7a561e96714ab)).1
private def s161 : State := .search 2717 3360 31 4
private def z161 : Certificate := (decode 4096 (inflate 91 0x66ed4e3ea9ba6dcf87418d56e86e67725617aee7f9c30bb714b0f68f284ab3bb757b168cb3e0c59ece96770772ec51f7593963b3a5c018add0d98abd3e76c0bde03102a961eeb783b01e714aa87a709e8e23e271e5e438aa56e6165de56ac78dbcb36db6dad1c)).1
private def s162 : State := .search 51623 64008 29 4
private def z162 : Certificate := (decode 4096 (inflate 79 0x746678f03c91637199c3e42ef811733d219d6b4acef5d83eea3c9395d5ebbb372bc6f5f615a1d19ca422fcab21dce29ea4f41ddb736f7b75aebed45e31550bb77a67a55d09593486c70b63e764663c836add0c0f54f2b5df00)).1
private def s163 : State := .search 3289 4032 29 4
private def z163 : Certificate := (decode 4096 (inflate 74 0x2cd28aceb4cd363c43a00d37745270636b470b6de78c3369075637ced598941d6be8fcaad4edd5e3c5c71e325b9ceab849551e597795a385b61b78f11c71bbaa1e92c42c3caa5e1f5b2efa2de1eabde32aaa055)).1
private def s164 : State := .search 143 168 19 5
private def z164 : Certificate := (decode 4096 (inflate 94 0x21256ba8780f5535def1f617a49bcf83c591f5de7c1f75c336e78f079562b0f0f3168015a5d1c2c730b2efa897cf6b23f954c2fc5f8fcaa5986bc6192f9495cdebb99c36385b1f3b25ed52b0f4cf015bcfb9464b739d563dba161ef0163b551e79759e9bc7a6796dad1c)).1
private def s165 : State := .search 31603 39528 31 4
private def z165 : Certificate := (decode 4096 (inflate 108 0xf527a25742b9dddcdea1ea6ac5d2faee45b09c408b3d89107a5bb4922cae3219d07afcfdbdc325ec781ac39f42881eb4e56e0ac5ce9ee760c0fd651ec579e584ce204a19b4243d1283ab5be768ac243d0761d40aa9e6f41d86def68f2ac9b77442eb425717cec07e32b262ab9fc663c5617aeeccab98c74abb9)).1
private def s166 : State := .search 31603 39528 19 4
private def z166 : Certificate := (decode 4096 (inflate 91 0x42c3df283b63aeef0f564f0036a961bebb0f3cd82ea552cb1a0f84d170d8d8ac2aab2d2a96214aaa81be545667aee47282d83fb4c0d4d58db371e4ca871881abc9edd41b3c3d2da647204749bf4b41632f67a2be5bf44079baa387a38569095b39022bb79db1c)).1
private def s167 : State := .search 35321 43920 29 4
private def z167 : Certificate := (decode 4096 (inflate 108 0x3dc5ecf1243ff557b147e82cf125ed44ae2777379e794a507a48ad47da47b3af940f4df75e4243dba558dfee8f9dc056108552cfaa5687682cf125ed44f537944f33f24783f5b6dee78f332bdcc67b6db483ab1be768ac2684b07bab1ed562c422b3ba5cfa21c1ea1316af0efa670b1f955305d4debc3d4df00)).1
private def s168 : State := .search 1859 2196 23 5
private def z168 : Certificate := (decode 4096 (inflate 57 0x7aa843f40f09c408b79ea2453d5075e9f5b3dc8e17c7cec78c36385b1f3b35eaba1378790e0f5098bb14f729a6ee884e0b2ef8018ea06f2b470b1281efa57be9)).1
private def s169 : State := .power 11 12 13 2 5
private def z169 : Certificate := (decode 4096 (inflate 94 0x2447970bc3d0f547d096e9e7b0787be356670ad3f2aa1ef11c2c03cacf5dca79e6c7552b9fabc87154b2ef9da00790ea12b8dedd9f52a43027ccdb3e80a7408cd3791cca871c813c66cf3ca42241dd2ee781f3ccfdd20483ca3de0eb03c462b81e5bf090ff7752b1f4ab)).1
private def s170 : State := .search 3553 4320 23 4
private def z170 : Certificate := (decode 4096 (inflate 95 0x696799f923c1fadb8a74b5a5becd07386cb743e70561e1e95745e4427cf08b1b06dd0c97b1e06dd7b9bf9fea4f41d667d6cbbe891483bd6aef186d554edd5e3c5c71e325ba1e552db3ffe7a679e9672931b7a165551bb98eaa6f42caaa3d7424aa68b73bcaa6f1e98dab74)).1
private def s171 : State := .search 187 216 19 5
private def z171 : Certificate := (decode 4096 (inflate 55 0x3d4de568cb3c3d2da67055c8f6eaf2116a70b9e06af6f9d879a5c017c7cecfcaad4f690f7da8578855155627b48f7d26f0f79becac871e9bd787b3d4b6d5)).1
private def s172 : State := .search 3179 3684 19 5
private def z172 : Certificate := (decode 4096 (inflate 56 0xf03cad4555d8a8fb0963e1fadb67c6728f781ab81f69e3c05627d6cc3c3d1c2e8f9d9198f27a4e56c9fe554c9b9b3cb6d52db1d573158bb2165b6b3d4b6d5)).1
private def s173 : State := .search 11 12 13 6
private def z173 : Certificate := (decode 4096 (inflate 31 0x17d9f2f6a95c7eb17eb7d57117a98dbd86ac7a53eb76c1ecf4b36f37958f759b59ebe9)).1
private def s174 : State := .search 26741 33516 37 4
private def z174 : Certificate := (decode 4096 (inflate 78 0x1e3c9950f531cc599ddcde78e3e443da898a6fcf1e4ca9d022d6781f448a6b4ed3678c30f7299f620c0f5f615a1719ca3de06ae07da68914d69da6d59dd2c1eeac7b49cc128acc18f536acc00c2ef2dc78b007e3799671e)).1
private def s175 : State := .search 26741 33516 29 4
private def z175 : Certificate := (decode 4096 (inflate 96 0x853c1eec39b50f53562e97d7601b6c883d245633ed3a0b3f05a926b563c0f2c7449ba5a0b195bcf08e5c0d59231e49cc14e2c49e04c37737b331f8e3428d4bff6ad566bbde3e441eeb34eafe5df87bac23d8a3e799f923c24c3d9d07ac2aba7b9e03a71e7d35eac7bf083e55)).1
private def s176 : State := .search 29887 37240 31 4
private def z176 : Certificate := (decode 4096 (inflate 77 0x13f85d3640e79632baee3a3ec3272a64fed3dcec180e3d023a4de13e78458cc137acc659f062cf647909c04fbed02f173fd49e83accfadb8bc243d616adee1a3c93a2f8aeb98aac07178e17c7cecd7de238608c7999f00)).1
private def s177 : State := .search 29887 37240 23 4
private def z177 : Certificate := (decode 4096 (inflate 103 0x7a154bc9c00bcdf5dd2f27062f97d77a0784bac65fec07a5b79b195d4eeeca52a43dd354de4732a1c7204607860c0f246067e0ec07baf4ad589538ddd179039eaaa1ebbbe7680a479258b4c6bc6db228dc9e04769bf977e0f2ae2d8eeea3c6728f7fe80ef7168cb3ff909a24a4c10afb705be55)).1
private def s178 : State := .search 1573 1862 23 5
private def z178 : Certificate := (decode 4096 (inflate 69 0x16655ccedb22adca8ae67774407b3ad6959debbe3c3a0c6afda7ab27b9498a6d12ba78dbd076f71fd5075697cec78874e0aecf5dd07386c9b463cd5c848f4b0f55e9587bb931b7a65f698b796f74)).1
private def s179 : State := .power 121 133 13 1 5
private def z179 : Certificate := (decode 4096 (inflate 68 0xe249d78f07c0f9d87aa8400ce87479550f788e1601e561e959efc88564e00bcc1c00dd37945d478f03d8eeaf202a9b66f0b9c256dcefe578bfe7a679ea72b93eb64fcaa5ba7a8aab0fab1f4ab)).1
private def s180 : State := .search 39083 47880 23 4
private def z180 : Certificate := (decode 4096 (inflate 63 0x5d7239ac659f514efed790ad11e21d052ff603d09f3d3a0c5777aefdb59831ebf6bce7f24e536895d3425bea98dbd0e96c1996eea843caa5e1f3b214ad77c0179099c27a3974)).1
private def s181 : State := .power 121 133 17 1 5
private def z181 : Certificate := (decode 4096 (inflate 42 0x2163d71b54b27b583c5d4b07afa4ad3f2aa3cb6d52cba95ae08561a9c8f2dc793e58a2fc2127a5707cec7a5baa9bcab)).1
private def s182 : State := .search 17303 20496 19 5
private def z182 : Certificate := (decode 4096 (inflate 28 0xccbc6f71698ac21186ac23cdf064f48e1501a3e723fe6c301d58f7552b5d79c)).1
private def s183 : State := .search 1331 1464 13 6
private def z183 : Certificate := (decode 4096 (inflate 56 0xc31e0f36b83d763e07aec0ebd2c3da4e567d2cdbda59dfb106d83cbac4f693d33cdf00e9ce13d1c47c00c1995e95c1ebb0f2acf5e65ba01ecf55e959ebe9)).1
private def s184 : State := .power 221 252 19 1 4
private def z184 : Certificate := (decode 4096 (inflate 44 0x1e96daa9e992ac8edd5e53907ae2a961ef5c874ed54b83eb6d9e3d2c0f9daea5642eb070e033ffe1f3b3dd83736add13cab)).1
private def s185 : State := .power 13 14 17 1 5
private def z185 : Certificate := (decode 4096 (inflate 31 0x7440fc656560ac7a580f4b0f7ae1ee5a5551bb9bd087a9707cec8e23e62cf3d2b610ab)).1
private def s186 : State := .power 169 183 17 1 5
private def z186 : Certificate := (decode 4096 (inflate 38 0xf71d0f5701e5b6b4711fe95e07a9da13796daba12b0f61f382c8f9db0c7a9687cec98fc0aa587b1e9bcab)).1
private def s187 : State := .search 1 1 11 7
private def z187 : Certificate := (decode 4096 (inflate 50 0xf4fe73bc1fc0176bacf5e68e9551e7b6b3d4b6d5ba37d6e9eb3ba762bc7a9e2dcea5530dbcb7ae3d4ceb75531dceb36b3d4b2f75eaf4acf5)).1
private def s188 : State := .search 1 1 7 7
private def z188 : Certificate := (decode 4096 (inflate 53 0x1087f6ba62cf89b1e02e36eaf5de3c3cbb0f729773b47eaa59b1d5e3d6cc5b26553f7ed3deae32a95e5f3b5aa1b3283aad4ff793b1d76bf2b0fcb2f5)).1
private def s189 : State := .search 119 144 23 6
private def z189 : Certificate := (decode 4096 (inflate 31 0x4496ebf27aec0eac7bee4b0f0847d03d4e2c3d8f731d31e962e755e7102ed779553d27)).1
private def s190 : State := .search 133 160 23 6
private def z190 : Certificate := (decode 4096 (inflate 45 0x1757a9a3f69e85954b03e7607a9c58a723cb7294042338589de19ecf5e36183ccf33aa962ed77954ac075e99d6eaa61b6dad27)).1
private def s191 : State := .search 161 192 29 6
private def z191 : Certificate := (decode 4096 (inflate 36 0xb8dd96e75ce0ac075e9be8aab03ab1eff637c010108bc2cdbd863d37962eb98ac07aeb1eaf4ad9c)).1
private def s192 : State := .search 7 8 13 7
private def z192 : Certificate := (decode 4096 (inflate 50 0x2447b707019f75aa8bced5998ac211867b5859e7b8bc26005a3dad5f4b747b58f0fa5848bfe7a6f2ac0ead75cc580f7f337954c07aaf4ad27)).1
private def s193 : State := .search 2431 3024 29 5
private def z193 : Certificate := (decode 4096 (inflate 34 0x22bbf1efb1790989ca4c03d55bba28ac2f9d81e56a2d703d3841b550eb7aa8783cdec33d51f06)).1
private def s194 : State := .search 2717 3360 31 5
private def z194 : Certificate := (decode 4096 (inflate 42 0xe875853916eea3955e7c5754520ec079b1eb93475618f11c43ace3c56c0ce343ff0f2ce3c608c2b07b74301efff27)).1
private def s195 : State := .search 3289 4032 37 5
private def z195 : Certificate := (decode 4096 (inflate 33 0x11a1e4c6f01e63c0580feeccc586db8f1603e776ea0dad382b00dacf52cbab4dff7a961ed1c)).1
private def s196 : State := .search 3289 4032 29 5
private def z196 : Certificate := (decode 4096 (inflate 43 0x747c8aa6adee1e1eaa89ed33c8e15a791c2c0f262c07a98dbd0755c821e1ee44bea10031c42008363d701e56a12ac3e55)).1
private def s197 : State := .search 4147 5040 31 5
private def z197 : Certificate := (decode 4096 (inflate 49 0x10a0f30dbcb783c41778c7bdd11f0030bbcf4cdabbd51f00403d57a56a1302257465f15cf863d37ab9212aa3e62c75bd7006d55e96dad1c)).1
private def s198 : State := .search 143 168 17 6
private def z198 : Certificate := (decode 4096 (inflate 58 0x326675e42a8aaa5707cec0f752ae132d0f6b4daee8b9e1ec3d55f15ceaa58b9e0eae7e954ce877530dd8038a2a9b357a716daa603d2dd57ff0f3d4de5b6ae84b729)).1
private def s199 : State := .search 3553 4320 31 5
private def z199 : Certificate := (decode 4096 (inflate 67 0x74479cc40cd9eeac7b58586e49bf30fd36e5abcbe760f3d53cdee4731b78c7bdd10ebd37c00c1e4552c5d5a737c19013b552d7d1136f5540fe6553021df41edd0c6db6a95802ea6f2b5d79c)).1
private def s200 : State := .search 3553 4320 23 5
private def z200 : Certificate := (decode 4096 (inflate 78 0x2e36f9ddbabc7baf4bdd9b538e3c64b743c3dc931c4374c186cc55766bc58cc6de858787ae3949591ebb8abc5c2ec7ff66ac8f1e0fddebb079e99e6783b0dd1371ebb9be760f3d53cde80ac01f582c47102ea6f41dbe55)).1
private def s201 : State := .search 4301 5184 29 5
private def z201 : Certificate := (decode 4096 (inflate 86 0x3a3448bbd4d137fcab9be76d7acdb3abd37c954ae6f9dab2552babd761eacc00e536c9954c72941c5e31550bb750750752abe0552b46954de563df91d10f4c55a5f3b71e02b1f444dbd55079be006078c364e836aaf7425b6add0b00f3796dab74)).1
private def s202 : State := .search 209 240 23 6
private def z202 : Certificate := (decode 4096 (inflate 57 0x1ce1ec3554b8b8d66315c6f9da66e7e3554aff747c663c5617aec0eadc52c03d136f405d3738a571ef5c0f2cdabc6c34ba388f2cba9587b98d40aa5601b557be9)).1
private def s203 : State := .power 1 1 11 1 7
private def z203 : Certificate := (decode 4096 (inflate 35 0x429ecf7fb1edb6d61efa4de3d76ba986fa679e9fa6743ba9800f3d37bccb7f32a9bc7d33a796f55)).1
private def s204 : State := .search 96577 120960 31 4
private def z204 : Certificate := (decode 4096 (inflate 65 0x78a51ec1f186849a14ab41d5dea9eb19580eb173aad477367c634df75e427e8df3b48e393efb7f264aa5ffa39ef780af7d13373c0560f7563da4e60e7d54aedde9ce0c71e300f7d3b9)).1
private def s205 : State := .search 4199 5040 29 5
private def z205 : Certificate := (decode 4096 (inflate 69 0x7ba38f4acc77751e331e2ff65e30cce15cdebb8ac27005aec83e317883ac3030e8017c7cec78c36385b1f3b35eab98b05c6d52cbbcaa8f2dc78c1238e34ddd109c165de552c0f4de5b6f5707b74)).1
private def s206 : State := .search 13 14 17 7
private def z206 : Certificate := (decode 4096 (inflate 53 0x36db3c3dbf8921d7ae1e037a06ac0f9d8fcab0f954ce803c43a62ad4f9dad4eabc2ce3c607baacf5a73d79959316f1e2ccf52db54de5b6a9bcacf5)).1
private def s207 : State := .search 1 1 7 8
private def z207 : Certificate := (decode 4096 (inflate 29 0x11a7bbdcedcbae4234a555e1ebe106573b9fa587eb85daeb3d2cdd73b5e96dad1c)).1
private def s208 : State := .search 1 1 7 9
private def z208 : Certificate := (decode 4096 (inflate 3 0x79ed58)).1
private def s209 : State := .search 1 1 7 10
private def z209 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s210 : State := .search 1 1 7 11
private def z210 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s211 : State := .search 425 558 163 4
private def z211 : Certificate := (decode 4096 (inflate 68 0x9fe6a398b07d6cf00ff4e2e2a1e79b3cc16343a05d8fa57f69bcbe2fb753e65936b4b00f33af515463ea5ee6dd17f1714ab00b85d4b42fda41e55303d4b2ead383caa636b1e9560756baeb102)).1
private def s212 : State := .search 425 558 107 4
private def z212 : Certificate := (decode 4096 (inflate 66 0x2e568ad3dd7b056251ad57db83de08b70fda755707bdfd6bac40596e568c4414b80f774762b9090c020a61704a3055e73aaa9366de46afeb01e64303045874b343d82a061f9a3d7083f2a)).1
private def s213 : State := .search 42275 55800 161 3
private def z213 : Certificate := (decode 4096 (inflate 85 0x134868f2ac67fc007bf196ac091d460f691c7507540d5a37abc2351100f7596b2684df3bf51337e00078d9cd1cf3955a964c1ee1c8e31395917ed3d08a4e55601bd5f21b395800211a863f58010a88d591f7cc52c64b00d0c6157212c3d77305)).1
private def s214 : State := .search 46075 60760 163 3
private def z214 : Certificate := (decode 4096 (inflate 76 0xe6fd68b395725ee6c0784cb48e363d248b2685dbf87238c524f3268aed62c55bbace6deffd07a6304d365b6678ca95b2db33c654b15ae20f0f539601e36718962c0014a8540d803d87eea29938023fc955079623905)).1
private def s215 : State := .search 47975 63240 163 3
private def z215 : Certificate := (decode 4096 (inflate 65 0x115dacf6feae73d5fdffa91c9e0aaca366b872393c15e9461e57f9b3f2adde2bb571b56ef1aad71079952c6d5cf39bc7340fc200deaf8eaeb0032f1883ab2cd1855450f578ff8f7d305)).1
private def s216 : State := .search 48925 64480 163 3
private def z216 : Certificate := (decode 4096 (inflate 68 0x7c27a110c0414d77607d93f52393f85a736c4f12272982a1e3fb2d23aafec08556b883c98c118108e681e72acd94464f8b1e7eaa256b852a152456002653b81ac01fb4aa87a30ac8c2cdab05)).1
private def s217 : State := .search 50825 66960 157 3
private def z217 : Certificate := (decode 4096 (inflate 72 0x8ad7f9bf5a14115867abcd76b1683414cb769fd93f41eab417a715dab8e3d770f03e13d0679560a58aff36357f604239a3da8963223c85d44b15acbc6248b00f70e39023000619c92c01f8df02cbb23905)).1
private def s218 : State := .search 51775 68200 157 3
private def z218 : Certificate := (decode 4096 (inflate 73 0x135dacf60f045729ef6e3c27367f618234aa40fcd70c3dad82f4e2bb571c7aee1e07c27a0cf2ac14b15fe681e9322b7f0e4f0231b7b9a3da898d80f0994ee58c03c4b43d888120234f367c18c1e455543d305)).1
private def s219 : State := .search 53675 70680 151 3
private def z219 : Certificate := (decode 4096 (inflate 68 0xea6ce68e7f9b2aa582dac360f4904c9ae5b2d26ae08c1bef418f07822c313c4e55dc3c0f84f41ab053042edfc3ca96288c0784ca77c28d8f32f9ccc56b2f9c81201e132bf2c0010893a0dab05)).1
private def s220 : State := .search 60325 79360 139 3
private def z220 : Certificate := (decode 4096 (inflate 70 0x2441ec4f1227d58297d1f8c78ceb13c41e70608c38a7536718f9ac2d57de87560a83885931da998d267f64c76d2936607c273727c58781f09b83dfad66c2d17fb22b7d0959687bf20f07a5581fed05)).1
private def s221 : State := .search 62225 81840 137 3
private def z221 : Certificate := (decode 4096 (inflate 72 0x1c53a9b38940e92b19374b35c30f0f73a5947e31e33ac4f107963bbeaba1d5bbc6ba92d0f7260a6078df73718822b03d8990bbe0bd38ad79c19cc58781f0991662bf1a81b02101eaac6e39e22b0f4df05)).1
private def s222 : State := .search 475 620 149 4
private def z222 : Certificate := (decode 4096 (inflate 79 0x6a806c3f715a352b88c6258ac0f4affceafecfec963e9c564e5890154c0f52c58cc16abed9b853fad9e2c7a1add63f95b8321d0f867a99e06b0c0d5206c192c1ba61eae730c6d693958030dc018216552c470b00755ffc7bec)).1
private def s223 : State := .search 475 620 137 4
private def z223 : Certificate := (decode 4096 (inflate 98 0x2cdbce6cffbb7711cd87990c76a6c304566f39b6182301e710b263ab1052c5cb0b459cb06fa0363cb16189b1f8c1f0907ff2be1e83b02117859ca71603885cb654580d241f82c88f24f05304bf09a373af6ef81c48f6a3a1cd7074d6407e2c3c0f8483ff95fa12c398675bce5831c)).1
private def s224 : State := .search 475 620 109 4
private def z224 : Certificate := (decode 4096 (inflate 123 0x5c01ed2772123da8978deeea3d003dc77bc11db52e844266e7bfab92f571e713c13882b8a8c008556b883c9a62a08d6a9593f52393c14e77613c73300099693b9093d411eb52fd07b8f7f6cd4a88c0784cb48e3a83aafebf4fda613d08807a39e139cdba9b39a39e0f4954c99fd03560026bb59ec1e08ae53dee1f9ae1c8ead7709bed771c40be96356)).1
private def s225 : State := .search 475 620 103 4
private def z225 : Certificate := (decode 4096 (inflate 116 0x85802b278a12ad80ff3b48f4bfe7540d5e77abc3beb598c4b168dfb4d003dc77bce55ed7abf37eb93bb92f80c0784cb48e3a83aa08ad0bdeddf96d9cd1c71e82af28cbf951628603886da718b1ddba1e78f04b65471fc002137cefc67dc5715dbaf57cefc65ab053e7e3a396d9cd1c71e829deec0f84f42201e80c119d520fcb16ed5)).1
private def s226 : State := .search 475 620 89 4
private def z226 : Certificate := (decode 4096 (inflate 118 0x22b0a9146c7a836ab60febb8ac2700640ff69f539586362b0a01b1dc43f6ec7f328783b207f69db6b4b8079b07b49dc8c4915a37d8af21df5acd44ac1b9b713c03d951abf02ff7162956607954aca1a3697fd8a55901fe760f6078f88813da8da4ee4247b5132fe3a1100f53a5462fc7ea470b8296c5fda6f737eb45822b82f7b7d4e56f1e)).1
private def s227 : State := .search 475 620 79 4
private def z227 : Certificate := (decode 4096 (inflate 114 0x325628bccdd8fb03cda7f382ebbf19a473c1dd752be4360ef3a95f1c729d09e07942560f03d8040b8e3c607bdfe08b1c6c2f761e7b1868d592a9740f36852a9e03f6ea03c10639fe007100f41d8f528dcd1cf0755ab7af2591d58ae9b9b70e47632b1ae6c0fa007a0714d26ae20781e5863b1ae40f03d869c23cabb83acdcfa55)).1
private def s228 : State := .search 27025 35712 193 3
private def z228 : Certificate := (decode 4096 (inflate 88 0xac9e297245780e4cf186e6506c08c4b1ff520f71de07890ca9bd46b36078ef03c654ebf80042b49dc8481e921ed44436c3d9515af9dfba87a72ac8dcd21b9943ce560f09a4373287962b303c7c44090078877ca06c08707a85a68cc78b118679be0105)).1
private def s229 : State := .search 30475 40176 179 3
private def z229 : Certificate := (decode 4096 (inflate 84 0x1e57f9bf5ac9e0780f955de2bb5efdd41e03ef5de355ae278288c173c9209f0e84436c1ef9ac5c078d9cd21b9943c1e9201bd5f3bf75a1411580099691c750951803d4891d8fc51b3c558c7170f6b4c0f741b1e0ec360ba956036a961eb05)).1
private def s230 : State := .search 30475 40176 131 3
private def z230 : Certificate := (decode 4096 (inflate 106 0x36c1e915e631045d03eaf3486e6506c0dfcff5b052d3bf5df5ac9e297438c41e08fba900211a8886d83d22a64733a7afc0077df5ac9e296f360baa49045715eaffa0f71de078cbcaa0a78fc03f2db39a437328360424f52ca4be64deffd07b8ef03c485d5398233aa41e07c27a110db07a45b839dd83f51)).1
private def s231 : State := .search 33925 44640 149 3
private def z231 : Certificate := (decode 4096 (inflate 65 0x19d62789e01ecaa0ae8a36f39bf5a2cb208b0b55f7a11481d267f9ae187ac30460df6e14a855ff4d64c76d208c38ee5be52c587bf1d9ccc51180f0ab23edf802b0f2430040620c195)).1
private def s232 : State := .search 33925 44640 103 3
private def z232 : Certificate := (decode 4096 (inflate 104 0x781e242e7403c5c10ae5414b287b777212074052b020fda7cd5ef7bdf7eea0f00c31e1230f53b3a5a77bba29a4ee4240e80a56041f51f086e6d66d9693b90903a02940f98c129239933de3fb2d27721207404224100dc18eec03c2737eb593c0f01e55dc3928cf1bef4221b60f0f77069bb01e3d02)).1
private def s233 : State := .search 35075 46128 137 3
private def z233 : Certificate := (decode 4096 (inflate 75 0x67589e27835f39822cf588747dcb65a471d41d52c822f758819ef536718f9ab379cd03fcf4d72d964e0177c0e2642ef829625711b7c9f1715af81d0f24d3c56bce781e9a132281182120f8023e30ac8c33cdf05)).1
private def s234 : State := .search 35075 46128 97 3
private def z234 : Certificate := (decode 4096 (inflate 102 0x29743e742c3d31823707f690f564f14ba1f3a163dce9fff1f5ac9e29743e742e719d2b8ee6d0ad277212074052b020f8c4e608bf2fb7506cfa007b8ef03c485ce8078b832be155cd83dc391e9622f096805c6c1755fe08b22fb75001ec4f13c14460b8395b83cddb05b5efdd41fb830dd83fdd)).1
private def s235 : State := .search 38525 50592 109 3
private def z235 : Certificate := (decode 4096 (inflate 75 0x60713c4f051182e36aee18946c87e83dc77beddd952e8c57218ed4f0608f0a903ed9d4f97cd60f0a0dcb0b4580c11603d9ef52390530576b6783d4b34f82854b1616a92c6206b03c4381f063043b01d39c18dab05)).1
private def s236 : State := .search 40825 53568 107 3
private def z236 : Certificate := (decode 4096 (inflate 70 0x22b90fd48e4f9d395d81f5dcd70c3d45924115e87b9c775570a542a4904645480135c8486017707db257fe755241f15a9c81cfc69cac07b3d958f654819e8f21798a9c620fa689c78b03c3d69cb7ee)).1
private def s237 : State := .search 41975 55056 103 3
private def z237 : Certificate := (decode 4096 (inflate 72 0xe8eaba1101ed460a5c47e328372d9445ef2c823a2a47b8eeaae14a8549208bcd647c1f5dcd469eff35c6b1012bd507afeacb2dc8f539d3c56a6788e62e2b538c49180f19d49cad4fc5301e6cf2ae84b7ee)).1
private def s238 : State := .search 45425 59520 97 3
private def z238 : Certificate := (decode 4096 (inflate 73 0xf0a0dcb65118e674b20f774762b90c74273a5701dba4b5dcd01fd9e17bf161f6c95c4775491dd5fd7547851603496dd5c3d30de50a08b9c68026b198a4b23b158cb1e48b0785075a5899c5bf9af58bac7b2a)).1
private def s239 : State := .search 47725 62496 89 3
private def z239 : Certificate := (decode 4096 (inflate 68 0xe8eaba150eeddc473695eaae0f7f9bfa4ddbc84860d0533cded7aa07c1a0aad9b46be2f7dcc14b0df5dd2fe32782bd66d1ab04ba1c3dbb8026b196ac08c0f78f8f2c2ac1e07b10580f620c195)).1
private def s240 : State := .search 575 744 101 4
private def z240 : Certificate := (decode 4096 (inflate 62 0x3da2894e62922add451f4d903bcab989146eac56003d53d562c5e61c07e34918e80a40f73122f241d580175d095607403cea1ab5846b27fc07c00b14d83202385601b54b71e)).1
private def s241 : State := .search 575 744 89 4
private def z241 : Certificate := (decode 4096 (inflate 91 0x6ee573b80d25377b7076ea7202adddafaea5d825d0e0f5fd5cafb4d2ec12e78baa08b17076e335082a03b71967ca8c00f8df2e0f1d07c010ebd33ade58ac8d68aba7aa487b453473a7a08b173a02901e87544b1929c62c01480f53b3003a8154c0f537c08b31c)).1
private def s242 : State := .search 575 744 73 4
private def z242 : Certificate := (decode 4096 (inflate 96 0xc0e9622f096805c71d9e58e0a5c03f01bd4891e9622f096805c71dfcedd60dffbaf36bdfba83c030c7848c3d4e836e0b6cfe2c3f35c391e962395bb84e6d90fd07a26de96525a3267f41d594c8556b89e0a2305c1329141b70aca360b6bdfba87b6efca90be3c580faac3f00)).1
private def s243 : State := .search 575 744 67 4
private def z243 : Certificate := (decode 4096 (inflate 167 0x427e478c083e5ec3a84a8acb1a348f4b11784b402e38efe64904579deaffa0f71de07890b9d00f17042a03b75625eaf0aad713c14460b82640363a0fabb833dd8795fe6fd6b278a5d0cf729dc1ceec0fcd70e47a588d9e63b7651fcee7e9233e32c0dfcfe2af170b9e0304610fdba9ef051182e09900d8f1f8cc7a05775dcd879c4f051182e09900d8f1fdd6ddb35207e6b8723d2c45e1f2bfc115ca7b9b3c3d89e278288c1754e608ac13ec51f72d9693b9091eee1b1463f40d6ed5)).1
private def s244 : State := .search 575 744 41 4
private def z244 : Certificate := (decode 4096 (inflate 107 0x1e26bb5efd633a79bb1e28372d9693b9092aee0b60fd71e2d723783cd82ea553d87edd404b43d075a23ee6c0dfd58c21fc64a22367bf2ad40ff3b8fe03047d499ef3ea5005c13201b1d07de2fa1e6cfe923d24cf367878010a1e0f2ac5853cda5a0171c77f3395923dee77c52b91edd5ece81f293c4dcfb06)).1
private def s245 : State := .search 26825 35340 167 3
private def z245 : Certificate := (decode 4096 (inflate 66 0x3a9b39a437328360bab6eb0c4f13c14461ca73a878fecb49dc8c7cd810aad713c01ebf4118108e6fd663048bfeb5f0463a06f57c71ca717d063ce56000a542a06c09da7ab87b6b1ec7b05)).1
private def s246 : State := .search 26825 35340 131 3
private def z246 : Certificate := (decode 4096 (inflate 102 0x22b0efad64f14ba1f3a17afdbab06f7bbd5f3bf750780618f091879e6cf806e0c5f8fd07b8ef03c485ce8078b821501dbb66a566d9693b90903a029581a16dd5ce7abc2ab5c4f051182e09900e2907dbaf53edd8f83e13d0886d83d223cb85d57fa4ba64dd4d9cd21b9941b023104a48a7af63)).1
private def s247 : State := .search 29725 39060 127 3
private def z247 : Certificate := (decode 4096 (inflate 67 0x74755d0880f6a3052e23ddd1dd57418f2c823e2a41e07d7735c38e677a7aacdc497b02bbcff055e70562efaa01b0fdc568d4ae2318962b03d2bff3abfb3fb258fa715939624055303d4b195)).1
private def s248 : State := .search 29725 39060 89 3
private def z248 : Certificate := (decode 4096 (inflate 109 0x1e915e6410f07d3dc2eaf9b487edd41c5e47a588bc25a0171c76793473ee770574dcdb89e0a2305c13201b1e3fce78c58ab9d829cbf1cdfad64f14ba1f3a161e0f51607b75725ee6ded9693b90903a02958107d620db837dda2bb5efdd41e018659e8b01dbabccf577bc7f65a4ee4240e808447370b4a301dab02)).1
private def s249 : State := .search 31175 40920 107 3
private def z249 : Certificate := (decode 4096 (inflate 77 0x1aae844266e7e34e608bbd621d1f72d9691c750754b208bdd621d7990fd07a399d2c23f181ef8d79c15883414b1f1af38e530543c7f781e8269abb5b3c1ea08c078cea23632b53e1a1e81e9a790a83ac2331e8fde1eb05)).1
private def s250 : State := .search 34075 44640 89 3
private def z250 : Certificate := (decode 4096 (inflate 84 0x7e0b6bdf8cfba0a98a3596e5b2c99573a78bb03ecb72b4569eff357bbdba9e986f00e8783c115aef6ea061f6c95c44f729f0adf19ebaa3c24f052d37d7600a0576b700829600717c3c9159651e58cb12071d420c603dd4200608c33cdf05)).1
private def s251 : State := .search 38425 50220 73 3
private def z251 : Certificate := (decode 4096 (inflate 77 0x1d1c16d7bf75cac14ba8f77451e141b96cb2655ce9681faeede401e0f83784ef8cb5d3e4b18bfab0dedd41b3ef3358cd42ee9777453453473af60a636f1e2d61ea2ce62922add451f4d9039fac00d487a06c00f4e13d95)).1
private def s252 : State := .search 42775 55800 61 3
private def z252 : Certificate := (decode 4096 (inflate 88 0xc9c576bdfba83c030c7850b6ec6a90f07b3dea6ce3124822db589ef5e241f61a49edee6fb5eaa4506f0adddd17c958a2f1c82b5780dea55ae9eea822e31ba0c91ea72dc9307a940f89b7a48b1863c25d6347de69d06f1005cf0763a05d58607954b7de)).1
private def s253 : State := .search 725 930 71 4
private def z253 : Certificate := (decode 4096 (inflate 72 0x3dd1f61117baf65459ec4cf1f220f4b1584f6ea0e8fbf07f74c13279b3ff95f8e18dbcb36df54b7141e4ca8718eb01e7d4a0f491819f83b01eebd2b5620c803c67e0eab00b9f8d868e158014e2b1eaf127)).1
private def s254 : State := .search 725 930 61 4
private def z254 : Certificate := (decode 4096 (inflate 114 0xf510b6753e5f370548f1dbc8602eeb77737b7b7298d2437736f42f763d82968bebb1edb77b053f4de354a07c4d8729cc07a940f1e5f959b083ab2160394a3c780f8018d82ea5531d6fc2f942f763df085ddcde85de66b19f71582eee8bcca87a90f4e5e9261e4ca87a993e2e45bf03af7171585470ad32557c2709eb1958fa55)).1
private def s255 : State := .search 725 930 47 4
private def z255 : Certificate := (decode 4096 (inflate 158 0x2b318ae37cedcf91f941e07e34e55c33ebbbe22f096805c71d9e5741e3ce66e0b887fda7879a588bc25a0171c76795d078f2c3b75eb7ed36fe1c8f4b11784b402e38ecf2c7b8347e3331fd9693b90903a021120806e0be4fe2bf60c5757aeecdca2b0f1e1230f3cd8e8747f9de6c38ef0608ce1fb757aefa2305c13201b1e3fce78cea5c78a16ddd03fb4e5b673486e6506c0dfcfe2b4e836e0b02fd71e26bb5efdd41e036aee0b44f773be3de37aa7d6f1e)).1
private def s256 : State := .search 725 930 41 4
private def z256 : Certificate := (decode 4096 (inflate 110 0x25138344de513c97ca5fc7f5d8be3c5703ebab30040f019fcee742c3d23f287a03045813f62bc8481d014ac083e5ec3884f2b12a829b03eee8bc2b49dc8481d014ac083e5ec3884f2399d82aea8d66d9693b90903a029581b0edded52ea6ce690dcca0d8118dbab94fb147e6b8723d2c45e138dc2928c7e923f762d5)).1
private def s257 : State := .search 21025 27001 47 4
private def z257 : Certificate := (decode 4096 (inflate 42 0x3168cb3e0c769b5663350cc5d6d5aba3c658f07564ce1f002b0f07a8f54db9d55c0f30dad382b00dacf531b6dab02)).1
private def s258 : State := .search 28675 37696 131 3
private def z258 : Certificate := (decode 4096 (inflate 70 0x3a59ae1c8e24bda8f8547361ecf7a9b3894b208bed647f79cd9fd460a6cbb00e2172d950a08acde68e19c982a061f9a03af60a6078df406c7e14fec9212ae2e2b5f0f40d871d9dc1d810ae4f4cb7ee)).1
private def s259 : State := .search 28675 37696 97 3
private def z259 : Certificate := (decode 4096 (inflate 109 0x1ee4240e80a56041f2f61c43f3b75fb7ed31b9a4373283606fe7f1578b867b27dc178dfae1ec3cf1e0a2305c13201b1e3fce78c5b3b055d5183dc391e9622f096805c71d9e465ab9d8296c5faee84436c1e915e6410f909573b05347e22bb5efdd41e01863c2461e83c1292399353735c391e9677b76e548fb02)).1
private def s260 : State := .search 31775 41664 101 3
private def z260 : Certificate := (decode 4096 (inflate 70 0x22b90fd07a399d2c23ddd1dd57419f5182ac28df1c88f2c705345d81f6cea7cbe6e0a976f200fb37cdbd2601c5f0f54822b2ca3cd2ca90f1fb1541d524604a03d196ac09033da12c3d5b9e99557b2a)).1
private def s261 : State := .search 33325 43648 89 3
private def z261 : Certificate := (decode 4096 (inflate 77 0x115c87ea467a964116bac403de3fbcd1c31ef03a4a064d40aee683d07822b9dedd9f7c6bce783c1158ef6ea02815dad9e285494dd5c3d30de49e0a639beeef8eabfb003d609747204607bc7ff307d3c5684c094400c195)).1
private def s262 : State := .search 36425 47616 73 3
private def z262 : Certificate := (decode 4096 (inflate 76 0x7cbf09cdfad6641b842518f71dd57423d9d325dbb79007d9a0f497dd5ed7aac0414b8df5dd98f16ba7b8dab052f17d772ddd8f6ef3b4052267163d4e5572eb587a4f0247d3640e38f408c16b9c40901136ae84ad95)).1
private def s263 : State := .search 41075 53568 61 3
private def z263 : Certificate := (decode 4096 (inflate 84 0x8d62789e0a2305c1cadc2528dcb07d7735c38e675c146e95b25711dd52476f737ef6e47b61ca60a5c6faee5bbbe6414bc5f5dccb453473c11582f6ea03074d9039e08b0f7d9e25748178af35631b78f12183788071e2c3c2705601b54b7de)).1
private def s264 : State := .search 775 992 67 4
private def z264 : Certificate := (decode 4096 (inflate 68 0x8d3c71f220f4b1584f6eaf1e38f91544f937f2efec6607860e0c5691670c3ab679e61fa0787057571b563e06c170b9d7b8a60560b71e2b74a42ef83181e1882c0f4df0030079ea587a9587bb9)).1
private def s265 : State := .search 775 992 59 4
private def z265 : Certificate := (decode 4096 (inflate 110 0x1e2ea5ba7be391ce97dbebb0f68aba1ea7784afae85de66b1967f842eee6f60e9b2071d420a7e9b9e71f228de5553c0ca5281e3c3d4b1612da65f9810ac478a31787bfdaa28f2c42b455dbba5f5d32d11e32a6e3f3b71f22adc15336e7787a5b4cb53aa58c4930f265438c491612dda41f4d0998fc0b2ed757f43e55)).1
private def s266 : State := .search 775 992 43 4
private def z266 : Certificate := (decode 4096 (inflate 185 0x1b63dca537aed2c55e2e19e8f078f07872e0f045913f629eac9e29743e742c3d23f283c1f06dc1700ffb4f3c2690dcca0d81bf9fc55e2e19e8f078f0c46760a75fc07a155ae278288c1704c806c78fd8609493cf5e1f64fd07b8ef03c484abb832dd80f562f7674b938015c5ebb1e4821e0fa7b85ce878f83e0d052c29ff683606fe7f1578b867a3c1e3c1e1cbbfc11d83fb4f37eb593c52e87ce858783d45f9d244bd777e6b8723d2c45e1f2bfc115ca77b9df14c5abf3def0155cb6dfc391e9622f096805c6c1d5edddd523f2ac3f00)).1
private def s267 : State := .search 775 992 37 4
private def z267 : Certificate := (decode 4096 (inflate 126 0x2474e2b11ddcdee90f03cf363a1d1fe779b3eeec9a317e0eb4b8c862d002daf9db161e467281e079efbc5d33fed02e38ecf2ba0f1e0f35be178d18f6c1efdd41e01863c2461e79b1d0e8ff3bcd8ff3a4bb7aeef915003dc7781e242e7403c5c10a1e0f23314966dd5857b9b781f09e84436c1e915328b01dbae53edd40ceb13c4f06be73045987ed2d5811dbf6d5)).1
private def s268 : State := .search 24025 30783 53 4
private def z268 : Certificate := (decode 4096 (inflate 43 0x56632c781ab079090f0f51f062b51186d87d7603d07580f53ed3abd38c2eb98aae42629bebd58f7aac88aa9e8e20dad56)).1
private def s269 : State := .search 37925 49476 61 3
private def z269 : Certificate := (decode 4096 (inflate 85 0x189e278288c1704cacd01825253326784a305b571c7b3a5b07eba57aab83dfe6fe7eb6e29f1af39e0f04563bed3799ad4e314955ec5790ade8f0f5045a63741921eca8b7d8b342e9b58c5cca441e81fc2963d8123e9701bc59a02b007954b7de)).1
private def s270 : State := .search 39775 51832 59 3
private def z270 : Certificate := (decode 4096 (inflate 82 0x1f72d9693b9098d6dd709f6eaf67bd4d9cd1c729ceaa28d198be1f135682a7780dededca85047d3f5b6ded15743d8882a56dceff7e4a27ee2bb9f5da0c91ea72ac67b750183a6e7317158548a05e2a6509590b03f22125547965df2a)).1
private def s271 : State := .power 925 1178 47 1 3
private def z271 : Certificate := (decode 4096 (inflate 76 0xd28f61b038bbc6fbd0886d83db76154879ebc4d8608ee7eb6d81ebaa7260acdb73bf61600f46208e2ebc5b61549cab99edd5ee3e451b93c08aea7774507932a1c63ad3ccfa05d5035646a107b94963c8aaa81bcf5c2)).1
private def s272 : State := .search 925 1178 59 4
private def z272 : Certificate := (decode 4096 (inflate 73 0xf07a87f6aa5baf1e38f03f58c7736f74b41632b21f5d19ca3de06b747cf374ab973d7c6b783ac1ebe28ce51effd1ece83d565e1e62d002c3cd9e554f49cb1081e620de1e8c2a986db8f27a1c554f2b5df00)).1
private def s273 : State := .search 925 1178 43 4
private def z273 : Certificate := (decode 4096 (inflate 86 0x27fb684f74ce8fd277212074052b020f97b0e213c3cb85c0f78fbd60bb83afe05f1e31bc2b23ddc962154ab587a8b3955bcdee6fd0648f5395633ed33ccfa0311022fe7878f3ca42241dd2ee7a33948456330f3ca3de0eb03c462b81e5bff43f00)).1
private def s274 : State := .search 34225 43617 47 4
private def z274 : Certificate := (decode 4096 (inflate 61 0x13fba87ca77b75df961fe7adc75ebeb8ed154d8930f4cfec2b484c53707f29236e8b154b118560f77258acce0ac8777442706173aa962eaae605ea561e98daba12cba9bd56)).1
private def s275 : State := .search 44075 57288 47 3
private def z275 : Certificate := (decode 4096 (inflate 90 0x1f0b8dcd21b9941b037f3f8abc5c33d1e0f1e0f0e5c136eb06fda47b3dea6ce68e79cc118952a5fc61501a486dee6fbccd6a718a4aaee6cff7e48f5396e75dcf3ea503e26c79cad6e2f1c7c8bc93972499e794a507a48ac78e3ec2ab00c31efb92c07967de)).1
private def s276 : State := .search 1025 1302 53 4
private def z276 : Certificate := (decode 4096 (inflate 82 0x6d97d5c41f5833ee7c53ccfa05d5245d5c7a5a0a7408b39ea245079995ec08b2ef973c714b747fe6aa1e8c2cdbd0755c6961713d2cdb30cf2c08bfd98487a3155ac954b7145531f907a8a7a93d0159b7a8aad73f9955147b3d4df00)).1
private def s277 : State := .search 1025 1302 43 4
private def z277 : Certificate := (decode 4096 (inflate 76 0x78c3478f36c0f4cf2463bae7e783e13feebd3a4dcf4c781b1d01ebaa3de03490ddcd9fefc90f6545bec1e33e80a40f6a25633bba2ef1c7c8aa25bcf58a8fbfb19588eee6f5ab1ffdf3c224fa190c010eb7922b0fa55)).1
private def s278 : State := .search 42025 53413 47 4
private def z278 : Certificate := (decode 4096 (inflate 57 0x113a3963b1af6c49a9cd19b3dafcc0e61f26fb4552eae33373aa95a0fb4879ebe37a9624e5690c5a00819b42cabe22b0f4df00e9ce11e3d2cbb5d4aa8e9587bec)).1
private def s279 : State := .search 1075 1364 53 4
private def z279 : Certificate := (decode 4096 (inflate 72 0x909e26ef75e9a26e1e59b7a02b07b4a2799f922d2e27d07b753dd290bbe045ccf512283c9395b9f3156c5a70587bade0fa62cba99fe28cb1e0eac8487be90a56b9fccaa58bae89502a965de7a6f2abe100)).1
private def s280 : State := .power 25 31 43 1 4
private def z280 : Certificate := (decode 4096 (inflate 108 0x3c1ec3ce493730e9378cb57c6f52c558b1222aa4780dee52866c7ba8154b14e4796714b096c023e7abc3d6e858f27da631d2b49f4344b32b11f691e961ea9e83ab217799ac658f4925dcf294a07c4dbdc249bdcdfcec1805cf2c6249a513ccfdd204e1e037ad4e1863dffb19ca3de0714e5181ea636ae61f4ab)).1
private def s281 : State := .search 1175 1488 53 4
private def z281 : Certificate := (decode 4096 (inflate 51 0x7c954fdbdb9d54b1752a982e755bded23d9d5856fe87aa3c7b3a83ac61918552cdbc7a5ba796f015581d66d54f4521d002c3cdacf52b43bd374)).1
private def s282 : State := .search 25 31 47 5
private def z282 : Certificate := (decode 4096 (inflate 34 0x25a552ff66655503ab1efc88d2a982eb3d69cad315587cac01763d7d2836db59e6d67af19599c)).1
private def s283 : State := .search 25 31 31 5
private def z283 : Certificate := (decode 4096 (inflate 109 0x1196787a38749bbcd9f1967c00aeef5dd6632cf83167b3a51ecea06b93eb643f8a603fcade0a2452710259bba21b697c7a04b77a95879a5acdf96c7d6db1d02e38ecf2ba0f1e0f2367ba8547c2f1a35bf8723d2c45e12d00b8e3b3c8c40f6eaf0bbdcd6fa552d8fadc7f2b03dc73d81d58f7922c1fcae7ea7d3f00)).1
private def s284 : State := .search 25 31 23 5
private def z284 : Certificate := (decode 4096 (inflate 124 0x8d42c3c1e1e97bb1212b89f18f3a8154ac47774407931d3f28c14e30bac3d27cc0f9d87a3f955eebb99b9d77718cd40aa5623bb9bdcfc01c26e3f80add1f5dcd70e47a51eb8e3db83e5d83cf678b86183c84954ac39a33cd8e874787ac2ab5a3fcec3c7848c3cf363a1d1e3d9515d634601b07bf750780618f091879e7149cc11f7525fd45136e7d2a9be55)).1
private def s285 : State := .search 25 31 17 5
private def z285 : Certificate := (decode 4096 (inflate 100 0x79e1ea629bc2078f0e5ab96f57d95f95605933c2176f8d3de58b94ffdd795fd1b9f8d2c5b27dbaaf6ac08bebe76c37da3cb0aacaedd5e5d7511481afcbedd5eb80f1b33c49f168bb743ee5b288d3a0d7731f01bcf0a0dcb6511e4e75c0fe76bbecb72d9691d53982302a41f81b6762d5)).1
private def s286 : State := .search 2875 3744 97 4
private def z286 : Certificate := (decode 4096 (inflate 42 0x3def09742a48acd84ee49f0a5d160eab9703c783d4f37a06c7403cd86de59b6faa600787d43267bc1d60075e961ed63)).1
private def s287 : State := .search 3625 4680 89 4
private def z287 : Certificate := (decode 4096 (inflate 75 0x42b4518962b361fe754922f678921e48acbcc3ac3789107aac6090c0103ab5580618f09758d1f79ab23c7807dc961e1382b00daa5b8f1627681c54500f0158b8238636dc7a7c0f8023c7a56ac684b2ef2aa3cb729)).1
private def s288 : State := .search 3625 4680 79 4
private def z288 : Certificate := (decode 4096 (inflate 101 0x1301e6a648b0d6202815da89596eee8ed2ec1af9cb2a4d4ab587a8b39f852ec07a962b2f335e0de2451b3db1e58c00f4c2fcab0044ae8581e96fbc80c90f3693956abdbb1f85d3640e3a84a8ae1777453447893e6215228d9ed8fc2975ae718ba5c45ef245846bfdab56005d745922b0fa55)).1
private def s289 : State := .search 3625 4680 71 4
private def z289 : Certificate := (decode 4096 (inflate 136 0x3c7cf4af53d5de710dd2b58f57c3df9d1528d5825d1c81175bebbdd8f6a25a6faef767a962e71b4bb06be58bec6d2ec1afe1002807887544b0038b87b93a19039e0ec38efd03cab1eddfeb882b84edd3d1e585a95207db28b035a6b101db8cb1f845babdae47c98118e6e78b5c8e4f022d97d772eb5c8f2a8fa6c81c750a895801480f438ab8b004d6ad1f079ee528743e18f5e69caac3e55)).1
private def s290 : State := .search 3625 4680 61 4
private def z290 : Certificate := (decode 4096 (inflate 127 0x422d4e09daa96c9fb4cf2385827bba8e1e98aace32678cea4e5a47bba2f1963c1d63ac404a25d562e83f181eb007afcacb2d874f153dca7a61e80b029c8f2ceae091d0f0fd673697c5e4e5f47e330f562b90e6c7b8ed3dd5035c07ed3651e705fd26edc658f2c59e36d723c4408bcdf5d80291338b544e73700c94f156303de3f42560f03d882c07b10608e5dcfa55)).1
private def s291 : State := .search 3625 4680 47 4
private def z291 : Certificate := (decode 4096 (inflate 97 0xf79f52ad61e7ac14f5378ce529407581e9e5528d4c5b9528cb3caa5731cd8791280b0ea0552c1ee850464499e6cf8cb1d0e8f8c31aa4787a9d6ec1e8cc7909461e43a00b8a3576005651cdacc0f9a39e06b8d647c1f3473c0d583c99c360eb01ec3602b0e618dadad829fbf71e)).1
private def s292 : State := .search 3875 4992 79 4
private def z292 : Certificate := (decode 4096 (inflate 96 0x96eec7b052d17d771aa55ac3d3956b3dbbd39da01e750757f65b4dcc42a441e81c52450647f46005803aa95bab558033e80a40f655d39da01e6c792452871883c5de1802c50e38561e07ab87bb0ab3a33b40e29572d07c00b10a98ac5cf7859ca4c132557c3fef5f1b796fec)).1
private def s293 : State := .search 3875 4992 71 4
private def z293 : Certificate := (decode 4096 (inflate 113 0x115a99e2c65847f164b5d0f726047f9bc6ac01e8cf78b4df5d83e976097654ba5f5dd9a17bb822b361603d4b2f1a28c75a5d6be0ac5c03c8703f160079d4314ab001e9bd3960502ba1ee10eeaf6b91c3a54586faee2b92b17b8ae97c642b45129caae5b4d9039e5978d170559798703fba8fa6d620c60078f284ac03f083e55)).1
private def s294 : State := .search 3875 4992 61 4
private def z294 : Certificate := (decode 4096 (inflate 153 0x11a783c0f4ab4cc99e7103c49cb04fc64a25d0e1ec08aec39b502ba3da8af66ddb8cb1e58af37b75030fb60f6a25a6faec3dbd1e1ea72fa9364ac5ee305ae47c9cc00e2e1e8740a3e0f3c49fc60f8c5701f18c350a09a69039e02b14fb753d7cc52d13edd404a25d0e9c4096146b2cf2152c5c6b10140ae8f654ad9b42f763d82a56dd0cc90f369490f68a68e74f41162e740522671695163243c3d4b1611aaa491801ec99574256ca958fa55)).1
private def s295 : State := .search 3875 4992 53 4
private def z295 : Certificate := (decode 4096 (inflate 132 0x3cc325ec07bace6d0e9c1649fae0f4ee02b44fda65cf1c53b2a54f71ca4bc8f77476470e8315d87369fdb3831d8ac67abe307cd1cf0755d9a27292c0787be35658608fdbdc58f10e03d70cf7b9d4ee0eae63d5def1fb131e48bcd621d1f6ce5408bedf5df6e33502ae2def8cf5cb17b8d8d5825d27811ae6fbb1eca8c00fb2df9607b8e87aac878fcc55766fa484b2edd5c11be55)).1
private def s296 : State := .search 4625 5928 67 4
private def z296 : Certificate := (decode 4096 (inflate 93 0x1a0c91ea72dc934cb4558952666cf1c7c883d2c5613dba83a3efc0f74cc68392568abdee8587bab1ed63301e33e8079d41d52c5cdc7032da67056078cfa7a06c084e4e005603ab2ac60e760c0f245607a5b1883b021331d316e525803cf9ef015580dab74301efff27)).1
private def s297 : State := .search 4625 5928 59 4
private def z297 : Certificate := (decode 4096 (inflate 127 0x64239023b5dad74f92c6208de936f4791243dfd638da5d825d0e0f5fd6d8d07ec2c01e8c411618d96de66b955ccda5b798703e546085de6ac569901e0f1778600b0f361c791e3d2b1efbc60b5d3e4a5582ab6dce7407ae777f572bed3799ac66294965d5f074d9038fdcb9b763e451b93c08aea7c667d00f363cb1810aa1d591f3b43f2217382c5391e59757583e55)).1
private def s298 : State := .search 4625 5928 47 4
private def z298 : Certificate := (decode 4096 (inflate 148 0x1c5f68b09872e0eac53dee755492332a41e07d76371cc590e6c1e9858a2f9533cdf7b3cca9ce6fbd9e654b0df5d83f77459cadb1b4bb007a25045846ac12ecaa02561e83ab2b70643a1f0dff93c14b5d989206fa3d813928c3d9ecaf27512b08f811da7c96312c5621eaf40aec6f2a563be303d30b145deb0531cdc3da2ae8f7c297c642b45129caae5b4d9039e5978d170559798703fba8fa6d620c60078f284ac03dfd631c)).1
private def s299 : State := .search 4625 5928 41 4
private def z299 : Certificate := (decode 4096 (inflate 145 0x3c845a9c07b02c99e0f52e33fb4de0f2a95aa7bdf724ec4a34be2f272fa3f8b3a9dc0de952001ee3b4f7540d71ac8f83ebbdd30b82512eb1f4e474e8318268e780ac21c55f1b7a0f0457b7ced28acc55ea5d67e31e7103c585f9521e54cf1635451a833c8540d5847b9c769f0de0acb589e78506790aeb3064d358cc5248ac03d5c1f651e705607b8ec8e9d0230b82501eb0ac07b3d83ac226d52c560c6def9bb762d5)).1
private def s300 : State := .search 220375 288288 67 3
private def z300 : Certificate := (decode 4096 (inflate 72 0x9f9e0f4ab42c9bdf802f33f8b3aaa3dfac319303ebb5b953428ddba99e32abd9b6ec790bbb8dddd14decf1eb053acde15bdfcc119526d15760a6360502bb054076e33de4044d871ed09e3e83d758f6e905)).1
private def s301 : State := .power 5125 6552 47 1 3
private def z301 : Certificate := (decode 4096 (inflate 75 0x67af615cd9e710b24e20461bb59b787a9cb62a5f1ca9a2ec00f5ff9d5046b498f16ba7c36710536cde65bd1e1ea08b4c6c561522adcabc5798701d7b5147de61c0f2ae6287a9ab15a979381202d58a580795549)).1
private def s302 : State := .search 5125 6552 61 4
private def z302 : Certificate := (decode 4096 (inflate 87 0x60e9b2073c1199261e4ca87a993c08b9d89e67d00f363f08275778e3c1e55cc0f2654e83202111c2c0796ffda6e81e1c15d5c7cf83bf2ae7f2177c18c0f0c41607a6f832061f2173f1a06c171d1e0056909551f00304d1d586ac18e3c601e9bcad27)).1
private def s303 : State := .search 5125 6552 53 4
private def z303 : Certificate := (decode 4096 (inflate 122 0x2e0c80f6a25e47e325182854e55c87abdae9f258c5fd738d9da03d73b5552457b14f68abb774be33074d9039e72ab59dce8fb0ff3aa58af27b750183a6d47a73b40e29572d9c15a7774f11587a6f95180f16ba7c9601055acdb074d9038d8f045fdc47932a1ea43d397a499e183a69efbca99b73b060173cb1581e96d32c658d049cb1e4fb705be55)).1
private def s304 : State := .search 5375 6864 61 4
private def z304 : Certificate := (decode 4096 (inflate 69 0x3ca5281e3c3d4b16371f3e0c071e811d26f6ac783ea26078b8618f7f668642ef801580eabb0ac2c54784df9596a70b9d7bab584d1d586ac18e528187c860c6078ba9583df495a35786f619ed27)).1
private def s305 : State := .search 5375 6864 53 4
private def z305 : Certificate := (decode 4096 (inflate 109 0x170c96bb5b8c41161ac9f7c5ef7482965bebb8ae4879a9822bc5edd9f52ad61eca96fb1a0c91ea72bbb881e7d4a07c4dbdc249d5de18300b9e58c0cfa0faa58affd0f6d63d9ea58c08568a68e74f52417577860e9a7bef2a66cf1c7c8aa27c9bbcf294a0f4915a8f6ea0f2908b0aac0f3e845590108ae5f9be55)).1
private def s306 : State := .power 125 156 43 1 4
private def z306 : Certificate := (decode 4096 (inflate 86 0x29b15af3be0cdca34c0f6c3ea958a7367bc7f787a9caad8326edd4e40e7bfacf1b1af8c720a6b9b87b455d0f5fde52685de66b75822b05edd40db6455b9515ccf8c8550f531c8123e7680a74191f79ab23c780f8018d811c2c03caa6f82961f4ab)).1
private def s307 : State := .search 5875 7488 59 4
private def z307 : Certificate := (decode 4096 (inflate 69 0x18196d32d4ea963124de7c1ce20491b74ea5b58811861f2177c0907108047ef107564ce1fa0b19590eee884f21361d3cf374ab9fcc586d693962470e801625f1e303d53d55914e0b0f7c33d4df00)).1
private def s308 : State := .search 125 156 53 5
private def z308 : Certificate := (decode 4096 (inflate 52 0x8af96137e5683dbb1fb538e5256b1478b1b4aa81d5b8a604a2272931c53e999ae4c557222b0f7d28f37c00b166a2aaa28ac7b470c6de5530dab74)).1
private def s309 : State := .search 125 156 31 5
private def z309 : Certificate := (decode 4096 (inflate 120 0x8d623c565bf3fbaeeff7e487b2a3f1f9daefd064bf37f7a75e752da644e7e5562519e6c7c327dba819ec058714aad995780829673c037ec00b0f67f2cdbd0e0bc70e4fb5a3f81eea55afc792073a03d67a822bc5f69d85835f04614987932a1ea64f02354de799f40622045fcf5ab1e07eb18eaef1c7c0d82e1863dfd860e523fba617d2a98f29)).1
private def s310 : State := .search 23125 29678 43 4
private def z310 : Certificate := (decode 4096 (inflate 46 0x24316c01826fcff527a0eb3f46da5fd52b48e503cb0ac2116ac52ae2a787b600b0f07d7601e5b8f20d9e58ec51556075e96dab02)).1
private def s311 : State := .search 25625 32802 53 4
private def z311 : Certificate := (decode 4096 (inflate 45 0xfbadab57a7a230df5371e98fab3e3d81d73710f2c714ab00bb89f691e97f3d1a55d16b81e8c2b91edd41b5b388175d16f156)).1
private def s312 : State := .search 26875 34364 53 4
private def z312 : Certificate := (decode 4096 (inflate 59 0x456121e1fa9ddcc781ab278f9ec079a926e6160f4de83b05d83d54f018eab09d5e9c6175d09591a3d2ad477b73a7ab81e59b7a02c079b3caba12cba956036b1eaf156)).1
private def s313 : State := .search 29375 37488 53 4
private def z313 : Certificate := (decode 4096 (inflate 61 0x1153c3e7b01e7aaa66d18583d51f981f99fb4c75584ef6e74f2a9d126da55634aba2f203d185b5c41fca48cd9e6cf2ae84b2ef832062d382b6bd560756470b1afbc69cadad)).1
private def s314 : State := .search 625 781 53 5
private def z314 : Certificate := (decode 4096 (inflate 60 0x97b54ae47774743d18aac8f106173e18f4cf8374c3d18aac8e393e5530db71e2b4fcf5a7ffcc582eb1e96dbdc8e887be912c33dd54c780ac07aebac19ee8580f3d7d374)).1
private def s315 : State := .search 625 781 29 5
private def z315 : Certificate := (decode 4096 (inflate 101 0xf1863c1e6d613f69bc3cc41a26fcf98aad0757944e0adf955c84aa8758bb5d5d6779d9e30c3c3d4c53799b9d3d017049aea3ce495a8914e44ce1f002b0f212552b511aba13d2cdbd2c5642632c780ad07e771faae2b0997558bdd9e3f4b162f5d81e388186fb4797e558bdaa580faac3f06)).1
private def s316 : State := .power 1 1 5 3 5
private def z316 : Certificate := (decode 4096 (inflate 146 0x242e75535ced0b1eb4ddd109ddd0aede76c5a13003042a388fa2fc0ad5635aec7b0d5623dba9e3c43a8914b19747cec0fc795ceca1c70da7e76bbc7b3a96d328b396075ddeb377378f10e8c392a4f75e07b105e07e32d77e58e343d43d487a48f2ebbbe7680a44e2045c2faec036d9179258b3b887a5b79871ea58b5b8c8b613be105dd52c64dce29887baee3314b007ac6563bbb9bda23c472045d2faec3f015bc78d6bb)).1
private def s317 : State := .power 1 1 5 2 5
private def z317 : Certificate := (decode 4096 (inflate 4 0xfa7cd6bb)).1
private def s318 : State := .search 25 31 37 6
private def z318 : Certificate := (decode 4096 (inflate 36 0x9fce166ee884e0b03c98b01ea636f40557f5aacfcaa580f2b338569f954b01e56670b00755ce11f00)).1
private def s319 : State := .power 1 1 5 2 6
private def z319 : Certificate := (decode 4096 (inflate 44 0xb9d6add4f3cea0ea552b4ee675eb8daab3d74b43dad7baef6c7f2f9d81e58ab1bc3c797efa230c5abbd51f6158c9cd6bb)).1
private def s320 : State := .power 1 1 5 2 7
private def z320 : Certificate := (decode 4096 (inflate 2 0x1e7b)).1
private def s321 : State := .power 1 1 5 2 8
private def z321 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s322 : State := .power 1 1 5 2 9
private def z322 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s323 : State := .power 1 1 5 2 10
private def z323 : Certificate := (decode 4096 (inflate 0 0x0)).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem allRoots : s188.Closed ∧ s207.Closed ∧ s208.Closed ∧ s209.Closed ∧ s210.Closed ∧ s317.Closed ∧ s319.Closed ∧ s320.Closed ∧ s321.Closed ∧ s322.Closed ∧ s323.Closed := by
  have h0 : s0.Closed :=
    checkCertificate_sound z0 s0 [] True.intro (by decide +kernel)
  have h1 : s1.Closed :=
    checkCertificate_sound z1 s1 [s0] ⟨h0,True.intro⟩ (by decide +kernel)
  have h2 : s2.Closed :=
    checkCertificate_sound z2 s2 [s1] ⟨h1,True.intro⟩ (by decide +kernel)
  have h3 : s3.Closed :=
    checkCertificate_sound z3 s3 [s2] ⟨h2,True.intro⟩ (by decide +kernel)
  have h4 : s4.Closed :=
    checkCertificate_sound z4 s4 [s3] ⟨h3,True.intro⟩ (by decide +kernel)
  have h5 : s5.Closed :=
    checkCertificate_sound z5 s5 [] True.intro (by decide +kernel)
  have h6 : s6.Closed :=
    checkCertificate_sound z6 s6 [] True.intro (by decide +kernel)
  have h7 : s7.Closed :=
    checkCertificate_sound z7 s7 [] True.intro (by decide +kernel)
  have h8 : s8.Closed :=
    checkCertificate_sound z8 s8 [] True.intro (by decide +kernel)
  have h9 : s9.Closed :=
    checkCertificate_sound z9 s9 [] True.intro (by decide +kernel)
  have h10 : s10.Closed :=
    checkCertificate_sound z10 s10 [] True.intro (by decide +kernel)
  have h11 : s11.Closed :=
    checkCertificate_sound z11 s11 [s10] ⟨h10,True.intro⟩ (by decide +kernel)
  have h12 : s12.Closed :=
    checkCertificate_sound z12 s12 [s11,s9,s8,s7,s6,s5] ⟨h11,⟨h9,⟨h8,⟨h7,⟨h6,⟨h5,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h13 : s13.Closed :=
    checkCertificate_sound z13 s13 [] True.intro (by decide +kernel)
  have h14 : s14.Closed :=
    checkCertificate_sound z14 s14 [] True.intro (by decide +kernel)
  have h15 : s15.Closed :=
    checkCertificate_sound z15 s15 [] True.intro (by decide +kernel)
  have h16 : s16.Closed :=
    checkCertificate_sound z16 s16 [] True.intro (by decide +kernel)
  have h17 : s17.Closed :=
    checkCertificate_sound z17 s17 [] True.intro (by decide +kernel)
  have h18 : s18.Closed :=
    checkCertificate_sound z18 s18 [s17] ⟨h17,True.intro⟩ (by decide +kernel)
  have h19 : s19.Closed :=
    checkCertificate_sound z19 s19 [s18] ⟨h18,True.intro⟩ (by decide +kernel)
  have h20 : s20.Closed :=
    checkCertificate_sound z20 s20 [s19,s16,s15,s14,s13] ⟨h19,⟨h16,⟨h15,⟨h14,⟨h13,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h21 : s21.Closed :=
    checkCertificate_sound z21 s21 [] True.intro (by decide +kernel)
  have h22 : s22.Closed :=
    checkCertificate_sound z22 s22 [] True.intro (by decide +kernel)
  have h23 : s23.Closed :=
    checkCertificate_sound z23 s23 [] True.intro (by decide +kernel)
  have h24 : s24.Closed :=
    checkCertificate_sound z24 s24 [] True.intro (by decide +kernel)
  have h25 : s25.Closed :=
    checkCertificate_sound z25 s25 [] True.intro (by decide +kernel)
  have h26 : s26.Closed :=
    checkCertificate_sound z26 s26 [s25] ⟨h25,True.intro⟩ (by decide +kernel)
  have h27 : s27.Closed :=
    checkCertificate_sound z27 s27 [s26,s24,s23,s22,s21] ⟨h26,⟨h24,⟨h23,⟨h22,⟨h21,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h28 : s28.Closed :=
    checkCertificate_sound z28 s28 [] True.intro (by decide +kernel)
  have h29 : s29.Closed :=
    checkCertificate_sound z29 s29 [] True.intro (by decide +kernel)
  have h30 : s30.Closed :=
    checkCertificate_sound z30 s30 [] True.intro (by decide +kernel)
  have h31 : s31.Closed :=
    checkCertificate_sound z31 s31 [s30] ⟨h30,True.intro⟩ (by decide +kernel)
  have h32 : s32.Closed :=
    checkCertificate_sound z32 s32 [] True.intro (by decide +kernel)
  have h33 : s33.Closed :=
    checkCertificate_sound z33 s33 [] True.intro (by decide +kernel)
  have h34 : s34.Closed :=
    checkCertificate_sound z34 s34 [] True.intro (by decide +kernel)
  have h35 : s35.Closed :=
    checkCertificate_sound z35 s35 [s34,s33,s32] ⟨h34,⟨h33,⟨h32,True.intro⟩⟩⟩ (by decide +kernel)
  have h36 : s36.Closed :=
    checkCertificate_sound z36 s36 [s35,s31,s29,s28,s27,s20] ⟨h35,⟨h31,⟨h29,⟨h28,⟨h27,⟨h20,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h37 : s37.Closed :=
    checkCertificate_sound z37 s37 [s36,s12,s4] ⟨h36,⟨h12,⟨h4,True.intro⟩⟩⟩ (by decide +kernel)
  have h38 : s38.Closed :=
    checkCertificate_sound z38 s38 [] True.intro (by decide +kernel)
  have h39 : s39.Closed :=
    checkCertificate_sound z39 s39 [s38] ⟨h38,True.intro⟩ (by decide +kernel)
  have h40 : s40.Closed :=
    checkCertificate_sound z40 s40 [] True.intro (by decide +kernel)
  have h41 : s41.Closed :=
    checkCertificate_sound z41 s41 [s40] ⟨h40,True.intro⟩ (by decide +kernel)
  have h42 : s42.Closed :=
    checkCertificate_sound z42 s42 [s41] ⟨h41,True.intro⟩ (by decide +kernel)
  have h43 : s43.Closed :=
    checkCertificate_sound z43 s43 [s42] ⟨h42,True.intro⟩ (by decide +kernel)
  have h44 : s44.Closed :=
    checkCertificate_sound z44 s44 [] True.intro (by decide +kernel)
  have h45 : s45.Closed :=
    checkCertificate_sound z45 s45 [] True.intro (by decide +kernel)
  have h46 : s46.Closed :=
    checkCertificate_sound z46 s46 [] True.intro (by decide +kernel)
  have h47 : s47.Closed :=
    checkCertificate_sound z47 s47 [] True.intro (by decide +kernel)
  have h48 : s48.Closed :=
    checkCertificate_sound z48 s48 [] True.intro (by decide +kernel)
  have h49 : s49.Closed :=
    checkCertificate_sound z49 s49 [s48] ⟨h48,True.intro⟩ (by decide +kernel)
  have h50 : s50.Closed :=
    checkCertificate_sound z50 s50 [s49,s47] ⟨h49,⟨h47,True.intro⟩⟩ (by decide +kernel)
  have h51 : s51.Closed :=
    checkCertificate_sound z51 s51 [s50,s46,s45,s44] ⟨h50,⟨h46,⟨h45,⟨h44,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h52 : s52.Closed :=
    checkCertificate_sound z52 s52 [s51] ⟨h51,True.intro⟩ (by decide +kernel)
  have h53 : s53.Closed :=
    checkCertificate_sound z53 s53 [] True.intro (by decide +kernel)
  have h54 : s54.Closed :=
    checkCertificate_sound z54 s54 [] True.intro (by decide +kernel)
  have h55 : s55.Closed :=
    checkCertificate_sound z55 s55 [] True.intro (by decide +kernel)
  have h56 : s56.Closed :=
    checkCertificate_sound z56 s56 [] True.intro (by decide +kernel)
  have h57 : s57.Closed :=
    checkCertificate_sound z57 s57 [] True.intro (by decide +kernel)
  have h58 : s58.Closed :=
    checkCertificate_sound z58 s58 [] True.intro (by decide +kernel)
  have h59 : s59.Closed :=
    checkCertificate_sound z59 s59 [] True.intro (by decide +kernel)
  have h60 : s60.Closed :=
    checkCertificate_sound z60 s60 [s59,s58,s57,s56] ⟨h59,⟨h58,⟨h57,⟨h56,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h61 : s61.Closed :=
    checkCertificate_sound z61 s61 [s60,s55,s54,s53] ⟨h60,⟨h55,⟨h54,⟨h53,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h62 : s62.Closed :=
    checkCertificate_sound z62 s62 [] True.intro (by decide +kernel)
  have h63 : s63.Closed :=
    checkCertificate_sound z63 s63 [] True.intro (by decide +kernel)
  have h64 : s64.Closed :=
    checkCertificate_sound z64 s64 [] True.intro (by decide +kernel)
  have h65 : s65.Closed :=
    checkCertificate_sound z65 s65 [] True.intro (by decide +kernel)
  have h66 : s66.Closed :=
    checkCertificate_sound z66 s66 [] True.intro (by decide +kernel)
  have h67 : s67.Closed :=
    checkCertificate_sound z67 s67 [s66,s65] ⟨h66,⟨h65,True.intro⟩⟩ (by decide +kernel)
  have h68 : s68.Closed :=
    checkCertificate_sound z68 s68 [s67,s64,s63,s62] ⟨h67,⟨h64,⟨h63,⟨h62,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h69 : s69.Closed :=
    checkCertificate_sound z69 s69 [] True.intro (by decide +kernel)
  have h70 : s70.Closed :=
    checkCertificate_sound z70 s70 [] True.intro (by decide +kernel)
  have h71 : s71.Closed :=
    checkCertificate_sound z71 s71 [] True.intro (by decide +kernel)
  have h72 : s72.Closed :=
    checkCertificate_sound z72 s72 [] True.intro (by decide +kernel)
  have h73 : s73.Closed :=
    checkCertificate_sound z73 s73 [s72,s71,s70,s69] ⟨h72,⟨h71,⟨h70,⟨h69,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h74 : s74.Closed :=
    checkCertificate_sound z74 s74 [] True.intro (by decide +kernel)
  have h75 : s75.Closed :=
    checkCertificate_sound z75 s75 [s74] ⟨h74,True.intro⟩ (by decide +kernel)
  have h76 : s76.Closed :=
    checkCertificate_sound z76 s76 [] True.intro (by decide +kernel)
  have h77 : s77.Closed :=
    checkCertificate_sound z77 s77 [s76] ⟨h76,True.intro⟩ (by decide +kernel)
  have h78 : s78.Closed :=
    checkCertificate_sound z78 s78 [] True.intro (by decide +kernel)
  have h79 : s79.Closed :=
    checkCertificate_sound z79 s79 [] True.intro (by decide +kernel)
  have h80 : s80.Closed :=
    checkCertificate_sound z80 s80 [] True.intro (by decide +kernel)
  have h81 : s81.Closed :=
    checkCertificate_sound z81 s81 [] True.intro (by decide +kernel)
  have h82 : s82.Closed :=
    checkCertificate_sound z82 s82 [s81,s80,s79,s78] ⟨h81,⟨h80,⟨h79,⟨h78,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h83 : s83.Closed :=
    checkCertificate_sound z83 s83 [s77,s75,s73,s68,s61,s52,s43,s82] ⟨h77,⟨h75,⟨h73,⟨h68,⟨h61,⟨h52,⟨h43,⟨h82,True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h84 : s84.Closed :=
    checkCertificate_sound z84 s84 [] True.intro (by decide +kernel)
  have h85 : s85.Closed :=
    checkCertificate_sound z85 s85 [] True.intro (by decide +kernel)
  have h86 : s86.Closed :=
    checkCertificate_sound z86 s86 [] True.intro (by decide +kernel)
  have h87 : s87.Closed :=
    checkCertificate_sound z87 s87 [] True.intro (by decide +kernel)
  have h88 : s88.Closed :=
    checkCertificate_sound z88 s88 [] True.intro (by decide +kernel)
  have h89 : s89.Closed :=
    checkCertificate_sound z89 s89 [] True.intro (by decide +kernel)
  have h90 : s90.Closed :=
    checkCertificate_sound z90 s90 [] True.intro (by decide +kernel)
  have h91 : s91.Closed :=
    checkCertificate_sound z91 s91 [s90,s89,s88,s87,s86,s85] ⟨h90,⟨h89,⟨h88,⟨h87,⟨h86,⟨h85,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h92 : s92.Closed :=
    checkCertificate_sound z92 s92 [] True.intro (by decide +kernel)
  have h93 : s93.Closed :=
    checkCertificate_sound z93 s93 [] True.intro (by decide +kernel)
  have h94 : s94.Closed :=
    checkCertificate_sound z94 s94 [] True.intro (by decide +kernel)
  have h95 : s95.Closed :=
    checkCertificate_sound z95 s95 [] True.intro (by decide +kernel)
  have h96 : s96.Closed :=
    checkCertificate_sound z96 s96 [s95,s94,s93,s92] ⟨h95,⟨h94,⟨h93,⟨h92,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h97 : s97.Closed :=
    checkCertificate_sound z97 s97 [] True.intro (by decide +kernel)
  have h98 : s98.Closed :=
    checkCertificate_sound z98 s98 [] True.intro (by decide +kernel)
  have h99 : s99.Closed :=
    checkCertificate_sound z99 s99 [] True.intro (by decide +kernel)
  have h100 : s100.Closed :=
    checkCertificate_sound z100 s100 [] True.intro (by decide +kernel)
  have h101 : s101.Closed :=
    checkCertificate_sound z101 s101 [] True.intro (by decide +kernel)
  have h102 : s102.Closed :=
    checkCertificate_sound z102 s102 [s101] ⟨h101,True.intro⟩ (by decide +kernel)
  have h103 : s103.Closed :=
    checkCertificate_sound z103 s103 [] True.intro (by decide +kernel)
  have h104 : s104.Closed :=
    checkCertificate_sound z104 s104 [s103,s102,s99,s98,s100,s96,s97] ⟨h103,⟨h102,⟨h99,⟨h98,⟨h100,⟨h96,⟨h97,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h105 : s105.Closed :=
    checkCertificate_sound z105 s105 [] True.intro (by decide +kernel)
  have h106 : s106.Closed :=
    checkCertificate_sound z106 s106 [] True.intro (by decide +kernel)
  have h107 : s107.Closed :=
    checkCertificate_sound z107 s107 [] True.intro (by decide +kernel)
  have h108 : s108.Closed :=
    checkCertificate_sound z108 s108 [s107,s106,s105] ⟨h107,⟨h106,⟨h105,True.intro⟩⟩⟩ (by decide +kernel)
  have h109 : s109.Closed :=
    checkCertificate_sound z109 s109 [s108] ⟨h108,True.intro⟩ (by decide +kernel)
  have h110 : s110.Closed :=
    checkCertificate_sound z110 s110 [] True.intro (by decide +kernel)
  have h111 : s111.Closed :=
    checkCertificate_sound z111 s111 [] True.intro (by decide +kernel)
  have h112 : s112.Closed :=
    checkCertificate_sound z112 s112 [] True.intro (by decide +kernel)
  have h113 : s113.Closed :=
    checkCertificate_sound z113 s113 [] True.intro (by decide +kernel)
  have h114 : s114.Closed :=
    checkCertificate_sound z114 s114 [s112,s111,s110,s113] ⟨h112,⟨h111,⟨h110,⟨h113,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h115 : s115.Closed :=
    checkCertificate_sound z115 s115 [] True.intro (by decide +kernel)
  have h116 : s116.Closed :=
    checkCertificate_sound z116 s116 [s115] ⟨h115,True.intro⟩ (by decide +kernel)
  have h117 : s117.Closed :=
    checkCertificate_sound z117 s117 [] True.intro (by decide +kernel)
  have h118 : s118.Closed :=
    checkCertificate_sound z118 s118 [] True.intro (by decide +kernel)
  have h119 : s119.Closed :=
    checkCertificate_sound z119 s119 [] True.intro (by decide +kernel)
  have h120 : s120.Closed :=
    checkCertificate_sound z120 s120 [s119,s118] ⟨h119,⟨h118,True.intro⟩⟩ (by decide +kernel)
  have h121 : s121.Closed :=
    checkCertificate_sound z121 s121 [] True.intro (by decide +kernel)
  have h122 : s122.Closed :=
    checkCertificate_sound z122 s122 [s121] ⟨h121,True.intro⟩ (by decide +kernel)
  have h123 : s123.Closed :=
    checkCertificate_sound z123 s123 [s122,s117,s116,s114,s120] ⟨h122,⟨h117,⟨h116,⟨h114,⟨h120,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h124 : s124.Closed :=
    checkCertificate_sound z124 s124 [s123,s104,s91,s84,s109,s83,s37,s39] ⟨h123,⟨h104,⟨h91,⟨h84,⟨h109,⟨h83,⟨h37,⟨h39,True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h125 : s125.Closed :=
    checkCertificate_sound z125 s125 [] True.intro (by decide +kernel)
  have h126 : s126.Closed :=
    checkCertificate_sound z126 s126 [] True.intro (by decide +kernel)
  have h127 : s127.Closed :=
    checkCertificate_sound z127 s127 [s126] ⟨h126,True.intro⟩ (by decide +kernel)
  have h128 : s128.Closed :=
    checkCertificate_sound z128 s128 [s127] ⟨h127,True.intro⟩ (by decide +kernel)
  have h129 : s129.Closed :=
    checkCertificate_sound z129 s129 [] True.intro (by decide +kernel)
  have h130 : s130.Closed :=
    checkCertificate_sound z130 s130 [] True.intro (by decide +kernel)
  have h131 : s131.Closed :=
    checkCertificate_sound z131 s131 [s130] ⟨h130,True.intro⟩ (by decide +kernel)
  have h132 : s132.Closed :=
    checkCertificate_sound z132 s132 [] True.intro (by decide +kernel)
  have h133 : s133.Closed :=
    checkCertificate_sound z133 s133 [s132] ⟨h132,True.intro⟩ (by decide +kernel)
  have h134 : s134.Closed :=
    checkCertificate_sound z134 s134 [] True.intro (by decide +kernel)
  have h135 : s135.Closed :=
    checkCertificate_sound z135 s135 [] True.intro (by decide +kernel)
  have h136 : s136.Closed :=
    checkCertificate_sound z136 s136 [s135,s134,s133,s131,s129] ⟨h135,⟨h134,⟨h133,⟨h131,⟨h129,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h137 : s137.Closed :=
    checkCertificate_sound z137 s137 [] True.intro (by decide +kernel)
  have h138 : s138.Closed :=
    checkCertificate_sound z138 s138 [s137] ⟨h137,True.intro⟩ (by decide +kernel)
  have h139 : s139.Closed :=
    checkCertificate_sound z139 s139 [] True.intro (by decide +kernel)
  have h140 : s140.Closed :=
    checkCertificate_sound z140 s140 [s139] ⟨h139,True.intro⟩ (by decide +kernel)
  have h141 : s141.Closed :=
    checkCertificate_sound z141 s141 [] True.intro (by decide +kernel)
  have h142 : s142.Closed :=
    checkCertificate_sound z142 s142 [s141] ⟨h141,True.intro⟩ (by decide +kernel)
  have h143 : s143.Closed :=
    checkCertificate_sound z143 s143 [] True.intro (by decide +kernel)
  have h144 : s144.Closed :=
    checkCertificate_sound z144 s144 [] True.intro (by decide +kernel)
  have h145 : s145.Closed :=
    checkCertificate_sound z145 s145 [] True.intro (by decide +kernel)
  have h146 : s146.Closed :=
    checkCertificate_sound z146 s146 [s145,s144] ⟨h145,⟨h144,True.intro⟩⟩ (by decide +kernel)
  have h147 : s147.Closed :=
    checkCertificate_sound z147 s147 [s146,s143,s142,s140,s138] ⟨h146,⟨h143,⟨h142,⟨h140,⟨h138,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h148 : s148.Closed :=
    checkCertificate_sound z148 s148 [s147,s136,s128] ⟨h147,⟨h136,⟨h128,True.intro⟩⟩⟩ (by decide +kernel)
  have h149 : s149.Closed :=
    checkCertificate_sound z149 s149 [] True.intro (by decide +kernel)
  have h150 : s150.Closed :=
    checkCertificate_sound z150 s150 [s149] ⟨h149,True.intro⟩ (by decide +kernel)
  have h151 : s151.Closed :=
    checkCertificate_sound z151 s151 [] True.intro (by decide +kernel)
  have h152 : s152.Closed :=
    checkCertificate_sound z152 s152 [] True.intro (by decide +kernel)
  have h153 : s153.Closed :=
    checkCertificate_sound z153 s153 [] True.intro (by decide +kernel)
  have h154 : s154.Closed :=
    checkCertificate_sound z154 s154 [] True.intro (by decide +kernel)
  have h155 : s155.Closed :=
    checkCertificate_sound z155 s155 [] True.intro (by decide +kernel)
  have h156 : s156.Closed :=
    checkCertificate_sound z156 s156 [s155,s154,s153,s152,s151] ⟨h155,⟨h154,⟨h153,⟨h152,⟨h151,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h157 : s157.Closed :=
    checkCertificate_sound z157 s157 [] True.intro (by decide +kernel)
  have h158 : s158.Closed :=
    checkCertificate_sound z158 s158 [s157] ⟨h157,True.intro⟩ (by decide +kernel)
  have h159 : s159.Closed :=
    checkCertificate_sound z159 s159 [] True.intro (by decide +kernel)
  have h160 : s160.Closed :=
    checkCertificate_sound z160 s160 [] True.intro (by decide +kernel)
  have h161 : s161.Closed :=
    checkCertificate_sound z161 s161 [] True.intro (by decide +kernel)
  have h162 : s162.Closed :=
    checkCertificate_sound z162 s162 [] True.intro (by decide +kernel)
  have h163 : s163.Closed :=
    checkCertificate_sound z163 s163 [] True.intro (by decide +kernel)
  have h164 : s164.Closed :=
    checkCertificate_sound z164 s164 [s163,s161,s160,s159,s162] ⟨h163,⟨h161,⟨h160,⟨h159,⟨h162,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h165 : s165.Closed :=
    checkCertificate_sound z165 s165 [] True.intro (by decide +kernel)
  have h166 : s166.Closed :=
    checkCertificate_sound z166 s166 [s165] ⟨h165,True.intro⟩ (by decide +kernel)
  have h167 : s167.Closed :=
    checkCertificate_sound z167 s167 [] True.intro (by decide +kernel)
  have h168 : s168.Closed :=
    checkCertificate_sound z168 s168 [] True.intro (by decide +kernel)
  have h169 : s169.Closed :=
    checkCertificate_sound z169 s169 [s168,s167,s166] ⟨h168,⟨h167,⟨h166,True.intro⟩⟩⟩ (by decide +kernel)
  have h170 : s170.Closed :=
    checkCertificate_sound z170 s170 [] True.intro (by decide +kernel)
  have h171 : s171.Closed :=
    checkCertificate_sound z171 s171 [s170] ⟨h170,True.intro⟩ (by decide +kernel)
  have h172 : s172.Closed :=
    checkCertificate_sound z172 s172 [] True.intro (by decide +kernel)
  have h173 : s173.Closed :=
    checkCertificate_sound z173 s173 [s171,s172,s164,s156,s158,s169] ⟨h171,⟨h172,⟨h164,⟨h156,⟨h158,⟨h169,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h174 : s174.Closed :=
    checkCertificate_sound z174 s174 [] True.intro (by decide +kernel)
  have h175 : s175.Closed :=
    checkCertificate_sound z175 s175 [s174] ⟨h174,True.intro⟩ (by decide +kernel)
  have h176 : s176.Closed :=
    checkCertificate_sound z176 s176 [] True.intro (by decide +kernel)
  have h177 : s177.Closed :=
    checkCertificate_sound z177 s177 [s176] ⟨h176,True.intro⟩ (by decide +kernel)
  have h178 : s178.Closed :=
    checkCertificate_sound z178 s178 [] True.intro (by decide +kernel)
  have h179 : s179.Closed :=
    checkCertificate_sound z179 s179 [s178,s177,s175] ⟨h178,⟨h177,⟨h175,True.intro⟩⟩⟩ (by decide +kernel)
  have h180 : s180.Closed :=
    checkCertificate_sound z180 s180 [] True.intro (by decide +kernel)
  have h181 : s181.Closed :=
    checkCertificate_sound z181 s181 [s180] ⟨h180,True.intro⟩ (by decide +kernel)
  have h182 : s182.Closed :=
    checkCertificate_sound z182 s182 [] True.intro (by decide +kernel)
  have h183 : s183.Closed :=
    checkCertificate_sound z183 s183 [s182] ⟨h182,True.intro⟩ (by decide +kernel)
  have h184 : s184.Closed :=
    checkCertificate_sound z184 s184 [] True.intro (by decide +kernel)
  have h185 : s185.Closed :=
    checkCertificate_sound z185 s185 [s184] ⟨h184,True.intro⟩ (by decide +kernel)
  have h186 : s186.Closed :=
    checkCertificate_sound z186 s186 [] True.intro (by decide +kernel)
  have h187 : s187.Closed :=
    checkCertificate_sound z187 s187 [s185,s186,s173,s181,s179,s183] ⟨h185,⟨h186,⟨h173,⟨h181,⟨h179,⟨h183,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h188 : s188.Closed :=
    checkCertificate_sound z188 s188 [s187,s124,s148,s125,s150] ⟨h187,⟨h124,⟨h148,⟨h125,⟨h150,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h189 : s189.Closed :=
    checkCertificate_sound z189 s189 [] True.intro (by decide +kernel)
  have h190 : s190.Closed :=
    checkCertificate_sound z190 s190 [] True.intro (by decide +kernel)
  have h191 : s191.Closed :=
    checkCertificate_sound z191 s191 [] True.intro (by decide +kernel)
  have h192 : s192.Closed :=
    checkCertificate_sound z192 s192 [s191,s190,s189] ⟨h191,⟨h190,⟨h189,True.intro⟩⟩⟩ (by decide +kernel)
  have h193 : s193.Closed :=
    checkCertificate_sound z193 s193 [] True.intro (by decide +kernel)
  have h194 : s194.Closed :=
    checkCertificate_sound z194 s194 [] True.intro (by decide +kernel)
  have h195 : s195.Closed :=
    checkCertificate_sound z195 s195 [] True.intro (by decide +kernel)
  have h196 : s196.Closed :=
    checkCertificate_sound z196 s196 [s195] ⟨h195,True.intro⟩ (by decide +kernel)
  have h197 : s197.Closed :=
    checkCertificate_sound z197 s197 [] True.intro (by decide +kernel)
  have h198 : s198.Closed :=
    checkCertificate_sound z198 s198 [s197,s196,s194,s193] ⟨h197,⟨h196,⟨h194,⟨h193,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h199 : s199.Closed :=
    checkCertificate_sound z199 s199 [] True.intro (by decide +kernel)
  have h200 : s200.Closed :=
    checkCertificate_sound z200 s200 [s199] ⟨h199,True.intro⟩ (by decide +kernel)
  have h201 : s201.Closed :=
    checkCertificate_sound z201 s201 [] True.intro (by decide +kernel)
  have h202 : s202.Closed :=
    checkCertificate_sound z202 s202 [] True.intro (by decide +kernel)
  have h203 : s203.Closed :=
    checkCertificate_sound z203 s203 [s202,s201,s200,s198] ⟨h202,⟨h201,⟨h200,⟨h198,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h204 : s204.Closed :=
    checkCertificate_sound z204 s204 [] True.intro (by decide +kernel)
  have h205 : s205.Closed :=
    checkCertificate_sound z205 s205 [] True.intro (by decide +kernel)
  have h206 : s206.Closed :=
    checkCertificate_sound z206 s206 [s205,s204] ⟨h205,⟨h204,True.intro⟩⟩ (by decide +kernel)
  have h207 : s207.Closed :=
    checkCertificate_sound z207 s207 [s206,s203,s192] ⟨h206,⟨h203,⟨h192,True.intro⟩⟩⟩ (by decide +kernel)
  have h208 : s208.Closed :=
    checkCertificate_sound z208 s208 [] True.intro (by decide +kernel)
  have h209 : s209.Closed :=
    checkCertificate_sound z209 s209 [] True.intro (by decide +kernel)
  have h210 : s210.Closed :=
    checkCertificate_sound z210 s210 [] True.intro (by decide +kernel)
  have h211 : s211.Closed :=
    checkCertificate_sound z211 s211 [] True.intro (by decide +kernel)
  have h212 : s212.Closed :=
    checkCertificate_sound z212 s212 [s211] ⟨h211,True.intro⟩ (by decide +kernel)
  have h213 : s213.Closed :=
    checkCertificate_sound z213 s213 [] True.intro (by decide +kernel)
  have h214 : s214.Closed :=
    checkCertificate_sound z214 s214 [] True.intro (by decide +kernel)
  have h215 : s215.Closed :=
    checkCertificate_sound z215 s215 [] True.intro (by decide +kernel)
  have h216 : s216.Closed :=
    checkCertificate_sound z216 s216 [] True.intro (by decide +kernel)
  have h217 : s217.Closed :=
    checkCertificate_sound z217 s217 [] True.intro (by decide +kernel)
  have h218 : s218.Closed :=
    checkCertificate_sound z218 s218 [] True.intro (by decide +kernel)
  have h219 : s219.Closed :=
    checkCertificate_sound z219 s219 [] True.intro (by decide +kernel)
  have h220 : s220.Closed :=
    checkCertificate_sound z220 s220 [] True.intro (by decide +kernel)
  have h221 : s221.Closed :=
    checkCertificate_sound z221 s221 [] True.intro (by decide +kernel)
  have h222 : s222.Closed :=
    checkCertificate_sound z222 s222 [] True.intro (by decide +kernel)
  have h223 : s223.Closed :=
    checkCertificate_sound z223 s223 [s222] ⟨h222,True.intro⟩ (by decide +kernel)
  have h224 : s224.Closed :=
    checkCertificate_sound z224 s224 [s223,s221,s220,s219,s218] ⟨h223,⟨h221,⟨h220,⟨h219,⟨h218,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h225 : s225.Closed :=
    checkCertificate_sound z225 s225 [s224,s217,s216] ⟨h224,⟨h217,⟨h216,True.intro⟩⟩⟩ (by decide +kernel)
  have h226 : s226.Closed :=
    checkCertificate_sound z226 s226 [s225,s215,s214,s213] ⟨h225,⟨h215,⟨h214,⟨h213,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h227 : s227.Closed :=
    checkCertificate_sound z227 s227 [s226] ⟨h226,True.intro⟩ (by decide +kernel)
  have h228 : s228.Closed :=
    checkCertificate_sound z228 s228 [] True.intro (by decide +kernel)
  have h229 : s229.Closed :=
    checkCertificate_sound z229 s229 [] True.intro (by decide +kernel)
  have h230 : s230.Closed :=
    checkCertificate_sound z230 s230 [s229] ⟨h229,True.intro⟩ (by decide +kernel)
  have h231 : s231.Closed :=
    checkCertificate_sound z231 s231 [] True.intro (by decide +kernel)
  have h232 : s232.Closed :=
    checkCertificate_sound z232 s232 [s231] ⟨h231,True.intro⟩ (by decide +kernel)
  have h233 : s233.Closed :=
    checkCertificate_sound z233 s233 [] True.intro (by decide +kernel)
  have h234 : s234.Closed :=
    checkCertificate_sound z234 s234 [s233] ⟨h233,True.intro⟩ (by decide +kernel)
  have h235 : s235.Closed :=
    checkCertificate_sound z235 s235 [] True.intro (by decide +kernel)
  have h236 : s236.Closed :=
    checkCertificate_sound z236 s236 [] True.intro (by decide +kernel)
  have h237 : s237.Closed :=
    checkCertificate_sound z237 s237 [] True.intro (by decide +kernel)
  have h238 : s238.Closed :=
    checkCertificate_sound z238 s238 [] True.intro (by decide +kernel)
  have h239 : s239.Closed :=
    checkCertificate_sound z239 s239 [] True.intro (by decide +kernel)
  have h240 : s240.Closed :=
    checkCertificate_sound z240 s240 [] True.intro (by decide +kernel)
  have h241 : s241.Closed :=
    checkCertificate_sound z241 s241 [s240] ⟨h240,True.intro⟩ (by decide +kernel)
  have h242 : s242.Closed :=
    checkCertificate_sound z242 s242 [s241,s239,s238,s237] ⟨h241,⟨h239,⟨h238,⟨h237,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h243 : s243.Closed :=
    checkCertificate_sound z243 s243 [s242,s236,s235] ⟨h242,⟨h236,⟨h235,True.intro⟩⟩⟩ (by decide +kernel)
  have h244 : s244.Closed :=
    checkCertificate_sound z244 s244 [s243,s234,s232,s230,s228] ⟨h243,⟨h234,⟨h232,⟨h230,⟨h228,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h245 : s245.Closed :=
    checkCertificate_sound z245 s245 [] True.intro (by decide +kernel)
  have h246 : s246.Closed :=
    checkCertificate_sound z246 s246 [s245] ⟨h245,True.intro⟩ (by decide +kernel)
  have h247 : s247.Closed :=
    checkCertificate_sound z247 s247 [] True.intro (by decide +kernel)
  have h248 : s248.Closed :=
    checkCertificate_sound z248 s248 [s247] ⟨h247,True.intro⟩ (by decide +kernel)
  have h249 : s249.Closed :=
    checkCertificate_sound z249 s249 [] True.intro (by decide +kernel)
  have h250 : s250.Closed :=
    checkCertificate_sound z250 s250 [] True.intro (by decide +kernel)
  have h251 : s251.Closed :=
    checkCertificate_sound z251 s251 [] True.intro (by decide +kernel)
  have h252 : s252.Closed :=
    checkCertificate_sound z252 s252 [] True.intro (by decide +kernel)
  have h253 : s253.Closed :=
    checkCertificate_sound z253 s253 [] True.intro (by decide +kernel)
  have h254 : s254.Closed :=
    checkCertificate_sound z254 s254 [s253] ⟨h253,True.intro⟩ (by decide +kernel)
  have h255 : s255.Closed :=
    checkCertificate_sound z255 s255 [s254,s252,s251,s250] ⟨h254,⟨h252,⟨h251,⟨h250,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h256 : s256.Closed :=
    checkCertificate_sound z256 s256 [s255,s249,s248] ⟨h255,⟨h249,⟨h248,True.intro⟩⟩⟩ (by decide +kernel)
  have h257 : s257.Closed :=
    checkCertificate_sound z257 s257 [] True.intro (by decide +kernel)
  have h258 : s258.Closed :=
    checkCertificate_sound z258 s258 [] True.intro (by decide +kernel)
  have h259 : s259.Closed :=
    checkCertificate_sound z259 s259 [s258] ⟨h258,True.intro⟩ (by decide +kernel)
  have h260 : s260.Closed :=
    checkCertificate_sound z260 s260 [] True.intro (by decide +kernel)
  have h261 : s261.Closed :=
    checkCertificate_sound z261 s261 [] True.intro (by decide +kernel)
  have h262 : s262.Closed :=
    checkCertificate_sound z262 s262 [] True.intro (by decide +kernel)
  have h263 : s263.Closed :=
    checkCertificate_sound z263 s263 [] True.intro (by decide +kernel)
  have h264 : s264.Closed :=
    checkCertificate_sound z264 s264 [] True.intro (by decide +kernel)
  have h265 : s265.Closed :=
    checkCertificate_sound z265 s265 [s264] ⟨h264,True.intro⟩ (by decide +kernel)
  have h266 : s266.Closed :=
    checkCertificate_sound z266 s266 [s265,s263,s262,s261] ⟨h265,⟨h263,⟨h262,⟨h261,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h267 : s267.Closed :=
    checkCertificate_sound z267 s267 [s266,s260,s259] ⟨h266,⟨h260,⟨h259,True.intro⟩⟩⟩ (by decide +kernel)
  have h268 : s268.Closed :=
    checkCertificate_sound z268 s268 [] True.intro (by decide +kernel)
  have h269 : s269.Closed :=
    checkCertificate_sound z269 s269 [] True.intro (by decide +kernel)
  have h270 : s270.Closed :=
    checkCertificate_sound z270 s270 [] True.intro (by decide +kernel)
  have h271 : s271.Closed :=
    checkCertificate_sound z271 s271 [] True.intro (by decide +kernel)
  have h272 : s272.Closed :=
    checkCertificate_sound z272 s272 [] True.intro (by decide +kernel)
  have h273 : s273.Closed :=
    checkCertificate_sound z273 s273 [s272,s271,s270] ⟨h272,⟨h271,⟨h270,True.intro⟩⟩⟩ (by decide +kernel)
  have h274 : s274.Closed :=
    checkCertificate_sound z274 s274 [] True.intro (by decide +kernel)
  have h275 : s275.Closed :=
    checkCertificate_sound z275 s275 [] True.intro (by decide +kernel)
  have h276 : s276.Closed :=
    checkCertificate_sound z276 s276 [] True.intro (by decide +kernel)
  have h277 : s277.Closed :=
    checkCertificate_sound z277 s277 [s276,s275] ⟨h276,⟨h275,True.intro⟩⟩ (by decide +kernel)
  have h278 : s278.Closed :=
    checkCertificate_sound z278 s278 [] True.intro (by decide +kernel)
  have h279 : s279.Closed :=
    checkCertificate_sound z279 s279 [] True.intro (by decide +kernel)
  have h280 : s280.Closed :=
    checkCertificate_sound z280 s280 [s279] ⟨h279,True.intro⟩ (by decide +kernel)
  have h281 : s281.Closed :=
    checkCertificate_sound z281 s281 [] True.intro (by decide +kernel)
  have h282 : s282.Closed :=
    checkCertificate_sound z282 s282 [s281] ⟨h281,True.intro⟩ (by decide +kernel)
  have h283 : s283.Closed :=
    checkCertificate_sound z283 s283 [s282,s280,s277,s278,s273,s269,s274,s267,s268] ⟨h282,⟨h280,⟨h277,⟨h278,⟨h273,⟨h269,⟨h274,⟨h267,⟨h268,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h284 : s284.Closed :=
    checkCertificate_sound z284 s284 [s283,s256,s246,s257,s244] ⟨h283,⟨h256,⟨h246,⟨h257,⟨h244,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h285 : s285.Closed :=
    checkCertificate_sound z285 s285 [s284,s227,s212] ⟨h284,⟨h227,⟨h212,True.intro⟩⟩⟩ (by decide +kernel)
  have h286 : s286.Closed :=
    checkCertificate_sound z286 s286 [] True.intro (by decide +kernel)
  have h287 : s287.Closed :=
    checkCertificate_sound z287 s287 [] True.intro (by decide +kernel)
  have h288 : s288.Closed :=
    checkCertificate_sound z288 s288 [s287] ⟨h287,True.intro⟩ (by decide +kernel)
  have h289 : s289.Closed :=
    checkCertificate_sound z289 s289 [s288] ⟨h288,True.intro⟩ (by decide +kernel)
  have h290 : s290.Closed :=
    checkCertificate_sound z290 s290 [s289] ⟨h289,True.intro⟩ (by decide +kernel)
  have h291 : s291.Closed :=
    checkCertificate_sound z291 s291 [s290] ⟨h290,True.intro⟩ (by decide +kernel)
  have h292 : s292.Closed :=
    checkCertificate_sound z292 s292 [] True.intro (by decide +kernel)
  have h293 : s293.Closed :=
    checkCertificate_sound z293 s293 [s292] ⟨h292,True.intro⟩ (by decide +kernel)
  have h294 : s294.Closed :=
    checkCertificate_sound z294 s294 [s293] ⟨h293,True.intro⟩ (by decide +kernel)
  have h295 : s295.Closed :=
    checkCertificate_sound z295 s295 [s294] ⟨h294,True.intro⟩ (by decide +kernel)
  have h296 : s296.Closed :=
    checkCertificate_sound z296 s296 [] True.intro (by decide +kernel)
  have h297 : s297.Closed :=
    checkCertificate_sound z297 s297 [s296] ⟨h296,True.intro⟩ (by decide +kernel)
  have h298 : s298.Closed :=
    checkCertificate_sound z298 s298 [s297] ⟨h297,True.intro⟩ (by decide +kernel)
  have h299 : s299.Closed :=
    checkCertificate_sound z299 s299 [s298] ⟨h298,True.intro⟩ (by decide +kernel)
  have h300 : s300.Closed :=
    checkCertificate_sound z300 s300 [] True.intro (by decide +kernel)
  have h301 : s301.Closed :=
    checkCertificate_sound z301 s301 [] True.intro (by decide +kernel)
  have h302 : s302.Closed :=
    checkCertificate_sound z302 s302 [] True.intro (by decide +kernel)
  have h303 : s303.Closed :=
    checkCertificate_sound z303 s303 [s302] ⟨h302,True.intro⟩ (by decide +kernel)
  have h304 : s304.Closed :=
    checkCertificate_sound z304 s304 [] True.intro (by decide +kernel)
  have h305 : s305.Closed :=
    checkCertificate_sound z305 s305 [s304] ⟨h304,True.intro⟩ (by decide +kernel)
  have h306 : s306.Closed :=
    checkCertificate_sound z306 s306 [s305] ⟨h305,True.intro⟩ (by decide +kernel)
  have h307 : s307.Closed :=
    checkCertificate_sound z307 s307 [] True.intro (by decide +kernel)
  have h308 : s308.Closed :=
    checkCertificate_sound z308 s308 [] True.intro (by decide +kernel)
  have h309 : s309.Closed :=
    checkCertificate_sound z309 s309 [s308,s307,s306,s303,s301,s300,s299,s295] ⟨h308,⟨h307,⟨h306,⟨h303,⟨h301,⟨h300,⟨h299,⟨h295,True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h310 : s310.Closed :=
    checkCertificate_sound z310 s310 [] True.intro (by decide +kernel)
  have h311 : s311.Closed :=
    checkCertificate_sound z311 s311 [] True.intro (by decide +kernel)
  have h312 : s312.Closed :=
    checkCertificate_sound z312 s312 [] True.intro (by decide +kernel)
  have h313 : s313.Closed :=
    checkCertificate_sound z313 s313 [] True.intro (by decide +kernel)
  have h314 : s314.Closed :=
    checkCertificate_sound z314 s314 [] True.intro (by decide +kernel)
  have h315 : s315.Closed :=
    checkCertificate_sound z315 s315 [s314,s313,s312,s311,s310] ⟨h314,⟨h313,⟨h312,⟨h311,⟨h310,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h316 : s316.Closed :=
    checkCertificate_sound z316 s316 [s309,s291,s286,s315] ⟨h309,⟨h291,⟨h286,⟨h315,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h317 : s317.Closed :=
    checkCertificate_sound z317 s317 [s285,s316] ⟨h285,⟨h316,True.intro⟩⟩ (by decide +kernel)
  have h318 : s318.Closed :=
    checkCertificate_sound z318 s318 [] True.intro (by decide +kernel)
  have h319 : s319.Closed :=
    checkCertificate_sound z319 s319 [s318] ⟨h318,True.intro⟩ (by decide +kernel)
  have h320 : s320.Closed :=
    checkCertificate_sound z320 s320 [] True.intro (by decide +kernel)
  have h321 : s321.Closed :=
    checkCertificate_sound z321 s321 [] True.intro (by decide +kernel)
  have h322 : s322.Closed :=
    checkCertificate_sound z322 s322 [] True.intro (by decide +kernel)
  have h323 : s323.Closed :=
    checkCertificate_sound z323 s323 [] True.intro (by decide +kernel)
  exact ⟨h188, h207, h208, h209, h210, h317, h319, h320, h321, h322, h323⟩

private theorem close0 : (State.search 1 1 7 7).Closed := allRoots.1
private theorem close1 : (State.search 1 1 7 8).Closed := allRoots.2.1
private theorem close2 : (State.search 1 1 7 9).Closed := allRoots.2.2.1
private theorem close3 : (State.search 1 1 7 10).Closed := allRoots.2.2.2.1
private theorem close4 : (State.search 1 1 7 11).Closed := allRoots.2.2.2.2.1
private theorem close5 : (State.power 1 1 5 2 5).Closed := allRoots.2.2.2.2.2.1
private theorem close6 : (State.power 1 1 5 2 6).Closed := allRoots.2.2.2.2.2.2.1
private theorem close7 : (State.power 1 1 5 2 7).Closed := allRoots.2.2.2.2.2.2.2.1
private theorem close8 : (State.power 1 1 5 2 8).Closed := allRoots.2.2.2.2.2.2.2.2.1
private theorem close9 : (State.power 1 1 5 2 9).Closed := allRoots.2.2.2.2.2.2.2.2.2.1
private theorem close10 : (State.power 1 1 5 2 10).Closed := allRoots.2.2.2.2.2.2.2.2.2.2

open OddHighExponent

/-- The cofactor of the full power of three lies in a short rational interval. -/
theorem window_of_fourteen {n : ℕ} (hn : n<10^21) (_ho : Odd n)
    (ha : n.Abundant) (hprim : ∀ d∈n.properDivisors,d.Deficient)
    (hexp : n.factorization 3 = 14) {xs : Coordinates}
    (coords : primeCoordinates n=(3,n.factorization 3)::xs) :
    Window (number xs) (divisorSum xs) := by
  let a := n.factorization 3
  have a14 : a = 14 := hexp
  have valid : PrimeCoordinates (primeCoordinates n) :=
    ⟨fun x hx => (primeCoordinates_prime_pos hx).1,primeCoordinates_pairwise n⟩
  rw [coords] at valid
  have validTail : PrimeCoordinates xs := by
    exact ⟨fun x hx => valid.1 x (List.mem_cons_of_mem _ hx),(List.pairwise_cons.mp valid.2).2⟩
  have validPrev : PrimeCoordinates ((3,a-1)::xs) := by
    simpa only [PrimeCoordinates,List.mem_cons,forall_eq_or_imp,List.pairwise_cons] using valid
  have mp : 0<number xs := number_pos validTail.1
  have nEq : n=3^a*number xs := by
    have h := primeCoordinates_prod (n:=n) ha.pos.ne'
    change number (primeCoordinates n)=n at h
    rw [coords,number_cons] at h
    exact h.symm
  have sigmaEq : (∑ d∈n.divisors,d)=powerSum 3 a*divisorSum xs := by
    have h := divisorSum_eq valid
    change powerSum 3 a*divisorSum xs=(∑ d∈(3^a*number xs).divisors,d) at h
    rw [←nEq] at h
    exact h.symm
  have abundant : 2*(3^a*number xs)<powerSum 3 a*divisorSum xs := by
    have h := (Nat.abundant_iff_sum_divisors).mp ha
    rwa [sigmaEq,nEq] at h
  have powRel : 3^a=3*3^(a-1) := by
    rw [←pow_succ']
    congr 1
    omega
  let d := number ((3,a-1)::xs)
  have dp : 0<d := number_pos validPrev.1
  have nPrev : n=3*d := by
    rw [nEq,powRel]
    dsimp [d,number_cons]
    ring
  have proper : d∈n.properDivisors := by
    rw [Nat.mem_properDivisors,nPrev]
    exact ⟨dvd_mul_left d 3,by omega⟩
  have deficient := (deficient_iff_divisorSum_lt validPrev).mp (hprim d proper)
  change powerSum 3 (a-1)*divisorSum xs<2*(3^(a-1)*number xs) at deficient
  rw [a14] at nEq abundant deficient
  norm_num [powerSum] at abundant deficient nEq
  exact ⟨mp, by omega, by omega, by omega⟩

open Finset ArithmeticFunction

private def witnessValid (row : ℕ × ℕ × List ℕ) : Bool :=
  let n := 3^14 * row.1
  let total := powerSum 3 14 * row.2.1
  let E := total - 2*n
  let subset := row.2.2.toFinset
  decide (2*n ≤ total) && decide (∀ d ∈ subset, d ∣ n ∧ d < n ∧ d ≤ E) &&
    decide (∑ d ∈ subset, d = E)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem allWitnessesValid : witnessRows.all witnessValid = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witnessOfException {c s : ℕ} (h : (c,s) ∈ exceptionCofactors) :
    let n : ℕ := 3^14 * c
    let E : ℤ := ((powerSum 3 14 * s : ℕ) : ℤ) - 2*(n : ℤ)
    ∃ t ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ t, (d : ℤ)) = E := by
  change (c,s) ∈ witnessRows.map (fun entry => (entry.1,entry.2.1)) at h
  obtain ⟨entry, present, heq⟩ := List.mem_map.mp h
  rcases entry with ⟨c',s',values⟩
  have pair : (c',s') = (c,s) := heq
  obtain ⟨hc,hs⟩ := Prod.mk.inj pair
  subst c'
  subst s'
  have checked := List.all_eq_true.mp allWitnessesValid _ present
  simp only [witnessValid, Bool.and_eq_true, decide_eq_true_eq] at checked
  dsimp only
  obtain ⟨⟨nonnegative, proper⟩, total⟩ := checked
  have castExcess : (((powerSum 3 14 * s - 2 * (3^14*c) : ℕ) : ℤ)) =
      ((powerSum 3 14 * s : ℕ) : ℤ) - 2*((3^14*c : ℕ) : ℤ) := by
    rw [Nat.cast_sub nonnegative]
    push_cast
    rfl
  rw [← castExcess]
  refine ⟨values.toFinset, ?_, ?_⟩
  · intro d hd
    obtain ⟨dvd, lt, le⟩ := proper d hd
    exact mem_filter.mpr ⟨Nat.mem_properDivisors.mpr ⟨dvd,lt⟩, by exact_mod_cast le⟩
  · rw [← Nat.cast_sum]
    exact congrArg (fun value : ℕ => (value : ℤ)) total

private theorem witnessFromCoordinates {n : ℕ} {xs : Coordinates}
    (exp3 : n.factorization 3 = 14) (coords : primeCoordinates n=(3,n.factorization 3)::xs)
    (nEq : n = 3^(n.factorization 3)*number xs)
    (h : (number xs,divisorSum xs) ∈ exceptionCofactors) :
    let E : ℤ := (sigma 1 n : ℤ) - 2*(n : ℤ)
    ∃ t ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ t, (d : ℤ)) = E := by
  have valid : PrimeCoordinates (primeCoordinates n) :=
    ⟨fun x hx => (primeCoordinates_prime_pos hx).1,primeCoordinates_pairwise n⟩
  rw [coords] at valid
  have sumEq := divisorSum_eq valid
  change powerSum 3 (n.factorization 3)*divisorSum xs =
    ∑ d ∈ (3^(n.factorization 3)*number xs).divisors,d at sumEq
  rw [← nEq, exp3] at sumEq
  have total : sigma 1 n = powerSum 3 14 * divisorSum xs := by
    simpa [sigma, pow_one] using sumEq.symm
  have witness := witnessOfException h
  rw [exp3] at nEq
  dsimp only at witness ⊢
  simpa only [total, ← nEq] using witness

theorem primitiveClassification
    {n q : ℕ} (bound : n < 10^21) (odd : Odd n) (abundant : n.Abundant)
    (primitive : ∀ d ∈ n.properDivisors, d.Deficient)
    (exp3 : n.factorization 3 = 14) (hq : q.Prime) (largest : ∀ p ∈ n.primeFactors, p ≤ q)
    (repeated : 2 ≤ n.factorization q) (partition : (8 ≤ n.primeFactors.card ∧ n.factorization 5 = 0) ∨
      (7 ≤ n.primeFactors.card ∧ 2 ≤ n.factorization 5)) :
    let E : ℤ := (sigma 1 n : ℤ) - 2*(n : ℤ)
    ∃ t ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ t, (d : ℤ)) = E := by
  have many : 5 < n.primeFactors.card := by omega
  have np : n ≠ 0 := abundant.pos.ne'
  have three : 3 ∣ n := (Nat.prime_three.dvd_iff_one_le_factorization np).mpr (by omega)
  obtain ⟨xs, coords, hfive⟩ := primeCoordinates_three odd three
  have len : 5 ≤ xs.length := by
    have h := primeCoordinates_length n
    rw [coords, List.length_cons] at h
    omega
  have xmax : ∀ x ∈ xs, x.1 ≤ q := by
    intro x hx
    have hm : x ∈ primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ hx
    exact largest x.1 (mem_primeCoordinates.mp hm).1
  have q3 : 3 < q := by
    cases xs with
    | nil => simp at len
    | cons x ys =>
      have h5 := hfive x (by simp)
      have hq := xmax x (by simp)
      omega
  have qmem : (q, n.factorization q) ∈ xs := by
    have hm : (q, n.factorization q) ∈ primeCoordinates n :=
      mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,
        (hq.dvd_iff_one_le_factorization np).mpr (by omega), np⟩, rfl⟩
    rw [coords] at hm
    rcases List.mem_cons.mp hm with hm | hm
    · have h := congrArg Prod.fst hm
      change q = 3 at h
      omega
    · exact hm
  have sorted : xs.Pairwise (fun x y => x.1 < y.1) := by
    have h := primeCoordinates_pairwise n
    rw [coords] at h
    exact (List.pairwise_cons.mp h).2
  have rep := lastRepeated_of_max sorted qmem xmax repeated
  have tail : TailFits 5 xs := tailFits_of_sorted (by decide) hfive (by
    intro x hx
    have hm : x ∈ primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ hx
    exact ⟨(primeCoordinates_prime_pos hm).1, primeCoordinates_odd odd hm,
      (primeCoordinates_prime_pos hm).2⟩) sorted
  have nEq : n = 3^(n.factorization 3)*number xs := by
    have h := primeCoordinates_prod (n := n) np
    change number (primeCoordinates n) = n at h
    rw [coords, number_cons] at h
    exact h.symm
  have hw := window_of_fourteen bound odd abundant primitive exp3 coords
  have limit : xs.length ≤ 11 := by
    by_contra! beyond
    have small : 209075158128769 ≤ tailMinimum 5 12 := by decide +kernel
    have middle := tailMinimum_mono_length (p:=5) (by decide) beyond
    exact hw.2.1.not_ge (small.trans (middle.trans (tailMinimum_le_number tail rep)))
  have cardEq : n.primeFactors.card = xs.length+1 := by
    simpa only [coords,List.length_cons] using (primeCoordinates_length n).symm
  by_cases zero : n.factorization 5 = 0
  · have five := zero
    have seven : ∀ x ∈ xs, 7 ≤ x.1 := by
      intro x hx
      have original : x ∈ primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ hx
      obtain ⟨k, oddForm⟩ := primeCoordinates_odd odd original
      have minimum := hfive x hx
      have notFive : x.1 ≠ 5 := by
        intro eq
        have divides := (Nat.mem_primeFactors.mp (mem_primeCoordinates.mp original).1).2.1
        rw [eq] at divides
        have positive := ((by norm_num : Nat.Prime 5).dvd_iff_one_le_factorization np).mp divides
        omega
      omega
    have fits : TailFits 7 xs := tailFits_of_sorted (by decide) seven (by
      intro x hx
      have original : x ∈ primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ hx
      exact ⟨(primeCoordinates_prime_pos original).1, primeCoordinates_odd odd original,
        (primeCoordinates_prime_pos original).2⟩) sorted
    have cases : xs.length = 7 ∨ xs.length = 8 ∨ xs.length = 9 ∨ xs.length = 10 ∨ xs.length = 11 := by
      omega
    have hm : (number xs, divisorSum xs) ∈ exceptionCofactors := by
      by_contra outside
      have hAd : Admissible (number xs) (divisorSum xs) := ⟨hw, outside⟩
      rcases cases with length | length | length | length | length
      · exact close0 xs (by decide) fits length rep
          (by simpa only [one_mul] using hAd)
      · exact close1 xs (by decide) fits length rep
          (by simpa only [one_mul] using hAd)
      · exact close2 xs (by decide) fits length rep
          (by simpa only [one_mul] using hAd)
      · exact close3 xs (by decide) fits length rep
          (by simpa only [one_mul] using hAd)
      · exact close4 xs (by decide) fits length rep
          (by simpa only [one_mul] using hAd)
    exact witnessFromCoordinates exp3 coords nEq hm
  · by_cases one : n.factorization 5 = 1
    · have five := one
      omega
    · have five : 2 ≤ n.factorization 5 := by omega
      have fiveDvd := ((by norm_num : Nat.Prime 5).dvd_iff_one_le_factorization np).mpr (by omega : 1 ≤ n.factorization 5)
      have fiveMem : (5, n.factorization 5) ∈ xs := by
        have original : (5, n.factorization 5) ∈ primeCoordinates n :=
          mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by norm_num, fiveDvd, np⟩, rfl⟩
        rw [coords] at original
        rcases List.mem_cons.mp original with eq | inside
        · have impossible := congrArg Prod.fst eq
          norm_num at impossible
        · exact inside
      cases xs with
      | nil => simp at fiveMem
      | cons first ys =>
        have equal : first = (5, n.factorization 5) := by
          rcases List.mem_cons.mp fiveMem with eq | after
          · exact eq.symm
          · have tooSmall := (List.pairwise_cons.mp sorted).1 _ after
            have atLeast := hfive first (by simp)
            change first.1 < 5 at tooSmall
            omega
        subst first
        have seven : ∀ x ∈ ys, 7 ≤ x.1 := by
          intro x hx
          have larger := (List.pairwise_cons.mp sorted).1 x hx
          change 5 < x.1 at larger
          have original : x ∈ primeCoordinates n := by rw [coords]; simp [hx]
          obtain ⟨k, oddForm⟩ := primeCoordinates_odd odd original
          omega
        have fits : TailFits 7 ys := tailFits_of_sorted (by decide) seven (by
          intro x hx
          have original : x ∈ primeCoordinates n := by rw [coords]; simp [hx]
          exact ⟨(primeCoordinates_prime_pos original).1, primeCoordinates_odd odd original,
            (primeCoordinates_prime_pos original).2⟩) (List.pairwise_cons.mp sorted).2
        have cases : ys.length = 5 ∨ ys.length = 6 ∨ ys.length = 7 ∨ ys.length = 8 ∨ ys.length = 9 ∨ ys.length = 10 := by
          simp only [List.length_cons] at cardEq limit
          omega
        have hm : (number ((5, n.factorization 5)::ys), divisorSum ((5, n.factorization 5)::ys)) ∈ exceptionCofactors := by
          by_contra outside
          have hAd : Admissible (number ((5, n.factorization 5)::ys)) (divisorSum ((5, n.factorization 5)::ys)) := ⟨hw, outside⟩
          rcases cases with length | length | length | length | length | length
          · exact close5 (n.factorization 5) ys (by decide) five fits length rep
              (by simpa only [one_mul, number_cons, divisorSum, List.map_cons, List.prod_cons] using hAd)
          · exact close6 (n.factorization 5) ys (by decide) five fits length rep
              (by simpa only [one_mul, number_cons, divisorSum, List.map_cons, List.prod_cons] using hAd)
          · exact close7 (n.factorization 5) ys (by decide) five fits length rep
              (by simpa only [one_mul, number_cons, divisorSum, List.map_cons, List.prod_cons] using hAd)
          · exact close8 (n.factorization 5) ys (by decide) five fits length rep
              (by simpa only [one_mul, number_cons, divisorSum, List.map_cons, List.prod_cons] using hAd)
          · exact close9 (n.factorization 5) ys (by decide) five fits length rep
              (by simpa only [one_mul, number_cons, divisorSum, List.map_cons, List.prod_cons] using hAd)
          · exact close10 (n.factorization 5) ys (by decide) five fits length rep
              (by simpa only [one_mul, number_cons, divisorSum, List.map_cons, List.prod_cons] using hAd)
        exact witnessFromCoordinates exp3 coords nEq hm

end OddValuation14

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1.H4 := by
  intro n q exp3 bound odd abundant primitive hq largest repeated partition
  exact OddValuation14.primitiveClassification bound odd abundant primitive exp3 hq largest repeated partition
