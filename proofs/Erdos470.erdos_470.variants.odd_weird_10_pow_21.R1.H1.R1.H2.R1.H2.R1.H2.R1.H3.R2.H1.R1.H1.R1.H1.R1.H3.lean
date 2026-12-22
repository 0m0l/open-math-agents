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
    (8257956477745, 11010610437120, [3, 45, 1053, 13815, 863865, 297732591, 32813072097, 7376508162081]),
    (8523806110885, 11365077185280, [9, 45, 1215, 34515, 1750995, 572232681, 62586737127, 11263255860123]),
    (9124436609345, 12165917644800, [1, 3, 47, 423, 11859, 225321, 5016357, 595745361, 18907076457, 9435055727961]),
    (11364752410205, 15153004627200, [1, 3, 9, 243, 41211, 1352705, 81888489, 2831496345, 81841382559, 2480501162745]),
    (11410740295555, 15214322534400, [1, 5, 29, 667, 15579, 105705, 60991785, 3190240323, 137180333889, 7608081189627]),
    (12174551483335, 16232737167360, [3, 51, 1945, 13311, 1699541, 110313009, 1385475435, 12469278915, 336670530705, 4850549497935]),
    (13926643666115, 18568859904000, [5, 9, 95, 11455, 392283, 23324355, 1331259705, 2785328733223]),
    (14365383589765, 19153846252800, [1, 3, 81, 405, 10935, 173329, 10889073, 1077430705, 38333725065, 904608064233]),
    (14906196594965, 19874932229376, [3, 5, 15, 485, 9585, 258795, 33298403, 1152535473, 497976573573, 14215434352821]),
    (18222204177535, 24296273971200, [3, 9, 171, 18639, 515679, 32181705, 2158116615, 293666117949]),
    (20084199671065, 26778935316672, [9, 46161, 17353845, 1558854963, 130213142379, 3854685799089]),
    (21362055533195, 28482744850560, [3, 15, 405, 3645, 71613, 1074195, 33349095, 3393382005, 126924939765, 15327881611029]),
    (21638605947545, 28851476935680, [1, 3, 15, 51, 1713, 15417, 88505, 38712087, 3565258335, 2351369384703]),
    (24810179273755, 33080242314240, [1, 3, 9, 115, 14345, 3210411, 50486895, 2908238105, 647222068011, 6360316735635]),
    (27165967887565, 36221296366080, [1, 5, 27, 585, 17823, 555255, 43865145, 3704772411, 144486124029, 23706838657989]),
    (30424571306065, 40566100291200, [1, 3, 335, 3015, 63423, 2051787, 5262833655, 17136838947411])
  ],
  [
    (32827491946855, 43769997388800, [1, 3, 47, 1349, 65965, 20132685, 1096244685, 27783558333, 1583662824981, 34804391273361]),
    (33173531402785, 44231380058880, [37, 555, 15635, 1941867, 52430409, 4246863129, 97185462039, 12615990741639]),
    (33908757983855, 45211684073472, [1, 3, 15, 135, 9963, 137195, 10311705, 1056681855, 1343042637705, 24561301701249]),
    (34665736023295, 46220987473920, [5, 45, 135, 2187, 19851, 155277, 5081115, 951115365, 97649960629, 20623414905441]),
    (37221542149385, 49628732085504, [9, 257, 21789, 446809, 158253507, 25273019943, 3775770423513, 37530434615355]),
    (44069240449495, 58758992835840, [81, 19737, 8973369, 3379550445, 311848889895, 10265872060683]),
    (48543703515385, 64724946150816, [3, 81, 13095, 133407, 20726199, 3550679277, 169801730865, 25794632064591]),
    (52959953442605, 70613283686400, [1, 5, 15, 955, 13365, 181035, 25592985, 2174216985, 906744102759, 52959953442605]),
    (53292902516065, 71057212047360, [15, 645, 9021, 100251, 6460491, 2414879505, 132282455535, 26701392394647]),
    (53736788843155, 71649065299968, [11, 55, 495, 15471, 256533, 19606455, 779623947, 27961840467, 2729983187745, 58337094331935]),
    (54795175934395, 73060243220160, [3, 9, 81, 405, 24705, 3133923, 121699989, 10765025505, 470774454705, 24982427595645]),
    (55981304534545, 74641749122304, [13, 65, 8235, 229665, 21010509, 585959751, 60353854353, 32518223908911]),
    (59786283970345, 79715055513600, [45, 405, 7965, 1680615, 193254795, 17972695935, 831064778595, 32614767533835]),
    (61170078109985, 81560112641280, [15, 531, 51861, 1279395, 19197243, 1430031915, 125953111323, 20036891856627]),
    (62311992632615, 83082672207360, [1, 55, 243, 8305, 67311, 2018115, 1218890655, 34110540585, 1823216641749, 66827510539191]),
    (66564563804765, 88752765104640, [1, 13, 15, 195, 1833, 16497, 681453, 7057791, 581894811, 39504192169, 1838205707949, 49631554114623])
  ],
  [
    (67211428969165, 89615245015296, [1, 39, 645, 8397, 426465, 17606565, 1249105065, 1034021984141]),
    (71182031932685, 94909394960640, [3, 5, 145, 1305, 11745, 1436859, 41668911, 3223939077, 316812548835, 88901384039505]),
    (71361916449995, 95149232642880, [3, 5, 9, 145, 9315, 105705, 29890215, 5754620295, 407230267203, 28847561181435]),
    (72052992457385, 96070666567680, [3, 9, 285, 50301, 9266319, 1873259541, 320327381511, 23084468968941]),
    (76311235865345, 101748326752800, [1, 3, 27, 585, 63115, 2388321, 50782329, 4538728485, 1174019013313, 35946728623611]),
    (76802171222465, 102402903576960, [13, 39, 10935, 525395, 7010793, 1033371135, 93072148065, 10502833939335]),
    (80334104382905, 107112154705920, [1, 361, 2755, 55245, 2560611, 714788145, 54466856649, 57798770108103]),
    (84410891986465, 112547865038976, [3, 33, 1485, 32805, 6663789, 1123821963, 129927581415, 8574197349465]),
    (88148413388165, 117531236100096, [27, 81, 12717, 314199, 37994805, 5436818577, 1709376033339, 70447634549973]),
    (89625526284565, 119500716031632, [5, 243, 9963, 129765, 92437929, 14897216331, 1227746935405, 41737034420685]),
    (89774626091095, 119699517256704, [135, 729, 49545, 4904955, 429196563, 38177299215, 1855794629205, 51625908580455]),
    (90330350702015, 120440485630080, [9, 27, 85, 39015, 3190415, 170245395, 570151827855, 68546127078369]),
    (91830351583295, 122440482964800, [9, 27, 135, 38259, 645165, 12383163, 251017299, 50742872415, 731213391987, 39782036100231]),
    (92876146462255, 123834877004160, [1, 5, 81, 243, 13845, 1819233, 242396145, 6696596673, 2070305474445, 44013029753619]),
    (93061469904545, 124081980883200, [1, 9, 15, 1035, 19757, 270135, 21880935, 706980555, 153144283527, 88543800065421]),
    (95896612801055, 127862167680000, [9, 1341, 44253, 2160351, 291647385, 20269297521, 559282468635, 59453534955915])
  ],
  [
    (97032130179415, 129376197070848, [729, 14229, 177147, 4782969, 840208221, 71953207605, 4746958616889, 99079566872085]),
    (100245004436915, 133660023932736, [3, 117, 8115, 95715, 31945509, 9351374643, 577978262667, 61843674105369]),
    (102623491322465, 136831332788640, [5, 9, 29, 153, 939, 33959, 4166343, 119297967, 15186320235, 10669908597111]),
    (107985308466295, 143980436779200, [9, 13, 445, 12015, 93717, 1650861, 40566663, 5940088479, 2901097839393, 107985308466295]),
    (108336531191915, 144448732209600, [243, 23985, 17388423, 5678971965, 180261893799, 99444478079115]),
    (109385039691265, 145846742823936, [1, 5, 45, 1053, 18063, 431505, 12230791, 3820214115, 508767626471, 93266635453389]),
    (115853682713285, 154471596134400, [1, 5, 165, 16155, 772209, 153217251, 36618922989, 60357505468095]),
    (117265584396565, 156354129550080, [1, 3, 443, 8679, 122715, 17537553, 494096949, 17831518605, 1266749811441, 42656558806881]),
    (119956161774215, 159941565168000, [9, 45, 597, 65073, 97253703, 10240988355, 1980927442143, 33802876665405]),
    (120593497683065, 160791345267840, [1, 9, 81, 24695, 4909815, 3054204549, 1012052325555, 26376435586845]),
    (121824182147795, 162432255439872, [1, 3, 9, 283, 849, 7915, 4419927, 2127499761, 220008741867, 8788701512691]),
    (122630453759255, 163507285888128, [1, 5, 41, 1107, 12751, 531441, 15492465, 663266799, 57353289867, 20131004743317]),
    (124091588894515, 165455485738560, [9, 15, 135, 8481, 216513, 30114261, 1615433895, 100202669109, 2861342884557, 157373858650635]),
    (125507366842835, 167343170641920, [1, 5, 19, 135, 15471, 139239, 5662577, 7003860939, 498928325355, 22373681511789]),
    (127909546265105, 170546088480768, [243, 891, 17145, 1008207, 57569859, 8189964189, 1400142430215, 105550594435665]),
    (128090774614465, 170787722918400, [1, 3, 81, 797, 27495, 594063, 268693407, 30114484803, 1578547173915, 81112206567465])
  ],
  [
    (132418806560095, 176558440988160, [99, 297, 11835, 749655, 263063295, 18034450335, 2408615876799, 140608051280055]),
    (132724080317215, 176965473484800, [3, 9, 573, 33777, 6145173, 1576785447, 3024092969253, 145692268857495]),
    (133566237004805, 178088334652800, [1, 5, 45, 633, 28655, 132435, 29587069, 26840469015, 1659900162195, 43046744206257]),
    (133945405303265, 178593892761600, [9, 45, 531, 16767, 9664623, 4509457065, 538533670635, 46646182407555]),
    (138365941366055, 184487950140480, [9369, 281151, 11873223, 2659118949, 688134171465, 110239094268693]),
    (138757767876545, 185010393012480, [1, 57, 9015, 96615, 105665057, 12030584211, 1752455100069, 162889553594205]),
    (138978778221085, 185305075716096, [5, 33, 165, 8115, 299085, 37170487, 803253537, 108439227495, 2713355697933, 177785287035903]),
    (139104557880805, 185472776636928, [1, 5, 11, 55, 58185, 743865, 21867813, 705332793, 213533879535, 142341684098031]),
    (139555075082585, 186073465032000, [3, 57, 8265, 318753, 67644153, 3485564055, 3456982429749, 130133338541235]),
    (141648869394565, 188865192063744, [9, 13, 45, 1781, 29181, 5690295, 626237001, 293674228185, 7480015600329, 133624476218223]),
    (145042178037965, 193389587868960, [45, 135, 15795, 3405159, 232277877, 8786221065, 676947071223, 25673119851411]),
    (153153239191535, 204204342311424, [3, 5, 283, 8565, 59049, 1856763, 230597739, 7074321705, 257631436539, 65438890635591]),
    (153477397845995, 204636571032960, [17, 153, 1717, 8787, 177147, 1391679, 548658765, 12204542565, 6741009159705, 182007247312035]),
    (154255622647295, 205674191435328, [1, 5, 15, 81, 405, 10935, 1977285, 310892985, 511848893907, 96858181662255]),
    (158748152692705, 211664230099200, [3, 57, 8535, 70173, 8601471, 274582467, 665455693635, 83689207698969]),
    (160807971261355, 214410648291840, [1, 3, 9, 495, 11835, 2108997, 114608651, 5826988287, 418387536387, 35453101382865])
  ],
  [
    (162486681687055, 216648936273600, [1, 3, 257, 11565, 94635, 3268269, 163434645, 48361229415, 723153540285, 87179153229135]),
    (163115668782085, 217487576275200, [9, 11223, 295245, 53739207, 17166075741, 19655156723445]),
    (163684831280665, 218246471767296, [1, 15, 81, 893, 35391, 1011921, 90876411, 12984550695, 2169079689195, 104356833935715]),
    (164081149471615, 218774895684480, [9, 45, 435, 29385, 577935, 8566281, 517166205, 15951201615, 1328393114163, 102509132083497]),
    (166451838583085, 221935811328000, [15, 165, 19755, 217305, 475246035, 11512617399, 254556762489, 79251259762107]),
    (169063691325035, 225418289224128, [1, 5, 135, 405, 23301, 426465, 18337995, 618655959657, 8575683612795, 122918131783395]),
    (172776044122715, 230368075660800, [1, 33, 99, 729, 9195, 148959, 13679685, 5124604601, 68789400447, 5491769616981]),
    (173059245199405, 230745707251200, [1, 3, 45, 179, 46971, 2546991, 324033855, 29204277273, 4132410269697, 217559246551695]),
    (173801936669755, 231735955885056, [9, 27, 16281, 850833, 825800265, 60641379405, 3769198626573, 169613938195785]),
    (174746065512005, 232994784282624, [13, 729, 23153, 1409967, 74294415, 8806634685, 5502089653965, 95138074502055]),
    (176067761016565, 234757052449920, [1, 5, 15, 1635, 10935, 659745, 25130169, 3893371515, 1660157379639, 151873131577131]),
    (178681807408115, 238242459686400, [3, 11, 55, 309, 12123, 153819, 18002655, 16782729633, 851616734337, 237362085119385]),
    (179799966098545, 239733307273824, [9, 65, 2379, 24705, 1979235, 213720637, 32969005317, 17436640325715]),
    (181142980989905, 241524002603520, [3, 297, 11121, 245673, 45566145, 9850258935, 1386454635819, 78369871300677]),
    (182921070118435, 243894780043200, [1, 3, 9, 1199, 17985, 472635, 140884353, 2757694005, 203629590765, 20512145841615]),
    (183606505366735, 244808707373568, [9, 55, 1415, 59049, 2586903, 228790089, 170400710799, 118136930637555])
  ],
  [
    (184229732200415, 245639682521856, [3, 11, 243, 8895, 351649, 125798427, 2429203689, 25517139615, 2062393931961, 159111737446005]),
    (185630901625895, 247507899609600, [3, 5, 45, 167, 10935, 91935, 6572819, 2938050093, 654704757423, 96382733300865]),
    (185930311018855, 247907105429760, [79, 405, 14823, 85293, 11522229, 6911149635, 609607577111, 48128243810715]),
    (189391325724785, 252521802014976, [45, 17595, 398565, 23914845, 413638245, 31235618763, 577347385635, 119801631261105]),
    (190558702359245, 254078316366336, [5, 15, 99, 13203, 201085, 36927495, 2902501107, 87612533415, 15261254262369, 191608610578605]),
    (192455126840465, 256606871609088, [3, 9, 9465, 231255, 20026683, 4353890535, 1904391720009, 126789646269735]),
    (194875362826105, 259833855583008, [3, 81, 16605, 633015, 52455195, 3153671415, 28903675905, 1122123010515, 10099107094635, 134913712725765]),
    (194994978661015, 259993341558720, [1, 5, 27, 353, 8385, 327937, 378577719, 35644456341, 3183324139377, 129924043362945]),
    (195650963659715, 260868000798720, [3, 15, 141, 8037, 59049, 28081335, 2463543963, 147769827255, 7956251099739, 214818779692953]),
    (197214367906915, 262952511494400, [9, 27, 267, 801, 42555, 1148985, 89341137, 6868402533, 611287825437, 18223547140179]),
    (197887590968015, 263850143477760, [9, 15, 1899, 63001, 3058445, 122412951, 56851963857, 27198076692033]),
    (198611098480265, 264814837056000, [3, 5, 15, 271, 12195, 454897, 18150085, 1392198273, 159271129495, 147826139209191]),
    (199332379961455, 265776559776000, [1, 9, 745, 52515, 20883663, 1260887095, 110787832215, 248398811951967]),
    (199811853105365, 266415826913280, [1, 3, 9, 29, 1215, 41673, 4239945, 555432795, 484937255295, 29688936407505]),
    (200700571159435, 267600781334016, [3, 93, 2295, 29565, 502605, 10837755, 229690485, 7900723395, 266063505735, 7894226476287]),
    (200703174179705, 267604284729600, [15, 555, 24679, 299885, 33442713, 27152127693, 6388360213815, 236369327911155])
  ],
  [
    (200831541296555, 267775428501504, [3, 1101, 54189, 3191799, 108354915, 11634107355, 2332943616645, 151506926807715]),
    (201911418346055, 269215256793600, [1, 33, 535, 8019, 70513, 2935845, 625506057, 42778849905, 3757437113067, 93557344742235]),
    (202888672810615, 270518251253760, [3, 33, 405, 63585, 1174419, 274161591, 173821804407, 14079566156967]),
    (204231748108645, 272309034816000, [5, 9, 27, 85, 18405, 1439271, 72833661, 1966508847, 133416979965, 131588382533715]),
    (206254133506115, 275005558429056, [9, 153, 9315, 264465, 8282655, 4748464701, 1811404620405, 198508635753795]),
    (206395224112415, 275193659744640, [1, 5, 27, 309, 12051, 193185, 35816499, 5949963135, 1253783578815, 59120675197623]),
    (206714034123355, 275618739916800, [1, 5, 15, 55, 297, 10935, 299043, 5027535, 113113943, 10837203921, 252809662605, 61034641910055]),
    (207215526347005, 276287396601600, [1, 5, 81, 597, 13365, 216513, 15329169, 22701363795, 3089701783179, 60625303902405])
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
  #[(0x5555,2), (0xaaaa,2), (0x55555555,4), (0xaaaaaaaa,4), (0x5555555555555555,8), (0xaaaaaaaaaaaaaaaa,8), (0x555555,3), (0xf79e,2), (0x3c78,2), (0x79e3,2), (0xaaaaaa,3), (0xf3de,2), (0x7bcf,2), (0x79ef,2), (0x1e78,2), (0xf3c7,2)],
  #[(0x3de7,2), (0x55555555555555555555555555555555,16), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,16), (0x3de0,2), (0x7bc,2), (0xf1ef,2), (0x1e3c,2), (0xcf1e,2), (0xe78f,2), (0xc79e,2), (0x79e,2), (0xf1e3,2), (0x83de,2), (0xc1ef,2), (0xe7bc,2), (0xc78f,2)],
  #[(0x3c7b,2), (0x5555555555,5), (0xf78f,2), (0x3c3c,2), (0xf3de78,3), (0x3de3,2), (0x879e,2), (0x79ea,2), (0xaaaaaaaaaa,5), (0xc7bc,2), (0x555555555555,6), (0x1e7bcf,3), (0x78f,2), (0xf78,2), (0xf1e,2), (0xc3cf,2)],
  #[(0xf783de,3), (0x79e0,2), (0x55555555555555,7), (0xf3d5,2), (0xfdd8,2), (0xf3de7,3), (0x1ef0,2), (0xaaaaaaaaaaaa,6), (0x3cf,2), (0xf1e1,2), (0xf3c0,2), (0x3c079e,3), (0x79e3de,3), (0x3cf79e,3), (0xaaaaaaaaaaaaaa,7), (0xf1e78f,3)],
  #[(0x7bd5,2), (0xfbb0,2), (0xf3c7bc,3), (0xf1e3de,3), (0xf555,2), (0xf55555,3), (0x7aaa,2), (0x1e78f0,3), (0xfeec,2), (0x78f0,2), (0x3c7bc1ef,4), (0xf1ef07bc,4), (0x3cf1e,3), (0xf783,2), (0x1e78f,3), (0xf07b,2)],
  #[(0xf3c7879e,4), (0x79e3c3cf,4), (0x1e3,2), (0x7bc79e,3), (0xf1e0,2), (0x8f78,2), (0xf3c7bc1e,4), (0xc78f3c78,4), (0xf01e78,3), (0xc1e3,2), (0x555555555555555555555555555555555555555555555555,24), (0x79ef3c,3), (0xf760,2), (0x7bc0,2), (0x3de0f78f,4), (0x3de,2)],
  #[(0xf783de3c,4), (0x7f76,2), (0xf1e3c,3), (0x7aaaaa,3), (0xf5555555,4), (0x7aaaaaaa,4), (0xf1e3cf1e,4), (0x79e03c,3), (0x7eec,2), (0x79e1,2), (0x781e,2), (0xaaaaaaaaaaaaaaaaab,9), (0xf555555555,5), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,24), (0x78f1e,3), (0xf79ef,3)],
  #[(0x3d55,2), (0x3de3c79e,4), (0x3dea,2), (0x3fbb,2), (0xf1e7bc,3), (0x3d5555,3), (0x3def,2), (0x3c78f78f,4), (0xbdea,2), (0xf03c,2), (0x3c3cf0,3), (0x3de780,3), (0xf55555555555,6), (0xaaab,2), (0xf3c3c,3), (0x3c7,2)],
  #[(0x7aaaaaaaaa,5), (0x3de0f79e,4), (0xf7bd,2), (0x81e0,2), (0xf3c3,2), (0xe7bcf0,3), (0xf763,2), (0x1e78f78,4), (0x555555555555555556,9), (0xc7bc1e,3), (0xf1ea,2), (0x81ef,2), (0x3de7bc,3), (0xaaaaab,3), (0x78f3c7,3), (0xf1ef1e,3)],
  #[(0xf3c7bc1ef,5), (0x3de3cf,3), (0xf078,2), (0x3c0,2), (0xf3de07,3), (0xf1e1e7,3), (0xd55555,3), (0x3c3cf79e,4), (0x780,2), (0x7aaaaaaaaaaa,6), (0x7bc0f0,3), (0xbf76,2), (0xd555,2), (0x79e3c3,3), (0xf1e0f,3), (0xc78f1e,3)],
  #[(0xf781e0,3), (0xf3c079e3de,5), (0xf1e7,2), (0x878f,2), (0xdd8f,2), (0xd5555555,4), (0xc78f78,3), (0x3cf79e3de0,5), (0xe7bcf79e,4), (0xf3de7bc,4), (0xcf1e1e7bcf,5), (0x7aaaaaaaaaaaaa,7), (0xf1e3de3c,4), (0xc1ef07bc,4), (0xf3de781e,4), (0xc1e0,2)],
  #[(0x79eaaa,3), (0xf3de78f783,5), (0x79ef3c079e,5), (0x8783de,3), (0xf3de780f1e0f,6), (0xf03cf,3), (0xaaaaaaab,4), (0x3de78f,3), (0xe7bcf1ef,4), (0xe1ea,2), (0xf3de7bcf,4), (0x1e03cf,3), (0x7bc1e0,3), (0xc7bc79ef,4), (0x3d55555555,5), (0xdd80,2)],
  #[(0xeec0,2), (0xaaaaaaaaaaaaaaaaac,9), (0xc78f1ef1e7bc,6), (0xfbb1,2), (0x1e78f1ef07bc,6), (0x3cf1ef07b,5), (0x3f76,2), (0xf5555555555555,7), (0x780f3de780f1e0f,8), (0x1e3cf1e3de,5), (0xf555555555555555,8), (0x3c7878,3), (0xaaaaaaaaab,5), (0x781e079e,4), (0xf3de0781,4), (0x7879e,3)],
  #[(0x7bc1e,3), (0x1ef3c7,3), (0x7bcf1e,3), (0x7bc1e03cf79e,6), (0xaaac,2), (0x79e1e0,3), (0x1e3c1ef,4), (0x3c783de,4), (0x3c7bc1e3,4), (0xf767,2), (0x555555555555555555,9), (0xf1e3c7bc79ef,6), (0x3de078,3), (0x3c0f3de78f783,7), (0x79e3c7bc1e,5), (0x1e0f78,3)],
  #[(0x3d555555555555,7), (0xc1ef1e78f0,5), (0x1e7878,3), (0xf3de780,4), (0x3de3cf78,4), (0xf03cf79e3de,6), (0xf1e1e78783de,6), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab,17), (0x79e3c3c78f3c78,7), (0x3d5555555555,6), (0x3de0f0,3), (0xeec3,2), (0x3de1ea,3), (0x3d555555,4), (0xf3c7b,3), (0x3c3c78,3)],
  #[(0x63cf,2), (0x79e03c78,4), (0xdd9e,2), (0x1ef07bcf,4), (0x5555555555555555555555555555555555555555555555555555555555555555,32), (0xf3de78f78,5), (0xf781e079ef,5), (0xab1e,2), (0x1e7,2), (0x79ef3de780,5), (0xaaaaaaac,4), (0xe3c79e,3), (0xfbb3,2), (0x79ef3c0f,4), (0xdfbb,2), (0xf78f3c7879e,6)]
]

private def inflate : ℕ → ℕ → ℕ
  | 0, _ => 0
  | count + 1, word =>
      let token := word % 512
      let index := token - 256
      let row := dictionary[index / 16]?.getD #[]
      let entry := if token < 256 then (token,1) else row[index % 16]?.getD (0,1)
      entry.1 + 256 ^ entry.2 * inflate count (word / 512)

private def s0 : State := .search 4345 5760 367 3
private def z0 : Certificate := (decode 4096 (inflate 76 0x7d1f09ada8cc6f904305441fd09fcd506d581410c1e6ffc3e156be7f7e4baa0f42a0ac0ead832b78b580d87ada8d02645603c73fef782b026d5391f1f07221e49ff52d87a7b6c038c8f28a618c5d4c13331b6f3904)).1
private def s1 : State := .search 4345 5760 313 3
private def z1 : Certificate := (decode 4096 (inflate 89 0x1cfefc9754039783fc1043017ddd1fbf4daa797e787b8f0437a7f8162f37fe74f087f9c58ff3b03ec5e6ffce9e0f36795622714ff021fa3a3e135b51989e1eb112b72e7f7e9b54f2f2c2ac4506c3abf56c1398f5e7958801d5fab609cc7af3ca8221dab2a)).1
private def s2 : State := .search 4565 6048 359 3
private def z2 : Certificate := (decode 4096 (inflate 80 0x3c4fefd36a9e5fc104404fefd36a9e5e0705580f3cdff7bc2b83161e3c29fe185d160860786135b51a0768b17e9b54e46f5821603ddf92c5c7b32c1d83453756005df1484b3e4258efc2e14c0915ca02b090354b14030bb28b04)).1
private def s3 : State := .search 4565 6048 313 3
private def z3 : Certificate := (decode 4096 (inflate 80 0x7845ba3a3a3e135b51989e212d595444c19ef4756c139c2c8f1528f380079d1d1d1f09ada8cc4f1458895802efe5cfefd36a9e5e3501893021fa3a3e135b5198f2b11cb9fdfa6d53cb83e228361d5fab609ce14f53e82b1dab21)).1
private def s4 : State := .search 4565 6048 277 3
private def z4 : Certificate := (decode 4096 (inflate 99 0x4b28f84d6d466278b4c6007a5889e53eee60b87f77aa7f875d0e84b1e0712618ff481e8b5441fd09fcd502e173c987980893747eddc1c1fdf50efc9754039783c796c8895d93480045ba3a3a3e135b51989e2d2ea944495ee39a3c22dd1d1d1f09ada8cc4f1096ac86225738bf9db6c)).1
private def s5 : State := .search 4565 6048 229 3
private def z5 : Certificate := (decode 4096 (inflate 108 0xa6452a4c79f3ed7fa4bf552bb167ac10b6b7a0ff6fd54ae87ac76b233fcec78fedfaa95d0f5960aaf75cd25b25d500e5e0f844d83d37b5bc9fe7601eb6a3313c5a6315f0f4fad6127f9d83de2af423fb7eaa1ed879c88b04febb8d5ea9fe1d743a12c0a2444bce7fe466f54ff0eba1d096051622ce3faec3f2a)).1
private def s6 : State := .search 4895 6480 317 3
private def z6 : Certificate := (decode 4096 (inflate 79 0x45ba3a3a3e135b51a01562256001e36f62f34b61e9e9f41581b7b179a5b3381410b147b378b030a82c7ec5e607d02010441b0eafd5a6e720880b378aed04404fefde040c62fde9306564d0360b863106403cd9f0043af60104)).1
private def s7 : State := .search 4895 6480 281 3
private def z7 : Certificate := (decode 4096 (inflate 81 0x1e078070b16e8e8e8f84d6d466278b4bbe0d5a2c6efe3b7b179bff3a78611bd0ab6b0271f1dbd8bcdff9d3c21eaab6ab002ef1e4b22939fddea9fe1d75f223f0eb72e7f7e9b54f2e0f81444ac3c9645273fbbd53fc324b2444b36c)).1
private def s8 : State := .search 4895 6480 257 3
private def z8 : Certificate := (decode 4096 (inflate 84 0xf1d520fefa877e4baa01cbc1f080f406daab743fcec00da7a3ab609ce16f50f47c1ab4790ff01e12beb72e7f7e9b54f2fcf87592b4f83faef91e8ead827385bd3cd9f06ad16d0f41a6b02b72c8a4e7f77aa7f875d0e93c2adaf41fb753f06)).1
private def s9 : State := .search 4895 6480 227 3
private def z9 : Certificate := (decode 4096 (inflate 106 0xf13fbf4daa797e7d1e260ff0444ae99a47bea1df92ea8072f07c226c075ecca22614fbba5339fddea9fe1d743a12c07ba0395113327f80f0e945aa20fe84fe6a8170b9e4c3c969eadaba27e198f1ca4d9bc55e847f6fd543db0dab5a2f09e823c7845ba3a3a3e135b51989e2d31801e72b47b0fbb98fa5)).1
private def s10 : State := .search 5335 7056 277 3
private def z10 : Certificate := (decode 4096 (inflate 78 0x3a7d7a4d9bc5468931d06c0adcb22939fddea6732c4723d1096acab100095f5b973f0f40f8201778f259149cfed550558b9d015483fbdef6b0f75e93a282b022dd1d1ead56001e7453db60041ee501580f1eeaa63ab28904)).1
private def s11 : State := .search 5335 7056 241 3
private def z11 : Certificate := (decode 4096 (inflate 75 0x4bbc93b9d527a516a883fa13f9aa0f4b5a3bafd7600d6535815b9645273fbbd53e3b0ec55b55603def23d1d5b071e22568a43791e8eacc33312585d377f1dbd8bcd65894bcf13b9d527a516a883c0f7880c49636c)).1
private def s12 : State := .search 5335 7056 223 3
private def z12 : Certificate := (decode 4096 (inflate 86 0x3dd3ebd26cde2af423fb7eaa6aedae41fe903dd3ebd26cde2af423fb7ec54a2dad81ffcae9bbf8edec5e6ffce9e0f397c86b4740fbbb4d0b078070b16e8e8e8f84d6d46627884b56055a2d01e8278c7f4faf49b378abd08feefab46f5faecfb00)).1
private def s13 : State := .search 5335 7056 191 3
private def z13 : Certificate := (decode 4096 (inflate 98 0x3d1d5b04e70b7a87e2c0149d85b556b47f9dba3a3a3e135b51989e2d318af80272ea555b556547f9da11b7b179bff3a786122f14a933e0d5a2c89e8349e945aa20fe84fe6a8170b9e4c3c9680e3303b6b847fbf8d4ea93d28b5441fd09fcd502e173c98792dafcdedaaf11cd03f02)).1
private def s14 : State := .search 5555 7344 263 3
private def z14 : Certificate := (decode 4096 (inflate 80 0x917aa57d6e5cfc3d12585d377f1dbd8a672a8249b25e3aa41fdf3390c10c14d6056e59149cb8d9f028216325e3aa41c7920d2c13073debd262b0682160015b96453456b00433ade92c4ea938063a02a9642b002a964300799fda)).1
private def s15 : State := .search 5555 7344 229 3
private def z15 : Certificate := (decode 4096 (inflate 76 0xf5dfd52beb72e7f7e9b54c7944ad1587741a6f0b77f1dbd8bcd2d99956b4d6a40f03d77f54afadcb9fdfa6c7b6f5b56108c7f4faf49b378a27ca889822d53c978ea907f7d403d65f380f7bc8f41e5cf01892b0fb02)).1
private def s16 : State := .search 5555 7344 197 3
private def z16 : Certificate := (decode 4096 (inflate 95 0x3c03858b7474747c26b6a3313c5a6315f004ce655a421fd77c8f4756c139c2dea1f8b0049e7d6d56b0e695f1e535815b9645273fbbd53fc3ae87602daab603fced52d342c1e01c2c5ba3a3a3e135b51a0402b47b5faec07c2ddfc76f62f34b61e875ec02b45c77bb9bf02)).1
private def s17 : State := .search 5555 7344 173 3
private def z17 : Certificate := (decode 4096 (inflate 99 0x45aa20fe84fe6a8170b9e4c3c96dfd071fa0156b4b63faeebf49b378abd08fedfaa95d8b45ac95a2d29f86e083fbea1df92ea8072f07c226d2c8d40edad91feff69e8ead827385bd43f16003c4ce555a7a1fd771a9d527a516a883fa13f9aa05c2e7930f25a038ccfadaea1fb753f06)).1
private def s18 : State := .search 5665 7488 257 3
private def z18 : Certificate := (decode 4096 (inflate 85 0x1208ce4bc75483fbe173eb5d7c794d6056e59149cb8d9f2a82185c6cf3c4ee7549e907b7d880f74faf4999c1b112d9dcea93d2b1c1562e0784afac3ca2413073debc9f82009edfd06d595202f7158123c78075ec00b0f00f5150172552c1eb04)).1
private def s19 : State := .search 5665 7488 227 3
private def z19 : Certificate := (decode 4096 (inflate 83 0xf1377f54afadcb9fdfbe655ad178deeed34231fd3ebd26cde289bdd556d564d8f1aca6b02b72c8a4e7f77aa7b7a7d12560f03d77f54afadcb9fdfaf911301e3594d6056e59149cfeef4f794449612ef24ee7549e945a12c780c498fa5)).1
private def s20 : State := .search 5665 7488 193 3
private def z20 : Certificate := (decode 4096 (inflate 91 0x3c03858b7474747c26b6a3313c5a6315f01b56555a2b986910de47a3ab609ce16f50f40baa516d55a41fe760f74faf49b378abd08fedfa36d590d68be07a0dbae9bbf8edec5e6ffbcd82ea855b576dfdf9eeb3a68583c03858b7474747c26b7616d75d84fb02)).1
private def s21 : State := .search 5665 7488 167 3
private def z21 : Certificate := (decode 4096 (inflate 105 0xfa3e135b51989e2d318af802a943a35b57ccfae74a2d5107f427f3540b85cf261e4b6fe838cc2adaab2a3fcec00aa41fdf50efc9754039783e11369646a516d55be1fe761e4b22939fddea9fe1d743a12c07ba02103ce3d68ce1fe04ee7549e945aa20fe84fe6a8170b9e4c3c96ce3e8f83faecfb06)).1
private def s22 : State := .search 5885 7776 241 3
private def z22 : Certificate := (decode 4096 (inflate 74 0x2a5a68583c03858b747463d8895aa5bde44259f2a82205c6de1e535815b964526706c44521bc893c07823c86f20ab880f74c0719e0cd8f1e399ca8b192f1bde6eac078070a1ebe158012b03c0d60075e965dfda)).1
private def s23 : State := .search 5885 7776 211 3
private def z23 : Certificate := (decode 4096 (inflate 85 0x115b7792773aa4f4a2d5107f41eeaab6af1bfbf864d8f1aca6b02b72c8a4e7f723c54de24b18c1e2118fe9f5e93660f5f2228f9b1e3594d6056e59149cfec7980892c0f759d342c1e01c2c5ba3a3873de15e707dbbc93b9d527a516d84496fa5)).1
private def s24 : State := .search 5885 7776 181 3
private def z24 : Certificate := (decode 4096 (inflate 80 0x1e6efe3b7b179bff3a786122f1403cfadaab183fcec03def23d1d5b04e70b2399c0ab45c03d071fd3ebd26cde2af422b72e81db5803fd245aa792f1d520fefa877e4baa0f42adaac7be1b85bbf8edec5e6ffbde156d7bd840fa5)).1
private def s25 : State := .search 5885 7776 157 3
private def z25 : Certificate := (decode 4096 (inflate 96 0x1c66f54ff0eba1d09603dd0108bbdd6b48e3faec02efe5cfefd36a9e5f9f4789cba5d7690d69947f5df5e9366f157a11fdbf552bb168b5f2b45704d2257d6e5cfefd36a9e5f9f4789e787b32ad15da348078070b16e8e8e8f84d6d466278b4c62be0099ccab47e0fbb9bf06)).1
private def s26 : State := .search 5995 7920 239 3
private def z26 : Certificate := (decode 4096 (inflate 82 0x781ebbfaa57d68472a08603c6b29ac0adcb229a29f415612ef24ee75498640b112c3c42c1e01c2c583d0a82b0245ea95d499e55c445a9ac0ad81d7b322b07ba75f9f2b26c789aa0dab212c64a6a8f90980f13547c85011aa2a01eb04)).1
private def s27 : State := .search 5995 7920 199 3
private def z27 : Certificate := (decode 4096 (inflate 78 0x3a177f54afadcb9fdfa6d53a2568dabf5d807716ef24ee7549e945aa20f07d68dcbf5d8020f13edf233b1f1e49e0712564f2c553c978ea907f7cce01112b7634d0b078070b16e8e8c3d63f3f42efea95f5b96f75579c3f21)).1
private def s28 : State := .search 5995 7920 179 3
private def z28 : Certificate := (decode 4096 (inflate 90 0x1fea95f5b973fbf4daa797e7d1fc15a2c21ff919c978ea907f7d43bf25d500e5e0f1e666dab607d70f1aca6b02b72c8a4e7f77aa7f864964ad19d7ebbb154f25e3aa41fdf50efc962e1e3db7a156d6bd84781ebbfaa57d6e5cfefd36a98f28b5a7b3f9db45)).1
private def s29 : State := .search 5995 7920 151 3
private def z29 : Certificate := (decode 4096 (inflate 96 0x8b0f1e14ff0eba1d09603dd0108bb8f6b45b73d061fa3a3e135b51989e2d318af802a943b2db556b47f9dbadcb9fdfa6d53cbf3e8f13974bb576d608fdba875e3c22dd1d1d1f09ada8cc4f1698c57c015499caab45718d2377f1dbd8bcdff9d3c309178a5499ff42c11f8764)).1
private def s30 : State := .search 6215 8208 229 3
private def z30 : Certificate := (decode 4096 (inflate 73 0x78a6f0b77f18827a7d6be85dfd52beb783101eb154f25e3d140ed603e16eecf27855ac01aca6b02b60780c15818fe987a0ab0f24ede6cf99185c6cf3c4ee512f3c4ef99d003fe8f03c07c1b0763580f57b04)).1
private def s31 : State := .search 6215 8208 193 3
private def z31 : Certificate := (decode 4096 (inflate 78 0x23513edf23d1d57ba1d556d71d874fdbe47a2d3b99f4495ad7c333e7962a9e4bc75483fbea01e3d4fa24ae6bd7003b8b7792773aa4f4a2d0d90c44ac0177f634d0b078070b16e8a79551258c60f108c7f4faf279f4155b6c)).1
private def s32 : State := .search 6215 8208 167 3
private def z32 : Certificate := (decode 4096 (inflate 86 0x3a7d7a4d9bc55e847f6fd543db0dab2aad1790f41f24ee7549e945aa20fe84fe6a8170b9d0f28b6af01f5c3c63fa7d7a4d9bc55e8456c3d0ab6aad7b34edf23d1d5b0656f101b6af5bedd40b8dbd62a9e4bc75483fbea1dfbb156b4795faecfb06)).1
private def s33 : State := .search 6215 8208 139 3
private def z33 : Certificate := (decode 4096 (inflate 100 0xaf8f27385bd43f1600a49e31f2e94449a4bfdfce7f77aa7f875d0e84b01ee80845df7d5a2da9e83d28b5441fd09fcd502e173c98792dbfa0e3f2781db55c539a0f259149cfeef54ff0eba1d09603dd01081e49e6f6d558e1fe76ddfc76f62f37fe74f0c245e295263c4a24ae11bf5b364)).1
private def s34 : State := .search 6985 9216 197 3
private def z34 : Certificate := (decode 4096 (inflate 71 0x5e7eb08c7f4e70558898079f58463fa75f892b001a7ede62176c821622915b7790781e555ae1d4de1079eb0447cd8f1aca6b566460a6f087b3243a0f857c2c07aef10942ac0143b1ab25d44303d51fda)).1
private def s35 : State := .search 6985 9216 167 3
private def z35 : Certificate := (decode 4096 (inflate 77 0x1dc5bbc93b9d527a516a883c7b328895cd7417869fb7c8cec7c79279bc498b6100b821bd8d342c1e01c2c5ba3a3ccc499361eef0b77f1db83fd311715201fdc95cd8f1aca6b02b72c03c2a24accd69fb7c883444cfa5)).1
private def s36 : State := .search 6985 9216 139 3
private def z36 : Certificate := (decode 4096 (inflate 85 0x1b4f4756c139c2dea1f8b00524f133fa1748f419046725e3aa41fdf50efc97540397efab45640d23594d6056e59149cfeef54ff0ebacb6d55bf668788463fa7d7a4d9bc55e1e6c2daab76cd27962a9e4bc75483fbea01e07c9e7de746bf5b364)).1
private def s37 : State := .search 7205 9504 193 3
private def z37 : Certificate := (decode 4096 (inflate 74 0x26c3cfac231fd307c44ac3cf2d8aa7929aa3e6588eef0b767973cfa0ab0006c7841e03c2ad60083c4fb60f82162ad77884f95878a6e7f45789bac0f759d34ce42617046d8f78fd58a8106401e26655303d57b04)).1
private def s38 : State := .search 7205 9504 163 3
private def z38 : Certificate := (decode 4096 (inflate 78 0x23556bbfaa57d6e5cfc1e3ce5445d5481e7d6118fe9f5e931b67f8222f2a4005c10dec69a160f00e162dd1d1c86225e17bba5fcdab5dfd52beb0f2d9117e5220f79fac231fd3ebd97ce799a07b35a7ede62480fa34496fa5)).1
private def s39 : State := .search 7205 9504 137 3
private def z39 : Certificate := (decode 4096 (inflate 74 0x391e8ead827385bd43f160093cfadabf07f6579bbf8edec5e6ffce9e1848bc507b32ad3a0febb0076f91e8ead832b7880db55a77eca0f85bbf8edec5e696c3d3d01b6af9bedd9344fb7c8f4757055a63520fb06)).1
private def s40 : State := .search 7535 9936 181 3
private def z40 : Certificate := (decode 4096 (inflate 76 0x8a7dbb1a68583c0385a379e71cdab5dfd41ed5f0735a7ede62672a8223fbbc20f01e51c103a07716ef20f30105604e27962a9ccf100177f623f99564f2c56c2c456dd80581eeb31981b0eb2de80ac079465603cdfda)).1
private def s41 : State := .search 7535 9936 151 3
private def z41 : Certificate := (decode 4096 (inflate 76 0xd8f0b77f1dbd8b2a8743db56e5fdfe9fb7c8f471e22725faec00f0d3f6f919d63af64311322fd77361e7d6118fe9f5cf1338144585480f73b716ef24ee7549b2c49769fdfc339b56bbfaa560177c02225659bed6fa5)).1
private def s42 : State := .search 7645 10080 181 3
private def z42 : Certificate := (decode 4096 (inflate 75 0x7b9db8b7792770f5579e71cdab5dfd5e0825543d1aab5dfd5e9c40f3cb62a9bc2810682163cb62a9bc2cb0558003639fd15ac010789c6d9f212c50a2d2781ac5c6de9759559363c3de14b0c9510ad2c8020dab04)).1
private def s43 : State := .search 7645 10080 151 3
private def z43 : Certificate := (decode 4096 (inflate 85 0x1dc5bbc93b9d527a516cec5e7d125997dbb8386f634d0b078070b16e8e8c3d99892b52ef730bbfbbc2ddfc76fbe889705eee8cde7eb08c7f4faf4083444becfe04339b56bbfaa575267c1a225e67fae3bdc95cd8f1aca6b02b61e80c496fa5)).1
private def s44 : State := .search 8195 10800 173 3
private def z44 : Certificate := (decode 4096 (inflate 76 0xc0de7eb08c7ef078f5889583d6feef083dab82ac319e5b154de199e083fb92b9b1e35945c477257363c6b28b042c5e7eb088af68c03cfac231505604e2792e942b2be78a6e58ac3c8add51e1e99954c1822aa3e8104)).1
private def s45 : State := .search 8305 10944 173 3
private def z45 : Certificate := (decode 4096 (inflate 74 0xf71dee4ae6c78d653580f588ecf35a7ed81e6f0558633cb62a9bc2f90430437bb9f9995711dc95cd8f143a2410b179fac226704403c34f1b67c10b00086f61ab214074a6700478f2190031b1ef0aa61b587b04)).1
private def s46 : State := .search 8635 11376 167 3
private def z46 : Certificate := (decode 4096 (inflate 72 0xa577257363c6b29ac1754496181bcfd6118f3db0dab2a826cf35a78dca64f0382b020f79fac231f8082b039db8b751a0b29f2cb8f50563e0e1bd86aca8addd63cf960009241e06c08827ba87b6b1ec7b04)).1
private def s47 : State := .search 55 72 179 4
private def z47 : Certificate := (decode 4096 (inflate 76 0x8673685ca2c07b353dccac5df9385db0c6c0bce0a0480bcbdf6c003d2cf4a569c735ef2894ed6810247e4deffa03e2e0c600f2de06c0ee58fef2c801601f702b03e0061706c1591abe81e02c00f510c2ea560f4b796)).1
private def s48 : State := .search 55 72 167 4
private def z48 : Certificate := (decode 4096 (inflate 91 0x4c335a78db1d7b02826cf35a7a1c07836feeb1d7bda2c07b35a7e55543d1aa171d1f939241e50ab00b821b206f4a1600085d1500f6e3958071dee4ae6c78a2410c10ce6d58f56b9c7361f78942ae6c3c9aa3f32ace6bcd9f21403c27b8058001ef7d0f4a16344)).1
private def s49 : State := .search 55 72 157 4
private def z49 : Certificate := (decode 4096 (inflate 78 0x297f6ec69a160ffc2aa24ac53e19ea56a937adfdde10f66504301ee3bdc95cd8f1acbe413679ad3c6d8f0a82ac319e5b1516086086f758f0558bbfbacf9915879e507ca8ad939241e50ac004f6c6ab003dd563d99158fa55)).1
private def s50 : State := .search 55 72 149 4
private def z50 : Certificate := (decode 4096 (inflate 101 0xfeef0b77f1dbefa22685faee29f6ec69a160f00e162c1e854495ce77b985c107bcfd6118fe9d7e03e74ccd0f71dee4ae6c78d6535815ba379dd2fd6c9fb1a0083de7eb08c7f4c0719854497a9f6ea1d781ee76e2dde49dbcd82ea5579c3334a5fdbb1a68583ff17855449d5610fe343e55)).1
private def s51 : State := .search 55 72 127 4
private def z51 : Certificate := (decode 4096 (inflate 95 0x7474747c26b6a3313c5a6315f00553597cad3a8febb8a3c22dd1d1d1f09ada8cc4f1698c57c0154a1bd7e85c63bed72fd2a9807eabb75d377f1dbd8bcdff9d4ce0d5a2fbbf8156bbfaa57d6e5cfefc1e99cca22570dbed77443069fb7c8f45a7733e892b5afd9752ac0f96)).1
private def s52 : State := .search 55 72 107 4
private def z52 : Certificate := (decode 4096 (inflate 147 0x3e77143c4220fcc4c1fdba8171d6652788441ed6903fefe4baa01cbc1f089b4b2dd5499c0a22e53faec7936a9e5f9f4789cba5d2560baa51125792e683f942acd6f737ceebe00aa6b22d0c83410c00fe1b86315f005535916ccc1578efae756c139c2dea1f8b00524f18f07cca225722bf9dcfd90a78018fa215990ff5dc52a559949e2110780dad007f6ea0d8f269d3c309178a54ab3293c0f2c712579adfad97d6340345)).1
private def s53 : State := .search 55 72 101 4
private def z53 : Certificate := (decode 4096 (inflate 147 0xd83183c5baa91b6ac85c83fe045a2c7b63a0e330556a05fe760f73e8f13974ba4b596acca088b3faec1f14a8cc4f1698c57c0154d6592225c2bf0dcfb3ffce9e1848bc52a55994c9e6f125d0bdee657d4dd6b9bac3dd0154aec5a2c7b63a0d8ebd83410b8f7fe4bc1f089b4b2dd54c54a20aad6dcd24baa01cbc1f089b4b2dd54b2444ea5ff5cbc1fd09fcd502e173c98792dbfa0f4d3399444e05f7731dd5285586fb2d5)).1
private def s54 : State := .search 55 72 89 4
private def z54 : Certificate := (decode 4096 (inflate 179 0x5df14c755402ef00524f1151ecc8bef7fe45e2952acca68904479fd76039783e1136965b9ef0382abcb6fd6cb9d02e173c98792dbfa0e3303b5999fe7601eb6a3313c5a6315f004e5d4aa892bc973496423ab609ce16f50fc58024f288931c7edd57e5a0864b983c794b0f4bac6b743cd0792dbfa0e3f493c51608676ff00f1698c57c0154d607a6f055a9beb922847f6fd54aec5a2d5380f9d54ff3b78abd08fedfaa95d8b45a192a889d0beee63c9bbf25d500e5e0f844da596e7bcfa24b017d70fd05773f5b344)).1
private def s55 : State := .search 55 72 79 4
private def z55 : Certificate := (decode 4096 (inflate 130 0x25b30cd69de0075e954c40fa09e26c1efd3ee683c7843f160f9095c3b48786122f14f01b9bfeb6f5aa1d096060a645726d226a8170b9e4c3c079eb821b9a3c35d0e84b01eb887ad200122847f6fd1bcb6212b489c03fa13f9aa05c2e7936660aba17d73ab609ce16f50b9bc15a0bf6eb7d55125729fb2bcef651015260b9e06b603cd0f1369603e549f3faec7fda6c520fa55)).1
private def s56 : State := .search 55 72 71 4
private def z56 : Certificate := (decode 4096 (inflate 105 0x1148adbbc93b9d527a516a883fa13f01b5ad95a38afd775dd8f0b77f1db83c0eb877d724eb337d703d465c9beb9078d6344cff3b03e6a83cb15deb480f4ac0f03772ff7f5087f3034ff3b002450886fa5ca7f5dd7c7995bc730071991e0a052691e0a0c569707ac6b03c6c1580f2b782b4625faec3e55)).1
private def s57 : State := .search 2405 3192 439 3
private def z57 : Certificate := (decode 4096 (inflate 91 0x423fb7eaa5762d7c821632fcfa3c4e5d9982b03fb7eaa5762d6c8218218039783e11368d406d70e0f43a12c07ba0079458223c072f07c226d1a80c15817a87e2c0140c4002d318af80dab2a2c07a8fece653229be2b4b2be1edb01f17635801d7a552c07a8b04)).1
private def s58 : State := .search 2405 3192 379 3
private def z58 : Certificate := (decode 4096 (inflate 113 0x113974bb23042fbde82f089cba5d91ed19dbeee60c62be00aa50e8d055f3beb83c7843f1600a49e22bed82185beee63c9a8f13974baed06c43b6901ee7d1e272e976020ac55feff5d0e84b01ee80840f2d98846d227bcfa3c4f3de9821c1bfc0a4eba1d09603dd0108ccdadb4ff3b5466278b4c62be008db5643042d35f87ca)).1
private def s59 : State := .search 2665 3528 323 3
private def z59 : Certificate := (decode 4096 (inflate 77 0x17041fdf50efc962fabb58020fefa877f239982b021fa3a3e135b6582c7ec5e607c9e0305581e0f13fbf4d8f6de80c1580789fdf83d33991601f47c247756ac07c22d3b9e64b2fd642b03c1e3cb96369d00303da8904)).1
private def s60 : State := .search 2665 3528 283 3
private def z60 : Certificate := (decode 4096 (inflate 79 0x4ee7549e945aa20fe84fe6a8170b9e4c3c07c86b456004afadcb9fdfa6d53cbf3c3d46b6aac010ceb72e7f7e9b54f2f1a9479e1d9ef4756c139c2e0224b1704236f62f37fde6c17542bce00a4f4a2d5107f427f3580f9c3f21)).1
private def s61 : State := .search 2665 3528 263 3
private def z61 : Certificate := (decode 4096 (inflate 96 0x9c7c76f62f37fe74f0c245e2952acb3cabf42c91e8278f1d520fefa877e4baa01cbc1f089b4b07bf43087fd6c0adcb22939fddea9fe1d743a12c07ba0079caad17d0f41c978ea907f7d43bf25d500e5e0f844db8f5a2ca1f86e0784afadcb9fdfa6d53cbf3e8f72945b55b45)).1
private def s62 : State := .search 2665 3528 239 3
private def z62 : Certificate := (decode 4096 (inflate 96 0x7c5273fbbd53fc3ae8742580f740422ef6e8db3ed41e9444a24af49cd0f1b7b179bff3a786122f14a95665278bb87abb3390fd1a47f5d805c108dbd8bcdff9d3c309178a54ab3293c0f24f018944958e39a56e59149cfeef54ff0eba1d09603dd0108bbdd7e88c3faec3f06)).1
private def s63 : State := .search 2665 3528 223 3
private def z63 : Certificate := (decode 4096 (inflate 107 0x4b211d5b04e70b7a87e2c01493c63e5d71bcf46aa1ebe7d0e69f77566337aa7f875d0e84b01ee80845dedd1b67da81f0994f83e8963faec3d16a883fa13f9aa05c2e7930f25b7f41c7e92788ac5b41079031e6f12f3a31fe761e4e7f77aa7f875d0e84b01ee80845dedd1b67da81f0994f2be8da3faec3f00)).1
private def s64 : State := .search 2665 3528 191 3
private def z64 : Certificate := (decode 4096 (inflate 107 0x44e5d2e92d665278ca470f115a60781e0f1ed68e00ffe31f1600a49e31f2eb8de7a355a3e4b616d569ee68f0c245e2952acca4f1770f66ba513ced674b5a2b3b690f0bd43f1600a49e31f2eb8de7a355a3bc3016d55859fe76001efc3ae8742580f740422ef6e8db3ed40f84ca41e3cd844a24ae65cd03f02)).1
private def s65 : State := .search 2795 3696 271 3
private def z65 : Certificate := (decode 4096 (inflate 74 0x23592f1d520fefa80f6225696cee7549e945b3ad595410c7af9ef5e9366f0413073debd26cde9c400257d6e5e8a150558451e1160f5427cab8767a12c79bfdfae7899c84b1d73c4ce42800f03e4f01605c11fda)).1
private def s66 : State := .search 2795 3696 239 3
private def z66 : Certificate := (decode 4096 (inflate 77 0x1dbe47a3ab60cac2adae7b0dbbc93b9d527a516a883fa13fbad68c116a9e4bc75483fbea1df884fa24b09046725e3aa41fdf500f03e4f03892c3c93b9d527a516a883c1f0688985c6cf3c4ee7549e945b3b1755449bf02)).1
private def s67 : State := .search 2795 3696 211 3
private def z67 : Certificate := (decode 4096 (inflate 93 0x789dcea93d28b5441fd09fcd502e173c98792d07ccab45630d2002ef0f74faf49b378abd08fe83c7980b6abc07349046725e3aa41fdf50efc97557f81db5600feca3c3d74ddfc76f62f37fe753383568beef7767fc93b9d527a516a883fa13f9aa3e0d5a2b1ef8764)).1
private def s68 : State := .search 2795 3696 191 3
private def z68 : Certificate := (decode 4096 (inflate 92 0xebd26cde2af423fb7eaa5762d163db1d07a6ba7a7e8e23faefaf49b378abd08fedfaa95d8b458f6c741e9b45038979c08ff3b0f1e116e8e8e8f84d6d466278b4c62be00aa6b03d75fa15d63488675b973fbf4daa797e7d1e272e9749582ea80c4a24e61fb750345)).1
private def s69 : State := .search 2795 3696 167 3
private def z69 : Certificate := (decode 4096 (inflate 111 0x5466278b4c62be00aa6b22c7b8ff736f361e4e5c0f0c91e1ef288944972af7b985c2e0b04e70b7a87e2c01493c63e5d71bcf46ab47c91e0787ab6c49f0bf6ea0e337aa7f875d0e84b01ee80845dedd1b67da81f099483f9723a2d6a22634ffaeafd5b04e70b7a87e2c01493c63e5d71bcf46ab4799d6a22562cd203f06)).1
private def s70 : State := .search 3055 4032 199 3
private def z70 : Certificate := (decode 4096 (inflate 84 0xf46aad77f54afac3cb2444c001dc5bbc93b9d49e6f6b0041e27dbcc42e4f0ae0cf2c553c903ee50182e9a118fde0f2898896c231fbc1e51208617076c0e81754f95962a9e4b8e56a96f41f2140b8dbd3dfd4b6174530b8d9e552c3d57bda)).1
private def s71 : State := .search 3055 4032 173 3
private def z71 : Certificate := (decode 4096 (inflate 74 0x219363c6b29ac0adcb22939fddea9edeb6abdaf5cd3f6f91e83cb9e7d125795eb9a7edf23d1c7889c97ebb0007a3556bbfaa57d6e5df222e2a45e7eb08c7f4faf497bca224b42fe93bbc2ddfc6209e8579cfb06)).1
private def s72 : State := .search 3055 4032 149 3
private def z72 : Certificate := (decode 4096 (inflate 90 0x391e8ead827385bd43f16003d4fadaae61cd29ac0adcb22939fddea9fe1d743a12c0c14aab45a43d04f122f54afadcb9fdfa6d53cb81d0f03b6ae01f5c8463fa7d7a4d9bc55e8449e036d5cb7dba875e07aefea95f5b973fbf4d8f6c75e956b4755faec3f06)).1
private def s73 : State := .search 3055 4032 127 3
private def z73 : Certificate := (decode 4096 (inflate 113 0x78a9e5f9f4789cba5d25acca4f1948e1e22b4c0f03c1e07d1f89e72f01b56055a889e4beee8bf8abd08fedfaa95d8b458f6c741e9ae80f8a50e35230f0781f62b656a227f4fbba3fe8ead827385bd43f1600a49e31f2eb8de43cf367cabe85a53bed6ebc3c6dec5e6ffce9e1848bc52a559949e2ee1eaedf3e8923faec0f96)).1
private def s74 : State := .search 3445 4536 157 3
private def z74 : Certificate := (decode 4096 (inflate 76 0xef73b716ef21ea7d6b78cd21130cd69e372993cde0b596f5bfbb9fb6410b1f3e6d0a2d2785415871dee4ae6c78a2410c10ce6d58f56b9c73685c731b780e81dc667ee0740c7a6702300f26a9e81ab001725530dab32)).1
private def s75 : State := .search 3445 4536 113 3
private def z75 : Certificate := (decode 4096 (inflate 95 0x63d0de47a3ab609ce16f4f7945b5640fae0f3eb08c7f4faf49b3782225c57bb99e0740ee2dde49dcea93d20f5ca07e712cd2179ad3f6f91068895ce6fb5ba1d79f6ec69a160f00e162d6488bb2912c3c633cb62a9e481f7088996e72e784339b56bbfa87b112ba4f877c)).1
private def s76 : State := .search 3445 4536 101 3
private def z76 : Certificate := (decode 4096 (inflate 100 0xa9466f54ff0eba1d09603dd0108bbdba36cfb503e132907f2c7946b6f9dd8ff3b491e166f157a11fdbf552bb168b1ed8e83d35d01f148db5655f42f29ff8de8675b973fbf4daa797e7d1e272e974958796fa230febbaed6e59149cfeef54ff0eba1d09603dd003c93cfadaae11bf5b344)).1
private def s77 : State := .search 3835 5040 127 3
private def z77 : Certificate := (decode 4096 (inflate 81 0x7babcc335a78db1d7b2ac428ff8cf3c4ffe7cda145af98811f0ddf14c755719e507caa08603dd5e619a9ec425105584221f55c66d68dc11e77b298bed183bd0b8d4fab389ca2f65483c4e5250ac96e32c8617041e02c0c1154b1ca)).1
private def s78 : State := .search 3835 5040 97 3
private def z78 : Certificate := (decode 4096 (inflate 79 0x1edbd62a9e4bc75483fbea1dfc8d1adab66ffcb4fdbe47a212d595444ac6b7dadd3d1aab5dfd52beb72f449e9bc49f36186f7785bbf8c413d0389306c30bcd69fb7c883444ae73fe33cf18cf2d8aa7929aa0f2d117a5200fa5)).1
private def s79 : State := .power 65 84 59 1 3
private def z79 : Certificate := (decode 4096 (inflate 119 0x497553103af4b68f77474aea3a0c95aa5761d0618552d83f813347965d4aab590fb2bc3c55359163dc7fb9b79b0f272e078648f1a2d1de83c0fafdbf30f79f44bced03ffc87936a9e5f9f4789cba5d25acca4f1948e1e22b4c0f03c1e07d1f89e72f07ccab511649fd761eda7a3ab609ce16f50fc58029278c7d1a25e70c3fcec1f831703ebb)).1
private def s80 : State := .search 3965 5208 113 3
private def z80 : Certificate := (decode 4096 (inflate 74 0x22943b7f77841e8930ac2038ef26dfdd6ac8608d0a442e5b3ff9f361f7881dac8334b077b9ce7bc42a0ac09171341408041103fba544e813230b8e2f817871cb1c483ca159163dc777c83c4e36bf4697959eb04)).1
private def s81 : State := .search 3965 5208 89 3
private def z81 : Certificate := (decode 4096 (inflate 92 0x92b78794d6056e59149cfeef54ff0eb83d2781db5680f7b985df389e58aa792f1d520fef87a3e6511455239db8b7792773aa4c337d11413f9db1efb7634d0b078070b160f42a24ae73f653cf086736ad77f54ac3d01893eac356e76e2dde49daaa24b24fb753f06)).1
private def s82 : State := .power 65 84 61 1 3
private def z82 : Certificate := (decode 4096 (inflate 113 0x177d1e167b63ac2bf703e5cc02efb81741feb8edd717702b03e010460bed6e9e7846d9e0f8759c3dd08583c031e7bc0624f94fe1b133f9aa05c2e7930f25b7f41c7e92788ac5b4107903021e8741b0d82e1fdc59e13a3c0f3955a88959cb48aa41fdf50efc9754039783e1136965baa9ac86ce243f42b926907d801603ebb)).1
private def s83 : State := .search 4355 5712 103 3
private def z83 : Certificate := (decode 4096 (inflate 77 0x1e91713edd88ccde0aae23f66383cef73b7007945ad42fd6db7a9f579866a7b10944155e07ecaf0f71de4dbf270bb641101488d57b8907554156789b36060ac38ef27c18be4e65610887c298719ba9603db061b6dab32)).1
private def s84 : State := .search 4355 5712 73 3
private def z84 : Certificate := (decode 4096 (inflate 98 0x25af0b378abd08fedfaa95d8b458f6c741e9ae80f8a50c0ebdad445f47f5dc5aa792f1d520fefa877e4baa01b0f4b5a2b00691b1e16efe3b7b16550e87b6bf6c376ee4ae6c78d6535815b9601ef10a892dd3edd43af2876feef083d1261584f13ff9f36ad08c14aa085751bed6fa5)).1
private def s85 : State := .search 4615 6048 101 3
private def z85 : Certificate := (decode 4096 (inflate 82 0x3ec17eb65df14c755719e594415a1613d9e2c1dee739ef10ab580668f6ab59b0379f6c10df687effa1d60ef42e350a82acf36075596eb956b3605e1458216bfd87b88f2193233d56e372e603e298e81ab25ba24f6dafeaa61b551f32)).1
private def s86 : State := .power 65 84 71 1 3
private def z86 : Certificate := (decode 4096 (inflate 111 0x45aa90c2aa229078884059161c0c05681f6ea1eab76833f7f917785157b411e4541f063dda2a4dea21830455479ea0ade1e535815b9645273fbbd53fc3ae874258f37b6af81f86606c785bbf8edec51b6acaa22caa442f35a7edf220d112b9cf8718f9f36ad7789cce65042b84e82f091713edd86ac86085b07bb99fb6)).1
private def s87 : State := .search 4745 6216 101 3
private def z87 : Certificate := (decode 4096 (inflate 80 0xbc03ff2af713414083410ff6879b59eeee67d2b936f01b0f4b046ed04f4f69a4f25b3ff9daa15057b4d07a5aff716af303db0f2d042e7f802ea5646abdc4a2c110156b34a1594b3c3cd9f21d9c832c568a500aa568d2b1edc7)).1
private def s88 : State := .power 65 84 73 1 3
private def z88 : Certificate := (decode 4096 (inflate 103 0x4e01e60784320090a41e26145305cc3dec552bddedd41c5de1452cffa35ec80abcdfbf9e07a14ae37efc787a5581d567a9f31d7ae03c4ae6c78d6535815b964534503f3a15fad98f07b9db8b7792770f80c497c9fd20f3bdcedc5bb2332c418e827f03f65781eb3606f33547d02058841ff1d58d)).1
private def s89 : State := .search 5135 6720 97 3
private def z89 : Certificate := (decode 4096 (inflate 85 0x127579bdba838bd3eaf303db0f2d0435da3f101633f5b6c09e4b67ff380410be5f5d8f01e552f97d773baf43a2a0780c15b5349d510ada196cfc3d33ed23c0f7d9dd7a1d8a82b1d610eb0425ab2a2b531e10c83162278280160f07a5583cad7c)).1
private def s90 : State := .search 5395 7056 89 3
private def z90 : Certificate := (decode 4096 (inflate 83 0x53a80553bda2792d9ffced56582b3a693b80be9fad9700f2978eaadc310d7774a5e1754abed6ebcac5821329a2410cb688600f2c9ed0cb67f708223c78f52b6865b3f8218dbcacac5824f3756562617294302781e80ac0f6de5531d7b2a)).1
private def s91 : State := .power 65 84 89 1 3
private def z91 : Certificate := (decode 4096 (inflate 79 0x4aff10a568bf497b99c191f31b1ac5ce8175752d57d005113d0a587f600564bbb9bd0cc3dc47b042d17d772b01e58df7bab46d9f0431b78f17533af2b1603d4fa32f52db3f0f109bb1d59589866566c09e07a06c03cbaee5cc)).1
private def s92 : State := .search 65 84 101 4
private def z92 : Certificate := (decode 4096 (inflate 67 0x430abf02b0f4cebd2a9620eaa67d9e2b8058b9d5767c54299e67404ce009e9c400c79c2c49d8eac7a9587aebb3d14b6cffc634780f2a96daa568600f386740ba9567a56b9d06d52db557a55)).1
private def s93 : State := .search 65 84 83 4
private def z93 : Certificate := (decode 4096 (inflate 87 0xf22b465be6c1f4ea0400aed777466990a5d66e194e83158aeee8cce20c8ffc63401b05601e50ac5f9583e8085ec162ef1e513e07a565013d442b4f6886fbdd0bd25883aa99f678a83e425899af2b1828123cb2e01e456caacac514b00f83158fb00)).1
private def s94 : State := .search 65 84 67 4
private def z94 : Certificate := (decode 4096 (inflate 152 0xf4fc0eb1779dae60f3d2f43edd8e5c0f973afd19741f6ea1d781e99954ac83a0cb0f1638e83e00875e99d66d5c41ef5b51989e2d318af802a9ac8b1ee3fdcdbcd87939703c32478d168ef5e0ad444aea57f3b8fe560fbbd807b68cd0f6c36a9781fc01e4541f063dda29d4080163fd3bbb418be5f5dc3bdcde81b1d010ffd53a0c801e9be54637d5ccf7579866b4f1b67caa085711d070478b9cd8f7579866a7b8082ab80f5c7ec013f00)).1
private def s95 : State := .search 65 84 43 4
private def z95 : Certificate := (decode 4096 (inflate 202 0x32116c5731f6f730c60f15f3c456981e0783c0fa3f142e7d6b1e1ffe43c8680e3b087ba06300f03a1d06c38fc8e4f0a892f48f343c5fd071fa49e22b16d041e40c087a1d06c360b87f7bead2407feb603c309178a54ab3293c5dc3d9ae944f3ac170b81e11b67c03e8585bbed64fe942bcdff2926403d729f349fad977c4347e279cbc02e0785da0d042f8ce90097ec18c3683db1e4d24c807a8d0558f1a931b6783e1d670f742160f01b5665042f8ce903ca8cc4f1698c57c0154d6458f71fee6de6c3c9cb81e1923c68b477a0f03ebe0f93c4a251258abdee617ec00f9685f8fc3f06)).1
private def s96 : State := .search 56615 74664 137 3
private def z96 : Certificate := (decode 4096 (inflate 93 0x120603fcec0177cb2c6ac5bf653d13c56351b34fa8f300af2bd70f12b9b49e50b62fefcf12b9b66556c59a437272483cdd7e9f6ee2fb92b0f4ce545967bba3bdc9587a672a2bace823cd056ef8636f01d031e99c08ac3cda9e5cf28601e257be2c0021b63601efdb04)).1
private def s97 : State := .search 59995 79056 149 3
private def z97 : Certificate := (decode 4096 (inflate 83 0x453cb2e9f2e0bff2cd69f153e5fa7f7f07bcfd47b0476523e7cda13d608f4a41e2619a9ec41550575587a1cedc1ea0ab0784339af367cc8c10ce6bcd9f3240c7b6b408118dbc0740b9ef10363e0e1b6555805c10db2ab001725530dab04)).1
private def s98 : State := .search 61685 81252 149 3
private def z98 : Certificate := (decode 4096 (inflate 81 0x114fb48182e755415ad613c633ca0f8215c6741a5fda40c1752aa0aeab0cbb03799aa3f61c10f606f33547ec20ac09866a7a7a9f2b0781ee747a672a2c07b9d1e99ca8c10dc9c2ed858fb60162e0b559100f0b940558007a961eb04)).1
private def s99 : State := .search 66755 87840 139 3
private def z99 : Certificate := (decode 4096 (inflate 75 0x4b3e7cdab58e0aad13d7079dee76e3db044c52079dee76e3db042c713ed206f40783163dc77b92bb84110789e747a6704c5c53edab5583e29f6d5b020f7907dda54608680d87962b7728a58bcd10ad388020dab04)).1
private def s100 : State := .search 70135 92232 137 3
private def z100 : Certificate := (decode 4096 (inflate 78 0x27ff3e6d5a07057a584f13ff9f368564821aae603abcc3353dbb41b11c9b7e4e172780c15810faae336a7973c060b59c4f39cf789f2ae5878c603ebf3e604c2bb8ae603e28f740b9e06acb7d7f6d3893fde66587bab5df04)).1
private def s101 : State := .search 75205 98820 127 3
private def z101 : Certificate := (decode 4096 (inflate 71 0x5dfc9b7f75ab0282322912d9ffcf9b42b6410d97307c531d55c679733056048b89a0add93112ce26828188e4dbc06c36acc8ad1aa544e4f3756458f71df67325878c65b31714a2960f170303d4b1ca)).1
private def s102 : State := .search 81965 107604 109 3
private def z102 : Certificate := (decode 4096 (inflate 73 0x1528be06f3f51e6020aecb0dc695dc95cda4f0382ab88f5c0f57b89f6c0415816196dc69513b559208617048b88f740b9d556baf8f3bd94554158166c0ca1560fe25f0c10994d9560788add4b03ca331d7b04)).1
private def s103 : State := .search 85345 111996 107 3
private def z103 : Certificate := (decode 4096 (inflate 75 0x4b389f690305cf2882b52c371a57725736c07048f5cb8d2bb92b9b6660aba0fefe95c9b7dfe1505581ee3bc9b7d7e030561c77936f1ec1317c9b79ea7cb08443d1f27db03e1d15df206317530629581e7a96dab32)).1
private def s104 : State := .search 845 1098 109 4
private def z104 : Certificate := (decode 4096 (inflate 106 0x789b3606f20fb2c155eefdfd2b920f93c175b8eaaead560f8a6391f27942c2e23cc02b2c58a80ac3449e80ac078f52b6ad812c3c5c640c79f2b26c7babc1e6eac1e07acd6c301ee3e3cb2aac071fbae8e8cb177c84ac009b1ee3f655583e29636041efa07c680e3b75c5d19614655801ea597533cdf02)).1
private def s105 : State := .search 845 1098 103 4
private def z105 : Certificate := (decode 4096 (inflate 135 0x5dfc9b7f75ab028218ae714c755719e507c86085b07bbb1366c0de66a8f93c0ed6c19a00f1366c0bc2e50182eb71d55c65c208617048b89cac5f241f4095180f13f0f4ce0c568b46f2c568d5c0ad2e5533cf53e55cb6e34aee4ac3d3381410ae83e1b8dbd2d9ffcf9af781f040f5c9753eaf3086768b15ee2728addf9f87a6721301eeaf07942b2c58a80ac27f002b46a88875bcf96ed5)).1
private def s106 : State := .search 845 1098 83 4
private def z106 : Certificate := (decode 4096 (inflate 152 0x3c0f5d8c39a5dfda775faec079f99c18c6bf5dcae6c78a1ca156759a4ae6c788db5654aaa47763e3d8238a9000a5fdbb196821e6e60f844c335a799c1a08f8a427dab2a407623f4081168deee63a07716e1ecc91548f2d8b945917fadbd9ad3c6d9fda2b9ce838cf2d8a8b0456520f130cd69e2b008215ca74103db0c1f3e6d0a2d45823d290789866b4f158341129481e50edfdd63c0e0afc3f9dcfcaa5877b9db89640a08f8a41f95b45)).1
private def s107 : State := .search 845 1098 71 4
private def z107 : Certificate := (decode 4096 (inflate 120 0x974ae632eb816ddeee94c5a4f8d36cd21bd867c08aceba0c37b0cf909795fc03fc1192fb5baf0f1f9ec46606b46fb7506cf9e58af85957f00f12b9b1e1ef3755a9669e5974dd56c59a17e0ab1e34b83c79761e22b757f5221115b1aacbb34ab421ef285c37f7e1ee76e2587ae0b9f0cdeb7f758eaab5866681ec0de7ea3ca2c10f3731fcc8b344)).1
private def s108 : State := .search 845 1098 53 4
private def z108 : Certificate := (decode 4096 (inflate 93 0x78b8d2a276a3db7a150574586263ca5e3aab8cafbd4eabf5d8020f4658b9d3caa6799e7d057d3f5b6cfb3d2f1c876fd84f8f7ae1e20eaa5e37f481e999554d48dbc9efaf57eb6771752dabf81383cb9e14b007d00c6de59b65d53e82af337979d5a5f52859f18fb00)).1
private def s109 : State := .power 5 6 13 1 4
private def z109 : Certificate := (decode 4096 (inflate 135 0x4d51f3693b72698a7a4d24eb9e34ba88836aa3e5468fe378f12bba95c57413f954ac8f5dc5a0f13ede62492eb72a964479a0f360b823cd2a915832707eeeacca4f03cc02c90f34974ba4ac173cdd56d03fefe596eaa728e80f7dac9fb0688958d7fc8fc832ce8a407a36cf07cba885b19d2079d1aad1f247891db208ae1fbba5f6a07c26520fe5c8c3de0821f91f411fca8e9733e955eebb)).1
private def s110 : State := .search 1955 2592 439 3
private def z110 : Certificate := (decode 4096 (inflate 95 0x4e70b7a87e2c01493c3de7d6be7ce9e1848bc52a4c173cded601c2dea1f8b001e3150382ac2208170b9e4c3c9680e330ae0cc4f1698c57c01332ae20780fbf552ba1ea35ac00f0c245e280177f68b1f8930f25bab603c21f8bc02c07954a0418c149ba9607946603d4dfda)).1
private def s111 : State := .search 1955 2592 397 3
private def z111 : Certificate := (decode 4096 (inflate 103 0x48e6d53cbf3e8f13974ba4b5994d00ab5a2b01e39ff9d3c309178a54ab3293c4220eaab6ac3a13f9aa05c2e7930f25b7f41c7e9278e3c44b1dfa84e9e1848bc52a559949e301125849754039783e1136965bb4503893027f3540b85cf261e4b6fe838fd00ab119365f9f4789cba5d72892b0fb21)).1
private def s112 : State := .search 1955 2592 367 3
private def z112 : Certificate := (decode 4096 (inflate 94 0x1f47c26b6a3313c5a6315f0055359163dc7e27278979e99e2af423fb7eaa5762d163db1d07a6ba0f6655a2c423ab609ce16f50fc58029278c7cbae2f0e3d68b17aa7f875d0e84b01ee80845dedd1b67d02435a406135b51989e2d318af802a9ac8b1ee3f7690d690fa5)).1
private def s113 : State := .search 1955 2592 347 3
private def z113 : Certificate := (decode 4096 (inflate 86 0x2a519bd53fc3ae8742580f740422ef6e8db3ed40f93c0625e7163fced62f37fe74f0c245e2952acca4f1770f66ac712892bc6734f7d43bf25d500e5e0f844da596eaa6b21a0361e97e880b378abd08fedfaa95d8b458f6c741e9ae80fbafd0c345)).1
private def s114 : State := .search 1955 2592 313 3
private def z114 : Certificate := (decode 4096 (inflate 93 0x1705827385bd43f1600a49e31f2eb8de7a355e5568aea5a41e0f15e847f6fd54aec5a2c7b63a0f4d7407c52867a894495e8b9a5fe4ddf92ea8072f07c226d2cb7553590d01c7479b08979d78ff3b45bcdff9d3c309178a54ab3293c5dc3d9a865d7e85c73d04fb02)).1
private def s115 : State := .search 1955 2592 281 3
private def z115 : Certificate := (decode 4096 (inflate 109 0x1e8742580f740422ef6e8db3ed40f84ca41f08a0402b4bb3faef9f4789cba5d25acca4f1948e1e22b4c0f592b4eb3faec02e1c2dea1f8b00524f18f975c6f3d1aac3af95a5e9fd7600b04e70b7a87e2c01493c63e5d71bcf46aa1ee5568b057a0cdaa797e7d1e272e97496b3293c65238788a83fe8662fbb9bf02)).1
private def s116 : State := .search 1955 2592 251 3
private def z116 : Certificate := (decode 4096 (inflate 112 0x1c7fb9b79b0f272e07864b9504750ffd6de1e458f71fee6de6c3c9cb81e0f0a2c45d83ff5b1d071fa49e22b16d041e40c087a1d072f90c44ba83a44da596eaa6b21a038ec21ee818c03e59328896807488a54ab3293c5dc3d9ae944f3ac1754fa24df5fb750f261e4b6fe838fd24f1158b6820f2060541556d593bfb3a5)).1
private def s117 : State := .search 2465 3240 131 3
private def z117 : Certificate := (decode 4096 (inflate 73 0x1e91713edd88ccde0aae23e1986de1e77b9db8964aa086cb99e2e34aee4ae6d99e087acd81bc83eed00821bf936fc9c2e89042c713407a9f2ae59f3b56aeb2deb7d7e50ac96e337db33db7a02acb7c00c1ca)).1
private def s118 : State := .search 2465 3240 101 3
private def z118 : Certificate := (decode 4096 (inflate 79 0x4e27962a9e4bc75483fbea01e079eadafdb0bc363c2ddfc76f629cbbe55112baaff8c07869fb7c8a8c8622785faee19cdab5dfd52beb0f2d9117e521e10ce6d5aefea95805df008895967418743eab8cf2d8aa73ee0b1fb3a5)).1
private def s119 : State := .search 2465 3240 79 3
private def z119 : Certificate := (decode 4096 (inflate 114 0x2e171ca4f1948e1e22b4c0f03c1e07d1f89e72f00b81e181c978e49f843a0e5f168d4224f0a8944a24e10ff657ae3d500e5e0f844da596eaa6b21a038ec21ee818c03c0e8741b0e3f23b4b9d0192f9ec22512892b55734784236f62f37fe74f0c245e2952acca4f177b2c4a24af71cd0f1dbe47a3ab60cade2036d569dfb396)).1
private def s120 : State := .search 71485 94068 137 3
private def z120 : Certificate := (decode 4096 (inflate 88 0xf606f33547c9f82a7eca3fe7cda15120869b9d4a2f81bccd53d0182b32c3c9b7e4e172780c15810faae336a7973c060b59c4f39cf789f2ae5878c66d68132301ee3b13b571f679ab94a18107bc83f32c085c6b1b361e514c6c099954b00fb81581fda)).1
private def s121 : State := .search 2635 3456 109 3
private def z121 : Certificate := (decode 4096 (inflate 73 0x78e51958877b9bcf171a5772561e99c0a085741d04f71dba9701eee6f57b89f6c04158161004568cb3c4d9b0333c403cad5ee2728ad5e8763e6ede96cfc3d3390c707909cb185c71780ab01f725583cdf32)).1
private def s122 : State := .search 2635 3456 83 3
private def z122 : Certificate := (decode 4096 (inflate 89 0x11483c4fb7c8f45a7733e892b5af8667c37bbc2ddfc7db112eb3f818a5c27fe478a5fdbb1a68587a24fcb0c5a88987f3b7f74aee4ae6c78a1cded6517eb65df16a215c47fc6f0f3bdcedc5bb57c123d70f6c75e954acc3a09eeaf30cd69ef9043a5ccfb06)).1
private def s123 : State := .search 2635 3456 67 3
private def z123 : Certificate := (decode 4096 (inflate 115 0x3cd9f6a07c26520fe5c8c3d16b4b8d9e0f1e01d06c09874e71318d0781e0f8456272e36050ac911fa1851ffc63c73ff3a786122f14a95665278bb87b35d289e7582e1703c236cf07c3a63c7ad444ae257f3b63162f37fe74f0c245e2952acca4f1770f66ba513a04cbe85674d20f18fe9f5e9366f157a115b9740edac01fb753f00)).1
private def s124 : State := .search 81685 107244 109 3
private def z124 : Certificate := (decode 4096 (inflate 70 0x7943b7f758f0382adc3fa4e4dbfbacf90c11514800583bdce73de215055701eb960ef6531706c477e7ff3b551a0ab0b8d2a2740821622dde85f1f470898665603ca187b6d6e99c0106c7ea0f57b04)).1
private def s125 : State := .search 3145 4104 89 3
private def z125 : Certificate := (decode 4096 (inflate 62 0x2bf0cc3dc60ab0cdeeb0f2563af6087eb45be77ec942b20fa10f4de33a1b616d9f678ae01590ca7502049ed0db3e14e8315a747973fe8f00fba965c03ca29801f7540510c7a5)).1
private def s126 : State := .search 3145 4104 67 3
private def z126 : Certificate := (decode 4096 (inflate 89 0x38cd2a27279baac62fd6db7879dee76e2ddab82ae43eddaadc695ec82bc2c35ee2682b76c821701eeed35c69510554157f9bab59b037907d96d67bae46abd0ec7dac36f737e1ee32060ba955057d4d20fc5abc1d55c157fcb432d9f8f608574bbb98f96)).1
private def s127 : State := .search 116365 151956 71 3
private def z127 : Certificate := (decode 4096 (inflate 74 0x2efe4dbfbb199bc1589613c5c695dc9587a6702821641fc09e4b67ff3b55960abdcdceebdc4a2c11eb418661ee37282bca681e926403d3e58c7ab130d5ac5df3bf67321dee63f303d4c7bc0d810ea29601f32)).1
private def s128 : State := .power 85 108 37 1 3
private def z128 : Certificate := (decode 4096 (inflate 92 0xbadcfa4876b2c85e77bb9bda78dca64f3e66d864b89e76e2dd8082b4ac23f8015d9ebb3c48ac5e6ffce9e1848bc52a559949e2ee1ecd74a2740997d0bea7e1c7a665775d074fdbe47a38f11392fd77cd7bed98afd6db7b35a7edf220d112db3ddcc7ce1599ebb)).1
private def s129 : State := .search 3485 4536 73 3
private def z129 : Certificate := (decode 4096 (inflate 65 0x1f9ab50e0abfe37e6ad15822e682f0dd61f56ab69f664d24f731e7cb5e303f5358e398e5fb2f016352f0df18750036ac0b17105ec013d0ba0154b10ba337a194658bbcf4ac83d113d6c)).1
private def s130 : State := .search 3485 4536 53 3
private def z130 : Certificate := (decode 4096 (inflate 97 0x12d0f46a857c342fd776feef0b776793c07ced99a3c245c4d0503b45b07bb9bd4fabcc3353d884a20aaf03bdcc2ef8a63aab8c07d7e15055c07dbabca5e3aab8c07d7e07056f4d2775e874541e55c435ddcde3c643934682baa6907d0cb67fda62ff1bd0cc3dc5eb04309f9db45)).1
private def s131 : State := .search 142885 186084 53 3
private def z131 : Certificate := (decode 4096 (inflate 92 0xa4e9e36c79f2accb347baf31d55c67965d7c821cae67b8ef26df939241e510564584013c96cffe740804111b4183f16aef58215d2eee67ecabd0e7ac10b85f5d807514c784320899a0bc3754ea04a9534195d9ed8568a41c1f06f8434aa56882a962e7558f57b32)).1
private def s132 : State := .search 3655 4752 71 3
private def z132 : Certificate := (decode 4096 (inflate 64 0x9c6ca2782991653ebb3c7e6843d993a7f92fd97b26eaf27fca57678aead6bc6974aecfc74f65e750d951581fa9787a51fa9787a501ba8349a1740801603cf75533e4eac7badd7b02)).1
private def s133 : State := .search 3655 4752 47 3
private def z133 : Certificate := (decode 4096 (inflate 95 0x1edb759d342c1e01c2c5ba3a3a3e135b0967c02b45f37bba5343b7e4e490780c1585611e77b9db8b74427d055e87f490eb077a171a85415679bc8726de0f834115b41c8726df75c40dddcdee2d5e9b9c823d6830cb3d2cf133991582eee6f432cf4b3c3de0aaf67b753f06)).1
private def s134 : State := .power 85 108 43 2 3
private def z134 : Certificate := (decode 4096 (inflate 80 0xbb1eeb17787b0379fa8f24f0a82b4ac310aadc69513b559310f77737b21c9b783e0d0456d060fa196cffb4c5a0fe6ad339936683f9ab3de7cab19bdcc2e397ecbc0584faef9fae943021b104f4296110bc2a98ebd33ade7cab)).1
private def s135 : State := .search 3995 5184 61 3
private def z135 : Certificate := (decode 4096 (inflate 65 0x1d47158f3e559cf0ccfd96067cae67b7747a9ac71cc5689cea271ab7c4d2a3fd95347f9aa98f81a341a849332aca8d6ef88363c9a17642cb8e5f27c6f3def8d0f4ae0c817533cb7a5)).1
private def s136 : State := .power 85 108 47 1 3
private def z136 : Certificate := (decode 4096 (inflate 106 0x2583ca5e3aab8c0783e0d042b9dddcc75ec7ab16084b5608713f3b5df8cac4c2e53e7e4d03d2bb3c5756ae27e92110d88205d5286c4d2a1ae942ad475c9cea206c170b9ef1016049d57e92c4fcf171a544e4f01b58eeb956b3605e1458216bfd2bb3d2cf0f367f690afb5ba7a49900f5ca7cab79bdcdf7d)).1
private def s137 : State := .power 85 108 53 1 3
private def z137 : Certificate := (decode 4096 (inflate 98 0xf1509203fc0f1fe6aa63995b7183d3f9ade206b4e30f2a365560f32bfa0f5c10ead754296149dd7e26ebee3542480f952c78718d4bc3d25723bba33979d5f0ac4777786167b6f4a166de1e4e63d6c2c4fc1fed2dc6646f781b0e2f752c43d1f002b03c7a563c3d4ac1e58ba9bdb6)).1
private def s138 : State := .search 85 108 61 4
private def z138 : Certificate := (decode 4096 (inflate 49 0x12d79b3e0058d175078f52b5d6383c99954ad53ba96344aa56b8d9f46584ccb1332c3de02ac078f4b2ed752c5ceab93b3cde6f2aa79ed44)).1
private def s139 : State := .search 85 108 41 4
private def z139 : Certificate := (decode 4096 (inflate 113 0x1276f1e57eaa56b83aaf087a3e9c1e8b643bf25600f665113fabff91707fa3ab609ce16f50fc58029278c7cbae2f0b67d0ae89a417daa571fa1deaaf61bc21b4785db0c1680f4fec6ac3c3cd9f009351962ef8015a1b4785db0c07e76c7aa32781ac38d2d87af60056a9dd4b1a24f5f71d015842d54b173af4aa636f4055b45)).1
private def s140 : State := .search 85 108 23 4
private def z140 : Certificate := (decode 4096 (inflate 139 0xf2615dbcd359e555d8ffd6c360b85c0f08aca8b253a451f24781e481ab322b191febb06bf7b4f4a41e6300f1eb85c6d53807ddd9fa32adbb343c5363fbe34afd760086736ac3d821dee61eb7f75ab0466520bed59515c8eee6f3c8fe5550bed6ebd4f54fa10883f305b341e7dbb11955415fd61c0de7ea3cd8704cfd9aae33cb2ea2c10eb73e27dbb1a582212907f9097d7ced72be9767d6c1f8fb00)).1
private def s141 : State := .search 41905 55260 173 3
private def z141 : Certificate := (decode 4096 (inflate 71 0x633cb6286402085b67f0319e5b1502010435dcebf9ad3c6d8f0a82b039db8b751a0b29f2d89eb881e7965c7a9f2b00e81dc4b07b322c0021bd86ac85010c9b5963313a29622a07c6c528926561e99fda)).1
private def s142 : State := .search 44795 58944 149 3
private def z142 : Certificate := (decode 4096 (inflate 75 0x54a2f81bcfd6118fe541131481e77b9db8b75ca6f05580f2876feec66076b967cf9b56b2c16b2deb7e4e4907557065b8cda9e5cf0561c76276a3db7a6eb0c66d681212c07b3564aa87aea561e03eea8099954c1ca)).1
private def s143 : State := .search 53465 69996 83 3
private def z143 : Certificate := (decode 4096 (inflate 83 0x5330379fac231e7b63c496e1fdf9eeaf30cd69def3782ba2c31aaf711ee81dcc2a0aee9a643936f07c1a08ada0c3ac1de85d8e0ab9cd87b8b57a6e72086db41e321c9b8410b1c5abf28ac00a59e2d91c96d14ac1e07d00aa603db7ba9ca)).1
private def s144 : State := .search 59245 77364 71 3
private def z144 : Certificate := (decode 4096 (inflate 76 0xf1eeaf30cd69f453782ac43edd5eb8245c4d056e192182192e61e87583bd0b8d42a0aaf37e930f71a55d6087db44f78b1f903560869b45be775e991624990d5ca6b0f743ca159678ad97ef4c7bc0d810ea29601f32)).1
private def s145 : State := .search 62135 81048 61 3
private def z145 : Certificate := (decode 4096 (inflate 94 0x3c7b8ef7257363c6b29ac0add1bcee99a53eaf30cd69ef9043a5ce2155b8d2bb96582b79fadb61c5e9f57985768b042badfd6de3c643934682acb378cac58212d5821c6d1a9ac4c0f53e5df1a2907a63de50acd96f8c6de3c03fdbf0fc4298e81752a9600f2a96dab2a)).1
private def s146 : State := .search 67915 88416 53 3
private def z146 : Certificate := (decode 4096 (inflate 85 0x1ee76e2dde49dcea930cdf444ff73efcffe7cdab666d6a17eb6dbd5ee27db0105605847958b042653708216cbebbbb5eead66b5a2dee6ffcd5a36cf8215dcfeb97ecbd9375793dba8397ecae537584ae63806041e17018ccccad10552cdab2a)).1
private def s147 : State := .search 1445 1842 59 4
private def z147 : Certificate := (decode 4096 (inflate 83 0x1ed8f26927b9bd3755a4f0d19cbbcd82ea942cb8d53cbcce045b8ce5ed88363c9a02ac0f1ebef0a56b8dbc3c9cea398c3ecaf2a3408316e3323c1418ad2ea32c0f4b1756343d531e514c3188047158f780ac079332aa1d6eaa583d4df00)).1
private def s148 : State := .search 1445 1842 43 4
private def z148 : Certificate := (decode 4096 (inflate 100 0xa931ef0aa5b1f5b72983f5e93339918c3eee8cde7eb08c7f4faf278544958177b9ddd4aa6cd722b7543ba980f531b7b432d9f879eeaae0abdbabd77deead66b5a2f0ccfd4d61ee879f2b49ff29cea2712a44bed6ebc9cea2712a2d87d772cd4bde06ac0f4ae4f0a604368cacc02ac3f00)).1
private def s149 : State := .search 1445 1842 37 4
private def z149 : Certificate := (decode 4096 (inflate 103 0x45360f5c337a11e3aa41cf5057e0ffe515b7792773aa4c326504733f9dae0d8f0b77f11ec44d4bf5d878f71dee4ae6c78d6535815ba379dd2fd6d3f60c6aa09e304552f8f9d98e4787ae9bbf8edfc104773f9dae367cf2c553c978ea9073d79c6b34917cf9b56bbfa8f5125689f0d453e3ed6ed5)).1
private def s150 : State := .search 1445 1842 29 4
private def z150 : Certificate := (decode 4096 (inflate 165 0xf0dd001ec1e03df410ff3b4b6172edb081fe760f790796c3007f8078a6f087b3234afd761eab5dfd93e57b5eb9f58445657da392fd76007869fb746b589669f6ec69a67da2b82df6b27ec0208997dadd7a9ea4bc27a0f831d43eee67e6249e93307dddc2ddc25ab322fbbfd7c2dd9e5ceaa82ad5bfa4ec69a160ffc2f6010438afd7600c6796c553785aa6fc173e19bd6feef083dab82ac53edd40b8dbd6feef087b32823929143b7f77843d99410d37301bd6085d0faec3e55)).1
private def s151 : State := .search 24565 31320 59 4
private def z151 : Certificate := (decode 4096 (inflate 66 0xf10da32aca75ca863547868c8f2c6ac1e68a02ac0f5c10eacb2ac31c8f8015d0eee8f8f24f0161c5e8856972a986d6f69831d01583cd9e552b03c7a56a0154b01ed830db6d52c500df00)).1
private def s152 : State := .search 24565 31320 41 4
private def z152 : Certificate := (decode 4096 (inflate 84 0xbbe441e603d37a6ef9eca3c3d743c3dd699b078f4b69f5d83e546ca09e1ee8758bbcd3683db79582fdfcccb29f5df3e02c07a99e50ab00bbceb687bad3361e0f1edbd7d69e198f2680b12699580abd1edd41c7e008367954c6de81ab0fb00)).1
private def s153 : State := .search 2185 2880 179 3
private def z153 : Certificate := (decode 4096 (inflate 75 0xf03dcedc5bbc83c07ccb1114fb7634d0b0780dab2ac446af3f58463cf6c3d2e23b92b9b1e2873d857079b56bbdd608601e7d6118fa2410b00086f623337558020f13c57ea780f8323e6d6358430aa5893b3cdf04)).1
private def s154 : State := .search 2185 2880 139 3
private def z154 : Certificate := (decode 4096 (inflate 91 0xf22b6ef24ee7549e945aa20fe85b5564d9a0f1e1a7edf233b1ff4c44be2f773783d1aab5dfd52beb72e67028895c9741cd69fb7c83cb9e07125817f7f07bcfd6118fe980e330a892f53fa48a7dbb1a68583c03850f516225c67f02619ad3f6f310bd879c3f21)).1
private def s155 : State := .search 2185 2880 109 3
private def z155 : Certificate := (decode 4096 (inflate 123 0x1efc3ae8742580f740422ef6e8db3ed40f84ca41fcb9187a2d6971b3c1e3c03a0d81075544a2512712ffe478a877e4baa01cbc1f089b4b2dd54d6434071d843dd031807f3e036d892b0e7349774faf49b378abd08fedfa36d590d68be07fe37a4119c978ea907f7d43bf25d54e2055a3fafd761e3dd674d0b078070b16e8e8e8f84d6d02b4572dbed6fa5)).1
private def s156 : State := .search 2185 2880 101 3
private def z156 : Certificate := (decode 4096 (inflate 112 0x8d0f34107903021e8741b0d82e1fdc59e13a3c0f25b8cddcc67a00eabc21e9e855b624ed0fbdcde1e97496b3293c65238788ad303c0f0781f47e279cbc02e07860725e3927e10e8397dd623f45c0fddd178600e5e0f844da596eaa6b21a038ec21ee818c03c0e8741b0e3f23b4b9d0192f99e2773ab6447e8706fbb9be55)).1
private def s157 : State := .search 2755 3600 97 3
private def z157 : Certificate := (decode 4096 (inflate 74 0x25787b88f6085a2faee1967a5e395505714d249908b728ad24c807ae53e58bbe775e0f728cebcac4c2e53758b9d015699c84df3bc0ca3ef4c7843242563c64332c0873dd0f0358439ee8781ac00eac7aa79ed6c)).1
private def s158 : State := .search 2755 3600 71 3
private def z158 : Certificate := (decode 4096 (inflate 86 0x25d81bcdf0b44f77378f14bfb7634d0b07c44c3731e77a171a9f3b2c23cef73b716ebb4ca08e8a44d8f757981edbd0568586bdc4fb5ca0705705861d60ef415dd34ab59b0379b24113b41ac58213297ac10be5f5dceebd0e8a81e03056d4d0fb06)).1
private def s159 : State := .search 2755 3600 53 3
private def z159 : Certificate := (decode 4096 (inflate 93 0x149c91e3df848cc381e07c5c529ac0d94eafc1e87550791b61b1d03183c4975a789c49e1512894495a297f9d8792beb72e7f7e9b54f2fcfa3c4e5d2ea344a24ca1fb757ae3def23d1d5b04e63d79b2568aefba0e6ae50a60d8719e5b154f25e39cbaa151267584fb00)).1
private def s160 : State := .search 79895 104520 79 3
private def z160 : Certificate := (decode 4096 (inflate 86 0x27ff3e6d5aee3d99410b28fe048b89f6ec35643042d83fd717a7d5e619ab942a0aad77eff21c9b7d8e0ab1cd8f2b16084ca68d055d66e1987b88f21855c415ddd19e2c7e40d59915a775e87728b1c58ff80b00394dd4c0f743c0586de59b6dab32)).1
private def s161 : State := .search 2945 3840 83 3
private def z161 : Certificate := (decode 4096 (inflate 73 0x16f9dd783c7a82b09fadb67ecabc1e7ac11f34195d9e2a07bc4f961bac3ead575f8653a429e927b9ab022c4901fed2db3ecef781ca5e01eb2b3ecef7db4383d016f1e01f002c3c2e0563c03e0061758f4df02)).1
private def s162 : State := .search 2945 3840 61 3
private def z162 : Certificate := (decode 4096 (inflate 100 0xafe06f3354f4f956a97eb65c789e76e2dde41e1ea24b84fb750ebc0f59b0379bac11c1483dc77936fc9c2e4f0382ae03edd41c5e9f5798575ef0a82acf370eb077b28bd83410f7688d57b88f743c2a0ab9cdf16af303db7a03c137b763878c845b44aa82bc9fadb67d9e978eb592fb396)).1
private def s163 : State := .search 91295 119160 67 3
private def z163 : Certificate := (decode 4096 (inflate 87 0x4e389f6ec699ef3ee0b1fb2bd7048b89a0adc3243042f03ddd17a7d5e615dbce0a0504305cc003ca5e3aab10bc4060ac69a41f8b5783aab82af6ec721987b8c15619b8a41f8ade9baae5787ccac5df3bbb408ac3cac590c6c084e58ac0099954b1c7)).1
private def s164 : State := .power 95 120 31 1 3
private def z164 : Certificate := (decode 4096 (inflate 105 0x7b8fd00aa6c7dadd1e1ed8f0b7706822e9fced77f77841e03ca20ab42fb750eeabe99fe41ee842c1e01c2cac003c7864a12c74043d1f2e8d57ba1549aa3c3c3dad444d42fe1bbfd52beb72e7f7e9b54f2fcfa3f82b4720fbb98ebd8f79756b74fb75781ee76e2dde49dcea8100889cee67d2a95c9ebb)).1
private def s165 : State := .search 3515 4560 61 3
private def z165 : Certificate := (decode 4096 (inflate 71 0x6a6b1303d4f977c695d9e2a075ecc8cd688b4f67527942bd1edd5e4e75138d5adb8d47dd01e50ab51e1b547973ca165c6a3eeb00aba3eeb00ab9603eed0633a3e6bfa0f07a8df70f500aa560796db7a5)).1
private def s166 : State := .search 3515 4560 41 3
private def z166 : Certificate := (decode 4096 (inflate 100 0x1e56e59149cfeef54ff0eba1d09603dd01088441d5512f39a1fe76a1cf614b007bdcdf3cb154f25e3aa41fdf500f03e81328895837fcd3633cb62b2410ae93e1c63e7cdab5de21126e586474bc755719758217bfd87b8d2aed00c40dddd2983e865b158217d3ebb9ee865bca371f9db45)).1
private def s167 : State := .search 3895 5040 53 3
private def z167 : Certificate := (decode 4096 (inflate 77 0x15267ecb033e5733dbabc9ee841f322f27d761ea86ba50ad47fca93ba00baa50ae47b764d9779b3e42643f3b5c7aa86c84f1680f4fc1f768115aa797e645a379637c3a6700930f28a8f90670b03c7a965c6d52cbbcdf02)).1
private def s168 : State := .power 95 120 41 1 3
private def z168 : Certificate := (decode 4096 (inflate 108 0xfc2f4ad22844c335a78dca64f37b5ac5fad970c60f171a544ec76b6de1a3324c80f6645d4faec3d509203fc06c3f3b5ce9ecbceaf85d0faee2951a04091f4799c1a4c3cb1ac24eb07aaf6426f1e77b9db8b74427d05665843d66c0de7ea3cccdacc2fd6cb82ad66c0bc28b042d7f8f190e483f616b75e19d4ab)).1
private def s169 : State := .search 4085 5280 47 3
private def z169 : Certificate := (decode 4096 (inflate 81 0x138b3d2f1c9eb5b2dee6fd95783d2782b8a6922d4d638e62b44e75138d5be268f75e5461be950bed6ebca8c36e5cc21e19bc3ccade36c837b9be4baa90a0683531e514ad53b940562e367dc0ad3f80185ce9eea4273861763d57b02)).1
private def s170 : State := .power 95 120 47 1 3
private def z170 : Certificate := (decode 4096 (inflate 78 0x2a4de1e4e751cc61e1a333f0f6d8eedd5e4361cf7db45360b171b54c6d6b2556a10bc02bc1edd5eb8f550d909683ebb9c6391f025dbba333fb2b75ee618f4272c561e48879658e87a8cac915cba9276f0f4ac3d33ab5d58d)).1
private def s171 : State := .search 95 120 53 4
private def z171 : Certificate := (decode 4096 (inflate 41 0x783c42ee50197ec1607a6f5f65c7b63af6005b8ce8a152fd82c63d465581d5aed752a9603d33fdd66d63d2dd7a55)).1
private def s172 : State := .search 95 120 37 4
private def z172 : Certificate := (decode 4096 (inflate 144 0xbbe419c2cbbcf10b0780f4a5b03ff19e78c6796c553786ae0afab08f2ad66c0de7db042eff83d07d0cb67fda62bed6ebc83e865b8a9f2bd9fa40f4aecf15d5ab89fa4844362081754a1b134a86ba50ab51d7273a881b05c2e7bc405812755f80ac9f6b07d8ebd2cc7ab16084b1d55055e66e11f987de26eb9e3497550d909e0fced779e2a10bb61683ebb8a4258ffac740560f367954ac0f2db5604af6b0fc3f00)).1
private def s173 : State := .search 95 120 23 4
private def z173 : Certificate := (decode 4096 (inflate 127 0x41f432dd120db6efe00f28cb16ffc9e1b05b37dba81dc01e14ad6be199f3cb1ab9af5cadc320c5e57f02b70c8132a90009ed8d560083d1962ef2cbb395884bbb99e0fafdbf3124f1f8a471b605b2226e17bed68fe552b49eddaae08aacb7737a4adec96b29ac093c156cdff95e7eb08c7ef3016b22bf5b6c36f66b4fdb8d4a2d6d99a0fe14b93eb69fa8b7733d8f9c)).1
private def s174 : State := .search 52345 68580 97 3
private def z174 : Certificate := (decode 4096 (inflate 77 0x177c531d55c679733057858695c9b7e4e176c822029156b3606f20fb2dacf75c9e4b67ff3b55960abdcdc6abdc47ba1e15056b4d38b57981edbd01b5800f1609e4a157d0b34a1871d8b590c07b8fd8d57382b0f4df32)).1
private def s175 : State := .search 55955 73152 73 3
private def z175 : Certificate := (decode 4096 (inflate 83 0x77b9db8b779078f588b129078b8d2bb92b9b6660aba0fe926c7babcc2bb79c140a0860b9802792d9ffccf163b5a6eb907e2d5e0eaae0abf497bab59ad61ed0cb7449e82ac5ce80ab50e7cc74055b15285846b03286007aec552b03cadca)).1
private def s176 : State := .search 66785 86868 47 3
private def z176 : Certificate := (decode 4096 (inflate 88 0x7baf21bc8ceb1d7b2182340febbe27dbb1a68583c7b1138dcc3d56b3606f3ed821bcfced7055acd8178516085aff07a0fa196cffb4c5fe46649901ecc8ba9f5d9e3f342f0158cfeb63c9a480f1e6ad63c607ea5e1e9406eac6abafd00ac3d758f57b32)).1
private def s177 : State := .power 1805 2286 41 1 3
private def z177 : Certificate := (decode 4096 (inflate 83 0x3eef656f1e29bc2ddfc76f2ea2444b46f7733f89f6ec69a161e892dc3fa4e2d5e610c80410ae37774661967a5d02646e3f3b5c3a8e2b7a7cac67e9211f999c84be1f5d8f2a35bf49643ebb3c542174081162110db1aaf9f0160baf32ab)).1
private def s178 : State := .search 1805 2286 47 4
private def z178 : Certificate := (decode 4096 (inflate 81 0x394d10ac3c786ea9d40952a786e3d543642917dadd7ae3d549e06ad07e924b170f59557258bd15787973df40eacb6205d51f92c5ecab73eb6e333f83162163ca2165de3d2c3d57b002c48a4ade80ac5cead752b5c6cf2db54df00)).1
private def s179 : State := .search 1805 2286 31 4
private def z179 : Certificate := (decode 4096 (inflate 128 0xf64680552b2bd77206f52667003327ddcde784afac3c93c15c43fd2796c553c978ea90780c49745ff9606f3f58463fa775889b6e61fcb22fd717c8d95647d6db797e5747aec3e8f0f4431a3cb077b9db8ccc15a161c6562c1096ac114bc373c9a49ee6f4dd5a4f6eaf5c72fd9780b09f5d87a7fa97bca179c6a9e5def286f0f32b78852c0f18a552c280636ac853f00)).1
private def s180 : State := .search 1805 2286 23 4
private def z180 : Certificate := (decode 4096 (inflate 109 0x1148d57a1d158d465680fc33600f410f4bafaed9a03e780ff69857ebb875372c63c4c055936a32ac1e3d2c3d53d125f66f23b05d9f5b2ef0f74fae7a82acc1ef737ddfd52ba9305d501b59f6699295cd8f1aca6b02b72cb844525483c633cb62a9e4bc745889cee60fe27dbb1a6859ea7d6b58cd07f2175bb9be55)).1
private def s181 : State := .search 34295 43440 43 4
private def z181 : Certificate := (decode 4096 (inflate 98 0x3c0fa0396827886d195653eca3c1f76801584fc0a842991349fdd4b10967c00b03c3d2ac1e58be1824782802a6823ccac2965c6a9c8ec868b407a7fed47c3a885687510b03d33c0d58018f4259f062b3bd760f92c5ec860915c0ac3c7a98dad45300f245638e95a8cc07aaf4ad45)).1
private def s182 : State := .power 5 6 19 3 4
private def z182 : Certificate := (decode 4096 (inflate 81 0x3c7aa78792292c5f00f57b9be41199f87a50b13eb61eebca1879ec97774be805b4faee34aa664d0f18a5584eb9332c1ef32ab63e92110d3d2bd9edd41b3e80554cd0693332a95d8feb8bdd5a34187a3e00569751106d547ca97d8d)).1
private def s183 : State := .search 3335 4320 59 3
private def z183 : Certificate := (decode 4096 (inflate 72 0xa94bf657699325f6b747ea6b0f79f311fadbd559ef85763bb9bd49dd7e17b2a2d87d760fa3eea42e17dadd795186dcb9843c34664782812f2a327db03e110db2ab2a365581e266554f5c9560f2c3d4c7a5)).1
private def s184 : State := .search 3335 4320 41 3
private def z184 : Certificate := (decode 4096 (inflate 83 0x42ec553785aa0aba6ffca3556bbfaa57d6e5e897b218895d96fb5ba3e1bdde16fb1073e1b8dbd6feef0b76558895d27fc679e2e34aee4ac3cf7944155a077b9be95c9b7e4def0382adf3776bdd5acd6b45f657907e2c7c7b0430da0fb00)).1
private def s185 : State := .search 96715 125424 41 3
private def z185 : Certificate := (decode 4096 (inflate 84 0x9c7aa575260baa0ab107bdcde7895cd8f1aca6b02b72c1ec4515487baf31d55c6796c5c7821cae70ec87243caa82ab55fa4d4d62607a9f2b19edd5e3c375873d4f9a93479eaa63995723fe53fd4db0ad47dd48506c793514b03ca331d7b2a)).1
private def s186 : State := .search 3565 4608 47 3
private def z186 : Certificate := (decode 4096 (inflate 89 0x18f562c10967f69cafb5baf20fc58f8f0f505570bf4949dd53a545613bbb55677bcdd5e8f6ed56a10bc02bc1edd5eb8f550d909683ebb0f4fe6abd8115c0eee679e2a1338130683531e514ad53b940562e367dc0ad3f80185ce9eea4273861763d57b02)).1
private def s187 : State := .power 115 144 31 2 3
private def z187 : Certificate := (decode 4096 (inflate 89 0x15267c2632c781ab0f12ba933e425e23ff34d8cf2d8aa6f0b579d92fd6db0dbc3cef73b711a945acc2fd6cb9d0156b344e89042d97d7736dd61f56ab69e199f0886c4106d590b45f6b75e5461bbe2ba1ddd199f83f7c8f874ce0126b97503c7a563de6eab)).1
private def s188 : State := .search 4255 5472 41 3
private def z188 : Certificate := (decode 4096 (inflate 73 0x138d4d61ee879f2b49edd5e1e3f30f5eca8ac277737aa12407f80d968a84901f2a3a5a2163ccade36c837b9be4baa90a0786ef3c42c793380158debbc8e3a06f57b985c6cfd82b5c6cfd82b27b7d0f500aded)).1
private def s189 : State := .power 115 144 41 1 3
private def z189 : Certificate := (decode 4096 (inflate 73 0xfb92dd79228443700b0e31edbc3c910f2c89b7769a174531b79eabd76baa02de858f32abd81182d10b1e46f4afb7733ea7a24f429667d6cbbc3d53b23addda685c0562ef0f500aa560f3d578f533add6f8d)).1
private def s190 : State := .search 115 144 43 4
private def z190 : Certificate := (decode 4096 (inflate 47 0x3dd57208cc560c6ae1b8dbd4663c062f74a0400b4be76b8dbc3c91418e5c371b7a8d29a223e8cab1e1e5d67a561e5d61e563d4ad70)).1
private def s191 : State := .search 115 144 31 4
private def z191 : Certificate := (decode 4096 (inflate 118 0x26f8ba6ecf2e79bbe07edd5e456dde49dcea93d28b5441f147ad698d4891422619ad3f6cf53e82ab98f866f0f3bdcedc4b25504783f9dae36f4b67ff3e6bcd9f21823029156b3606f36582bba687f80470f18a80b3cf1f9a10f664e97dadd3d979d49e50af47fca450886dda42a1e1bbc3d53f69db86ef95c00df2b8023e0c565f961fb44)).1
private def s192 : State := .search 76705 99540 41 3
private def z192 : Certificate := (decode 4096 (inflate 89 0xf1e747478056a4dfadb61f0b77f1db83c7b3282171deee679e297f6ec69a172e892d13fa48d57b88f743c2a0ad69a41e49908b3d6087e3f3b5c6cfd96067cae67e9211f999c84be1f5d8f2a1ae942ad46f737d1f75e9304e63cf7db73def8d01b557b2a)).1
private def s193 : State := .search 81995 106176 37 3
private def z193 : Certificate := (decode 4096 (inflate 79 0x7e13d79fac231fd3ebc9e15125605dee6f1e50edfdde10f622f8a44fcf171a544e4f01b58ef0ccfc656261729f2df8c3c9cea2712a3e1f9dae74f65e757c2e87d761ea9e5def285648a112785378793977c18c18a560f4df2a)).1
private def s194 : State := .search 2645 3318 43 4
private def z194 : Certificate := (decode 4096 (inflate 42 0x3c7a76d70f6de5531e02c75eb6ddcdeba1e5cffa6f9d81e58915da0056bb16dbcde80ac03cb1757deec5531b54ad70)).1
private def s195 : State := .search 2645 3318 37 4
private def z195 : Certificate := (decode 4096 (inflate 107 0x4301f762aa0683a2ea1e99f062cea38b1f1ec10c27e76bbf53587ba1e7cbde31e2a124f49588feb6cc7b3ade81bf70cde1e48879645e4343d6358b9ef0b36f40d60f90faec3c7a604d2ec5757aec1e7a679be0056914221b10943c268f61e48a11642daf9d83f57aec3d74a0400ad912a96d9e59754056ed5)).1
private def s196 : State := .search 60835 76320 37 4
private def z196 : Certificate := (decode 4096 (inflate 82 0x6d82faee474474d061e9ebea8eb90b1e62a02bf3eb60f10b1e4ce00560f54e02ac0f3dd54cfc030e323ca2b86830d87514acef5dd7c7922f6960f1332b0f4cf0a61b7879221e59137c09144214c36f2cdb79c2b005de7afbaa9679c)).1
private def s197 : State := .power 5 6 23 2 4
private def z197 : Certificate := (decode 4096 (inflate 96 0x9749344ec9a1e1ea62b40f2665d0faec1e3ca218266675ec84ae0f5d9e70afb4faee587a55b8fb29eb82c683221e510b41f5dc5a665530b9d3dd40f2cdab2130504fe552b4f641193fa3f492151bb9bcbf2e0f9dae74f43d1e3d41b643ebb0f1e966db6ac08c1c37d81f497d)).1
private def s198 : State := .power 145 180 31 1 3
private def z198 : Certificate := (decode 4096 (inflate 121 0x7b07c9d71c61e608aafbf5b7879443d50621d41ebaecab17787a5767c54dd88fd6cc7aa3408315c0eee6f4361d8a853f70cd97787aa70a7ae1a53b0561edbcb7db51f75f89bafb8d51ad81e6ebae3430f1507bf3007d94f4fc1f7281bf5ee6f0f54c7964373ed6e8f92c5e14bb3eb65c6de1e48ac6ab2bb76ab0bba9595ebb0f443a90c2a961efb6)).1
private def s199 : State := .power 145 180 37 1 3
private def z199 : Certificate := (decode 4096 (inflate 74 0x3c7a589f5b2e367954d94193ab5d5f73d397b35599954ac2f5d83cbe3e76b8d8f78552d8fad971b3caa6f2a960f617f964600585f3b0f107beb9dba9f33b757878c1154accf5d9e22b7559bba2e7afbdc0cf7d)).1
private def s200 : State := .search 4205 5226 37 4
private def z200 : Certificate := (decode 4096 (inflate 65 0x12e7baa9727d6c4568cc5ae4568caca0154b1153d2ad2ff2c8d020062e1b9d5617d207a66553e5064eac93ab280552c0f360c1753795716a219d1f702c0f4b2eb3d2b2809e7b3d4de55)).1
private def s201 : State := .power 5 6 29 2 4
private def z201 : Certificate := (decode 4096 (inflate 123 0x5de075cf183da2bea0f0ccf3c3de02fd7b985df2b801797cec96cccaa583db59ef03601e245768322fd729a217c7cec0f1ebef442b4ba8cb07aaf4ad726f5f692f623bba52f52e07d7716c1154babe764b666552c1edac7bb2ab293baa75025472b41ee4baaa0408b81f5d9e63d518117d7cec3df91e6cf8315d5ebb0f64600636f1e96ebd831587cab)).1
private def s202 : State := .search 155 192 37 4
private def z202 : Certificate := (decode 4096 (inflate 74 0x719552e8fad8d15f41e5b6a958787a5b1f5b2e363de154ae4f9d8787a558f360cf3dd1986c7553a7b28f0f510ba3e7646f38d37731d59a2be8f360cf3dd1982eb3d31d58f55e98dac7a679e96ead779bcde55)).1
private def s203 : State := .power 5 6 31 2 4
private def z203 : Certificate := (decode 4096 (inflate 69 0x15263de154b63eb63457d03aae8cc1758f4b6deea4baed0059bbb3f442b03cad4447878f4ab33b757878c1154accf5dc5a886747dc0b03d2c3d4cf7d96154cebd2b0f0f4ab1e99d7abd2b3dd6f7d)).1
private def s204 : State := .search 5 6 29 5
private def z204 : Certificate := (decode 4096 (inflate 40 0x4bf0fe2f60baee4b1758f360cf3d2b0f517a227ae4ab1ebb5d4b175dc99e7b3d2de02cf63b550eb36b5017a55)).1
private def s205 : State := .search 5 6 11 5
private def z205 : Certificate := (decode 4096 (inflate 136 0x1c6649908b45601043b5a0f7899c7c76f62f34b61e8f90c44b2877dad4ff016abdccafe3db1d564f3b46d9e556cbed6e9e3c62954ae47e903d74ceb7a50b53eb6c7f9c2d1ed6e897f2b47ada1fb70f6b07f9bdd62f7593dc6dee964700e17b9bc1eeb43fc9e1ae8742580f740422ef6e8db3ed40f84ca41fcb9187a2d6971b3c1e3c03a0d8130e9d9223f42fb5df6b57d2c0fad97d2b0fb00)).1
private def s206 : State := .search 5 6 7 5
private def z206 : Certificate := (decode 4096 (inflate 2 0x1f6b7)).1
private def s207 : State := .search 65 84 71 5
private def z207 : Certificate := (decode 4096 (inflate 51 0xf2a30df4c9b2f338118272e37eda1f65f5d879eabd83160781f35e19bcf54aff1b2ea80ac01e7b25e19bcb36cbaba8075e99d6eaa63add7b02)).1
private def s208 : State := .search 3485 4536 73 4
private def z208 : Certificate := (decode 4096 (inflate 52 0xfcc3e50b7e303f5358be1594eee60b8751389520375f84f4a1596f9ddb11f7b85ed83d3a86c18ac3c7807a81002c3c03d40801801f72be805df32)).1
private def s209 : State := .search 3655 4752 89 4
private def z209 : Certificate := (decode 4096 (inflate 52 0x8d4901e3cbe18219673f81dee6f81162480175a05fad977c091f310f805fad977c18ac3c7801d58f7852c1ec007aa7a8a58003d57a552b00dab02)).1
private def s210 : State := .search 3995 5184 97 4
private def z210 : Certificate := (decode 4096 (inflate 86 0x3cb60ffc9ec43a09edbcab40cd22b467f4d279442eff8007a67e0186c7bc2b00ef730c6280553bda0798a5533a680f1e519565bae03cb7962b46ae059ff46ae0575bf021d452c00dad452b002139646d0635016058d800fbaa02885600510c796)).1
private def s211 : State := .search 3995 5184 67 4
private def z211 : Certificate := (decode 4096 (inflate 53 0x149dd53a4f3e7c4d2a3b28841575c6a3eea9d2782d665fb20f3d57b32303c37400c11e2e607bc2b2812a304f4f847c33d2e6003c3d4ac0f2b5f10fa5)).1
private def s212 : State := .search 4505 5832 97 4
private def z212 : Certificate := (decode 4096 (inflate 67 0x7a7509d2a5786ef9def91f3bf6961e01eb1ac2350160595610ca740be1f88531d01338020079442b00f2c58b3d14b0f00f58d611a80b02c6acddc00ac01752ac079c2c00daa56b821d5945)).1
private def s213 : State := .search 4505 5832 79 4
private def z213 : Certificate := (decode 4096 (inflate 109 0x12c03af551480795c87fc61b54c9730f7b154b00fe926d442bbdddcc18c500aa59ff000f0f52b03cadc7301ee297070520f0f743c0581619e07a02b7cdc6aed002f7fa98f7c696eb9ee6f4296007563de6eb08d7b202ee9a7b9bd01569bf7f3ca29586feb604f2c86db41e3dcdedb00213963003cb2ef90960fb00)).1
private def s214 : State := .search 4505 5832 61 4
private def z214 : Certificate := (decode 4096 (inflate 60 0xa76a6b10782acb8dff9201d89611f90e82f7563d9eb881e5461a1e60481bcaa605841f402c1edacf58249a47223d945fad97603cae43a0cb280558e3d4ad729f2b0fb00)).1
private def s215 : State := .search 5015 6480 89 4
private def z215 : Certificate := (decode 4096 (inflate 88 0x8659e2b80570bf497b87c0d590ca740be1f88531d01338020079442b00dab02404901fed2c41e71062c4ea4f0158b828cac01b54ad752c5ee67002b0f1e1754780f38600f2a9679c30b9d02eaea5aafa00a22f4aa60785c0ac036a96daa607aaf4b796)).1
private def s216 : State := .search 5015 6480 73 4
private def z216 : Certificate := (decode 4096 (inflate 123 0x438f2eb28cd25b76801701eee8cfb2fa7b7b9863078b1ab1dfbfa17b4d7688d5da0ccda0c6aed062c5fd54b36f4f9601e9998ae72ea7b7a02ac03d7235ec8539a6958c1418fb68d0d90ba5f5dc3bdcde81b1d010fbc429611aba95800f54f71cc1ee61e58bdfe8d531ef03754d2194ea0418ae97774a6b182811627509d2a3e9d062c5331a01757303f00)).1
private def s217 : State := .search 5015 6480 61 4
private def z217 : Certificate := (decode 4096 (inflate 93 0x1ea9e5e75ec5781eb9822aa1d7a675baaa0ab0e34b61fa393b92c21e7baa9f161f62bc0f866f07954b40fb750f55a32adf75c973defa07fbbd608589f800f6de552e83edd8e07954ae03e1a53757ed06781ec68eeb942f6bb683ee6f635375c972a982ea6f4f95b44)).1
private def s218 : State := .search 5185 6696 89 4
private def z218 : Certificate := (decode 4096 (inflate 80 0x83cea12d5817c2cf8adb07a7527c6c381f752b4ee02acfc405601e81ab2353a93c2a52f00f596320780ac5c1465600daa56a21581f31b1ac5ce8175752d57d00ba95aea554bc079c2c3c2e0560f2dfa81e3d2b1eeaa63af4b796)).1
private def s219 : State := .search 5185 6696 73 4
private def z219 : Certificate := (decode 4096 (inflate 126 0x1e2ecafd19741f6ea063078b1aef374c785915b41f730f4a63b44eeed062b35ddcc74043ef10a5846aed062c00dad409515abe0f93df48334873dd0f0a674d03d4c7bed8d6f730bbe777681178bebb0f686d9f0a75020c58ac591003cc5405600756baa50ac000f22a0f8123683b2bb408ac9777467436c2c41e99038cd33f478078f2cac00f5195601757303f00)).1
private def s220 : State := .search 5695 7344 83 4
private def z220 : Certificate := (decode 4096 (inflate 75 0x5be777690986d16f9def8ad3d9c418ad7b99c00ac3c7807ac6ac3c03eea5803f52c8560041e7527fd6cbf50cfc7ea6346fb81e02c36b514ad3898d14c6ded8465587a67c02387afb9e966db6a960f6d67a99d7b06)).1
private def s221 : State := .search 5695 7344 73 4
private def z221 : Certificate := (decode 4096 (inflate 90 0x2e083df443343c4c28a5fff002781e852b8deddc5ceeed022f17d772ba750204636f1e3dcde81ab2cf8a8531d010ffd53a0c80e3980f1ee61e94be5f5dc52b182811e6d16f9ddda42589203c798094d62c8561e3c03d63561e01f752c4e20060f4958fa55)).1
private def s222 : State := .search 6035 7776 79 4
private def z222 : Certificate := (decode 4096 (inflate 95 0x3ecf15c03ca69f987de398f3ae432cf8a81ac70a1eb2ac5df3b852c5ce8099c00c6c093c05817037c08b138d97a4ad1483ce205f0b3d90c6de3c03fdbf001e70b0f0b81583cb781b003dae852c70b6358bbc7944f81e9587a67d8d56018f5111f4033aa960f63d2dd7b06)).1
private def s223 : State := .search 6205 7992 79 4
private def z223 : Certificate := (decode 4096 (inflate 86 0x2df3bbb4858b419ee86f85d4faeebf0cfc40d63850f59562ef9dc2962e740baba96abe805d4ad756d801f987cdd81079d49ff5fd8323e636358b9d079cf81553d642c57e1807852c63cf7be87a665899a79bd0156469eeaa59b65d4ac1eaf4df06)).1
private def s224 : State := .search 85 108 73 5
private def z224 : Certificate := (decode 4096 (inflate 48 0xbd4c001d44e24260861e5cf0156436e0636f1ebeef5bc634010cd82c5de5976510ac075e96f3856005d8aa8f37954ac1eea0f57b00)).1
private def s225 : State := .search 85 108 67 5
private def z225 : Certificate := (decode 4096 (inflate 101 0xf8a3d4b08ff5b781f27be906690e7ba1e14ce9a0f2b0f743f3156f730bbe777681178bebb0f686d9f0a75020c58ac591003cc5405600756baa6eae7e9623513c1418ef68a63c2c873b45ee85be2b15f8107d0df11f7b87c0d590ca740be1f88531d01338020079442b00dab2a43ba96ed5)).1
private def s226 : State := .search 85 108 53 5
private def z226 : Certificate := (decode 4096 (inflate 107 0xd87aab3c547b322b31ddcc77a9617e60a98f01f275887dbb55bb401c1483db0daa5641d062a0f801fed13c0f4055cef6ea063078b1aadb75c972a982ea6f4163e3c0f4ccc573961e28cac03d7285752b1dddcc18c1e2c6ab6dd721cf743ed937d94043ef18d75d73dcde852c2585533af664597d2a98f9c)).1
private def s227 : State := .search 85 108 41 5
private def z227 : Certificate := (decode 4096 (inflate 98 0x22943783d4ae83fe45de1455ed0743642e97d776f9ddda4261b41fe04bc8db063078b2b59fad9700f22b657d4d3f30fbc731e78697ecbd25753bb98f269203c79995594eb939d4533948397ecae537593f6425971b063078b2b5a69f987de398f37b987514c7bcddd9343f4056344)).1
private def s228 : State := .search 85 108 29 5
private def z228 : Certificate := (decode 4096 (inflate 87 0x5de78a84901f3250bed6ebc86d1e167b63b02c2036acc8babe761ef4c7b03de1701ff91e304552dff81f4ea0400aed7f5b78f00f1e5955e2f6ec9a480fdf3e6838c7807acaab95fe36c1e9d517e003ce161e1702b005d4ab00ba955055b1f5b344)).1
private def s229 : State := .search 3515 4560 101 4
private def z229 : Certificate := (decode 4096 (inflate 79 0x46bd97d3dd72781e853da690e7ba1e14ad37efc7915b2b003d7041b557b062b61ecad69a7b9bd8d4dd73dcde852c2585533af60c583c7b9bd0a5f66c010fbc634007a67d8d56001e456cac00f2cdbd8d0007966de80ac03d64)).1
private def s230 : State := .search 3515 4560 83 4
private def z230 : Certificate := (decode 4096 (inflate 94 0x3d2b3c3cdaca3a0d7c3caa5701eb8f743c0586de59b65d53755d49b0f751d0618553e5cebf465d07dba875e079ef015a07f7f206f7503cf7552c1eeac7b71d0130a32ad833498510ac83a0c541f003fda2781e80ab9dedd40c60f16355b6eb92e7bdf40ff7b6158fb00)).1
private def s231 : State := .search 3515 4560 53 4
private def z231 : Certificate := (decode 4096 (inflate 66 0xf190c02c7363cdd61f56dc9a4f7421e9baac66f730c635358a6b5608b1a0d4765137ae208febd559de0fe47bb9bc0fed16211f907d00b60f7731d0eaa645843c1e55305d4b36acc8cfa5)).1
private def s232 : State := .search 3895 5040 97 4
private def z232 : Certificate := (decode 4096 (inflate 84 0x9ed31e17c31b78f1ee61b5604561e563050247d3a8106307b9bd0a5801d58f781ab03da1b67c29d4083162b18283158010f853003cb36f6d81f3bbb408c6c09e590b14cc6800f4de856bc798ac68021396305d4c11a80b028cab005117b00)).1
private def s233 : State := .search 3895 5040 83 4
private def z233 : Certificate := (decode 4096 (inflate 105 0x1143c3de02b10fb7502e36f03e4f0157bbdba838bbc219024ed06780f93c295e6fdf8f22a07bc40d8cfd6cb80791503de206becd80285be40481bdd40f3dd54b177cc9014c7843204571bbb98e80ab3de50fa7eb65ce80a16f8ba5f5dc3bdcc36ac08c6c09e07a06acc3d9556003c3d4ac0f2b5f10f9c)).1
private def s234 : State := .search 3895 5040 73 4
private def z234 : Certificate := (decode 4096 (inflate 96 0x1e550f6899a1e1eeaa5987fe543bea46681ec52a9b1613c497385907bbb5b45385cc00787ba1e02ac9b510b0783d2ac7a9ee08781e3d2fa3f801e8ac00e973e862a02b80fe93e7063fda0794bb21ded10e9859556dbae43a616c66d065878b1c74f4ab079e99e6f99158fa55)).1
private def s235 : State := .search 3895 5040 61 4
private def z235 : Certificate := (decode 4096 (inflate 83 0x4b211f9c239ae61e7a5840ebd37f68ae877778616797a27f48b8a457c1fb05781eb930b1ab0797041b54c144c40f33b195827dbb26559c669152aaa2907b63af4aa62b9f7e885621d065878bb418c0f743c0586c36a9607a563d4155b44)).1
private def s236 : State := .search 4085 5280 97 4
private def z236 : Certificate := (decode 4096 (inflate 69 0x11ad0db0b107a63df990ef737a06c74043ef10a5846aea5601e963878f737a06acb3e2a14c74043ff5f880ac5d5d41e562c8636049e02c00f51957702c4ee02ac01b54acf52c00daa567a99d7b00)).1
private def s237 : State := .search 4085 5280 83 4
private def z237 : Certificate := (decode 4096 (inflate 81 0x18792b7b6c7bae562618055baf0ccfc3c4250ab55f657958985f0cb68b3c541f2147e1f00b08d7b3f5526f510c0f531b7a6eab004330f7695397871eac3dd0f28fbe843d2858b9d0142df15a7776812007915b2b003d704f5f10f9c)).1
private def s238 : State := .search 4085 5280 73 4
private def z238 : Certificate := (decode 4096 (inflate 116 0x9c4e2e06eb981e3920cb1641eeed3495bd0a5807f49363db1e14af77b75071778432049da0cf01f27852bcdfbf1e52ed856004541f002c7b154b07bab1ecf582200f0f367c00f57396c958ebd831e2e600ab4ce0c5eff002ad3381337f8c09e03e4f0357abf493b89e0a4258ac4c2f8801e4541f02304b9ef7d03de1594095158fa55)).1
private def s239 : State := .search 4085 5280 67 4
private def z239 : Certificate := (decode 4096 (inflate 104 0x8a42582e75689f0d19553b2c278d1405a96196c56005f07f02454655a86687b8e87a02ad03d725d4f6f42a3a0f8021d0eaa581e959448223e1c1e5e27dbb8b8b51511483c4958ebd83242907b8e87a8a5a07faf138ac6befb29ec0c296f9b8d60606f69a00e5375303dd0f0161b7966d9754156ed5)).1
private def s240 : State := .search 4465 5760 83 4
private def z240 : Certificate := (decode 4096 (inflate 94 0x31958986ad719b8a41e98f0be15a7b4c785f0c6de3c7b986d5811587958c14091f4eb2ac23563587a5018cac60a43f0b3e2b6c1e9d4274a589d49e02b17051958036a95a8a569c4c6c6ac8600f2c8f1e3d4ad7267d195714999551e3d2c3d53caa584cd1e5b6a99d7b06)).1
private def s241 : State := .search 4465 5760 73 4
private def z241 : Certificate := (decode 4096 (inflate 106 0x2be3c84e58b08ff5b7a5ba281b42c3c58fe65ed341e56261995d66c3da107c9e50af17e92cf4be3a3e7713c1484b158985f1003c8a83e0460973defa07bc2b281322c61e4ac75ec84b5fe07cef0328572bdbb8bbdd5a672a2c49321ab94d61ee87942b2cf1507c851f87c02c235768316006d6be158fa55)).1
private def s242 : State := .search 4465 5760 67 4
private def z242 : Certificate := (decode 4096 (inflate 125 0x1143c425aa5771d043d1b67fb4d9738d5783d6c37da3201eb61eed11aaf4859bc3700f2976c2bb5ddcc74055a6721400f2976c2b0022a0f80163d8aa583dd58f67ae207916c57518f5c3dc7c796458520794b3c4ce046fb4002792db61586eee8cd31e10c9095caeee67d9e977c2c97d770ec87a4ad3b89e0a4260f730f4a58bfde1551d3d2ac1e7a6f4156ed5)).1
private def s243 : State := .search 4465 5760 59 4
private def z243 : Certificate := (decode 4096 (inflate 108 0xc7a12c03d3cac23c3cb9efab19a1e26655745203d1b67c00aec3a0c958ebd8015c8741985ca02b40fefe95ed304c28a61dcab03cab03c06d6776ec9a7e038cd1958c7ae4883d635f07dbb8b8b514ae43a0cc241a55052297408015807c38c1e24ba55ed065878bb418c0f743c0586c36a9607a56a35ac3e55)).1
private def s244 : State := .search 5035 6480 79 4
private def z244 : Certificate := (decode 4096 (inflate 63 0x6eb0f109f2ad675c9ee878f8bbdcce0c58d76343d3aa2fc2e08f3d2cdbd035846a480f1e5f0c10c98d9632f367c011f0d2a962668f2de58ac0083cccabf0a0161eeabbae2cad45)).1
private def s245 : State := .search 5035 6480 71 4
private def z245 : Certificate := (decode 4096 (inflate 106 0x2951699c08bffe000f2967899c84ac37774a6b130b94a1562bae41f420f93cdd619b8a41e98f0a04a91f7b87de206b177ceeed022b0f2b16431b024f016007a8df7942ae35c58fead5cafd25eead8a9bb4a693dd083e4f37559ceb90cb3e3e50ab95d3b00b177cef7c8f9de3777002b005d4abc02ac3e55)).1
private def s246 : State := .search 5035 6480 61 4
private def z246 : Certificate := (decode 4096 (inflate 132 0x85cb079637a586be3c84e94e973c845ad85bff662ad159095daeee8cf158f37753f5b2ef9de0650ab15e199f87884dd8e80ab4ce42801e4540f7881ac25878b1c74f4ab079e9bcaae080e33753d5ce5b3f8317c1eee60c60f171ccaef3787b8cddcd348661e4ade9bacb371483d31e10c997c2cf4be398dbc78c8665570ef730dab0231b02781e81ab29d408015806d595158fa55)).1
private def s247 : State := .search 5605 7200 73 4
private def z247 : Certificate := (decode 4096 (inflate 65 0x12bb3c540f789f3326878fcc3ef1376a4d352f00f601575f865d7e127fbcccb0f756bbe045600b875007942c2567973feadf4658bbcb2ed754055801d4636bef52cbbe0058079557b00)).1
private def s248 : State := .search 5605 7200 67 4
private def z248 : Certificate := (decode 4096 (inflate 98 0x21d603cb9e6ead37fcb8b1ff017cbebbb7ceebdab55a2f0ccfd957a645f4faec03a8a63c38e568a41e99cc95fe36c1e9d517e003ce161e14658bb5d52858493201eb94f9a5349ee841f279baace78697ecbd9375793f7fbaa74ab171040bab1b2bb815a20bd2afc0ac3d33ca16ed5)).1
private def s249 : State := .search 5795 7440 71 4
private def z249 : Certificate := (decode 4096 (inflate 89 0x15f8661e4ade9f2c3361e95d9e2a0f991ead01e95d9e2bab55807513890982190d807c24ff799961ed6c301e3f30fbc4dda934cbce8f2e79bab235ae81ac319442c42dea56b933e04600f4ae636c2c6a68a580f3dd54cfb1ab3f178552c07a6f8020dad45)).1
private def s250 : State := .search 95 120 67 5
private def z250 : Certificate := (decode 4096 (inflate 98 0x3d2bb3c5756b5e34ba5731b94a1581e95cc6d858d4d14b01e7baa99f65564ba5731ccac0f10d882f60c569c436c6b0b937a14c091e0a005807dc0cf7d00bacf4aca2a0293ba81181e10ba0400b00fb819e02ac01cbe006176ba9560755d19612c2a961efd40f2b5d4ab03af4b79c)).1
private def s251 : State := .search 95 120 59 5
private def z251 : Certificate := (decode 4096 (inflate 128 0x1e68afa099a07acd0a56a1f0cde96cfe045641d072116be16bfc0fc3dc66eab35bdcc31eac4c3c05a2faeebf0cc3c427cb18f561ee87947df421e942c5ce8087de3f478f737b6c0084e58c03d8225dd4b007e1ee337559afb2bcac5824f37558adee61d47158f3e57b3dba81d4715bd3e5633f7fbaa750242568a41c0ffafec191f31a2a3ee4b175dca50b17d2ac3e55)).1
private def s252 : State := .search 95 120 47 5
private def z252 : Certificate := (decode 4096 (inflate 96 0x3c3dd7951ad805de5947bba527a5711eb910552b50f5c86403165bce410d1685f954b0f0ba481aa69b9cb079637a5865b71c0342c38792b1d7b213dda30f256f4a1639b3c6403d285f66c7958986655878c87a4b14c784324260973c28b1c0f5f41e7a679be010433ba96344)).1
private def s253 : State := .search 95 120 41 5
private def z253 : Certificate := (decode 4096 (inflate 110 0xf6c36f519b161aecf01f2781abd5eddaafe6843d993a68351d944cf8c7ecadd55055723dbadf80ab5cebd8f56261c762f0e31a9ac4c0f56b71bdcc2efa3ee800fd47bba32b50fefe0eaa5b07dbb8bb81581e55c421ddccf92ea8f0fa27f02294458520f11080b22c21e07ec1580fa0155079c821603ebb07e58ced5)).1
private def s254 : State := .search 95 120 29 5
private def z254 : Certificate := (decode 4096 (inflate 118 0x30f0b8a5c0b80f7730631402a967fd9887de214da9a632b16c62f0e3d58b623ecf6447cef1bbb8015801332a9601fda2c2f9db189b7b154e0b0c6bd901579bf7f3c0f6d836f730c7ab18281168bebb95d9e2b997e4d35358be1603d2407ef91f7b87c0d590cfc2f60c589d4360c63604360c801e3de02ac00bbcad458234ddd19c2510b344)).1
private def s255 : State := .search 3335 4320 101 4
private def z255 : Certificate := (decode 4096 (inflate 85 0x15f3c64332b2cd8f2b0f743ca18e80a16f8b14c78590ac008ad19607a58bbe0456877b986d58118d813c0f40d5987b2aac0078c1154b03d2c3de06ac0f531e16c307b9bd0a584b0aa607a9be0c608d5da0c58bfaa966dec68003cb36f4056145)).1
private def s256 : State := .search 3335 4320 89 4
private def z256 : Certificate := (decode 4096 (inflate 82 0x26c7b8fd95681fd25283d642dffa1d30f695cefc09e03e4fb62dd70794bb61ced187884a1612c3c58e3a0f8021d7a675bcdd5800874c300ac37e930f10942b55fa49dc4f05212c562617c400f22a0f811825cf7be81ef0aca0408b344)).1
private def s257 : State := .search 3335 4320 79 4
private def z257 : Certificate := (decode 4096 (inflate 110 0x2a4c0c52e13eddd18f2885947bb99f16a21691fc09107ac6ad43f663920cb1641eeed6d02005c07f003d81852c0f71db1ac1e0f52b03caa836ac1102ec8b6c16a1fdfc883d6355a85fad9704883d452b10f86e36f4b5effa03e1b13158315deeee60c60f125d2967fc003c4c28a5696d19583cb820daa679f2b0fa55)).1
private def s258 : State := .search 3335 4320 67 4
private def z258 : Certificate := (decode 4096 (inflate 101 0x122847e478f53f5ce5cf52b18e827b63aa9621f6ea1d79467c58634ac3d33e01042d07d77169cc79e6f5b983c7a5c27f02bf72552b90f866f4b68ae0a40f03d332a9603d332a980f6d6a2410b1513c3cdac93fe33c7a5609d0745d463d725b25cb28291f3836ce8cabafd19581e554156344)).1
private def s259 : State := .search 3565 4608 97 4
private def z259 : Certificate := (decode 4096 (inflate 68 0xd944f052a31b78f1909523e77ec81ac5c03c8ad95594e83202c86083d31efcc877b9bd0363a021ffafc4056163584ea13a547fe31a0086c00b1442c4ee02ac01b54acf52c00daa567a99d7b00)).1
private def s260 : State := .search 3565 4608 83 4
private def z260 : Certificate := (decode 4096 (inflate 96 0x87580f2e7942b5dedd41b02792d8aca8be5f5dc3b201ebe15caeee67d9e9799558af0ccfc3c426ec74055a6721400f2976c2b0022a0f80163d8aa583dd5aef991801f67a5eade53492643c05883d31e10c95163420f93ca162e01e4540f78e6002781e81b003d704f5f10f9c)).1
private def s261 : State := .search 3565 4608 73 4
private def z261 : Certificate := (decode 4096 (inflate 129 0x1e0f35ac31ab92a96e1f6ea0e3b16c57e90f5cb01e5cfcc40cd2967899c09fb419e4b74528563bdba838bd3e3fe92f7f801568ac84e768a93781f27c6f42670030ee5581e5581d55c196483385631d06c109d295d0741875824fcc1dd721d6093ca15c6ff97163fab7d4d3432d7bcdd5878c807a50ab004f01f2781ab2a4de0f405607b61e70c3b956079563d99158fa55)).1
private def s262 : State := .search 3565 4608 67 4
private def z262 : Certificate := (decode 4096 (inflate 116 0x96c3d06c75e95927c371c5efab19a63a02af23d72450eb23c2912dd127a14ae43bdcc2ef8a1e26706345cc0078987b4b15e83185c10780b020f7dafade03c13c3cd82e7558a6681eb342989611e07acd0364586bc1e93ed883343c5824f037f3f5b3183c5c7987bae4f25b159097bfc003c4c2cbada2960f1768062e8cb0a34156ed5)).1
private def s263 : State := .search 3565 4608 53 4
private def z263 : Certificate := (decode 4096 (inflate 81 0x14c95d9e9740ed3c786ef3c542492c1e510ed738b6c16a1fdfc883d45365cebf20cb1603c7a58bac3d0182ab41eddaad41e6cf31b1d56499a005df16a29f2e7dfd17e90ef730b82456358495bd01580f1ea636b5d6085703bb98f9c)).1
private def s264 : State := .search 4255 5472 73 4
private def z264 : Certificate := (decode 4096 (inflate 95 0x7a49908b62a0ab8cdcaecf4ba04c8dd688d493dcc36aca8b01e9203f7c8fbdbdff50c01e591e3c0f5f43c7a561ef00ab00b87514c7bcdd5653ae4f6752781ab01f5b0f42a330bea430abf02b1eecaac00ea00f03565bee0561e608aa8f3d2cf2c6007d00c6de5bdf41f06)).1
private def s265 : State := .search 4255 5472 67 4
private def z265 : Certificate := (decode 4096 (inflate 119 0x5821329be1781eee8bd3eaf079bab00f5c8d57a1d339923786ef9dd7a1cf7e0abdbb1c8661ee3055866e2907e2b7a6eab95e1f32b177ceeed022b0f2b16431b0213962b00266552c71d003ca5e391f322b8dddd1d9dd7a1cf5823968307d0cb745c117eff758788415618cac60a43f0b3d90c6de3c03fdbf001e70b0f0b81580eaa6f4a16ed5)).1
private def s266 : State := .search 4255 5472 59 4
private def z266 : Certificate := (decode 4096 (inflate 162 0x21110552cd3edd43af03d33802d291719031f98919a5821329be1781fc0ab59bc0563bf02b16084b5664b5e1bbe775e87728ac57774a6b16084b56088f9dd783c7a9f31d01568db3e6460c807af860973c28b1c7a95ae4aa82ac0f6da17faf1333801649eee8cc8182ea853f2c3363dd5e0f2855b066956b34427cb7cd802792d9f8f66458ff57cf1908b62a7cab65e199f67a59e1e6cfc45eead1b67c111f3baf4a8c6c09e03e4f286043a616c2c5fd54b36f5ac3e55)).1
private def s267 : State := .search 4255 5472 47 4
private def z267 : Certificate := (decode 4096 (inflate 125 0x1e858f32a9f6ccd22b703adce5d332a9e6e60f1e6c17e1fdf9e2e3be48522bc1e93ed883343c5c7f52dd17ea5cf52b079ea58a2e200eee8cdd0f00f2aab2910ec7c29f96107c531c8f90a4291363dc7c7927e6206694bc72f6425fff46abd0ebe158eeee60c60f171f01eed1c58f8f356ae37efe941eb940f5b408015bbf45c5dc0ad1a561e99f02821eb8744)).1
private def s268 : State := .search 4715 6048 71 4
private def z268 : Certificate := (decode 4096 (inflate 71 0x6a6b1309f2cf8d169ecea12d595226827886c4102ea81ab2350b93e36be7b6f750f6d63dd95577f934901fe0303c374036ac08b1a9a29603cf75533ecab007ea6c8601e608aa560f405801ea337bef45)).1
private def s269 : State := .search 4715 6048 61 4
private def z269 : Certificate := (decode 4096 (inflate 108 0x1e26cdec9bab00f5c1e52f1c8f93cf95a6ff9716af07b5badee6177deead66b5a2f0ccfd9578f53e5ff1a71b2f64dd596f9def8ad3d9c418ad1040baa031903c0562e0a218db6d59562ef756b35ad17d94f49321167ac10fd68cbe843d3e7a4d32fa19baac03a803c0d596fb97521b7031b78f4abdf158fa55)).1
private def s270 : State := .search 4715 6048 53 4
private def z270 : Certificate := (decode 4096 (inflate 161 0x1526f4acaa7fb9c58f71df69689eee67f12d85d47bbb5b8eaaf1d41481e52f1c8f93cdd56bb7b985c03ca5e391f043eda25787b88f6085a2faee5787b8c16535898481ab3247cef0328fbd31e10c909580142df200787a55dc955055860667002f93f817190305d5285721f0d17a7d5e45322dffa355e874547b322badfd6de3c6422d1b6ac10cb688659e978e55415c53495d9e97ca3b5a2df3bbb484b124078f301297807acb199c4191e03ce1803caa5bcf9be55)).1
private def s271 : State := .search 4715 6048 43 4
private def z271 : Certificate := (decode 4096 (inflate 155 0x3c79228403cb4cff5ca68865b9c5a19002e13ddd5783c29761f6ee8e11452ba8e827b8f8f24f0a5f07f7f4a8b62a51ad3c3cd9f21d98f24f0a604883d6560454aa617531e150557b7ced0d0f1ed86de7ab0a918180af93edd41c6640c781b32c3d0b34426eb40fb750f55b88f332ab7de1a2f4f8f8f24f2855aeeb93c96cff56bdcdf163e3cd5ab8dfbf1e52f1d3e56549bd2dd14a35a787bc0d614f63c05592da215a34ac7b592085e5f3b0fa55)).1
private def s272 : State := .search 4945 6336 67 4
private def z272 : Certificate := (decode 4096 (inflate 85 0x1bac3dda645633bb99fa9ac3dd0f3e5ef1a5d2bb3f1d072ffec84c13d99c00c07b6f7ddeabd81185c72fd96ad89348443620836ac08ac0fd4d90c03cc1154ac0756bab1b7f9342e81062b03f5364300f304552b5d4b1cf80b05d7468e9557b00)).1
private def s273 : State := .search 4945 6336 59 4
private def z273 : Certificate := (decode 4096 (inflate 129 0x15f1e77a6721395cf8b57914113b41ac58213297ae21aeee67d9e978e47ec20aca9a7e6ad1b6acc8be9f5dce36513c14c8b29f5d807514c7bcdd580ffec18b1aec687b099c2c42feeb36f4dd56008758213297ac10c768bdd5acc7a82abc5ff2926422d8a82ae33738d96067cab19bdcc2e1d4531ef375594eb93d9d49e06ac07d6c3d0a8cc2fa90c2afc0ac7bccaac3e55)).1
private def s274 : State := .search 4945 6336 47 4
private def z274 : Certificate := (decode 4096 (inflate 171 0x5de1e9fc9d605f6ec9a95be42522e32061b56045847f02c10994f1d8148c3dc479c72b2dddcc74055acdca3eda0f1908b62a7cda9a6865b3f8218d813c96cfe08801e52cf0f367cc8c12e784320c58f62a960f07a958f76382ab8be761e1e5ec5f6ea0631f3a0408b68fe01eeaf4d6ac84ba0ff5b7a5b3f9b71cb80fe043ac10994bd608cde1b9d0156b34415505572bdba875e41f8b1f1e1ea0aae17b77177bab4ce5458927b986d590a3ecf1507c84b1a1b215a77ed3003eea81754156344)).1
private def s275 : State := .search 5405 6912 61 4
private def z275 : Certificate := (decode 4096 (inflate 90 0x3f35699ca8ace7f5cbf65256aca8b49f5d83f5358c14a8ae27775665ffd909581fa999c18b135bc40580f54f7329da9787a4ae47f5eaa637c2b4ba574083181e10ba2980f4b785302a10bc02b22c3c7bc2ab2d52b5cafb7f93405581e3d7defa01759e96796)).1
private def s276 : State := .search 5405 6912 53 4
private def z276 : Certificate := (decode 4096 (inflate 130 0xe838be0667022fa3ddd29c755621789bb12c3c5abbdd0f05579bdba874055acd10554156d9b8661ee3206f2aa0ab2cdea6b130b94f96fc68d493207a9f2cf8d38d95da54580f6ba14b1c2d8d62ef1e513e0561e99d7b322c002ad66f6704dedd8e4330f717ac10c368d4d62607a9f2b19ff295d9e2a0f991ead1169ecea4f2855f3f5d2860436210a60608ac3d75e65be55)).1
private def s277 : State := .search 6095 7776 59 4
private def z277 : Certificate := (decode 4096 (inflate 89 0x1bac3dda645633bbab32fd94ddf1341e4e7500f95246835085d02045884436c6abe7c0582ebb2ab01f0886c4102ea942eb8c3ca8c37d326cbcce0460cae3658552c3df6c038cc8ec8618c07a02ac0f5c10ead757501e3ca32b03c7a563defa036b3d4b145)).1
private def s278 : State := .search 115 144 43 5
private def z278 : Certificate := (decode 4096 (inflate 60 0x3abdac783f2b01eab0054e4782811627e1ec683c7927bec69577280ac0787973c065f4663af4aa580f3d4b2ea6f510b12ea34bcaa636a9581e5b6b3defa036db557b06)).1
private def s279 : State := .search 115 144 29 5
private def z279 : Certificate := (decode 4096 (inflate 114 0x2185c1f3b375363db1f6c7bc333f65819baac17866f65f432d7ae204eee67c23f356c52aa0ad87eb647f0360bdcc2e7552c630788ac00be0f7737a792d7bc0d779b3db7a1987884dd568bae3fa02ac1ea7a73a8e2b1d0eb3ce6204eee6f547640f32dcc787a5a27f7fa2ea31dee6171b3e018b2aa7a03055d7197e5533a7d6f9c)).1
private def s280 : State := .search 211265 276480 71 3
private def z280 : Certificate := (decode 4096 (inflate 87 0x3d8f07a5685eb943b7ef8b84f7747f8982952a291363dd5e9ad5951a2e6009e4b67e1e99cc8b5fe004f25b3f0f4ce088de1b80794bc723e4f0556abf493baf43a670447e1ee23c7ac11003ca5e3a7caca93781f27c6f41ef8d0783caa607a96dab04)).1
private def s281 : State := .search 4495 5760 67 4
private def z281 : Certificate := (decode 4096 (inflate 82 0x23524c80f6645d4faef2fa10f4f9e934847e667212b03f52f0f4a03756355d7dea587bab5d5b6974aecf8a9bb12690886c4102ea94305c3a8fd469ef01603d57b063052775be2c65e67064042e8858b1ab0072fb1b05d7468e9557b00)).1
private def s282 : State := .search 4495 5760 59 4
private def z282 : Certificate := (decode 4096 (inflate 135 0xeaf303db0dab2a355ce355ee23d6085dff07b8b57a6e7208f5fe33f0f711e433b45d2faef535898481ab322bb9ddcc1d4531e10c9915ccfc0fcc3ef12855d7e19f881ac70b752b441079c2b0f1eeaa63ab1ef3e60643920fd8415739bbdd5acc3dc415ddccfbdd5acd05568bdba81d4531e10c9915ccfeb97ecbd9375594eb93d9d49e06ac07d6c3d0a8cc2fa90c2afc0ac7bccaac3e55)).1
private def s283 : State := .search 4495 5760 53 4
private def z283 : Certificate := (decode 4096 (inflate 86 0x2a4cf1e9897ebb8d52bd9287e586298eaae3394b0a41ee3bc9b79ea7cab20cd2355e874540eaa82b5a6878c8726e10436da27bc58f8f0f5055a66e2907a63c21932f859e2a0f9095af742f4fc29d4083162b1828315800f367c00ac07554158ed5)).1
private def s284 : State := .search 4495 5760 41 4
private def z284 : Certificate := (decode 4096 (inflate 151 0x3cd9f8e4041d54ceb0cb6e05669d062a07c6b26683ca1fb4dd73e4fb4ac63a0c8a1d15df1611fc00f57a1cf79beb71d285853e3e3cc0302450eb215add4655cba8cac079e959648217d7ced7787aa61eb7d8dcd61964229ba52b18e8322874541f21315ce298eaadf16148af43a2be050522bd0e8af80e1738758212c79bab5dfbfa545b1528d6e3a50b0a7c7c79642b450f1338015add442c1e1ef7d0f592085737aee411fce1ab8744)).1
private def s285 : State := .search 219965 287280 61 3
private def z285 : Certificate := (decode 4096 (inflate 77 0x3c0f605e17281ab14f866f0f3bd0b0f4f9c9618a63aab8c1ec11a148c8726df4682acf3600ab59b030182b1a697bab59ae10472d071958b01ea7cab95e1e2137fbe841f4090963421ee607a98f781b021d82831807b04)).1
private def s286 : State := .search 230695 300960 59 3
private def z286 : Certificate := (decode 4096 (inflate 83 0x5aae05745ff23b1393c295c67ae5c695ec9f2d83edd43d56e34a882aa0abfcdc3ac1de85d1b82ef6ec9b8b577ba1e0305754d249908b62a0ad29a4f7432de51bad16f9ddda42589203c798094d62c8561e3c03d63561e01f63605c0df32)).1
private def s287 : State := .search 5365 6840 59 4
private def z287 : Certificate := (decode 4096 (inflate 81 0x1e95d9e2bab5713dba83d54c6f874b41e2a10bc02ac1f0886dda04569707ac6b093ab2cab03c5421740811783ebb8b4e63cf7e603e110db2ab22d44303d4c7962b4b0792780b0e2f442b03c7a56a0154b01ed830db6d52c500df00)).1
private def s288 : State := .search 5365 6840 47 4
private def z288 : Certificate := (decode 4096 (inflate 128 0x975e68cab22cd03d66c0bc2e53e55b866960ef42c3d6b20cd0f190e483f616b75e199f67a5e3ad64bc337a1987b8c15619b9c6cbd93759f181fa9ac60a6480dd7e250b0c64ccaa569eaa962efb823cf4de9f2b0f167a5e391f27b5aafb29ed0cb67f884bfae5fb2f64dd5e4fd207a5767c54dd89349cea2712a3e5a22d3d79b3e045607ea6c8601e608aa560f4a16344)).1
private def s289 : State := .search 5945 7560 53 4
private def z289 : Certificate := (decode 4096 (inflate 80 0x3a05c3a8a63de7ce49a4e75138951f2d03ca8c377c5743bbaaf0db2aac1f0886d955916a2181ea63d295bff0bb61683ebb8a4258ffac740560f367954ac0f2de5b170e7bc2a3e3ca2160f2e7be87a8a8171b54c6d67a961ed45)).1
private def s290 : State := .search 5945 7560 43 4
private def z290 : Certificate := (decode 4096 (inflate 143 0x43d3cf0865ab7c5769d06bdc47ba1d55055c07dbb26af711ee8780f05dedd8e1e32116d12aa0af29a6eb0f2563af6087eb44f7420f93cf9d9340f4aecf15d5ab89edd41cbf652855807500f8118219b058b9d7a563d8f664563c488f171a544e81da2c03ddd1d9dd7a1d8a82abc5ff2926422d33823168278fcd087b32355a211f999c84be1f5d8f273a803ca15663ae4e7516c41cbe1b65604368cacccab0fa55)).1
private def s291 : State := .search 6235 7920 47 4
private def z291 : Certificate := (decode 4096 (inflate 122 0x25dc5abcc0f6de80f04dedd41b3f655e99159ceee60ea298f0e39653ebb07c23f333909598eee60c635333811643ebb07c221b10945665f408016247442b079bd2858b82a1ae942ad46f730c635333811643ebb8a546810247c3b15015843d3d015849d66dedb4e0f15081afcfad8c8dd4c719552c26658a2e2e1d4531b1d7a5543aae8cb01eaf4b796)).1
private def s292 : State := .search 145 180 43 5
private def z292 : Certificate := (decode 4096 (inflate 59 0x78fa674783e4b170f1edbd035603f49258b87b00fdae48879454787a8d2f2a98f2c5807e47db1c3d7ddbdd407d00cebd2a98f385600434aa597531d5aea560f57b00)).1
private def s293 : State := .power 5 6 29 1 5
private def z293 : Certificate := (decode 4096 (inflate 69 0x10db81581f4031b6dbd7d07dcbef51adcb1d9481e3d5a94893b2ac32c1e5195cc7c3466ea98a403c7944303d53d6482345f6b27f2aa3a563c3c5e6fa553e5ee6fa49fcaa5b1f3b4fcaa678fcdf7d)).1
private def s294 : State := .power 5735 7296 41 1 3
private def z294 : Certificate := (decode 4096 (inflate 91 0x5324b8985c6a50ab24cd31d55c603c7b322f23ddcc18c1e2e34af62aa0aae77e930f71a55d6087db46865b3f0f4ce08572bbba5fb2af078f5055ff1b5358981ea7cbbe34e36576951603d2407ef91f1040baa02b1778f03d0158b9d3caa63af4b2ef8215c9ebb)).1
private def s295 : State := .search 5735 7296 53 4
private def z295 : Certificate := (decode 4096 (inflate 87 0x64bf3421ecc8d5689cea299375613dba818c6a667022c87d77169cea250c38b878f6dedb4b01f638e9551f022c0f2a30ddf15d0eeef0cce0c589fdd4b109ce181eeabb9405592d87a3e0c589fc00c2e74f7503cb780ab25d4661b553caa61b6dad45)).1
private def s296 : State := .search 5735 7296 43 4
private def z296 : Certificate := (decode 4096 (inflate 153 0x10e7baf1ee81dce34f334a7d5e615d99c10ba0f7745e9f5798575ef0182ac03edd93716af22ed15caeee94c1f8b1f1e1ea0aae17fca1967a59e1ef0557b3dba8793493dcc36aca8bc9f5df3e480f1e6ad612b98e01810785c0633332b5d8aa9e9f2ae95c9b7ce3b45907bbb5e3ca5e3aab4682adb377bab598f505578bf7fbac3dda645633bb982e1d4531ef3e724d273a89c4a8f9688b4f5e6c1757339f0bb2ac03c7b6f5f40eb79bab0fa55)).1
private def s297 : State := .search 6355 8064 47 4
private def z297 : Certificate := (decode 4096 (inflate 97 0x394c1f8b1f1e1ea0ab4cd83f5358c14a8b49f5dc23f2f367ca8b09f5d83e8fbac02ad87868ce5def2861c5c3c7b6f6dadd7d03fde50c743af2a30df4a8786efa3c2ed8c1a0d4c79452b0f0f2e780cbee0583dd95810d873df6d14d82c5cff75bc058122a32c5de5b6f7528100)).1
private def s298 : State := .search 6665 8448 47 4
private def z298 : Certificate := (decode 4096 (inflate 82 0x236cfd96067cae67b764d979d5f0d9681e4e7500f95246835391e0a04589f83fda5884b3e00581e3d4b0f6b618e5e78a83df9803c333f1c875ec09f6ee8e87a4f7d8b5110ebd2b58d591ad12f6005607c9d58f7bed7dea5977954b145)).1
private def s299 : State := .search 155 192 41 5
private def z299 : Certificate := (decode 4096 (inflate 100 0x83dbf26f7942d53fa4a5726df3880410aef7774becf4bc72f710977733f1958b049e0afc9a07a57678aead5c4f6ee8f52f00f66556e3c36aa63995723dba8363c9a176555f3def8dfc752f8561f959e6eb1e4b323ed30c7a1b068e5c954cfb1b021b4658ba962eba32b006db6b3d4b79c)).1
private def s300 : State := .search 7585 9576 43 4
private def z300 : Certificate := (decode 4096 (inflate 74 0x3f09e8659e9740991bad0798c6a5e1e92b91ddde185db183c38f546045f5f3b03da24f40562e367d1961332c5b13d8ca8d020481a0dd213a5936893d0a8edc11e7a6f429807885d19560fb92aee0607b3d57b00)).1
private def s301 : State := .search 5 6 37 6
private def z301 : Certificate := (decode 4096 (inflate 68 0x1e99d7cde3c5d212cf83159debb9754f1a0f92b7a02b03d37a02ac965c0c6d6a331d7b004f57d6eaa67954c79c33af3592283185c6de5533cdf0040ba9bcaa59b0db6d53795578f36b3d4de55)).1
private def s302 : State := .search 5 6 19 6
private def z302 : Certificate := (decode 4096 (inflate 67 0x7b986de3d2f0fad899a3cf4b176590b2e7936ba06ad27b7536fa558f219275707cecf367c34aa5607aee28f7ea434aa8f3d2cdbd0a62bf4b23fc59587abd2a981eeab07bddd4c7752b0fb00)).1
private def s303 : State := .search 5 6 7 6
private def z303 : Certificate := (decode 4096 (inflate 67 0x63ea63cf4aaddcde8615546ee8cbcd9f0db8160bebba3eea04f1a0d4e4782811c2d10b1e4e7517c2c07d7714a8c9e06b57d40d7dd95e1ed86d87b1f53e7693e349e763c1f9568f3b3e956b7)).1
private def s304 : State := .search 5 6 7 7
private def z304 : Certificate := (decode 4096 (inflate 18 0x2ef1e62970f7378f0f4ab90354c2ef2db7b1ab7)).1
private def s305 : State := .search 5 6 7 8
private def z305 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s306 : State := .search 5 6 7 9
private def z306 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s307 : State := .search 5 6 7 10
private def z307 : Certificate := (decode 4096 (inflate 1 0xf)).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem allRoots : s206.Closed ∧ s303.Closed ∧ s304.Closed ∧ s305.Closed ∧ s306.Closed ∧ s307.Closed := by
  have h0 : s0.Closed :=
    checkCertificate_sound z0 s0 [] True.intro (by decide +kernel)
  have h1 : s1.Closed :=
    checkCertificate_sound z1 s1 [s0] ⟨h0,True.intro⟩ (by decide +kernel)
  have h2 : s2.Closed :=
    checkCertificate_sound z2 s2 [] True.intro (by decide +kernel)
  have h3 : s3.Closed :=
    checkCertificate_sound z3 s3 [s2] ⟨h2,True.intro⟩ (by decide +kernel)
  have h4 : s4.Closed :=
    checkCertificate_sound z4 s4 [s3] ⟨h3,True.intro⟩ (by decide +kernel)
  have h5 : s5.Closed :=
    checkCertificate_sound z5 s5 [s4] ⟨h4,True.intro⟩ (by decide +kernel)
  have h6 : s6.Closed :=
    checkCertificate_sound z6 s6 [] True.intro (by decide +kernel)
  have h7 : s7.Closed :=
    checkCertificate_sound z7 s7 [s6] ⟨h6,True.intro⟩ (by decide +kernel)
  have h8 : s8.Closed :=
    checkCertificate_sound z8 s8 [s7] ⟨h7,True.intro⟩ (by decide +kernel)
  have h9 : s9.Closed :=
    checkCertificate_sound z9 s9 [s8] ⟨h8,True.intro⟩ (by decide +kernel)
  have h10 : s10.Closed :=
    checkCertificate_sound z10 s10 [] True.intro (by decide +kernel)
  have h11 : s11.Closed :=
    checkCertificate_sound z11 s11 [s10] ⟨h10,True.intro⟩ (by decide +kernel)
  have h12 : s12.Closed :=
    checkCertificate_sound z12 s12 [s11] ⟨h11,True.intro⟩ (by decide +kernel)
  have h13 : s13.Closed :=
    checkCertificate_sound z13 s13 [s12] ⟨h12,True.intro⟩ (by decide +kernel)
  have h14 : s14.Closed :=
    checkCertificate_sound z14 s14 [] True.intro (by decide +kernel)
  have h15 : s15.Closed :=
    checkCertificate_sound z15 s15 [s14] ⟨h14,True.intro⟩ (by decide +kernel)
  have h16 : s16.Closed :=
    checkCertificate_sound z16 s16 [s15] ⟨h15,True.intro⟩ (by decide +kernel)
  have h17 : s17.Closed :=
    checkCertificate_sound z17 s17 [s16] ⟨h16,True.intro⟩ (by decide +kernel)
  have h18 : s18.Closed :=
    checkCertificate_sound z18 s18 [] True.intro (by decide +kernel)
  have h19 : s19.Closed :=
    checkCertificate_sound z19 s19 [s18] ⟨h18,True.intro⟩ (by decide +kernel)
  have h20 : s20.Closed :=
    checkCertificate_sound z20 s20 [s19] ⟨h19,True.intro⟩ (by decide +kernel)
  have h21 : s21.Closed :=
    checkCertificate_sound z21 s21 [s20] ⟨h20,True.intro⟩ (by decide +kernel)
  have h22 : s22.Closed :=
    checkCertificate_sound z22 s22 [] True.intro (by decide +kernel)
  have h23 : s23.Closed :=
    checkCertificate_sound z23 s23 [s22] ⟨h22,True.intro⟩ (by decide +kernel)
  have h24 : s24.Closed :=
    checkCertificate_sound z24 s24 [s23] ⟨h23,True.intro⟩ (by decide +kernel)
  have h25 : s25.Closed :=
    checkCertificate_sound z25 s25 [s24] ⟨h24,True.intro⟩ (by decide +kernel)
  have h26 : s26.Closed :=
    checkCertificate_sound z26 s26 [] True.intro (by decide +kernel)
  have h27 : s27.Closed :=
    checkCertificate_sound z27 s27 [s26] ⟨h26,True.intro⟩ (by decide +kernel)
  have h28 : s28.Closed :=
    checkCertificate_sound z28 s28 [s27] ⟨h27,True.intro⟩ (by decide +kernel)
  have h29 : s29.Closed :=
    checkCertificate_sound z29 s29 [s28] ⟨h28,True.intro⟩ (by decide +kernel)
  have h30 : s30.Closed :=
    checkCertificate_sound z30 s30 [] True.intro (by decide +kernel)
  have h31 : s31.Closed :=
    checkCertificate_sound z31 s31 [s30] ⟨h30,True.intro⟩ (by decide +kernel)
  have h32 : s32.Closed :=
    checkCertificate_sound z32 s32 [s31] ⟨h31,True.intro⟩ (by decide +kernel)
  have h33 : s33.Closed :=
    checkCertificate_sound z33 s33 [s32] ⟨h32,True.intro⟩ (by decide +kernel)
  have h34 : s34.Closed :=
    checkCertificate_sound z34 s34 [] True.intro (by decide +kernel)
  have h35 : s35.Closed :=
    checkCertificate_sound z35 s35 [s34] ⟨h34,True.intro⟩ (by decide +kernel)
  have h36 : s36.Closed :=
    checkCertificate_sound z36 s36 [s35] ⟨h35,True.intro⟩ (by decide +kernel)
  have h37 : s37.Closed :=
    checkCertificate_sound z37 s37 [] True.intro (by decide +kernel)
  have h38 : s38.Closed :=
    checkCertificate_sound z38 s38 [s37] ⟨h37,True.intro⟩ (by decide +kernel)
  have h39 : s39.Closed :=
    checkCertificate_sound z39 s39 [s38] ⟨h38,True.intro⟩ (by decide +kernel)
  have h40 : s40.Closed :=
    checkCertificate_sound z40 s40 [] True.intro (by decide +kernel)
  have h41 : s41.Closed :=
    checkCertificate_sound z41 s41 [s40] ⟨h40,True.intro⟩ (by decide +kernel)
  have h42 : s42.Closed :=
    checkCertificate_sound z42 s42 [] True.intro (by decide +kernel)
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
    checkCertificate_sound z48 s48 [s47] ⟨h47,True.intro⟩ (by decide +kernel)
  have h49 : s49.Closed :=
    checkCertificate_sound z49 s49 [s48,s46] ⟨h48,⟨h46,True.intro⟩⟩ (by decide +kernel)
  have h50 : s50.Closed :=
    checkCertificate_sound z50 s50 [s49,s45,s44] ⟨h49,⟨h45,⟨h44,True.intro⟩⟩⟩ (by decide +kernel)
  have h51 : s51.Closed :=
    checkCertificate_sound z51 s51 [s50,s43,s41,s39,s36] ⟨h50,⟨h43,⟨h41,⟨h39,⟨h36,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h52 : s52.Closed :=
    checkCertificate_sound z52 s52 [s51,s33,s29,s25] ⟨h51,⟨h33,⟨h29,⟨h25,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h53 : s53.Closed :=
    checkCertificate_sound z53 s53 [s52,s21,s17] ⟨h52,⟨h21,⟨h17,True.intro⟩⟩⟩ (by decide +kernel)
  have h54 : s54.Closed :=
    checkCertificate_sound z54 s54 [s53,s13,s9] ⟨h53,⟨h13,⟨h9,True.intro⟩⟩⟩ (by decide +kernel)
  have h55 : s55.Closed :=
    checkCertificate_sound z55 s55 [s54,s5,s1] ⟨h54,⟨h5,⟨h1,True.intro⟩⟩⟩ (by decide +kernel)
  have h56 : s56.Closed :=
    checkCertificate_sound z56 s56 [s55] ⟨h55,True.intro⟩ (by decide +kernel)
  have h57 : s57.Closed :=
    checkCertificate_sound z57 s57 [] True.intro (by decide +kernel)
  have h58 : s58.Closed :=
    checkCertificate_sound z58 s58 [s57] ⟨h57,True.intro⟩ (by decide +kernel)
  have h59 : s59.Closed :=
    checkCertificate_sound z59 s59 [] True.intro (by decide +kernel)
  have h60 : s60.Closed :=
    checkCertificate_sound z60 s60 [s59] ⟨h59,True.intro⟩ (by decide +kernel)
  have h61 : s61.Closed :=
    checkCertificate_sound z61 s61 [s60] ⟨h60,True.intro⟩ (by decide +kernel)
  have h62 : s62.Closed :=
    checkCertificate_sound z62 s62 [s61] ⟨h61,True.intro⟩ (by decide +kernel)
  have h63 : s63.Closed :=
    checkCertificate_sound z63 s63 [s62] ⟨h62,True.intro⟩ (by decide +kernel)
  have h64 : s64.Closed :=
    checkCertificate_sound z64 s64 [s63] ⟨h63,True.intro⟩ (by decide +kernel)
  have h65 : s65.Closed :=
    checkCertificate_sound z65 s65 [] True.intro (by decide +kernel)
  have h66 : s66.Closed :=
    checkCertificate_sound z66 s66 [s65] ⟨h65,True.intro⟩ (by decide +kernel)
  have h67 : s67.Closed :=
    checkCertificate_sound z67 s67 [s66] ⟨h66,True.intro⟩ (by decide +kernel)
  have h68 : s68.Closed :=
    checkCertificate_sound z68 s68 [s67] ⟨h67,True.intro⟩ (by decide +kernel)
  have h69 : s69.Closed :=
    checkCertificate_sound z69 s69 [s68] ⟨h68,True.intro⟩ (by decide +kernel)
  have h70 : s70.Closed :=
    checkCertificate_sound z70 s70 [] True.intro (by decide +kernel)
  have h71 : s71.Closed :=
    checkCertificate_sound z71 s71 [s70] ⟨h70,True.intro⟩ (by decide +kernel)
  have h72 : s72.Closed :=
    checkCertificate_sound z72 s72 [s71] ⟨h71,True.intro⟩ (by decide +kernel)
  have h73 : s73.Closed :=
    checkCertificate_sound z73 s73 [s72] ⟨h72,True.intro⟩ (by decide +kernel)
  have h74 : s74.Closed :=
    checkCertificate_sound z74 s74 [] True.intro (by decide +kernel)
  have h75 : s75.Closed :=
    checkCertificate_sound z75 s75 [s74] ⟨h74,True.intro⟩ (by decide +kernel)
  have h76 : s76.Closed :=
    checkCertificate_sound z76 s76 [s75] ⟨h75,True.intro⟩ (by decide +kernel)
  have h77 : s77.Closed :=
    checkCertificate_sound z77 s77 [] True.intro (by decide +kernel)
  have h78 : s78.Closed :=
    checkCertificate_sound z78 s78 [s77] ⟨h77,True.intro⟩ (by decide +kernel)
  have h79 : s79.Closed :=
    checkCertificate_sound z79 s79 [s78] ⟨h78,True.intro⟩ (by decide +kernel)
  have h80 : s80.Closed :=
    checkCertificate_sound z80 s80 [] True.intro (by decide +kernel)
  have h81 : s81.Closed :=
    checkCertificate_sound z81 s81 [s80] ⟨h80,True.intro⟩ (by decide +kernel)
  have h82 : s82.Closed :=
    checkCertificate_sound z82 s82 [s81] ⟨h81,True.intro⟩ (by decide +kernel)
  have h83 : s83.Closed :=
    checkCertificate_sound z83 s83 [] True.intro (by decide +kernel)
  have h84 : s84.Closed :=
    checkCertificate_sound z84 s84 [s83] ⟨h83,True.intro⟩ (by decide +kernel)
  have h85 : s85.Closed :=
    checkCertificate_sound z85 s85 [] True.intro (by decide +kernel)
  have h86 : s86.Closed :=
    checkCertificate_sound z86 s86 [s85] ⟨h85,True.intro⟩ (by decide +kernel)
  have h87 : s87.Closed :=
    checkCertificate_sound z87 s87 [] True.intro (by decide +kernel)
  have h88 : s88.Closed :=
    checkCertificate_sound z88 s88 [s87] ⟨h87,True.intro⟩ (by decide +kernel)
  have h89 : s89.Closed :=
    checkCertificate_sound z89 s89 [] True.intro (by decide +kernel)
  have h90 : s90.Closed :=
    checkCertificate_sound z90 s90 [] True.intro (by decide +kernel)
  have h91 : s91.Closed :=
    checkCertificate_sound z91 s91 [] True.intro (by decide +kernel)
  have h92 : s92.Closed :=
    checkCertificate_sound z92 s92 [] True.intro (by decide +kernel)
  have h93 : s93.Closed :=
    checkCertificate_sound z93 s93 [s92,s91,s90] ⟨h92,⟨h91,⟨h90,True.intro⟩⟩⟩ (by decide +kernel)
  have h94 : s94.Closed :=
    checkCertificate_sound z94 s94 [s93,s89,s88,s86,s84] ⟨h93,⟨h89,⟨h88,⟨h86,⟨h84,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h95 : s95.Closed :=
    checkCertificate_sound z95 s95 [s94,s82,s79,s76,s73,s69] ⟨h94,⟨h82,⟨h79,⟨h76,⟨h73,⟨h69,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h96 : s96.Closed :=
    checkCertificate_sound z96 s96 [] True.intro (by decide +kernel)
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
    checkCertificate_sound z102 s102 [] True.intro (by decide +kernel)
  have h103 : s103.Closed :=
    checkCertificate_sound z103 s103 [] True.intro (by decide +kernel)
  have h104 : s104.Closed :=
    checkCertificate_sound z104 s104 [] True.intro (by decide +kernel)
  have h105 : s105.Closed :=
    checkCertificate_sound z105 s105 [s104] ⟨h104,True.intro⟩ (by decide +kernel)
  have h106 : s106.Closed :=
    checkCertificate_sound z106 s106 [s105,s103,s102,s101,s100] ⟨h105,⟨h103,⟨h102,⟨h101,⟨h100,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h107 : s107.Closed :=
    checkCertificate_sound z107 s107 [s106,s99,s98,s97] ⟨h106,⟨h99,⟨h98,⟨h97,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h108 : s108.Closed :=
    checkCertificate_sound z108 s108 [s107,s96] ⟨h107,⟨h96,True.intro⟩⟩ (by decide +kernel)
  have h109 : s109.Closed :=
    checkCertificate_sound z109 s109 [s95,s64,s58,s108] ⟨h95,⟨h64,⟨h58,⟨h108,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h110 : s110.Closed :=
    checkCertificate_sound z110 s110 [] True.intro (by decide +kernel)
  have h111 : s111.Closed :=
    checkCertificate_sound z111 s111 [s110] ⟨h110,True.intro⟩ (by decide +kernel)
  have h112 : s112.Closed :=
    checkCertificate_sound z112 s112 [s111] ⟨h111,True.intro⟩ (by decide +kernel)
  have h113 : s113.Closed :=
    checkCertificate_sound z113 s113 [s112] ⟨h112,True.intro⟩ (by decide +kernel)
  have h114 : s114.Closed :=
    checkCertificate_sound z114 s114 [s113] ⟨h113,True.intro⟩ (by decide +kernel)
  have h115 : s115.Closed :=
    checkCertificate_sound z115 s115 [s114] ⟨h114,True.intro⟩ (by decide +kernel)
  have h116 : s116.Closed :=
    checkCertificate_sound z116 s116 [s115] ⟨h115,True.intro⟩ (by decide +kernel)
  have h117 : s117.Closed :=
    checkCertificate_sound z117 s117 [] True.intro (by decide +kernel)
  have h118 : s118.Closed :=
    checkCertificate_sound z118 s118 [s117] ⟨h117,True.intro⟩ (by decide +kernel)
  have h119 : s119.Closed :=
    checkCertificate_sound z119 s119 [s118] ⟨h118,True.intro⟩ (by decide +kernel)
  have h120 : s120.Closed :=
    checkCertificate_sound z120 s120 [] True.intro (by decide +kernel)
  have h121 : s121.Closed :=
    checkCertificate_sound z121 s121 [] True.intro (by decide +kernel)
  have h122 : s122.Closed :=
    checkCertificate_sound z122 s122 [s121] ⟨h121,True.intro⟩ (by decide +kernel)
  have h123 : s123.Closed :=
    checkCertificate_sound z123 s123 [s122] ⟨h122,True.intro⟩ (by decide +kernel)
  have h124 : s124.Closed :=
    checkCertificate_sound z124 s124 [] True.intro (by decide +kernel)
  have h125 : s125.Closed :=
    checkCertificate_sound z125 s125 [] True.intro (by decide +kernel)
  have h126 : s126.Closed :=
    checkCertificate_sound z126 s126 [s125] ⟨h125,True.intro⟩ (by decide +kernel)
  have h127 : s127.Closed :=
    checkCertificate_sound z127 s127 [] True.intro (by decide +kernel)
  have h128 : s128.Closed :=
    checkCertificate_sound z128 s128 [s126,s127] ⟨h126,⟨h127,True.intro⟩⟩ (by decide +kernel)
  have h129 : s129.Closed :=
    checkCertificate_sound z129 s129 [] True.intro (by decide +kernel)
  have h130 : s130.Closed :=
    checkCertificate_sound z130 s130 [s129] ⟨h129,True.intro⟩ (by decide +kernel)
  have h131 : s131.Closed :=
    checkCertificate_sound z131 s131 [] True.intro (by decide +kernel)
  have h132 : s132.Closed :=
    checkCertificate_sound z132 s132 [] True.intro (by decide +kernel)
  have h133 : s133.Closed :=
    checkCertificate_sound z133 s133 [s132] ⟨h132,True.intro⟩ (by decide +kernel)
  have h134 : s134.Closed :=
    checkCertificate_sound z134 s134 [] True.intro (by decide +kernel)
  have h135 : s135.Closed :=
    checkCertificate_sound z135 s135 [] True.intro (by decide +kernel)
  have h136 : s136.Closed :=
    checkCertificate_sound z136 s136 [s135] ⟨h135,True.intro⟩ (by decide +kernel)
  have h137 : s137.Closed :=
    checkCertificate_sound z137 s137 [] True.intro (by decide +kernel)
  have h138 : s138.Closed :=
    checkCertificate_sound z138 s138 [] True.intro (by decide +kernel)
  have h139 : s139.Closed :=
    checkCertificate_sound z139 s139 [s138,s137,s136,s133,s134,s130,s131] ⟨h138,⟨h137,⟨h136,⟨h133,⟨h134,⟨h130,⟨h131,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h140 : s140.Closed :=
    checkCertificate_sound z140 s140 [s139,s128,s123,s124,s119,s120,s116] ⟨h139,⟨h128,⟨h123,⟨h124,⟨h119,⟨h120,⟨h116,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h141 : s141.Closed :=
    checkCertificate_sound z141 s141 [] True.intro (by decide +kernel)
  have h142 : s142.Closed :=
    checkCertificate_sound z142 s142 [] True.intro (by decide +kernel)
  have h143 : s143.Closed :=
    checkCertificate_sound z143 s143 [] True.intro (by decide +kernel)
  have h144 : s144.Closed :=
    checkCertificate_sound z144 s144 [] True.intro (by decide +kernel)
  have h145 : s145.Closed :=
    checkCertificate_sound z145 s145 [] True.intro (by decide +kernel)
  have h146 : s146.Closed :=
    checkCertificate_sound z146 s146 [] True.intro (by decide +kernel)
  have h147 : s147.Closed :=
    checkCertificate_sound z147 s147 [] True.intro (by decide +kernel)
  have h148 : s148.Closed :=
    checkCertificate_sound z148 s148 [s147,s146,s145] ⟨h147,⟨h146,⟨h145,True.intro⟩⟩⟩ (by decide +kernel)
  have h149 : s149.Closed :=
    checkCertificate_sound z149 s149 [s148,s144,s143] ⟨h148,⟨h144,⟨h143,True.intro⟩⟩⟩ (by decide +kernel)
  have h150 : s150.Closed :=
    checkCertificate_sound z150 s150 [s149,s142,s141] ⟨h149,⟨h142,⟨h141,True.intro⟩⟩⟩ (by decide +kernel)
  have h151 : s151.Closed :=
    checkCertificate_sound z151 s151 [] True.intro (by decide +kernel)
  have h152 : s152.Closed :=
    checkCertificate_sound z152 s152 [s151] ⟨h151,True.intro⟩ (by decide +kernel)
  have h153 : s153.Closed :=
    checkCertificate_sound z153 s153 [] True.intro (by decide +kernel)
  have h154 : s154.Closed :=
    checkCertificate_sound z154 s154 [s153] ⟨h153,True.intro⟩ (by decide +kernel)
  have h155 : s155.Closed :=
    checkCertificate_sound z155 s155 [s154] ⟨h154,True.intro⟩ (by decide +kernel)
  have h156 : s156.Closed :=
    checkCertificate_sound z156 s156 [s155] ⟨h155,True.intro⟩ (by decide +kernel)
  have h157 : s157.Closed :=
    checkCertificate_sound z157 s157 [] True.intro (by decide +kernel)
  have h158 : s158.Closed :=
    checkCertificate_sound z158 s158 [s157] ⟨h157,True.intro⟩ (by decide +kernel)
  have h159 : s159.Closed :=
    checkCertificate_sound z159 s159 [s158] ⟨h158,True.intro⟩ (by decide +kernel)
  have h160 : s160.Closed :=
    checkCertificate_sound z160 s160 [] True.intro (by decide +kernel)
  have h161 : s161.Closed :=
    checkCertificate_sound z161 s161 [] True.intro (by decide +kernel)
  have h162 : s162.Closed :=
    checkCertificate_sound z162 s162 [s161] ⟨h161,True.intro⟩ (by decide +kernel)
  have h163 : s163.Closed :=
    checkCertificate_sound z163 s163 [] True.intro (by decide +kernel)
  have h164 : s164.Closed :=
    checkCertificate_sound z164 s164 [s162,s163] ⟨h162,⟨h163,True.intro⟩⟩ (by decide +kernel)
  have h165 : s165.Closed :=
    checkCertificate_sound z165 s165 [] True.intro (by decide +kernel)
  have h166 : s166.Closed :=
    checkCertificate_sound z166 s166 [s165] ⟨h165,True.intro⟩ (by decide +kernel)
  have h167 : s167.Closed :=
    checkCertificate_sound z167 s167 [] True.intro (by decide +kernel)
  have h168 : s168.Closed :=
    checkCertificate_sound z168 s168 [s167] ⟨h167,True.intro⟩ (by decide +kernel)
  have h169 : s169.Closed :=
    checkCertificate_sound z169 s169 [] True.intro (by decide +kernel)
  have h170 : s170.Closed :=
    checkCertificate_sound z170 s170 [] True.intro (by decide +kernel)
  have h171 : s171.Closed :=
    checkCertificate_sound z171 s171 [] True.intro (by decide +kernel)
  have h172 : s172.Closed :=
    checkCertificate_sound z172 s172 [s171,s170,s169,s168,s166] ⟨h171,⟨h170,⟨h169,⟨h168,⟨h166,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h173 : s173.Closed :=
    checkCertificate_sound z173 s173 [s172,s164,s159,s160,s156] ⟨h172,⟨h164,⟨h159,⟨h160,⟨h156,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h174 : s174.Closed :=
    checkCertificate_sound z174 s174 [] True.intro (by decide +kernel)
  have h175 : s175.Closed :=
    checkCertificate_sound z175 s175 [] True.intro (by decide +kernel)
  have h176 : s176.Closed :=
    checkCertificate_sound z176 s176 [] True.intro (by decide +kernel)
  have h177 : s177.Closed :=
    checkCertificate_sound z177 s177 [] True.intro (by decide +kernel)
  have h178 : s178.Closed :=
    checkCertificate_sound z178 s178 [] True.intro (by decide +kernel)
  have h179 : s179.Closed :=
    checkCertificate_sound z179 s179 [s178,s177,s176,s175] ⟨h178,⟨h177,⟨h176,⟨h175,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h180 : s180.Closed :=
    checkCertificate_sound z180 s180 [s179,s174] ⟨h179,⟨h174,True.intro⟩⟩ (by decide +kernel)
  have h181 : s181.Closed :=
    checkCertificate_sound z181 s181 [] True.intro (by decide +kernel)
  have h182 : s182.Closed :=
    checkCertificate_sound z182 s182 [s181] ⟨h181,True.intro⟩ (by decide +kernel)
  have h183 : s183.Closed :=
    checkCertificate_sound z183 s183 [] True.intro (by decide +kernel)
  have h184 : s184.Closed :=
    checkCertificate_sound z184 s184 [s183] ⟨h183,True.intro⟩ (by decide +kernel)
  have h185 : s185.Closed :=
    checkCertificate_sound z185 s185 [] True.intro (by decide +kernel)
  have h186 : s186.Closed :=
    checkCertificate_sound z186 s186 [] True.intro (by decide +kernel)
  have h187 : s187.Closed :=
    checkCertificate_sound z187 s187 [] True.intro (by decide +kernel)
  have h188 : s188.Closed :=
    checkCertificate_sound z188 s188 [] True.intro (by decide +kernel)
  have h189 : s189.Closed :=
    checkCertificate_sound z189 s189 [] True.intro (by decide +kernel)
  have h190 : s190.Closed :=
    checkCertificate_sound z190 s190 [] True.intro (by decide +kernel)
  have h191 : s191.Closed :=
    checkCertificate_sound z191 s191 [s190,s189,s188,s186,s187] ⟨h190,⟨h189,⟨h188,⟨h186,⟨h187,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h192 : s192.Closed :=
    checkCertificate_sound z192 s192 [] True.intro (by decide +kernel)
  have h193 : s193.Closed :=
    checkCertificate_sound z193 s193 [] True.intro (by decide +kernel)
  have h194 : s194.Closed :=
    checkCertificate_sound z194 s194 [] True.intro (by decide +kernel)
  have h195 : s195.Closed :=
    checkCertificate_sound z195 s195 [s194] ⟨h194,True.intro⟩ (by decide +kernel)
  have h196 : s196.Closed :=
    checkCertificate_sound z196 s196 [] True.intro (by decide +kernel)
  have h197 : s197.Closed :=
    checkCertificate_sound z197 s197 [s195,s193,s192,s196] ⟨h195,⟨h193,⟨h192,⟨h196,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h198 : s198.Closed :=
    checkCertificate_sound z198 s198 [] True.intro (by decide +kernel)
  have h199 : s199.Closed :=
    checkCertificate_sound z199 s199 [] True.intro (by decide +kernel)
  have h200 : s200.Closed :=
    checkCertificate_sound z200 s200 [] True.intro (by decide +kernel)
  have h201 : s201.Closed :=
    checkCertificate_sound z201 s201 [s200] ⟨h200,True.intro⟩ (by decide +kernel)
  have h202 : s202.Closed :=
    checkCertificate_sound z202 s202 [] True.intro (by decide +kernel)
  have h203 : s203.Closed :=
    checkCertificate_sound z203 s203 [] True.intro (by decide +kernel)
  have h204 : s204.Closed :=
    checkCertificate_sound z204 s204 [s202,s203,s199,s198,s201] ⟨h202,⟨h203,⟨h199,⟨h198,⟨h201,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h205 : s205.Closed :=
    checkCertificate_sound z205 s205 [s204,s191,s184,s185,s197,s173,s180,s182,s140,s150,s152,s109,s56] ⟨h204,⟨h191,⟨h184,⟨h185,⟨h197,⟨h173,⟨h180,⟨h182,⟨h140,⟨h150,⟨h152,⟨h109,⟨h56,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h206 : s206.Closed :=
    checkCertificate_sound z206 s206 [s205] ⟨h205,True.intro⟩ (by decide +kernel)
  have h207 : s207.Closed :=
    checkCertificate_sound z207 s207 [] True.intro (by decide +kernel)
  have h208 : s208.Closed :=
    checkCertificate_sound z208 s208 [] True.intro (by decide +kernel)
  have h209 : s209.Closed :=
    checkCertificate_sound z209 s209 [] True.intro (by decide +kernel)
  have h210 : s210.Closed :=
    checkCertificate_sound z210 s210 [] True.intro (by decide +kernel)
  have h211 : s211.Closed :=
    checkCertificate_sound z211 s211 [s210] ⟨h210,True.intro⟩ (by decide +kernel)
  have h212 : s212.Closed :=
    checkCertificate_sound z212 s212 [] True.intro (by decide +kernel)
  have h213 : s213.Closed :=
    checkCertificate_sound z213 s213 [s212] ⟨h212,True.intro⟩ (by decide +kernel)
  have h214 : s214.Closed :=
    checkCertificate_sound z214 s214 [s213] ⟨h213,True.intro⟩ (by decide +kernel)
  have h215 : s215.Closed :=
    checkCertificate_sound z215 s215 [] True.intro (by decide +kernel)
  have h216 : s216.Closed :=
    checkCertificate_sound z216 s216 [s215] ⟨h215,True.intro⟩ (by decide +kernel)
  have h217 : s217.Closed :=
    checkCertificate_sound z217 s217 [s216] ⟨h216,True.intro⟩ (by decide +kernel)
  have h218 : s218.Closed :=
    checkCertificate_sound z218 s218 [] True.intro (by decide +kernel)
  have h219 : s219.Closed :=
    checkCertificate_sound z219 s219 [s218] ⟨h218,True.intro⟩ (by decide +kernel)
  have h220 : s220.Closed :=
    checkCertificate_sound z220 s220 [] True.intro (by decide +kernel)
  have h221 : s221.Closed :=
    checkCertificate_sound z221 s221 [s220] ⟨h220,True.intro⟩ (by decide +kernel)
  have h222 : s222.Closed :=
    checkCertificate_sound z222 s222 [] True.intro (by decide +kernel)
  have h223 : s223.Closed :=
    checkCertificate_sound z223 s223 [] True.intro (by decide +kernel)
  have h224 : s224.Closed :=
    checkCertificate_sound z224 s224 [s223] ⟨h223,True.intro⟩ (by decide +kernel)
  have h225 : s225.Closed :=
    checkCertificate_sound z225 s225 [s224,s222,s221] ⟨h224,⟨h222,⟨h221,True.intro⟩⟩⟩ (by decide +kernel)
  have h226 : s226.Closed :=
    checkCertificate_sound z226 s226 [s225,s219,s217,s214] ⟨h225,⟨h219,⟨h217,⟨h214,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h227 : s227.Closed :=
    checkCertificate_sound z227 s227 [s226,s211,s209,s208] ⟨h226,⟨h211,⟨h209,⟨h208,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h228 : s228.Closed :=
    checkCertificate_sound z228 s228 [s227] ⟨h227,True.intro⟩ (by decide +kernel)
  have h229 : s229.Closed :=
    checkCertificate_sound z229 s229 [] True.intro (by decide +kernel)
  have h230 : s230.Closed :=
    checkCertificate_sound z230 s230 [s229] ⟨h229,True.intro⟩ (by decide +kernel)
  have h231 : s231.Closed :=
    checkCertificate_sound z231 s231 [s230] ⟨h230,True.intro⟩ (by decide +kernel)
  have h232 : s232.Closed :=
    checkCertificate_sound z232 s232 [] True.intro (by decide +kernel)
  have h233 : s233.Closed :=
    checkCertificate_sound z233 s233 [s232] ⟨h232,True.intro⟩ (by decide +kernel)
  have h234 : s234.Closed :=
    checkCertificate_sound z234 s234 [s233] ⟨h233,True.intro⟩ (by decide +kernel)
  have h235 : s235.Closed :=
    checkCertificate_sound z235 s235 [s234] ⟨h234,True.intro⟩ (by decide +kernel)
  have h236 : s236.Closed :=
    checkCertificate_sound z236 s236 [] True.intro (by decide +kernel)
  have h237 : s237.Closed :=
    checkCertificate_sound z237 s237 [s236] ⟨h236,True.intro⟩ (by decide +kernel)
  have h238 : s238.Closed :=
    checkCertificate_sound z238 s238 [s237] ⟨h237,True.intro⟩ (by decide +kernel)
  have h239 : s239.Closed :=
    checkCertificate_sound z239 s239 [s238] ⟨h238,True.intro⟩ (by decide +kernel)
  have h240 : s240.Closed :=
    checkCertificate_sound z240 s240 [] True.intro (by decide +kernel)
  have h241 : s241.Closed :=
    checkCertificate_sound z241 s241 [s240] ⟨h240,True.intro⟩ (by decide +kernel)
  have h242 : s242.Closed :=
    checkCertificate_sound z242 s242 [s241] ⟨h241,True.intro⟩ (by decide +kernel)
  have h243 : s243.Closed :=
    checkCertificate_sound z243 s243 [s242] ⟨h242,True.intro⟩ (by decide +kernel)
  have h244 : s244.Closed :=
    checkCertificate_sound z244 s244 [] True.intro (by decide +kernel)
  have h245 : s245.Closed :=
    checkCertificate_sound z245 s245 [s244] ⟨h244,True.intro⟩ (by decide +kernel)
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
    checkCertificate_sound z251 s251 [s250,s249,s248] ⟨h250,⟨h249,⟨h248,True.intro⟩⟩⟩ (by decide +kernel)
  have h252 : s252.Closed :=
    checkCertificate_sound z252 s252 [s251,s246,s243] ⟨h251,⟨h246,⟨h243,True.intro⟩⟩⟩ (by decide +kernel)
  have h253 : s253.Closed :=
    checkCertificate_sound z253 s253 [s252,s239,s235] ⟨h252,⟨h239,⟨h235,True.intro⟩⟩⟩ (by decide +kernel)
  have h254 : s254.Closed :=
    checkCertificate_sound z254 s254 [s253,s231] ⟨h253,⟨h231,True.intro⟩⟩ (by decide +kernel)
  have h255 : s255.Closed :=
    checkCertificate_sound z255 s255 [] True.intro (by decide +kernel)
  have h256 : s256.Closed :=
    checkCertificate_sound z256 s256 [s255] ⟨h255,True.intro⟩ (by decide +kernel)
  have h257 : s257.Closed :=
    checkCertificate_sound z257 s257 [s256] ⟨h256,True.intro⟩ (by decide +kernel)
  have h258 : s258.Closed :=
    checkCertificate_sound z258 s258 [s257] ⟨h257,True.intro⟩ (by decide +kernel)
  have h259 : s259.Closed :=
    checkCertificate_sound z259 s259 [] True.intro (by decide +kernel)
  have h260 : s260.Closed :=
    checkCertificate_sound z260 s260 [s259] ⟨h259,True.intro⟩ (by decide +kernel)
  have h261 : s261.Closed :=
    checkCertificate_sound z261 s261 [s260] ⟨h260,True.intro⟩ (by decide +kernel)
  have h262 : s262.Closed :=
    checkCertificate_sound z262 s262 [s261] ⟨h261,True.intro⟩ (by decide +kernel)
  have h263 : s263.Closed :=
    checkCertificate_sound z263 s263 [s262] ⟨h262,True.intro⟩ (by decide +kernel)
  have h264 : s264.Closed :=
    checkCertificate_sound z264 s264 [] True.intro (by decide +kernel)
  have h265 : s265.Closed :=
    checkCertificate_sound z265 s265 [s264] ⟨h264,True.intro⟩ (by decide +kernel)
  have h266 : s266.Closed :=
    checkCertificate_sound z266 s266 [s265] ⟨h265,True.intro⟩ (by decide +kernel)
  have h267 : s267.Closed :=
    checkCertificate_sound z267 s267 [s266] ⟨h266,True.intro⟩ (by decide +kernel)
  have h268 : s268.Closed :=
    checkCertificate_sound z268 s268 [] True.intro (by decide +kernel)
  have h269 : s269.Closed :=
    checkCertificate_sound z269 s269 [s268] ⟨h268,True.intro⟩ (by decide +kernel)
  have h270 : s270.Closed :=
    checkCertificate_sound z270 s270 [s269] ⟨h269,True.intro⟩ (by decide +kernel)
  have h271 : s271.Closed :=
    checkCertificate_sound z271 s271 [s270] ⟨h270,True.intro⟩ (by decide +kernel)
  have h272 : s272.Closed :=
    checkCertificate_sound z272 s272 [] True.intro (by decide +kernel)
  have h273 : s273.Closed :=
    checkCertificate_sound z273 s273 [s272] ⟨h272,True.intro⟩ (by decide +kernel)
  have h274 : s274.Closed :=
    checkCertificate_sound z274 s274 [s273] ⟨h273,True.intro⟩ (by decide +kernel)
  have h275 : s275.Closed :=
    checkCertificate_sound z275 s275 [] True.intro (by decide +kernel)
  have h276 : s276.Closed :=
    checkCertificate_sound z276 s276 [s275] ⟨h275,True.intro⟩ (by decide +kernel)
  have h277 : s277.Closed :=
    checkCertificate_sound z277 s277 [] True.intro (by decide +kernel)
  have h278 : s278.Closed :=
    checkCertificate_sound z278 s278 [s277,s276,s274] ⟨h277,⟨h276,⟨h274,True.intro⟩⟩⟩ (by decide +kernel)
  have h279 : s279.Closed :=
    checkCertificate_sound z279 s279 [s278,s271,s267,s263,s258] ⟨h278,⟨h271,⟨h267,⟨h263,⟨h258,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h280 : s280.Closed :=
    checkCertificate_sound z280 s280 [] True.intro (by decide +kernel)
  have h281 : s281.Closed :=
    checkCertificate_sound z281 s281 [] True.intro (by decide +kernel)
  have h282 : s282.Closed :=
    checkCertificate_sound z282 s282 [s281] ⟨h281,True.intro⟩ (by decide +kernel)
  have h283 : s283.Closed :=
    checkCertificate_sound z283 s283 [s282] ⟨h282,True.intro⟩ (by decide +kernel)
  have h284 : s284.Closed :=
    checkCertificate_sound z284 s284 [s283,s280] ⟨h283,⟨h280,True.intro⟩⟩ (by decide +kernel)
  have h285 : s285.Closed :=
    checkCertificate_sound z285 s285 [] True.intro (by decide +kernel)
  have h286 : s286.Closed :=
    checkCertificate_sound z286 s286 [] True.intro (by decide +kernel)
  have h287 : s287.Closed :=
    checkCertificate_sound z287 s287 [] True.intro (by decide +kernel)
  have h288 : s288.Closed :=
    checkCertificate_sound z288 s288 [s287] ⟨h287,True.intro⟩ (by decide +kernel)
  have h289 : s289.Closed :=
    checkCertificate_sound z289 s289 [] True.intro (by decide +kernel)
  have h290 : s290.Closed :=
    checkCertificate_sound z290 s290 [s289] ⟨h289,True.intro⟩ (by decide +kernel)
  have h291 : s291.Closed :=
    checkCertificate_sound z291 s291 [] True.intro (by decide +kernel)
  have h292 : s292.Closed :=
    checkCertificate_sound z292 s292 [s291] ⟨h291,True.intro⟩ (by decide +kernel)
  have h293 : s293.Closed :=
    checkCertificate_sound z293 s293 [s292,s290,s288,s286,s285,s284] ⟨h292,⟨h290,⟨h288,⟨h286,⟨h285,⟨h284,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h294 : s294.Closed :=
    checkCertificate_sound z294 s294 [] True.intro (by decide +kernel)
  have h295 : s295.Closed :=
    checkCertificate_sound z295 s295 [] True.intro (by decide +kernel)
  have h296 : s296.Closed :=
    checkCertificate_sound z296 s296 [s295] ⟨h295,True.intro⟩ (by decide +kernel)
  have h297 : s297.Closed :=
    checkCertificate_sound z297 s297 [] True.intro (by decide +kernel)
  have h298 : s298.Closed :=
    checkCertificate_sound z298 s298 [] True.intro (by decide +kernel)
  have h299 : s299.Closed :=
    checkCertificate_sound z299 s299 [s298,s297] ⟨h298,⟨h297,True.intro⟩⟩ (by decide +kernel)
  have h300 : s300.Closed :=
    checkCertificate_sound z300 s300 [] True.intro (by decide +kernel)
  have h301 : s301.Closed :=
    checkCertificate_sound z301 s301 [s300] ⟨h300,True.intro⟩ (by decide +kernel)
  have h302 : s302.Closed :=
    checkCertificate_sound z302 s302 [s301,s299,s296,s294,s293,s279,s254] ⟨h301,⟨h299,⟨h296,⟨h294,⟨h293,⟨h279,⟨h254,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h303 : s303.Closed :=
    checkCertificate_sound z303 s303 [s302,s228,s207] ⟨h302,⟨h228,⟨h207,True.intro⟩⟩⟩ (by decide +kernel)
  have h304 : s304.Closed :=
    checkCertificate_sound z304 s304 [] True.intro (by decide +kernel)
  have h305 : s305.Closed :=
    checkCertificate_sound z305 s305 [] True.intro (by decide +kernel)
  have h306 : s306.Closed :=
    checkCertificate_sound z306 s306 [] True.intro (by decide +kernel)
  have h307 : s307.Closed :=
    checkCertificate_sound z307 s307 [] True.intro (by decide +kernel)
  exact ⟨h206, h303, h304, h305, h306, h307⟩

private theorem close0 : (State.search 5 6 7 5).Closed := allRoots.1
private theorem close1 : (State.search 5 6 7 6).Closed := allRoots.2.1
private theorem close2 : (State.search 5 6 7 7).Closed := allRoots.2.2.1
private theorem close3 : (State.search 5 6 7 8).Closed := allRoots.2.2.2.1
private theorem close4 : (State.search 5 6 7 9).Closed := allRoots.2.2.2.2.1
private theorem close5 : (State.search 5 6 7 10).Closed := allRoots.2.2.2.2.2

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
    (repeated : 2 ≤ n.factorization q) (partition : 7 ≤ n.primeFactors.card ∧ n.factorization 5 = 1) :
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
    omega
  · by_cases one : n.factorization 5 = 1
    · have five := one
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
          · have tailRepeat : LastRepeated ys := by
              cases ys with
              | nil => simp at length
              | cons z zs => exact rep
            rw [five] at hAd
            exact close0 ys (by decide) fits length tailRepeat hAd
          · have tailRepeat : LastRepeated ys := by
              cases ys with
              | nil => simp at length
              | cons z zs => exact rep
            rw [five] at hAd
            exact close1 ys (by decide) fits length tailRepeat hAd
          · have tailRepeat : LastRepeated ys := by
              cases ys with
              | nil => simp at length
              | cons z zs => exact rep
            rw [five] at hAd
            exact close2 ys (by decide) fits length tailRepeat hAd
          · have tailRepeat : LastRepeated ys := by
              cases ys with
              | nil => simp at length
              | cons z zs => exact rep
            rw [five] at hAd
            exact close3 ys (by decide) fits length tailRepeat hAd
          · have tailRepeat : LastRepeated ys := by
              cases ys with
              | nil => simp at length
              | cons z zs => exact rep
            rw [five] at hAd
            exact close4 ys (by decide) fits length tailRepeat hAd
          · have tailRepeat : LastRepeated ys := by
              cases ys with
              | nil => simp at length
              | cons z zs => exact rep
            rw [five] at hAd
            exact close5 ys (by decide) fits length tailRepeat hAd
        exact witnessFromCoordinates exp3 coords nEq hm
    · have five : 2 ≤ n.factorization 5 := by omega
      omega

end OddValuation14

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1.H3 := by
  intro n q exp3 bound odd abundant primitive hq largest repeated partition
  exact OddValuation14.primitiveClassification bound odd abundant primitive exp3 hq largest repeated partition
