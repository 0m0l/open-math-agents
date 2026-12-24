import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib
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
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
namespace OddWeirdSubproblems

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

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

structure Box where
  slots : List Slot
  next : ℕ
  remaining : ℕ

def Box.Matches (b : Box) (xs ys : Coordinates) : Prop :=
  List.Forall₂ Slot.Fits b.slots xs ∧ TailFits b.next ys ∧ ys.length = b.remaining

def Box.Closed (b : Box) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → False

def Box.minimum (b : Box) : Coordinates := b.slots.map Slot.minimum

def Box.upper (b : Box) : ℚ := (b.slots.map Slot.upper).prod * tailUpper b.next b.remaining

def Slot.upperNum (s : Slot) : ℕ :=
  if s.fixed then powerSum s.prime s.exponent else s.prime

def Slot.upperDen (s : Slot) : ℕ :=
  if s.fixed then s.prime ^ s.exponent else s.prime - 1

def tailNum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => p * tailNum (p + 2) r

def tailDen : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => (p - 1) * tailDen (p + 2) r

def Box.upperNum (b : Box) : ℕ := (b.slots.map Slot.upperNum).prod * tailNum b.next b.remaining

def Box.upperDen (b : Box) : ℕ := (b.slots.map Slot.upperDen).prod * tailDen b.next b.remaining

theorem Slot.upper_eq (s : Slot) (hp : 1 < s.prime) :
    s.upper = (s.upperNum : ℚ) / (s.upperDen : ℚ) := by
  cases hs : s.fixed
  · have h : 1 ≤ s.prime := by omega
    simp [Slot.upper, Slot.upperNum, Slot.upperDen, hs, limitingIndex, Nat.cast_sub h]
  · simp [Slot.upper, Slot.upperNum, Slot.upperDen, hs, index]

theorem slot_upper_eq {ss : List Slot} (h : ∀ s ∈ ss, 1 < s.prime) :
    (ss.map Slot.upper).prod = ((ss.map Slot.upperNum).prod : ℚ) /
      ((ss.map Slot.upperDen).prod : ℚ) := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [s.upper_eq (h s (by simp)), ih (fun t ht => h t (by simp [ht])), div_mul_div_comm]

theorem Slot.upperDen_pos (s : Slot) (hp : 1 < s.prime) : 0 < s.upperDen := by
  unfold Slot.upperDen
  split
  · exact pow_pos (by omega) _
  · omega

theorem slot_den_pos {ss : List Slot} (h : ∀ s ∈ ss, 1 < s.prime) :
    0 < (ss.map Slot.upperDen).prod := by
  induction ss with
  | nil => decide
  | cons s ss ih =>
    exact Nat.mul_pos (s.upperDen_pos (h s (by simp))) (ih (fun t ht => h t (by simp [ht])))

theorem primeCoordinates_left {xs ys : Coordinates} (h : PrimeCoordinates (xs ++ ys)) :
    PrimeCoordinates xs :=
  ⟨fun x hx => h.1 x (List.mem_append_left _ hx), (List.pairwise_append.mp h.2).1⟩

theorem close_at_nondeficient_minimum {b : Box}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (hpoint : ¬ (number b.minimum).Abundant ∨ (number b.minimum).Pseudoperfect ∨
      ∃ d ∈ (number b.minimum).properDivisors, ¬ d.Deficient) :
    b.Closed := by
  intro xs ys ⟨hfit, _, _⟩ hvalid hw hprimitive
  have hdvd : number b.minimum ∣ number (xs ++ ys) := by
    rw [number_append]
    exact dvd_mul_of_dvd_left (minimum_dvd hfit) _
  have hmin : PrimeCoordinates b.minimum := minimum_valid hfit (primeCoordinates_left hvalid)
  have hnd : ¬ (number b.minimum).Deficient :=
    fun h => (deficient_iff_divisorSum_lt hmin).mp h |>.not_ge hnondef
  obtain hlt | heq := lt_or_eq_of_le (Nat.le_of_dvd hw.1.pos hdvd)
  · exact hnd (hprimitive _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))
  · rw [heq] at hpoint
    rcases hpoint with h | h | ⟨d, hd, h⟩
    · exact h hw.1
    · exact hw.2 h
    · exact h (hprimitive d hd)

def tightlySorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: as => decide (a < b) && tightlySorted (b :: as)

theorem tightlySorted_pairwise {ds : List ℕ} (h : tightlySorted ds = true) :
    ds.Pairwise (· < ·) := by
  induction ds with
  | nil => exact .nil
  | cons a ds ih =>
    cases ds with
    | nil => exact .cons (by simp) .nil
    | cons b ds =>
      simp only [tightlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpw := ih h.2
      refine .cons ?_ hpw
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h.1
      · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

theorem tightlySorted_nodup {ds : List ℕ} (h : tightlySorted ds = true) : ds.Nodup :=
  (tightlySorted_pairwise h).imp Nat.ne_of_lt

theorem pseudoperfect_of_excess_list {n : ℕ} {ds : List ℕ}
    (hn : 0 < n) (hnodup : ds.Nodup) (hdivs : ∀ d ∈ ds, d ∣ n ∧ d < n)
    (hsum : ∑ d ∈ n.divisors, d = 2 * n + ds.sum) : n.Pseudoperfect := by
  have hds : ∑ d ∈ ds.toFinset, d = ds.sum := by
    clear hsum hdivs
    induction ds with
    | nil => simp
    | cons d ds ih =>
      obtain ⟨hd, hnd⟩ := List.nodup_cons.mp hnodup
      have hd' : d ∉ ds.toFinset := by simpa using hd
      rw [List.toFinset_cons, sum_insert hd', List.sum_cons, ih hnd]
  have hsub : ds.toFinset ⊆ n.properDivisors := by
    intro d hd
    exact Nat.mem_properDivisors.mpr (hdivs d (List.mem_toFinset.mp hd))
  refine ⟨hn, n.properDivisors \ ds.toFinset, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun d : ℕ => d) hsub
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsum
  omega

theorem close_minimum_eq_two {b : Box}
    (h : divisorSum b.minimum = 2 * number b.minimum) : b.Closed := by
  intro xs ys hmatch hvalid hw hproper
  have hv : PrimeCoordinates b.minimum := minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hp : ¬ (number b.minimum).Abundant := by
    rw [Nat.abundant_iff_sum_divisors, ← divisorSum_eq hv, h]
    exact lt_irrefl _
  exact close_at_nondeficient_minimum h.ge (Or.inl hp) xs ys hmatch hvalid hw hproper

theorem close_minimum_witness {b : Box} {ds : List ℕ}
    (hnodup : ds.Nodup) (hdivs : ∀ d ∈ ds, d ∣ number b.minimum ∧ d < number b.minimum)
    (hsum : divisorSum b.minimum = 2 * number b.minimum + ds.sum) : b.Closed := by
  intro xs ys hmatch hvalid hw hproper
  have hv : PrimeCoordinates b.minimum := minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hnondef : 2 * number b.minimum ≤ divisorSum b.minimum := by omega
  have h : (number b.minimum).Pseudoperfect := pseudoperfect_of_excess_list
    (number_pos hv.1) hnodup hdivs (divisorSum_eq hv ▸ hsum)
  exact close_at_nondeficient_minimum hnondef (Or.inr (Or.inl h)) xs ys hmatch hvalid hw hproper

theorem close_minimum_has_nondeficient_divisor {b : Box} {d : ℕ}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (hdvd : d ∣ number b.minimum) (hdlt : d < number b.minimum) (hd : ¬ d.Deficient) :
    b.Closed :=
  close_at_nondeficient_minimum hnondef (Or.inr (Or.inr
    ⟨d, Nat.mem_properDivisors.mpr ⟨hdvd, hdlt⟩, hd⟩))

theorem forall₂_slot_split {ss : List Slot} {xs : Coordinates} {i : ℕ} {s : Slot}
    (h : List.Forall₂ Slot.Fits ss xs) (hi : ss[i]? = some s) (hf : s.fixed = false) :
    List.Forall₂ Slot.Fits (ss.set i {s with fixed := true}) xs ∨
    List.Forall₂ Slot.Fits (ss.set i {s with exponent := s.exponent + 1}) xs := by
  induction h generalizing i with
  | nil => simp at hi
  | @cons t x ss xs hfit _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst t
      rcases slot_fits_split hfit hf with h | h
      · exact Or.inl (.cons h (by assumption))
      · exact Or.inr (.cons h (by assumption))
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      rcases ih hi with h | h
      · exact Or.inl (.cons hfit h)
      · exact Or.inr (.cons hfit h)

theorem number_gt_one_of_tail {p : ℕ} {ys : Coordinates} (h : TailFits p ys)
    (hne : ys ≠ []) : 1 < number ys := by
  induction ys generalizing p with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨_, hq, hprime, _, he, ht⟩ := h
    have hpow : 1 < q ^ e := one_lt_pow₀ (by omega) he.ne'
    rw [number_cons]
    change 1 < q ^ e * number ys
    by_cases hnil : ys = []
    · simpa [hnil, number] using hpow
    · exact hpow.trans_le (Nat.le_mul_of_pos_right _ (ih ht hnil).pos)

theorem close_minimum_with_tail {b : Box} (hr : 0 < b.remaining)
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum) : b.Closed := by
  intro xs ys ⟨hfit, htail, hylen⟩ hvalid hw hprimitive
  have hne : ys ≠ [] := by
    rintro rfl
    simp at hylen
    omega
  have hlarge := number_gt_one_of_tail htail hne
  have hxs : 0 < number xs := number_pos (primeCoordinates_left hvalid).1
  have hdvd := minimum_dvd hfit
  have hlt : number b.minimum < number (xs ++ ys) := by
    rw [number_append]
    exact (Nat.le_of_dvd hxs hdvd).trans_lt (by
      simpa using (Nat.mul_lt_mul_of_pos_left hlarge hxs))
  have hmem : number b.minimum ∈ (number (xs ++ ys)).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨by
      rw [number_append]
      exact dvd_mul_of_dvd_left hdvd _, hlt⟩
  have hv : PrimeCoordinates b.minimum := minimum_valid hfit (primeCoordinates_left hvalid)
  exact (deficient_iff_divisorSum_lt hv).mp (hprimitive _ hmem) |>.not_ge hnondef

def decrement : Coordinates → ℕ → Coordinates
  | [], _ => []
  | (p, e) :: xs, 0 => (p, e - 1) :: xs
  | x :: xs, i + 1 => x :: decrement xs i

theorem decrement_primes (xs : Coordinates) (i : ℕ) :
    (decrement xs i).map Prod.fst = xs.map Prod.fst := by
  induction xs generalizing i with
  | nil => simp [decrement]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    cases i with
    | zero => rfl
    | succ i => simp [decrement, ih i]

theorem decrement_coordinates {xs : Coordinates} (h : PrimeCoordinates xs) (i : ℕ) :
    PrimeCoordinates (decrement xs i) := by
  have hprime (ls : Coordinates) :
      (∀ x ∈ ls, Nat.Prime x.1) ↔ ∀ p ∈ ls.map Prod.fst, Nat.Prime p := by simp
  have hordered (ls : Coordinates) :
      ls.Pairwise (fun x y => x.1 < y.1) ↔ (ls.map Prod.fst).Pairwise (· < ·) :=
    List.pairwise_map.symm
  rw [PrimeCoordinates, hprime, hordered, decrement_primes]
  exact ⟨(hprime xs).mp h.1, (hordered xs).mp h.2⟩

theorem decrement_dvd (xs : Coordinates) (i : ℕ) :
    number (decrement xs i) ∣ number xs := by
  induction xs generalizing i with
  | nil => simp [decrement]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    cases i with
    | zero =>
      simp only [decrement, number_cons]
      exact Nat.mul_dvd_mul (pow_dvd_pow p (Nat.sub_le e 1)) dvd_rfl
    | succ i =>
      exact Nat.mul_dvd_mul dvd_rfl (ih i)

theorem close_minimum_decrement {b : Box} {i : ℕ}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (hlt : number (decrement b.minimum i) < number b.minimum)
    (hdec : 2 * number (decrement b.minimum i) ≤ divisorSum (decrement b.minimum i)) :
    b.Closed := by
  intro xs ys hfit hvalid hw hprim
  have hv : PrimeCoordinates b.minimum := minimum_valid hfit.1 (primeCoordinates_left hvalid)
  have hd : ¬ (number (decrement b.minimum i)).Deficient :=
    fun h => (deficient_iff_divisorSum_lt (decrement_coordinates hv i)).mp h |>.not_ge hdec
  exact close_minimum_has_nondeficient_divisor hnondef (decrement_dvd b.minimum i)
    hlt hd xs ys hfit hvalid hw hprim

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def witnessOk (n s : ℕ) (ds : List ℕ) : Bool :=
  ds.all (fun d => decide (d ∣ n ∧ d < n)) && tightlySorted ds && decide (s = 2 * n + ds.sum)

theorem witnessOk_closes {b : Box} {ds : List ℕ}
    (h : witnessOk (number b.minimum) (divisorSum b.minimum) ds = true) :
    b.Closed := by
  simp only [witnessOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact close_minimum_witness (tightlySorted_nodup h.1.2) (by simpa using h.1.1) h.2

def decrementOk (fs : Coordinates) (i : ℕ) : Bool :=
  let ds := decrement fs i
  decide (number ds < number fs ∧ 2 * number ds ≤ divisorSum ds)

def minimumOk (witness : ℕ → List ℕ) (b : Box) : Bool :=
  let n := number b.minimum
  let s := divisorSum b.minimum
  decide (0 < b.remaining) || decide (s = 2 * n) ||
    (List.range b.slots.length).any (decrementOk b.minimum) || witnessOk n s (witness n)

theorem minimumOk_closes {witness : ℕ → List ℕ} {b : Box}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (h : minimumOk witness b = true) : b.Closed := by
  simp only [minimumOk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact close_minimum_with_tail h hnondef
  · exact close_minimum_eq_two h
  · obtain ⟨i, _, hi⟩ := h
    simp only [decrementOk, decide_eq_true_eq] at hi
    exact close_minimum_decrement hnondef hi.1 hi.2
  · exact witnessOk_closes h

def slotEqual (a b : Slot) : Bool :=
  decide ((a.prime, a.exponent, a.fixed) = (b.prime, b.exponent, b.fixed))

theorem slotEqual_iff_eq (a b : Slot) : slotEqual a b = true ↔ a = b := by
  cases a; cases b; simp [slotEqual, Slot.mk.injEq]

def slotsEqual : List Slot → List Slot → Bool
  | [], [] => true
  | a :: as, b :: bs => slotEqual a b && slotsEqual as bs
  | _, _ => false

theorem slotsEqual_iff_eq (as bs : List Slot) : slotsEqual as bs = true ↔ as = bs := by
  induction as generalizing bs <;> cases bs <;>
    simp [slotsEqual, slotEqual_iff_eq, *]

def boxEqual (a b : Box) : Bool :=
  slotsEqual a.slots b.slots && decide (a.next = b.next) && decide (a.remaining = b.remaining)

theorem boxEqual_iff_eq (a b : Box) : boxEqual a b = true ↔ a = b := by
  cases a; cases b; simp [boxEqual, slotsEqual_iff_eq, Box.mk.injEq, and_assoc]

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open scoped BigOperators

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

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def tailMinimum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => p * tailMinimum (p + 2) r

theorem tailMinimum_mono {p q : ℕ} (hpq : p ≤ q) (r : ℕ) :
    tailMinimum p r ≤ tailMinimum q r := by
  induction r generalizing p q with
  | zero => simp [tailMinimum]
  | succ r ih => exact Nat.mul_le_mul hpq (ih (by omega))

theorem tailMinimum_le_number {ys : Coordinates} {p : ℕ} (h : TailFits p ys) :
    tailMinimum p ys.length ≤ number ys := by
  induction ys generalizing p with
  | nil => simp [tailMinimum, number]
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, _, hprime, _, he, ht⟩ := h
    rw [number_cons]
    simp only [List.length_cons, tailMinimum]
    refine Nat.mul_le_mul (hpq.trans ?_) ?_
    · simpa using (Nat.pow_le_pow_right hprime.pos (show 1 ≤ e by omega))
    · exact (tailMinimum_mono (show p + 2 ≤ q + 2 by omega) _).trans (ih ht)

def Box.ClosedBelow (b : Box) (B : ℕ) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    number (xs ++ ys) < B → (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → False

theorem closeBelow_of_minimum_ge {b : Box} {B : ℕ}
    (hB : B ≤ number b.minimum * tailMinimum b.next b.remaining) :
    b.ClosedBelow B := by
  intro xs ys ⟨hf, ht, hy⟩ hcoord hlt hw _
  have hxpos : 0 < number xs := number_pos (primeCoordinates_left hcoord).1
  have hx : number b.minimum ≤ number xs := Nat.le_of_dvd hxpos (minimum_dvd hf)
  have hy' := tailMinimum_le_number ht
  rw [hy] at hy'
  rw [number_append] at hlt
  exact hlt.not_ge (hB.trans (Nat.mul_le_mul hx hy'))

theorem closedBelow_of_closed {b : Box} (h : b.Closed) (B : ℕ) : b.ClosedBelow B :=
  fun xs ys hm hv _ hw hp => h xs ys hm hv hw hp

theorem closeBelow_split_slot {b : Box} {B i : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hf : s.fixed = false)
    (h₁ : ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B)
    (h₂ : ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).ClosedBelow B) :
    b.ClosedBelow B := by
  intro xs ys ⟨hf₂, ht, hr⟩ hp hlt hw hprim
  rcases forall₂_slot_split hf₂ hi hf with h | h
  · exact h₁ xs ys ⟨h, ht, hr⟩ hp hlt hw hprim
  · exact h₂ xs ys ⟨h, ht, hr⟩ hp hlt hw hprim

theorem closeBelow_split_next {ss : List Slot} {B p r : ℕ} (hodd : Odd p)
    (hskip : (⟨ss, p + 2, r + 1⟩ : Box).ClosedBelow B)
    (htake : p.Prime → (⟨ss ++ [⟨p, 1, false⟩], p + 2, r⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B := by
  intro xs ys ⟨hx, hy, hlen⟩ hcoord hlt hw hprim
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    change p ≤ q at hpq
    by_cases heq : q = p
    · subst q
      have hfit : Slot.Fits ⟨p, 1, false⟩ (p, e) := ⟨hq, rfl, he, by simp⟩
      have eq : xs ++ (p, e) :: ys = (xs ++ [(p, e)]) ++ ys := by simp [List.append_assoc]
      rw [eq] at hcoord hlt hw hprim
      exact htake hq (xs ++ [(p, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hcoord hlt hw hprim
    · have hqmin : p + 2 ≤ q := by
        obtain ⟨a, ha⟩ := hodd
        obtain ⟨b, hb⟩ := hqodd
        omega
      exact hskip xs ((q, e) :: ys) ⟨hx, ⟨hqmin, hqlo, hq, hqodd, he, ht⟩, hlen⟩
        hcoord hlt hw hprim

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def RankFloor : List ℕ → Coordinates → Prop
  | [], _ => True
  | _ :: _, [] => True
  | p :: ps, x :: xs => p ≤ x.1 ∧ RankFloor ps xs

theorem tailFits_weaken {p q : ℕ} {xs : Coordinates} (hp : p ≤ q) (h : TailFits q xs) :
    TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨r, e⟩ := x
    obtain ⟨hlo, hpos, hprime, hodd, he, ht⟩ := h
    exact ⟨hp.trans hlo, hpos, hprime, hodd, he, ht⟩

theorem number_ge_floor_product {ps : List ℕ} {xs : Coordinates}
    (hr : RankFloor ps xs) (hlen : ps.length ≤ xs.length)
    (hp : ∀ x ∈ xs, x.1.Prime ∧ 0 < x.2) : ps.prod ≤ number xs := by
  induction ps generalizing xs with
  | nil => exact number_pos (fun x hx => (hp x hx).1)
  | cons p ps ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hle, ht⟩ := hr
      obtain ⟨hq, he⟩ := hp (q, e) (by simp)
      have hpq : p ≤ q ^ e := hle.trans (by
        simpa using Nat.pow_le_pow_right hq.pos (show 1 ≤ e by omega))
      exact Nat.mul_le_mul hpq
        (ih ht (by simpa using hlen) (fun y hy => hp y (List.mem_cons_of_mem _ hy)))

theorem one_le_limitingIndex {p : ℕ} (hp : 1 < p) : 1 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  unfold limitingIndex
  rw [le_div_iff₀ (sub_pos.mpr hp')]
  linarith

theorem floorIndex_ge_one {ps : List ℕ} (hp : ∀ p ∈ ps, 1 < p) :
    1 ≤ (ps.map limitingIndex).prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (one_le_limitingIndex (hp p (by simp)))
      (ih (fun q hq => hp q (by simp [hq])))

theorem floorIndex_upper {ps : List ℕ} {xs : Coordinates}
    (hr : RankFloor ps xs) (hlen : xs.length ≤ ps.length)
    (hp : ∀ p ∈ ps, 1 < p) :
    (xs.map fun x => index x.1 x.2).prod ≤ (ps.map limitingIndex).prod := by
  induction ps generalizing xs with
  | nil =>
    have hn : xs = [] := by simpa using hlen
    simp [hn]
  | cons p ps ih =>
    cases xs with
    | nil => exact floorIndex_ge_one hp
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hpq, ht⟩ := hr
      have hp' := hp p (by simp)
      have hq : 1 < q := hp'.trans_le hpq
      exact mul_le_mul ((index_le_limitingIndex hq).trans (limitingIndex_antitone hp' hpq))
        (ih ht (by simpa using hlen) (fun r hr => hp r (by simp [hr])))
        (coordinate_prod_nonneg _) (limitingIndex_nonneg hp')

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem squarefreeExcess {m q s : ℕ} (hq : q.Prime) (hfresh : ¬ q ∣ m)
    (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m) :
    (∑ d ∈ (m * q).divisors, d) + (2 * m - s) * q = 2 * (m * q) + s := by
  have hc : m.Coprime q := (hq.coprime_iff_not_dvd.mpr hfresh).symm
  have hqsum : (∑ d ∈ q.divisors, d) = 1 + q := by
    rw [hq.divisors]
    simp [hq.ne_one.symm]
  have hadd := congrArg (· * q) (Nat.sub_add_cancel hdef)
  rw [Nat.add_mul, Nat.mul_assoc] at hadd
  rw [hc.sum_divisors_mul, hs, hqsum, Nat.mul_add, Nat.mul_one]
  omega

theorem squarefreePseudoperfectOfSubset {m q s h : ℕ} (hq : q.Prime) (hfresh : ¬ q ∣ m)
    (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors) {t : Finset ℕ} (ht : t ⊆ m.divisors)
    (htsum : (∑ d ∈ t, d) + (2 * m - s + h) * q = s) :
    (m * q).Pseudoperfect := by
  have hm : 0 < m := Nat.pos_of_ne_zero (fun hm => hfresh (hm ▸ dvd_zero q))
  have hmq : 0 < m * q := Nat.mul_pos hm hq.pos
  have hltmq : m < m * q := by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hm
  have heq := squarefreeExcess hq hfresh hs hdef
  rw [Nat.add_mul] at htsum
  have hbase : t ⊆ (m * q).properDivisors := by
    intro d hd
    have hdvd := (Nat.mem_divisors.mp (ht hd)).1
    exact Nat.mem_properDivisors.mpr
      ⟨hdvd.trans (dvd_mul_right m q),
        (Nat.le_of_dvd hm hdvd).trans_lt hltmq⟩
  suffices hex : ∃ u ⊆ (m * q).properDivisors, ∑ d ∈ u, d = (∑ d ∈ t, d) + h * q by
    obtain ⟨u, hu, hus⟩ := hex
    refine ⟨hmq, (m * q).properDivisors \ u, Finset.sdiff_subset, ?_⟩
    have hc := Finset.sum_sdiff (f := fun d : ℕ => d) hu
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at heq
    omega
  rcases hh with rfl | hh
  · exact ⟨t, hbase, by simp⟩
  · obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hh
    have hmem : h * q ∈ (m * q).properDivisors := Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_right hdiv q, Nat.mul_lt_mul_of_pos_right hlt hq.pos⟩
    have hnot : h * q ∉ t := fun htq =>
      hfresh ((dvd_mul_left q h).trans (Nat.mem_divisors.mp (ht htq)).1)
    refine ⟨insert (h * q) t, Finset.insert_subset hmem hbase, ?_⟩
    rw [Finset.sum_insert hnot, Nat.add_comm]

theorem squarefreePseudoperfectOfInterval {m q s h a b : ℕ} (hq : q.Prime)
    (hfresh : ¬ q ∣ m) (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.divisors, ∑ d ∈ t, d = x)
    (hlo : a + (2 * m - s + h) * q ≤ s)
    (hhi : s ≤ b + (2 * m - s + h) * q) : (m * q).Pseudoperfect := by
  obtain ⟨t, ht, hsum⟩ := hcover (s - (2 * m - s + h) * q) (by omega) (by omega)
  exact squarefreePseudoperfectOfSubset hq hfresh hs hdef hh ht (by omega)

theorem subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ} (hv : v ∉ D)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (htouch : a + v ≤ b + 1) :
    ∀ x, a ≤ x → x ≤ b + v → ∃ t ⊆ insert v D, ∑ d ∈ t, d = x := by
  intro x ha hb
  by_cases hx : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x ha hx
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    refine ⟨insert v t, Finset.insert_subset_insert _ ht, ?_⟩
    rw [Finset.sum_insert (fun h => hv (ht h)), hs]
    omega

theorem subsetSumIntervalReflect {D : Finset ℕ} {a b : ℕ}
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (hab : a ≤ b) (hb : b ≤ ∑ d ∈ D, d) :
    ∀ x, (∑ d ∈ D, d) - b ≤ x → x ≤ (∑ d ∈ D, d) - a →
      ∃ t ⊆ D, ∑ d ∈ t, d = x := by
  intro x hlow hhigh
  obtain ⟨t, ht, hs⟩ := hcover ((∑ d ∈ D, d) - x) (by omega) (by omega)
  refine ⟨D \ t, Finset.sdiff_subset, ?_⟩
  have htotal := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  omega

theorem squarefreePseudoperfectOfProperInterval {m q s h a b c : ℕ} (hq : q.Prime)
    (hfresh : ¬ q ∣ m) (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors) (hc : c = 0 ∨ c = m)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x)
    (hlo : a + c + (2 * m - s + h) * q ≤ s)
    (hhi : s ≤ b + c + (2 * m - s + h) * q) : (m * q).Pseudoperfect := by
  refine squarefreePseudoperfectOfInterval hq hfresh hs hdef hh ?_ hlo hhi
  intro x hx hy
  have hm : m ≠ 0 := fun hm => hfresh (hm ▸ dvd_zero q)
  obtain ⟨t, ht, hsum⟩ := hcover (x - c) (by omega) (by omega)
  have hbase : t ⊆ m.divisors := fun d hd =>
    Nat.mem_divisors.mpr ⟨(Nat.mem_properDivisors.mp (ht hd)).1, hm⟩
  rcases hc with hz | he
  · subst c
    exact ⟨t, hbase, by simpa using hsum⟩
  · subst c
    have hnot : m ∉ t := fun h => (lt_irrefl m) (Nat.mem_properDivisors.mp (ht h)).2
    refine ⟨insert m t, Finset.insert_subset (Nat.mem_divisors.mpr ⟨dvd_rfl, hm⟩) hbase, ?_⟩
    rw [Finset.sum_insert hnot, hsum]
    omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem close_squarefree_interval
    {ss : List Slot} {q next : ℕ} {m s h a b c : ℕ}
    (hm : number (ss.map Slot.minimum) = m)
    (hs : divisorSum (ss.map Slot.minimum) = s)
    (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ (h ∣ m ∧ h < m)) (hc : c = 0 ∨ c = m)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x)
    (hlo : a + c + (2 * m - s + h) * q ≤ s)
    (hhi : s ≤ b + c + (2 * m - s + h) * q)
    (hnd : (2 * m - s) * q ≤ s) :
    (⟨ss ++ [⟨q, 1, false⟩], next, 0⟩ : Box).Closed := by
  let box : Box := ⟨ss ++ [⟨q, 1, false⟩], next, 0⟩
  intro xs ys hmatch hvalid hw hprim
  have hminimum : PrimeCoordinates box.minimum :=
    minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hcoords : box.minimum = ss.map Slot.minimum ++ [(q, 1)] := by
    simp [box, Box.minimum, Slot.minimum]
  rw [hcoords] at hminimum
  have hq : q.Prime := hminimum.1 (q, 1) (by simp)
  have hqcop : q.Coprime m := by
    rw [← hm]
    apply Nat.coprime_list_prod_right_iff.mpr
    intro w hw
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
    have hyq := (List.pairwise_append.mp hminimum.2).2.2 y hy (q, 1) (by simp)
    rw [← pow_one q]
    exact Nat.coprime_pow_primes _ _ hq (hminimum.1 y (List.mem_append_left _ hy)) (Ne.symm hyq.ne)
  have hsum : ∑ d ∈ m.divisors, d = s := by
    rw [← hm, ← divisorSum_eq (primeCoordinates_left hminimum), hs]
  have hnot : ¬ q ∣ m := hq.coprime_iff_not_dvd.mp hqcop
  have hpp : (m * q).Pseudoperfect := squarefreePseudoperfectOfProperInterval hq hnot
    hsum hdef (hh.imp_right Nat.mem_properDivisors.mpr) hc hcover hlo hhi
  have hn : number box.minimum = m * q := by
    rw [hcoords, number_append, hm]
    simp [number]
  have hd : 2 * number box.minimum ≤ divisorSum box.minimum := by
    rw [divisorSum_eq (hcoords.symm ▸ hminimum), hn]
    have he := squarefreeExcess hq hnot hsum hdef
    omega
  exact close_at_nondeficient_minimum hd (Or.inr (Or.inl (hn.symm ▸ hpp)))
    xs ys hmatch hvalid hw hprim

theorem close_nondeficient_squarefree_prefix {ss : List Slot} {q next r : ℕ}
    (hr : 0 < r)
    (hnondef : 2 * number (ss.map Slot.minimum) * q ≤
      divisorSum (ss.map Slot.minimum) * (1 + q)) :
    (⟨ss ++ [⟨q, 1, false⟩], next, r⟩ : Box).Closed := by
  apply close_minimum_with_tail (b := ⟨ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)], next, r⟩) hr
  change 2 * number ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum) ≤
    divisorSum ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum)
  rw [List.map_append, number_append, divisorSum_append, ← Nat.mul_assoc]
  simpa [Slot.minimum, number, divisorSum, powerSum] using hnondef

def HeadRangeClosed (ss : List Slot) (r lo hi : ℕ) : Prop :=
  ∀ q, lo ≤ q → q < hi → q.Prime → Odd q →
    (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).Closed

theorem headRange_join {ss : List Slot} {r lo mid hi : ℕ}
    (h₁ : HeadRangeClosed ss r lo mid) (h₂ : HeadRangeClosed ss r mid hi) :
    HeadRangeClosed ss r lo hi := by
  intro q hqlo hqhi hp ho
  by_cases h : q < mid
  · exact h₁ q hqlo h hp ho
  · exact h₂ q (Nat.le_of_not_gt h) hqhi hp ho

theorem headRange_single {ss : List Slot} {r q : ℕ}
    (h : q.Prime → Odd q → (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).Closed) :
    HeadRangeClosed ss r q (q + 1) := by
  intro p hlo hhi hp ho
  have e : p = q := by omega
  subst p
  exact h hp ho

theorem headRange_squarefree {ss : List Slot} {m s h a b c lo hi : ℕ}
    (hm : number (ss.map Slot.minimum) = m)
    (hs : divisorSum (ss.map Slot.minimum) = s)
    (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ (h ∣ m ∧ h < m)) (hc : c = 0 ∨ c = m)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x)
    (hlow : s ≤ b + c + (2 * m - s + h) * lo)
    (hhigh : a + c + (2 * m - s + h) * (hi - 1) ≤ s) :
    HeadRangeClosed ss 0 lo hi := by
  intro q hqlo hqhi _ _
  have hu : q ≤ hi - 1 := by omega
  have ha := Nat.mul_le_mul_left (2 * m - s + h) hu
  have hb := Nat.mul_le_mul_left (2 * m - s + h) hqlo
  have hc' := Nat.mul_le_mul_right q (show 2 * m - s ≤ 2 * m - s + h by omega)
  exact close_squarefree_interval hm hs hdef hh hc hcover (by omega) (by omega) (by omega)

theorem decrement_append_left {xs ys : Coordinates} {i : ℕ} (hi : i < xs.length) :
    decrement (xs ++ ys) i = decrement xs i ++ ys := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    cases i with
    | zero => rfl
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      simp [decrement, ih hi']

theorem product_after_head (ss : List Slot) (q : ℕ) :
    number ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum)
    = number (ss.map Slot.minimum) * q := by
  rw [List.map_append, number_append]
  simp [number, Slot.minimum]

theorem headRange_decrement_nondeficient {ss : List Slot} {r lo hi i z t : ℕ}
    (hi' : i < ss.length)
    (hz : number (decrement (ss.map Slot.minimum) i) = z)
    (ht : divisorSum (decrement (ss.map Slot.minimum) i) = t)
    (hzlt : z < number (ss.map Slot.minimum))
    (hcut : (2 * z - t) * (hi - 1) ≤ t) :
    HeadRangeClosed ss r lo hi := by
  intro q _ hqhi hq _
  let b : Box := ⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩
  intro xs ys hfit hcoord hw hprim
  have hv : PrimeCoordinates b.minimum :=
    minimum_valid hfit.1 (primeCoordinates_left hcoord)
  have hminimum : b.minimum = ss.map Slot.minimum ++ [(q, 1)] := by
    simp [b, Box.minimum, Slot.minimum]
  have hcut' : 2 * (z * q) ≤ t * (1 + q) := by
    have hq' : q ≤ hi - 1 := by omega
    have h₁ := (Nat.mul_le_mul_left (2 * z - t) hq').trans hcut
    have h₂ := Nat.mul_le_mul_right q (show 2 * z ≤ 2 * z - t + t by omega)
    rw [Nat.add_mul] at h₂
    rw [← Nat.mul_assoc, Nat.mul_add]
    simp only [Nat.mul_one]
    omega
  have hdcoords : decrement b.minimum i = decrement (ss.map Slot.minimum) i ++ [(q, 1)] := by
    rw [hminimum, decrement_append_left (by simpa using hi')]
  have hdn : number (decrement b.minimum i) = z * q := by
    rw [hdcoords, number_append, hz]
    simp [number]
  have hds : divisorSum (decrement b.minimum i) = t * (1 + q) := by
    rw [hdcoords, divisorSum_append, ht]
    simp [divisorSum, powerSum]
  have hdnd : ¬ (number (decrement b.minimum i)).Deficient := by
    rw [deficient_iff_divisorSum_lt (decrement_coordinates hv i), hdn, hds]
    exact hcut'.not_gt
  have hdnlt : number (decrement b.minimum i) < number b.minimum := by
    rw [hdn, show number b.minimum = _ from product_after_head ss q]
    exact Nat.mul_lt_mul_of_pos_right hzlt hq.pos
  have hminDvd : number b.minimum ∣ number (xs ++ ys) := by
    rw [number_append]
    exact dvd_mul_of_dvd_left (minimum_dvd hfit.1) _
  have hdvd := (decrement_dvd b.minimum i).trans hminDvd
  have hlt := hdnlt.trans_le (Nat.le_of_dvd hw.1.pos hminDvd)
  exact hdnd (hprim _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem closeBelow_jump_next {ss : List Slot} {B p stop r : ℕ}
    (hskip : (⟨ss, stop, r + 1⟩ : Box).ClosedBelow B)
    (htake : ∀ q, p ≤ q → q < stop → q.Prime → Odd q →
      (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B := by
  intro xs ys ⟨hx, hy, hlen⟩ hcoord hsize hw hprim
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    by_cases hqcut : q < stop
    · have hfit : Slot.Fits ⟨q, 1, false⟩ (q, e) := ⟨hq, rfl, he, by simp⟩
      have hsplit : xs ++ (q, e) :: ys = (xs ++ [(q, e)]) ++ ys := by simp [List.append_assoc]
      rw [hsplit] at hcoord hsize hw hprim
      exact htake q hpq hqcut hq hqodd (xs ++ [(q, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hcoord hsize hw hprim
    · exact hskip xs ((q, e) :: ys)
        ⟨hx, ⟨Nat.le_of_not_gt hqcut, hqlo, hq, hqodd, he, ht⟩, hlen⟩ hcoord hsize hw hprim

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def hasOddFactor (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    if n < d * d then false
    else if n % d = 0 then true
    else hasOddFactor n fuel (d + 2)

theorem hasOddFactor_false_of_prime {n : ℕ} (hp : n.Prime) (fuel d : ℕ)
    (hd : 2 ≤ d) : hasOddFactor n fuel d = false := by
  induction fuel generalizing d with
  | zero => rfl
  | succ fuel ih =>
    rw [hasOddFactor]
    split
    · rfl
    · next h =>
      have hlt : d < n := by
        have h₂ := Nat.mul_le_mul_right d hd
        omega
      have hmod : n % d ≠ 0 := by
        intro hmod
        rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with h₁ | hn
        · omega
        · omega
      exact (if_neg hmod).trans (ih (d + 2) (by omega))

def mayBeOddPrime (n : ℕ) : Bool := !hasOddFactor n n 3

theorem mayBeOddPrime_of_prime {n : ℕ} (hp : n.Prime) : mayBeOddPrime n = true := by
  simp [mayBeOddPrime, hasOddFactor_false_of_prime hp]

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def firstAllowedOdd (p : ℕ) : ℕ → ℕ
  | 0 => p
  | fuel + 1 => if mayBeOddPrime p then p else firstAllowedOdd (p + 2) fuel

theorem firstAllowedOdd_ge (p fuel : ℕ) : p ≤ firstAllowedOdd p fuel := by
  induction fuel generalizing p with
  | zero => rfl
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · rfl
    · exact (Nat.le_add_right _ _).trans (ih _)

theorem firstAllowedOdd_odd {p : ℕ} (hp : Odd p) (fuel : ℕ) : Odd (firstAllowedOdd p fuel) := by
  induction fuel generalizing p with
  | zero => exact hp
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · exact hp
    · exact ih (by obtain ⟨k, hk⟩ := hp; exact ⟨k + 1, by omega⟩)

theorem firstAllowedOdd_le_prime {p q : ℕ} (hp : Odd p) (hq : Odd q)
    (hprime : q.Prime) (hle : p ≤ q) (fuel : ℕ) : firstAllowedOdd p fuel ≤ q := by
  induction fuel generalizing p with
  | zero => exact hle
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · exact hle
    · next h =>
      have hneq : p ≠ q := by
        intro he
        subst q
        exact h (mayBeOddPrime_of_prime hprime)
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      exact ih ⟨a + 1, by omega⟩ (by omega)

def tailPrimeFloor (p : ℕ) : ℕ → List ℕ
  | 0 => []
  | r + 1 =>
    let q := firstAllowedOdd p 32
    q :: tailPrimeFloor (q + 2) r

theorem tailPrimeFloor_length (p r : ℕ) : (tailPrimeFloor p r).length = r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih => simp only [tailPrimeFloor, List.length_cons, ih]

theorem tailPrimeFloor_gt_one {p : ℕ} (hp : 1 < p) (r : ℕ) :
    ∀ q ∈ tailPrimeFloor p r, 1 < q := by
  induction r generalizing p with
  | zero => simp [tailPrimeFloor]
  | succ r ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp.trans_le (firstAllowedOdd_ge _ _)
    · apply ih (hp.trans_le ((firstAllowedOdd_ge _ _).trans (Nat.le_add_right _ _))) _ hq

theorem tailPrimeFloor_correct {p : ℕ} (hp : Odd p) {xs : Coordinates} (ht : TailFits p xs)
    (r : ℕ) : RankFloor (tailPrimeFloor p r) xs := by
  induction r generalizing p xs with
  | zero => trivial
  | succ r ih =>
    cases xs with
    | nil => trivial
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hlo, _, hprime, hodd, _, ht'⟩ := ht
      have hfirst := firstAllowedOdd_le_prime hp hodd hprime hlo 32
      have hodd' : Odd (firstAllowedOdd p 32 + 2) := by
        obtain ⟨k, hk⟩ := firstAllowedOdd_odd hp 32
        exact ⟨k + 1, by omega⟩
      exact ⟨hfirst, ih hodd' (tailFits_weaken (by omega) ht')⟩

private theorem tailFits_prime_pos {p : ℕ} {xs : Coordinates} (ht : TailFits p xs) :
    ∀ x ∈ xs, x.1.Prime ∧ 0 < x.2 := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    obtain ⟨_, _, hq, _, he, htail⟩ := ht
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨hq, he⟩
    · exact ih htail y hy

theorem tailPrimeFloor_product_le {p : ℕ} (hp : Odd p) {xs : Coordinates} (ht : TailFits p xs)
    {r : ℕ} (hr : r ≤ xs.length) : (tailPrimeFloor p r).prod ≤ number xs := by
  exact number_ge_floor_product (tailPrimeFloor_correct hp ht _)
    (by simpa only [tailPrimeFloor_length] using hr) (tailFits_prime_pos ht)

theorem closeBelow_of_ranked_minimum_ge {b : Box} {B : ℕ} (hodd : Odd b.next)
    (hB : B ≤ number b.minimum * (tailPrimeFloor b.next b.remaining).prod) : b.ClosedBelow B := by
  intro xs ys ⟨hf, ht, hy⟩ hcoord hlt _ _
  have hx := Nat.le_of_dvd (number_pos (primeCoordinates_left hcoord).1) (minimum_dvd hf)
  have hy' := tailPrimeFloor_product_le hodd ht hy.ge
  rw [number_append] at hlt
  exact hlt.not_ge (hB.trans (Nat.mul_le_mul hx hy'))

def rankedUpperNum (b : Box) : ℕ :=
  (b.slots.map Slot.upperNum).prod * (tailPrimeFloor b.next b.remaining).prod

def rankedUpperDen (b : Box) : ℕ :=
  (b.slots.map Slot.upperDen).prod * ((tailPrimeFloor b.next b.remaining).map (· - 1)).prod

private theorem ranked_indices_eq {ps : List ℕ} (h : ∀ p ∈ ps, 1 < p) :
    (ps.map limitingIndex).prod = (ps.prod : ℚ) / (((ps.map (· - 1)).prod : ℕ) : ℚ) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp : 1 ≤ p := (h p (by simp)).le.trans (by omega)
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [ih (fun q hq => h q (by simp [hq])), ← div_mul_div_comm, limitingIndex, Nat.cast_sub hp]
    simp

private theorem ranked_floor_den_pos {ps : List ℕ} (h : ∀ p ∈ ps, 1 < p) :
    0 < (ps.map (· - 1)).prod := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    have hp := h p (by simp)
    exact Nat.mul_pos (by omega : 0 < p - 1) (ih (fun q hq => h q (by simp [hq])))

theorem close_of_ranked_upper {b : Box} (hnext : 1 < b.next) (hodd : Odd b.next)
    (hbound : rankedUpperNum b ≤ 2 * rankedUpperDen b) : b.Closed := by
  intro xs ys ⟨hslots, htail, hlen⟩ hvalid hw _
  let ps := tailPrimeFloor b.next b.remaining
  have hp : ∀ q ∈ ps, 1 < q := tailPrimeFloor_gt_one hnext _
  have hslot (s : Slot) (hs : s ∈ b.slots) : 1 < s.prime := by
    obtain ⟨x, _, hx⟩ := exists_fit_of_mem hslots hs
    rw [hx.2.1]
    exact hx.1.one_lt
  have hden : 0 < rankedUpperDen b := Nat.mul_pos (slot_den_pos hslot) (ranked_floor_den_pos hp)
  have hupper : (b.slots.map Slot.upper).prod * (ps.map limitingIndex).prod ≤ 2 := by
    rw [slot_upper_eq hslot, ranked_indices_eq hp, div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul]
    change (rankedUpperNum b : ℚ) / (rankedUpperDen b : ℚ) ≤ 2
    rw [div_le_iff₀ (by exact_mod_cast hden)]
    exact_mod_cast hbound
  have hrat := floorIndex_upper (tailPrimeFloor_correct hodd htail b.remaining)
    (by simpa only [tailPrimeFloor_length] using hlen.le) hp
  have hle : ((xs ++ ys).map (fun x => index x.1 x.2)).prod ≤ 2 := by
    rw [List.map_append, List.prod_append]
    exact (mul_le_mul (slot_prod_upper hslots) hrat (coordinate_prod_nonneg _)
      ((coordinate_prod_nonneg _).trans (slot_prod_upper hslots))).trans hupper
  rw [coordinate_index_eq, divisorSum_eq hvalid, ← Nat.abundancyIndex] at hle
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge hle

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem closeBelow_fix_slot_of_size {b : Box} {B i : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hf : s.fixed = false) (hodd : Odd b.next)
    (hB : B ≤ number ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).minimum *
      (tailPrimeFloor b.next b.remaining).prod)
    (hfixed : ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B) :
    b.ClosedBelow B :=
  closeBelow_split_slot hi hf hfixed (closeBelow_of_ranked_minimum_ge hodd hB)

def sizeFixedSlot (B : ℕ) (b : Box) : Option (ℕ × Slot) :=
  let floor := (tailPrimeFloor b.next b.remaining).prod
  ((List.range b.slots.length).filterMap fun i => b.slots[i]?.map fun s => (i, s)).find?
    fun (i, s) => !s.fixed &&
      decide (B ≤ number ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).minimum * floor)

theorem sizeFixedSlot_closes {B i : ℕ} {b : Box} {s : Slot}
    (h : sizeFixedSlot B b = some (i, s)) (hodd : Odd b.next)
    (hfixed : ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B) :
    b.ClosedBelow B := by
  unfold sizeFixedSlot at h
  have hmem := List.find?_some h
  have hprune := List.mem_of_find?_eq_some h
  obtain ⟨j, _, hslot⟩ := List.mem_filterMap.mp hprune
  obtain ⟨u, hu, he⟩ := Option.map_eq_some_iff.mp hslot
  cases he
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmem
  exact closeBelow_fix_slot_of_size hu hmem.1 hodd hmem.2 hfixed

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def exponentBudget (B : ℕ) (b : Box) : ℕ :=
  (B - 1) / (number b.minimum * (tailPrimeFloor b.next b.remaining).prod)

private def floorSlot (p : ℕ) : Slot := ⟨p, 1, false⟩

def exponentCapSlot (R : ℕ) (s : Slot) : ℕ × ℕ :=
  (s.prime, if s.fixed then s.exponent else s.exponent + Nat.log s.prime R)

def exponentCapSlots (b : Box) : List Slot :=
  b.slots ++ (tailPrimeFloor b.next b.remaining).map floorSlot

def exponentCapCoordinates (B : ℕ) (b : Box) : Coordinates :=
  (exponentCapSlots b).map (exponentCapSlot (exponentBudget B b))

def exponentCapOk (B : ℕ) (b : Box) : Bool :=
  let cs := exponentCapCoordinates B b
  decide (divisorSum cs ≤ 2 * number cs)

private theorem index_succ_of_pos {p e : ℕ} (hp : 0 < p) :
    index p (e + 1) = index p e + 1 / (p : ℚ) ^ (e + 1) := by
  have hsum : powerSum p (e + 1) = p * powerSum p e + 1 := by
    simp only [powerSum_eq_sum]
    exact geom_sum_succ
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold index
  rw [hsum, Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_div, pow_succ',
    mul_div_mul_left _ _ hp0]

private theorem index_mono_exponent {p : ℕ} (hp : 0 < p) : Monotone (index p) := by
  apply monotone_nat_of_le_succ
  intro e
  rw [index_succ_of_pos hp]
  exact le_add_of_nonneg_right (by positivity)

private theorem index_antitone_base {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) (e : ℕ) :
    index q e ≤ index p e := by
  induction e with
  | zero => simp [index, powerSum]
  | succ e ih =>
    rw [index_succ_of_pos hp, index_succ_of_pos (hp.trans_le hpq)]
    have hpR : (0 : ℚ) < p := by exact_mod_cast hp
    have hpqR : (p : ℚ) ≤ q := by exact_mod_cast hpq
    exact add_le_add ih (one_div_le_one_div_of_le (pow_pos hpR _)
      (pow_le_pow_left₀ hpR.le hpqR _))

def NumericalFit (s : Slot) (x : ℕ × ℕ) : Prop :=
  1 < s.prime ∧ s.prime ≤ x.1 ∧ s.exponent ≤ x.2 ∧ (s.fixed = true → s.exponent = x.2)

theorem index_le_of_numericalFit {s : Slot} {x : ℕ × ℕ} {e : ℕ}
    (hx : NumericalFit s x) (he : x.2 ≤ e) : index x.1 x.2 ≤ index s.prime e :=
  have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
  (index_antitone_base hp hx.2.1 _).trans (index_mono_exponent hp he)

private theorem numericalFit_of_slotFits {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) : List.Forall₂ NumericalFit ss xs := by
  apply h.imp
  intro s x hx
  obtain ⟨hp, hq, he, hfix⟩ := hx
  exact ⟨hq ▸ hp.one_lt, hq.le, he, hfix⟩

private theorem numericalFit_of_rankFloor {ps : List ℕ} {xs : Coordinates} {p : ℕ}
    (hr : RankFloor ps xs) (hl : ps.length = xs.length)
    (hps : ∀ q ∈ ps, 1 < q) (ht : TailFits p xs) :
    List.Forall₂ NumericalFit (ps.map floorSlot) xs := by
  induction ps generalizing xs p with
  | nil =>
    have hx : xs = [] := List.length_eq_zero_iff.mp hl.symm
    subst xs
    exact .nil
  | cons q ps ih =>
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      obtain ⟨t, e⟩ := x
      obtain ⟨hle, htail⟩ := hr
      obtain ⟨_, _, _, _, he, ht'⟩ := ht
      exact .cons ⟨hps q (by simp), hle, he, by simp [floorSlot]⟩
        (ih htail (by simpa using hl) (fun q' hq' => hps q' (List.mem_cons_of_mem _ hq')) ht')

private theorem numericalFit_pow_le {s : Slot} {x : ℕ × ℕ} (h : NumericalFit s x) :
    s.prime ^ s.exponent ≤ x.1 ^ x.2 :=
  (Nat.pow_le_pow_right (Nat.zero_lt_one.trans h.1) h.2.2.1).trans
    (Nat.pow_le_pow_left h.2.1 _)

private theorem numericalFit_minimum_pos_le {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ NumericalFit ss xs) :
    0 < number (ss.map Slot.minimum) ∧ number (ss.map Slot.minimum) ≤ number xs := by
  induction h with
  | nil => exact ⟨Nat.one_pos, le_rfl⟩
  | @cons s x ss xs hx _ ih =>
    simp only [List.map_cons, number_cons, Slot.minimum]
    exact ⟨Nat.mul_pos (pow_pos (Nat.zero_lt_one.trans hx.1) _) ih.1,
      Nat.mul_le_mul (numericalFit_pow_le hx) ih.2⟩

private theorem numericalFit_cap {ss : List Slot} {xs : Coordinates} {R : ℕ}
    (h : List.Forall₂ NumericalFit ss xs)
    (hsize : number xs < number (ss.map Slot.minimum) * (R + 1)) :
    List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot R s).2) ss xs := by
  induction h with
  | nil => exact .nil
  | @cons s x ss xs hx ht ih =>
    simp only [List.map_cons, number_cons, Slot.minimum] at hsize
    have htail := numericalFit_minimum_pos_le ht
    have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
    have hsizeTail : number xs < number (ss.map Slot.minimum) * (R + 1) := by
      apply Nat.lt_of_mul_lt_mul_left (a := s.prime ^ s.exponent)
      rw [← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right _ (numericalFit_pow_le hx)).trans_lt hsize
    have hpower : s.prime ^ (x.2 - s.exponent) ≤ R := by
      by_contra! hh
      have hmul : (s.prime ^ s.exponent * number (ss.map Slot.minimum)) *
          s.prime ^ (x.2 - s.exponent) ≤ x.1 ^ x.2 * number xs := by
        calc
          _ = s.prime ^ x.2 * number (ss.map Slot.minimum) := by
            rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le hx.2.2.1]
          _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left hx.2.1 _) htail.2
      exact hsize.not_ge ((Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hh)).trans hmul)
    have he : x.2 ≤ (exponentCapSlot R s).2 := by
      cases hf : s.fixed
      · have hh := Nat.le_log_of_pow_le hx.1 hpower
        simp only [exponentCapSlot, hf, Bool.false_eq_true, if_false]
        have hle := hx.2.2.1
        omega
      · simp [exponentCapSlot, hf, hx.2.2.2 hf]
    exact .cons ⟨hx, he⟩ (ih hsizeTail)

private theorem indices_le_exponentCap {ss : List Slot} {xs : Coordinates} {R : ℕ}
    (h : List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot R s).2) ss xs) :
    (xs.map (fun x => index x.1 x.2)).prod ≤
      ((ss.map (exponentCapSlot R)).map (fun x => index x.1 x.2)).prod := by
  induction h with
  | nil => simp
  | @cons s x ss xs hx _ ih =>
    have hhead : index x.1 x.2 ≤ index (exponentCapSlot R s).1 (exponentCapSlot R s).2 :=
      index_le_of_numericalFit hx.1 hx.2
    simp only [List.map_cons, List.prod_cons]
    exact mul_le_mul hhead ih (coordinate_prod_nonneg xs) (index_nonneg _ _)

theorem numericalFit_of_matches {b : Box} {xs ys : Coordinates}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hmatch : b.Matches xs ys) :
    List.Forall₂ NumericalFit (exponentCapSlots b) (xs ++ ys) := by
  obtain ⟨hslots, ht, hl⟩ := hmatch
  exact List.rel_append (numericalFit_of_slotFits hslots)
    (numericalFit_of_rankFloor (tailPrimeFloor_correct hodd ht b.remaining)
      ((tailPrimeFloor_length b.next b.remaining).trans hl.symm)
      (tailPrimeFloor_gt_one hnext _) ht)

theorem exponentCapSlots_minimum_eq (b : Box) :
    number ((exponentCapSlots b).map Slot.minimum) =
      number b.minimum * (tailPrimeFloor b.next b.remaining).prod := by
  simp only [exponentCapSlots, Box.minimum, List.map_append, number_append]
  congr 1
  generalize tailPrimeFloor b.next b.remaining = ps
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons, number_cons, List.prod_cons, Slot.minimum, floorSlot,
      pow_one, ih]

private theorem match_capped_numericalFit {b : Box} {B : ℕ} {xs ys : Coordinates}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hmatch : b.Matches xs ys)
    (hsize : number (xs ++ ys) < B) :
    List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot (exponentBudget B b) s).2)
      (exponentCapSlots b) (xs ++ ys) := by
  let ps := tailPrimeFloor b.next b.remaining
  let ss := exponentCapSlots b
  let A := number b.minimum * ps.prod
  let R := exponentBudget B b
  have hfit : List.Forall₂ NumericalFit ss (xs ++ ys) := numericalFit_of_matches hnext hodd hmatch
  have hAeq : number (ss.map Slot.minimum) = A := exponentCapSlots_minimum_eq b
  have hA : 0 < A := hAeq ▸ (numericalFit_minimum_pos_le hfit).1
  have hnextSize : B - 1 < A * (R + 1) := by
    rw [Nat.mul_comm, ← Nat.div_lt_iff_lt_mul hA]
    exact Nat.lt_succ_self _
  have hR : number (xs ++ ys) < number (ss.map Slot.minimum) * (R + 1) := by
    rw [hAeq]
    omega
  exact numericalFit_cap hfit hR

theorem abundancyIndex_le_exponentCap_of_matches_below {b : Box} {B : ℕ} {xs ys : Coordinates}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hmatch : b.Matches xs ys)
    (hcoords : PrimeCoordinates (xs ++ ys)) (hsize : number (xs ++ ys) < B) :
    (number (xs ++ ys)).abundancyIndex ≤
      (divisorSum (exponentCapCoordinates B b) : ℚ) / (number (exponentCapCoordinates B b) : ℚ) := by
  have h := indices_le_exponentCap (match_capped_numericalFit hnext hodd hmatch hsize)
  change _ ≤ ((exponentCapCoordinates B b).map (fun x => index x.1 x.2)).prod at h
  rw [coordinate_index_eq, coordinate_index_eq, divisorSum_eq hcoords, ← Nat.abundancyIndex] at h
  exact h

theorem closeBelow_of_exponentCap {b : Box} {B : ℕ} (hnext : 1 < b.next) (hodd : Odd b.next)
    (hcap : divisorSum (exponentCapCoordinates B b) ≤ 2 * number (exponentCapCoordinates B b)) :
    b.ClosedBelow B := by
  intro xs ys hmatch hcoords hsize hw _
  have h := abundancyIndex_le_exponentCap_of_matches_below hnext hodd hmatch hcoords hsize
  let z := (number (exponentCapCoordinates B b) : ℚ)
  have hz : 0 ≤ z := by positivity
  have hh : (divisorSum (exponentCapCoordinates B b) : ℚ) ≤ 2 * z := by
    dsimp only [z]
    exact_mod_cast hcap
  have hle : (divisorSum (exponentCapCoordinates B b) : ℚ) / z ≤ 2 := by
    refine (div_le_div_of_nonneg_right hh hz).trans ?_
    by_cases h0 : z = 0
    · simp [h0]
    · simp [h0]
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge (h.trans hle)

theorem exponentCapOk_closes {b : Box} {B : ℕ} (hnext : 1 < b.next) (hodd : Odd b.next)
    (h : exponentCapOk B b = true) : b.ClosedBelow B :=
  closeBelow_of_exponentCap hnext hodd (of_decide_eq_true h)

private def freezeSlot (R : ℕ) (s : Slot) : Slot :=
  {s with fixed := s.fixed || decide (R < s.prime)}

def freezeSizeSlots (B : ℕ) (b : Box) : Box :=
  {b with slots := b.slots.map (freezeSlot (exponentBudget B b))}

private theorem slots_fit_frozen {ss : List Slot} {xs : Coordinates} {R : ℕ}
    (hf : List.Forall₂ Slot.Fits ss xs)
    (hcap : List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot R s).2) ss xs) :
    List.Forall₂ Slot.Fits (ss.map (freezeSlot R)) xs := by
  induction hf with
  | nil => exact .nil
  | @cons s x ss xs hs _ ih =>
    cases hcap with
    | cons hc hcs =>
      refine .cons ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩ (ih hcs)
      intro hfix
      change (s.fixed || decide (R < s.prime)) = true at hfix
      obtain hf | hsmall := Bool.or_eq_true_iff.mp hfix
      · exact hs.2.2.2 hf
      · have hlog : Nat.log s.prime R = 0 := Nat.log_of_lt (of_decide_eq_true hsmall)
        apply Nat.le_antisymm hs.2.2.1
        have hre := hc.2
        simp only [exponentCapSlot, hlog, Nat.add_zero, ite_self] at hre
        exact hre

theorem freezeSizeSlots_closes {B : ℕ} {b : Box} (hnext : 1 < b.next) (hodd : Odd b.next)
    (h : (freezeSizeSlots B b).ClosedBelow B) : b.ClosedBelow B := by
  intro xs ys hmatch hcoords hsize hw hproper
  have hslots := List.forall₂_take b.slots.length
    (match_capped_numericalFit hnext hodd hmatch hsize)
  rw [hmatch.1.length_eq] at hslots
  have hx : (exponentCapSlots b).take xs.length = b.slots := by
    rw [← hmatch.1.length_eq]
    simp [exponentCapSlots]
  rw [hx, List.take_left] at hslots
  exact h xs ys ⟨slots_fit_frozen hmatch.1 hslots, hmatch.2⟩ hcoords hsize hw hproper

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

def bitsStep (bits value : ℕ) : ℕ := bits ||| (bits <<< value)

def subsetBits : List ℕ → ℕ
  | [] => 1
  | w :: ws => bitsStep (subsetBits ws) w

theorem testBit_subsetBits {ds : List ℕ} (hnodup : ds.Nodup) {x : ℕ}
    (h : (subsetBits ds).testBit x = true) :
    ∃ t ⊆ ds.toFinset, ∑ d ∈ t, d = x := by
  induction ds generalizing x with
  | nil =>
    have hx : x = 0 := by
      cases x with
      | zero => rfl
      | succ x =>
        change (1 : ℕ).testBit (x + 1) = true at h
        simp [Nat.testBit_succ] at h
    exact ⟨∅, by simp, by simp [hx]⟩
  | cons w ws ih =>
    obtain ⟨hnmem, hnd⟩ := List.nodup_cons.mp hnodup
    simp only [subsetBits, bitsStep, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hl | ⟨hlo, hr⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hl
      exact ⟨t, ht.trans (by simp), hs⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hr
      have hnot : w ∉ t := fun hmem => hnmem (List.mem_toFinset.mp (ht hmem))
      refine ⟨insert w t, by simpa using Finset.insert_subset_insert w ht, ?_⟩
      rw [sum_insert hnot, hs]
      omega

def bitIntervalOk (ds : List ℕ) (a b : ℕ) : Bool :=
  let mask := 2 ^ (b + 1 - a) - 1
  decide (((subsetBits ds >>> a) &&& mask) = mask)

theorem cover_of_bitIntervalOk {ds : List ℕ} {a b : ℕ}
    (hnodup : ds.Nodup) (h : bitIntervalOk ds a b = true) :
    Covered ds.toFinset a b := by
  intro x hlo hhi
  simp only [bitIntervalOk, decide_eq_true_eq] at h
  have hb := congrArg (fun k : ℕ => k.testBit (x - a)) h
  have hj : x - a < b + 1 - a := by omega
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, Bool.and_true] at hb
  rw [show a + (x - a) = x by omega] at hb
  exact testBit_subsetBits hnodup hb

def growIntervalOk (a : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, w :: ws => decide (a + w ≤ b + 1) && growIntervalOk a (b + w) ws

theorem cover_of_growIntervalOk {ds ws : List ℕ} {a b : ℕ}
    (hnodup : (ds ++ ws).Nodup) (hcover : Covered ds.toFinset a b)
    (h : growIntervalOk a b ws = true) :
    Covered (ds ++ ws).toFinset a (b + ws.sum) := by
  induction ws generalizing ds b with
  | nil => simpa using hcover
  | cons w ws ih =>
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have heq : ds ++ w :: ws = (ds ++ [w]) ++ ws := by simp [List.append_assoc]
    rw [heq] at hnodup ⊢
    rw [List.sum_cons, ← Nat.add_assoc]
    apply ih hnodup _ h.2
    have hnot : w ∉ ds.toFinset := by
      intro hw
      have hnd : (ds ++ [w]).Nodup := (List.nodup_append.mp hnodup).1
      exact (List.nodup_append.mp hnd).2.2 _ (List.mem_toFinset.mp hw) _ (by simp) rfl
    have heq' : (ds ++ [w]).toFinset = insert w ds.toFinset := by
      ext d
      simp
    rw [heq']
    exact subsetSumIntervalInsert hnot hcover h.1

theorem cover_mono {D E : Finset ℕ} {a b : ℕ} (hDE : D ⊆ E)
    (h : Covered D a b) : Covered E a b := by
  intro x hx hy
  obtain ⟨t, ht, hs⟩ := h x hx hy
  exact ⟨t, ht.trans hDE, hs⟩

def divisorListOk (n : ℕ) (ds : List ℕ) : Bool :=
  tightlySorted ds && ds.all (fun d => decide (d ∣ n ∧ d < n))

theorem divisorListOk_sound {n : ℕ} {ds : List ℕ} (h : divisorListOk n ds = true) :
    ds.Nodup ∧ ds.toFinset ⊆ n.properDivisors := by
  simp only [divisorListOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨tightlySorted_nodup h.1, fun d hd => Nat.mem_properDivisors.mpr (h.2 d (List.mem_toFinset.mp hd))⟩

theorem cover_of_validated_growth {n a b : ℕ} {ds ws : List ℕ}
    (hd : divisorListOk n (ds ++ ws) = true)
    (hb : bitIntervalOk ds a b = true) (hg : growIntervalOk a b ws = true) :
    Covered n.properDivisors a (b + ws.sum) := by
  obtain ⟨hnodup, hsub⟩ := divisorListOk_sound hd
  exact cover_mono hsub (cover_of_growIntervalOk hnodup
    (cover_of_bitIntervalOk (List.nodup_append.mp hnodup).1 hb) hg)

theorem sum_toFinset_of_nodup {ds : List ℕ} (h : ds.Nodup) :
    ∑ d ∈ ds.toFinset, d = ds.sum := by
  simpa using List.sum_toFinset (fun x : ℕ => x) h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def divisorsFromCoordinates : Coordinates → List ℕ
  | [] => [1]
  | (p, e) :: fs =>
    let ds := divisorsFromCoordinates fs
    (List.range (e + 1)).flatMap (fun i => ds.map (fun d => d * p ^ i))

def mergeDivisors : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeDivisors fuel xs (y :: ys)
    else y :: mergeDivisors fuel (x :: xs) ys

def sortDivisors : ℕ → List ℕ → List ℕ
  | 0, ds => ds
  | fuel + 1, ds =>
    if ds.length < 2 then ds
    else
      let mid := ds.length / 2
      mergeDivisors ds.length (sortDivisors fuel (ds.take mid)) (sortDivisors fuel (ds.drop mid))

def sortedDivisors (fs : Coordinates) : List ℕ :=
  sortDivisors 30 (divisorsFromCoordinates fs)

def smallPrefix : ℕ → List ℕ → List ℕ
  | _, [] => []
  | room, d :: ds => if d ≤ room then d :: smallPrefix (room - d) ds else []

def highestPresent : ℕ → ℕ → ℕ → ℕ
  | 0, _, lo => lo
  | fuel + 1, bits, lo =>
    let mid := lo + 2 ^ fuel
    if bits >>> mid = 0 then highestPresent fuel bits lo
    else highestPresent fuel bits mid

def effectiveLow (bits total : ℕ) : ℕ :=
  let mask := 2 ^ (total / 2 + 1) - 1
  let missing := mask ^^^ (mask &&& bits)
  if missing = 0 then 0 else highestPresent 10 missing 0 + 1

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

structure IntervalSource where
  kind : ℕ
  low : ℕ
  high : ℕ

structure CoreCoverage where
  proper : List ℕ
  small : List ℕ
  growing : List ℕ
  seedLo : ℕ
  seedHi : ℕ
  central : List IntervalSource

def IntervalSource.ok (n : ℕ) (c : CoreCoverage) (t : IntervalSource) : Bool :=
  if t.kind = 0 then
    divisorListOk n (c.small ++ c.growing) &&
      bitIntervalOk c.small c.seedLo c.seedHi &&
      growIntervalOk c.seedLo c.seedHi c.growing &&
      decide (c.seedLo ≤ t.low ∧ t.high ≤ c.seedHi + c.growing.sum)
  else if t.kind = 1 then
    divisorListOk n c.small && bitIntervalOk c.small t.low t.high
  else if t.kind = 2 then
    divisorListOk n c.proper && tightlySorted c.small &&
      decide (c.small = c.proper.take c.small.length) &&
      bitIntervalOk c.small t.low t.high &&
      decide (t.low ≤ t.high ∧ t.high ≤ c.proper.sum)
  else false

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def bestDeletionBound (ss : List Slot) (stop : ℕ) : Option (ℕ × ℕ) :=
  let fs := ss.map Slot.minimum
  (List.range ss.length).foldl (fun best i =>
    let ds := decrement fs i
    let z := number ds
    let t := divisorSum ds
    let d := 2 * z - t
    let jump := if d = 0 then stop else min stop (t / d + 1)
    if z < number fs && (best.map Prod.snd).getD 0 < jump then some (i, jump) else best) none

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def nextThreshold (b : Box) : ℕ :=
  let n := number b.minimum
  let s := divisorSum b.minimum
  let bound := s / (2 * n - s)
  2 * ((bound + 1) / 2) + 1

theorem nextThreshold_odd (b : Box) : Odd (nextThreshold b) :=
  ⟨_, rfl⟩

theorem threshold_odd_product_le {b : Box} {q : ℕ} (hq : Odd q)
    (hlt : q < nextThreshold b)
    (hdef : divisorSum b.minimum < 2 * number b.minimum) :
    (2 * number b.minimum - divisorSum b.minimum) * q ≤ divisorSum b.minimum := by
  let d := 2 * number b.minimum - divisorSum b.minimum
  have hd : 0 < d := Nat.sub_pos_of_lt hdef
  let k := divisorSum b.minimum / d
  have hqk : q ≤ k := by
    obtain ⟨a, ha⟩ := hq
    change q < 2 * ((k + 1) / 2) + 1 at hlt
    omega
  exact (Nat.mul_le_mul_left d hqk).trans (Nat.mul_div_le _ _)

def chooseWideSlot (b : Box) : Option ℕ :=
  b.slots.findIdx? (fun s => !s.fixed)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

structure LiteralInterval where
  seed : List ℕ
  growth : List ℕ
  low : ℕ
  seedHigh : ℕ
  multiple : ℕ
  shift : ℕ

def literalIntervalOk (n s first stop : ℕ) (a : LiteralInterval) : Bool :=
  let high := a.seedHigh + a.growth.sum
  let slope := 2 * n - s + a.multiple
  divisorListOk n (a.seed ++ a.growth) &&
  bitIntervalOk a.seed a.low a.seedHigh &&
  growIntervalOk a.low a.seedHigh a.growth &&
  decide (s ≤ 2 * n ∧ (a.multiple = 0 ∨ (a.multiple ∣ n ∧ a.multiple < n)) ∧
    (a.shift = 0 ∨ a.shift = n) ∧
    s ≤ high + a.shift + slope * first ∧ a.low + a.shift + slope * (stop - 1) ≤ s)

theorem literalIntervalOk_closes {ss : List Slot} {first stop : ℕ} {a : LiteralInterval}
    (h : literalIntervalOk (number (ss.map Slot.minimum)) (divisorSum (ss.map Slot.minimum))
      first stop a = true) : HeadRangeClosed ss 0 first stop := by
  simp only [literalIntervalOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact headRange_squarefree rfl rfl h.2.1 h.2.2.1 h.2.2.2.1
    (cover_of_validated_growth h.1.1.1 h.1.1.2 h.1.2) h.2.2.2.2.1 h.2.2.2.2.2

inductive SweepAction where
  | nonprimitive (i stop : ℕ)
  | interval (stop : ℕ) (cert : LiteralInterval)
  | composite (stop : ℕ)
  | point (witness : List ℕ)

def SweepAction.stop (first : ℕ) : SweepAction → ℕ
  | .nonprimitive _ stop | .interval stop _ | .composite stop => stop
  | .point _ => first + 1

def sweepActionOk (ss : List Slot) (first : ℕ) : SweepAction → Bool
  | .nonprimitive i stop =>
    let fs := ss.map Slot.minimum
    let ds := decrement fs i
    let z := number ds
    let t := divisorSum ds
    decide (i < ss.length ∧ z < number fs ∧ (2 * z - t) * (stop - 1) ≤ t)
  | .interval stop cert =>
    let fs := ss.map Slot.minimum
    literalIntervalOk (number fs) (divisorSum fs) first stop cert
  | .composite stop =>
    (List.range (stop - first)).all
      (fun j => decide ((first + j) % 2 = 0) || !mayBeOddPrime (first + j))
  | .point ds =>
    let b : Box := ⟨ss ++ [⟨first, 1, false⟩], first + 2, 0⟩
    decide (2 * number b.minimum ≤ divisorSum b.minimum) &&
      minimumOk (fun _ => ds) b

theorem sweepActionOk_closes {ss : List Slot} {first : ℕ} {a : SweepAction}
    (h : sweepActionOk ss first a = true) : HeadRangeClosed ss 0 first (a.stop first) := by
  cases a with
  | nonprimitive i stop =>
    simp only [sweepActionOk, decide_eq_true_eq] at h
    exact headRange_decrement_nondeficient h.1 rfl rfl h.2.1 h.2.2
  | interval stop cert =>
    exact literalIntervalOk_closes h
  | composite stop =>
    simp only [sweepActionOk, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at h
    intro q hlo hhi hp ho
    change q < stop at hhi
    have hno := h (q - first) (List.mem_range.mpr (by omega))
    rw [show first + (q - first) = q by omega] at hno
    rcases hno with he | hnp
    · obtain ⟨k, hk⟩ := ho
      omega
    · exact (Bool.false_ne_true (hnp.symm.trans (mayBeOddPrime_of_prime hp))).elim
  | point ds =>
    simp only [sweepActionOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact headRange_single (fun _ _ => minimumOk_closes h.1 h.2)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def divisorsAtMost : Coordinates → ℕ → List ℕ
  | [], B => if 1 ≤ B then [1] else []
  | (p, e) :: fs, B =>
    (List.range (e + 1)).flatMap (fun i =>
      let w := p ^ i
      if w ≤ B then (divisorsAtMost fs (B / w)).map (fun d => d * w)
      else [])

def cappedExponent (p cap : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => if p ^ (e + 1) ≤ cap then e + 1 else cappedExponent p cap e

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def readVarNat : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, _ | _, [] => none
  | fuel + 1, b :: bs =>
    if b < 128 then some (b, bs)
    else (readVarNat fuel bs).map (fun (n, rest) => (b % 128 + 128 * n, rest))

def readNatList : ℕ → List ℕ → Option (List ℕ × List ℕ)
  | 0, rest => some ([], rest)
  | n + 1, bs => do
    let (value, tail) ← readVarNat 64 bs
    let (values, rest) ← readNatList n tail
    pure (value :: values, rest)

def readLengthPrefixed (bs : List ℕ) : Option (List ℕ × List ℕ) := do
  let (n, rest) ← readVarNat 64 bs
  readNatList n rest

def bytesFromNat : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, v => v % 256 :: bytesFromNat n (v / 256)

private def readLittleBytes : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, data => some (0, data)
  | _ + 1, [] => none
  | n + 1, byte :: data => do
    let (value, rest) ← readLittleBytes n data
    pure (byte + (value <<< 8), rest)

private def copyPacked (value size distance count : ℕ) : ℕ :=
  let chunk := value >>> (8 * (size - distance))
  let wholeBytes := count - count % distance
  let whole := chunk * (((1 <<< (8 * wholeBytes)) - 1) / ((1 <<< (8 * distance)) - 1))
  let remainder := chunk % (1 <<< (8 * (count % distance)))
  whole + (remainder <<< (8 * wholeBytes))

def expandPackedTokens : ℕ → List ℕ → ℕ → ℕ → Option (List ℕ)
  | _, [], size, value => some (bytesFromNat size value)
  | 0, _ :: _, _, _ => none
  | fuel + 1, token :: data, size, value => do
    let (arg, rest) ← readVarNat 64 data
    if token = 0 then
      let (chunk, rest) ← readLittleBytes arg rest
      expandPackedTokens fuel rest (size + arg) (value + (chunk <<< (8 * size)))
    else if token = 1 && 0 < arg && arg ≤ size then
      let (count, rest) ← readVarNat 64 rest
      let chunk := copyPacked value size arg count
      expandPackedTokens fuel rest (size + count) (value + (chunk <<< (8 * size)))
    else none

def decodeInterval (bs : List ℕ) : Option (LiteralInterval × List ℕ) := do
  let (seed, rest) ← readLengthPrefixed bs
  let (growth, rest) ← readLengthPrefixed rest
  let (lo, rest) ← readVarNat 64 rest
  let (hi, rest) ← readVarNat 64 rest
  let (h, rest) ← readVarNat 64 rest
  let (c, rest) ← readVarNat 64 rest
  pure (⟨seed, growth, lo, hi, h, c⟩, rest)

def decodeSweepAction : List ℕ → Option (SweepAction × List ℕ)
  | [] => none
  | 0 :: rest => do
    let (i, rest) ← readVarNat 64 rest
    let (stop, rest) ← readVarNat 64 rest
    pure (.nonprimitive i stop, rest)
  | 1 :: rest => do
    let (stop, rest) ← readVarNat 64 rest
    let (cert, rest) ← decodeInterval rest
    pure (.interval stop cert, rest)
  | 2 :: rest => do
    let (stop, rest) ← readVarNat 64 rest
    pure (.composite stop, rest)
  | 3 :: rest => do
    let (ds, rest) ← readLengthPrefixed rest
    pure (.point ds, rest)
  | _ => none

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def minimumNeedsWitness (b : Box) : Bool := !minimumOk (fun _ => []) b

structure PointReplay where
  verify : Box → List ℕ → Option (List ℕ)
  sound : ∀ {b data tail}, verify b data = some tail → b.Closed

def PointReplay.ofDivisors (read : Box → List ℕ → Option (List ℕ × List ℕ)) : PointReplay where
  verify b data := do
    let (ds, tail) ← read b data
    if witnessOk (number b.minimum) (divisorSum b.minimum) ds then some tail else none
  sound := by
    intro b data tail h
    obtain ⟨⟨ds, tail'⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · exact witnessOk_closes ‹_›
    · contradiction

def consumeMinimum (checkPoint : PointReplay) (b : Box) (data : List ℕ) : Option (List ℕ) :=
  if minimumNeedsWitness b then checkPoint.verify b data else some data

theorem consumeMinimum_closes
    {readPoint : PointReplay} {b : Box} {data tail : List ℕ}
    (hnd : 2 * number b.minimum ≤ divisorSum b.minimum)
    (h : consumeMinimum readPoint b data = some tail) : b.Closed := by
  unfold consumeMinimum minimumNeedsWitness at h
  split at h
  · exact readPoint.sound h
  · next hn =>
    have hm : minimumOk (fun _ => []) b = true := by simpa using hn
    exact minimumOk_closes hnd hm

def divisorOfRank (rank : ℕ) (xs : Coordinates) : ℕ :=
  let result := xs.reverse.foldl (fun (r, value) (p, e) =>
    (r / (e + 1), value * p ^ (r % (e + 1)))) (rank, 1)
  result.2

def rankDivisorList (fs : Coordinates) (gaps : List ℕ) : List ℕ :=
  let result := gaps.foldl (fun (previous, ds) gap =>
    let rank := previous + gap
    (rank, divisorOfRank (rank - 1) fs :: ds)) (0, [])
  sortDivisors 20 result.2

def decodeRankDivisors (fs : Coordinates) (bs : List ℕ) :
    Option (List ℕ × List ℕ) := do
  let (ds, rest) ← readLengthPrefixed bs
  pure (rankDivisorList fs ds, rest)

abbrev SweepReader := Box → ℕ → ℕ → List ℕ → Option (SweepAction × List ℕ)

structure SweepVerifier where
  run : Box → ℕ → ℕ → List ℕ → Option (ℕ × List ℕ)
  sound : ∀ {b first top data stop tail}, run b first top data = some (stop, tail) →
    HeadRangeClosed b.slots 0 first stop

def SweepVerifier.ofActions (reader : SweepReader) : SweepVerifier where
  run b first top data := do
    let (a, rest) ← reader b first top data
    if sweepActionOk b.slots first a then some (a.stop first, rest) else none
  sound := by
    intro b first top data stop tail h
    obtain ⟨⟨a, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · have he : a.stop first = stop := by simpa using congrArg (Option.map Prod.fst) h
      exact he ▸ sweepActionOk_closes ‹_›
    · contradiction

def consumeSweep (readSweep : SweepVerifier) (b : Box) (stop : ℕ) : ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, first, data => if stop ≤ first then some data else none
  | fuel + 1, first, data =>
    if stop ≤ first then none else do
      let (next, rest) ← readSweep.run b first stop data
      if first < next then
        consumeSweep readSweep b stop fuel next rest
      else none

theorem consumeSweep_closes {readSweep : SweepVerifier} {b : Box} {stop fuel first : ℕ}
    {data tail : List ℕ} (h : consumeSweep readSweep b stop fuel first data = some tail) :
    HeadRangeClosed b.slots 0 first stop := by
  induction fuel generalizing first data with
  | zero =>
    simp only [consumeSweep] at h
    split at h
    · intro q hlo hhi
      omega
    · contradiction
  | succ fuel ih =>
    simp only [consumeSweep] at h
    split at h
    · contradiction
    · next hl =>
      obtain ⟨⟨next, rest⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · exact headRange_join (readSweep.sound ha) (ih h)
      · contradiction

def consumeWholeSweep (readSweep : SweepVerifier) (b : Box) (stop : ℕ) (data : List ℕ) : Option (List ℕ) := do
  let (count, rest) ← readVarNat 64 data
  match bestDeletionBound b.slots stop with
  | some (i, jump) =>
    if b.next < jump then
      if sweepActionOk b.slots b.next (.nonprimitive i jump) then
        consumeSweep readSweep b stop count jump rest
      else none
    else consumeSweep readSweep b stop count b.next rest
  | none => consumeSweep readSweep b stop count b.next rest

theorem consumeWholeSweep_closes {readSweep : SweepVerifier} {b : Box} {stop : ℕ} {data tail : List ℕ}
    (h : consumeWholeSweep readSweep b stop data = some tail) : HeadRangeClosed b.slots 0 b.next stop := by
  unfold consumeWholeSweep at h
  cases hd : readVarNat 64 data with
  | none => simp [hd] at h
  | some row =>
    obtain ⟨count, rest⟩ := row
    rw [hd] at h
    dsimp only at h
    split at h
    · next i jump heq =>
      split at h
      · split at h
        · exact headRange_join (sweepActionOk_closes (a := .nonprimitive i jump) ‹_›) (consumeSweep_closes h)
        · contradiction
      · exact consumeSweep_closes h
    · exact consumeSweep_closes h

structure BranchPruning where
  verify : Box → List ℕ → Option (Bool × List ℕ)
  sound : ∀ {b data tail}, verify b data = some (true, tail) → b.Closed

def BranchPruning.none : BranchPruning where
  verify _ data := some (false, data)
  sound := by
    intro _ _ _ h
    simp at h

inductive ClosedCuts : List Box → Prop
  | nil : ClosedCuts []
  | cons {b : Box} {bs : List Box} : b.Closed → ClosedCuts bs → ClosedCuts (b :: bs)

theorem ClosedCuts.closedOfMem {cuts : List Box} (hcuts : ClosedCuts cuts)
    {b : Box} (hb : b ∈ cuts) : b.Closed := by
  induction hcuts with
  | nil => simp at hb
  | cons hd _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hd
    · exact ih hb

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def boundedSweepEnd (B : ℕ) (b : Box) : ℕ :=
  min (nextThreshold b) (2 * (((B - 1) / number b.minimum + 1) / 2) + 1)

private theorem boundedSweep_closes {B : ℕ} {b : Box} {data tail : List ℕ}
    {readSweep : SweepVerifier}
    (h : consumeWholeSweep readSweep b (boundedSweepEnd B b) data = some tail)
    (hrest : ({b with next := nextThreshold b} : Box).ClosedBelow B)
    (hr : b.remaining = 1) : b.ClosedBelow B := by
  rcases b with ⟨ss, p, r⟩
  change r = 1 at hr
  subst r
  apply closeBelow_jump_next (stop := nextThreshold ⟨ss, p, 1⟩) hrest
  intro q hq hqhi hp hodd
  by_cases hcut : q < boundedSweepEnd B ⟨ss, p, 1⟩
  · exact closedBelow_of_closed (consumeWholeSweep_closes h q hq hcut hp hodd) B
  · intro xs ys hm hv hlt _ _
    have hy : ys = [] := List.length_eq_zero_iff.mp hm.2.2
    have hx := Nat.le_of_dvd (number_pos (primeCoordinates_left hv).1) (minimum_dvd hm.1)
    have hmpos : 0 < number (ss.map Slot.minimum) := by
      have hvalid := minimum_valid hm.1 (primeCoordinates_left hv)
      simp only [List.map_append, List.map_cons, List.map_nil] at hvalid
      exact number_pos (primeCoordinates_left hvalid).1
    have hu : (B - 1) / number (ss.map Slot.minimum) < q := by
      unfold boundedSweepEnd at hcut
      change ¬ q < min (nextThreshold ⟨ss, p, 1⟩)
        (2 * (((B - 1) / number (ss.map Slot.minimum) + 1) / 2) + 1) at hcut
      omega
    have hsize := Nat.lt_mul_of_div_lt hu hmpos
    rw [Nat.mul_comm] at hsize
    dsimp only at hx
    rw [List.map_append] at hx
    change number (ss.map Slot.minimum ++ [(q, 1)]) ≤ number xs at hx
    rw [number_append, number_cons] at hx
    simp only [pow_one, show number [] = 1 from rfl, mul_one] at hx
    simp only [hy, List.append_nil] at hlt
    omega

private theorem thresholdSweep_closes {B : ℕ} {b : Box} {data tail : List ℕ}
    {readSweep : SweepVerifier} {limited : Bool}
    (h : consumeWholeSweep readSweep b
      (if limited then boundedSweepEnd B b else nextThreshold b) data = some tail)
    (hrest : ({b with next := nextThreshold b} : Box).ClosedBelow B)
    (hr : b.remaining = 1) : b.ClosedBelow B := by
  cases limited
  · rcases b with ⟨ss, p, r⟩
    change r = 1 at hr
    subst r
    apply closeBelow_jump_next (stop := nextThreshold ⟨ss, p, 1⟩) hrest
    intro q hq hqhi hp hodd
    exact closedBelow_of_closed (consumeWholeSweep_closes h q hq hqhi hp hodd) B
  · exact boundedSweep_closes h hrest hr

private theorem closeBelow_skip_composites {ss : List Slot} {B p r fuel : ℕ}
    (hodd : Odd p) (h : (⟨ss, firstAllowedOdd p fuel, r + 1⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B :=
  closeBelow_jump_next h fun _ hlo hhi hp hq =>
    (hhi.not_ge (firstAllowedOdd_le_prime hodd hq hp hlo fuel)).elim

private def normalizeSlots (fast : Bool) (B : ℕ) (b : Box) : Box :=
  if fast then freezeSizeSlots B b else b

private theorem normalizeSlots_closedBelow {B : ℕ} {b : Box} (fast : Bool)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (h : (normalizeSlots fast B b).ClosedBelow B) : b.ClosedBelow B := by
  cases fast
  · exact h
  · exact freezeSizeSlots_closes hlo hodd h

private def raiseAfterOddExclusion (b : Box) (i : ℕ) (s : Slot) : Box :=
  let step := if Even s.exponent then 2 else 1
  {b with slots := b.slots.set i {s with exponent := s.exponent + step}}

structure OddSplitReplay where
  verify : Box → List ℕ → Option (Option (ℕ × Slot) × List ℕ)
  sound : ∀ {b data i s rest B}, verify b data = some (some (i, s), rest) →
    (Even s.exponent → ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B) →
    (raiseAfterOddExclusion b i s).ClosedBelow B → b.ClosedBelow B

def OddSplitReplay.none : OddSplitReplay where
  verify _ data := some (Option.none, data)
  sound := by
    intro _ _ _ _ _ _ h
    simp at h

structure BoundedBranchPruning (B : ℕ) where
  verify : Box → List ℕ → Option (Bool × List ℕ)
  sound : ∀ {b data tail}, verify b data = some (true, tail) → b.ClosedBelow B

def replayWithSizeLimit (limited fast : Bool) (B : ℕ) (readPoint : PointReplay) (readSweep : SweepVerifier)
    (prune : BoundedBranchPruning B) (oddSplit : OddSplitReplay)
    (cut : Box → Bool) : ℕ → Box → List ℕ → Option (List ℕ)
  | 0, _, _ => none
  | fuel + 1, b, data =>
    if cut b then some data
    else if limited && decide (B ≤ number b.minimum * (tailPrimeFloor b.next b.remaining).prod) then some data
    else if (limited && fast) && exponentCapOk B b then some data
    else
      let b := normalizeSlots (limited && fast) B b
      match (if !limited || fast then none else sizeFixedSlot B b) with
      | some (i, s) =>
        replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
          {b with slots := b.slots.set i {s with fixed := true}} data
      | none =>
        if rankedUpperNum b ≤ 2 * rankedUpperDen b then some data
        else do
          let (closed, data) ← prune.verify b data
          if closed then some data
          else do
            let (split, data) ← oddSplit.verify b data
            match split with
            | some (i, s) => do
              let data ← (if Even s.exponent then
                  replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                    {b with slots := b.slots.set i {s with fixed := true}} data
                else some data)
              replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                (raiseAfterOddExclusion b i s) data
            | none =>
              if 2 * number b.minimum ≤ divisorSum b.minimum then consumeMinimum readPoint b data
              else if 0 < b.remaining && b.next < nextThreshold b then
                (if b.remaining = 1 then consumeWholeSweep readSweep b
                    (if limited then boundedSweepEnd B b else nextThreshold b) data
                  else some data).bind
                  (replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel {b with next := nextThreshold b})
              else match (chooseWideSlot b).bind (fun i => b.slots[i]?.map (fun s => (i, s))) with
              | some (i, s) => do
                if s.fixed then none else
                  let data ← replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                    {b with slots := b.slots.set i {s with fixed := true}} data
                  replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                    {b with slots := b.slots.set i {s with exponent := s.exponent + 1}} data
              | none =>
                match b.remaining with
                | 0 => none
                | r + 1 =>
                  let q := firstAllowedOdd b.next 32
                  if b.next < q then
                    replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel ⟨b.slots, q, r + 1⟩ data
                  else do
                    let data ← replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                      ⟨b.slots, b.next + 2, r + 1⟩ data
                    if mayBeOddPrime b.next then
                      replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                        ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩ data
                    else some data

theorem replayWithSizeLimit_closes
    {limited fast : Bool} {B : ℕ} {readPoint : PointReplay} {readSweep : SweepVerifier}
    {prune : BoundedBranchPruning B}
    {oddSplit : OddSplitReplay} {cut : Box → Bool} {fuel : ℕ} {b : Box} {data tail : List ℕ}
    (hcut : ∀ box, cut box = true → box.ClosedBelow B)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (h : replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel b data = some tail) :
    b.ClosedBelow B := by
  induction fuel generalizing b data tail with
  | zero => contradiction
  | succ fuel ih =>
    rw [replayWithSizeLimit] at h
    split at h
    · exact hcut b ‹_›
    split at h
    · exact closeBelow_of_ranked_minimum_ge hodd (of_decide_eq_true (Bool.and_eq_true_iff.mp ‹_›).2)
    split at h
    · exact exponentCapOk_closes hlo hodd ((Bool.and_eq_true_iff.mp ‹_›).2)
    apply normalizeSlots_closedBelow (limited && fast) hlo hodd
    have hlo' : 1 < (normalizeSlots (limited && fast) B b).next := by
      cases limited <;> cases fast <;> simpa [normalizeSlots, freezeSizeSlots] using hlo
    have hodd' : Odd (normalizeSlots (limited && fast) B b).next := by
      cases limited <;> cases fast <;> simpa [normalizeSlots, freezeSizeSlots] using hodd
    dsimp only at h
    generalize hbox : normalizeSlots (limited && fast) B b = normalized at h ⊢
    rw [hbox] at hlo' hodd'
    clear hlo hodd
    rename_i h_cut h_min h_cap
    clear h_cut h_min h_cap hbox b
    have hlo := hlo'
    have hodd := hodd'
    clear hlo' hodd'
    split at h
    · next i s hsize =>
      have hsize' : sizeFixedSlot B normalized = some (i, s) := by cases limited <;> cases fast <;> simp_all
      exact sizeFixedSlot_closes hsize' hodd (ih hlo hodd h)
    · split at h
      · exact closedBelow_of_closed (close_of_ranked_upper hlo hodd ‹_›) B
      obtain ⟨⟨closed, input⟩, hprune, h⟩ := Option.bind_eq_some_iff.mp h
      cases closed
      · simp only [Bool.false_eq_true, if_false] at h
        obtain ⟨⟨split, rest⟩, hsplit, h⟩ := Option.bind_eq_some_iff.mp h
        cases split with
        | some row =>
          obtain ⟨i, s⟩ := row
          dsimp only at h
          obtain ⟨mid, hfixed, hraise⟩ := Option.bind_eq_some_iff.mp h
          apply oddSplit.sound hsplit _ (ih hlo hodd hraise)
          intro heven
          rw [if_pos heven] at hfixed
          exact ih hlo hodd hfixed
        | none =>
          dsimp only at h
          split at h
          · exact closedBelow_of_closed (consumeMinimum_closes ‹_› h) B
          next hnondef =>
            split at h
            next hguard =>
              obtain ⟨hr, hnext⟩ : 0 < normalized.remaining ∧ normalized.next < nextThreshold normalized := by simpa using hguard
              obtain ⟨mid, hmid, hend⟩ := Option.bind_eq_some_iff.mp h
              have hskip := ih (hlo.trans hnext) (nextThreshold_odd _) hend
              rcases normalized with ⟨ss, p, r⟩
              cases r with
              | zero => exact (Nat.lt_irrefl 0 hr).elim
              | succ r =>
                cases r with
                | zero => exact thresholdSweep_closes (limited := limited) (by simpa using hmid) hskip rfl
                | succ r =>
                  apply closeBelow_jump_next hskip
                  intro q _ hq _ ho
                  apply closedBelow_of_closed _ B
                  apply close_nondeficient_squarefree_prefix (by omega)
                  have hnd : divisorSum (ss.map Slot.minimum) <
                      2 * number (ss.map Slot.minimum) := Nat.lt_of_not_ge hnondef
                  have hu := threshold_odd_product_le ho hq hnd
                  have hbase := Nat.mul_le_mul_right q
                    (show 2 * number (ss.map Slot.minimum) ≤
                      2 * number (ss.map Slot.minimum) - divisorSum (ss.map Slot.minimum) +
                        divisorSum (ss.map Slot.minimum) by omega)
                  rw [Nat.add_mul] at hbase
                  rw [Nat.mul_add, Nat.mul_one]
                  exact le_trans hbase (Nat.add_le_add_right hu _)
            next =>
              split at h
              next i s hs =>
                have hi : normalized.slots[i]? = some s := by
                  obtain ⟨j, _, hj⟩ := Option.bind_eq_some_iff.mp hs
                  cases hg : normalized.slots[j]? <;> simp_all
                split at h
                · contradiction
                · have hf : s.fixed = false := by simp_all
                  obtain ⟨mid, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
                  exact closeBelow_split_slot hi hf (ih hlo hodd h₁) (ih hlo hodd h₂)
              next =>
                rcases normalized with ⟨ss, p, r⟩
                cases r with
                | zero => contradiction
                | succ r =>
                  dsimp only at h
                  split at h
                  · exact closeBelow_skip_composites hodd
                      (ih (hlo.trans_le (firstAllowedOdd_ge _ _)) (firstAllowedOdd_odd hodd _) h)
                  · obtain ⟨mid, hskip, htake⟩ := Option.bind_eq_some_iff.mp h
                    have hodd' : Odd (p + 2) := by
                      obtain ⟨k, hk⟩ := hodd
                      exact ⟨k + 1, by dsimp at hk; omega⟩
                    have hlo' : 1 < p + 2 := by dsimp at hlo; omega
                    apply closeBelow_split_next hodd (ih hlo' hodd' hskip)
                    intro hp
                    exact ih hlo' hodd' (by simpa only [if_pos (mayBeOddPrime_of_prime hp)] using htake)
      · exact prune.sound hprune

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def PrefixGapBound : ℕ → List ℕ → Prop
  | _, [] => True
  | G, d :: ds => d ≤ G ∧ PrefixGapBound (G + d) ds

theorem PrefixGapBound.scale {G : ℕ} {ds : List ℕ} (h : PrefixGapBound G ds) (v : ℕ) :
    PrefixGapBound (v * G) (ds.map (v * ·)) := by
  induction ds generalizing G with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨hd, hs⟩ := h
    exact ⟨Nat.mul_le_mul_left v hd, by simpa only [Nat.mul_add] using ih hs⟩

private theorem growIntervalOk_of_prefixGapBound {C T G : ℕ} {ws : List ℕ}
    (hgap : PrefixGapBound G ws) (hwidth : G + 2 * C ≤ T + 1) :
    growIntervalOk C (T - C) ws = true := by
  induction ws generalizing T G with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨hw, htail⟩ := hgap
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    rw [show T - C + w = T + w - C by omega]
    exact ih htail (by omega)

theorem cover_of_fresh_prefixGapBound {D : Finset ℕ} {ws : List ℕ} {C T G : ℕ}
    (hcover : Covered D C (T - C)) (hnd : ws.Nodup) (hfresh : Disjoint D ws.toFinset)
    (hgap : PrefixGapBound G ws) (hwidth : G + 2 * C ≤ T + 1) :
    Covered (D ∪ ws.toFinset) C (T + ws.sum - C) := by
  have hnodup : (D.toList ++ ws).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨Finset.nodup_toList _, hnd, ?_⟩
    intro d hd d' hd' h
    subst d'
    exact (Finset.disjoint_left.mp hfresh) (Finset.mem_toList.mp hd) (List.mem_toFinset.mpr hd')
  have hg := cover_of_growIntervalOk hnodup (by simpa using hcover)
    (growIntervalOk_of_prefixGapBound hgap hwidth)
  simpa only [List.toFinset_append, Finset.toList_toFinset, show T - C + ws.sum = T + ws.sum - C by omega]
    using hg

private theorem sumDivisors_coprime_prime_power {u p : ℕ} (hp : p.Prime) (hpu : ¬ p ∣ u)
    (b : ℕ) : (∑ d ∈ (u * p ^ b).divisors, d) =
      (∑ d ∈ u.divisors, d) * ∑ j ∈ range (b + 1), p ^ j := by
  rw [((hp.coprime_iff_not_dvd.mpr hpu).symm.pow_right b).sum_divisors_mul,
    Nat.sum_divisors_prime_pow hp]

private theorem sumProperDivisors_raise_coprime_prime_power {u p a : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u) :
    (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) =
      (∑ d ∈ (u * p ^ a).properDivisors, d) + p ^ (a + 1) * (∑ d ∈ u.properDivisors, d) + u * p ^ a := by
  let hsum := sumDivisors_coprime_prime_power hp hpu
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      (∑ d ∈ (u * p ^ a).divisors, d) + (∑ d ∈ u.divisors, d) * p ^ (a + 1) := by
    rw [hsum, hsum, sum_range_succ, Nat.mul_add]
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ a),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ (a + 1)), Nat.add_mul,
    mul_comm (∑ d ∈ u.properDivisors, d)] at h
  omega

theorem cover_raise_coprime_prime_power {u p a C G : ℕ} {ds : List ℕ}
    (hu : 0 < u) (hp : p.Prime) (hpu : ¬ p ∣ u) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors) (hgap : PrefixGapBound G ds) :
    let m := u * p ^ a
    let n := u * p ^ (a + 1)
    let v := p ^ (a + 1)
    let T := ∑ d ∈ m.properDivisors, d
    let U := ∑ d ∈ u.properDivisors, d
    Covered m.properDivisors C (T - C) →
    v * G + 2 * C ≤ T + 1 →
    m + 2 * C ≤ T + v * U + 1 →
    Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) := by
  intro m n v T U hcover hscaled hlast
  let ws := ds.map (v * ·)
  have hv : 0 < v := pow_pos hp.pos _
  have hm : 0 < m := Nat.mul_pos hu (pow_pos hp.pos _)
  have hn : n = m * p := by simp only [n, m, pow_succ, mul_assoc]
  have hvnot : ¬ v ∣ m := by
    intro hvm
    apply hpu
    apply (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos a)).mp
    simpa only [v, m, pow_succ, mul_comm p, mul_comm u] using hvm
  have hval {d : ℕ} (hd : d ∈ ws.toFinset) : ∃ e ∈ u.properDivisors, d = v * e := by
    obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    exact ⟨e, hds ▸ List.mem_toFinset.mpr he, heq.symm⟩
  have hfresh : Disjoint m.properDivisors ws.toFinset := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    obtain ⟨e, _, rfl⟩ := hval hd'
    exact hvnot ((dvd_mul_right v e).trans (Nat.mem_properDivisors.mp hd).1)
  have hws : ws.Nodup := hnd.map (mul_right_injective₀ hv.ne')
  have hsum : ws.sum = v * U := by
    unfold U
    rw [← hds, sum_toFinset_of_nodup hnd]
    simpa only [List.map_id, ws, id_eq] using List.sum_map_mul_left ds id v
  have hc := cover_of_fresh_prefixGapBound hcover hws hfresh (hgap.scale v) hscaled
  rw [hsum] at hc
  have hnot : m ∉ m.properDivisors ∪ ws.toFinset := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact Nat.self_notMem_properDivisors h
    · obtain ⟨e, _, he⟩ := hval h
      exact hvnot ⟨e, he⟩
  have hmore := subsetSumIntervalInsert hnot hc (by omega : C + m ≤ T + v * U - C + 1)
  have hsub : insert m (m.properDivisors ∪ ws.toFinset) ⊆ n.properDivisors := by
    have hmlt : m < n := by
      rw [hn]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp.one_lt hm
    have hmdvd : m ∣ n := hn ▸ dvd_mul_right m p
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact Nat.mem_properDivisors.mpr ⟨hmdvd, hmlt⟩
    rcases Finset.mem_union.mp hd with hd | hd
    · exact Nat.mem_properDivisors.mpr
        ⟨(Nat.mem_properDivisors.mp hd).1.trans hmdvd, (Nat.mem_properDivisors.mp hd).2.trans hmlt⟩
    · obtain ⟨e, he, rfl⟩ := hval hd
      obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp he
      change v * e ∈ (u * v).properDivisors
      rw [mul_comm u v]
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left v hdvd, Nat.mul_lt_mul_of_pos_left hlt hv⟩
  have htotal : (∑ d ∈ n.properDivisors, d) = T + v * U + m :=
    sumProperDivisors_raise_coprime_prime_power (a := a) hp hpu
  rw [htotal, show T + v * U + m - C = T + v * U - C + m by omega]
  exact cover_mono hsub hmore

private theorem mul_sumProperDivisors_le_raise_coprime_prime_power {u p a : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u) :
    p * (∑ d ∈ (u * p ^ a).properDivisors, d) ≤ (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) := by
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      p * (∑ d ∈ (u * p ^ a).divisors, d) + ∑ d ∈ u.divisors, d := by
    rw [sumDivisors_coprime_prime_power hp hpu (a + 1), sumDivisors_coprime_prime_power hp hpu a,
      geom_sum_succ, Nat.mul_add, Nat.mul_one, mul_left_comm]
  have hm : u * p ^ (a + 1) = p * (u * p ^ a) := by
    rw [pow_succ]
    ac_rfl
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ a), Nat.mul_add] at h
  conv at h =>
    lhs
    arg 2
    rw [hm]
  omega

theorem cover_raise_coprime_prime_power_add {u p a C G : ℕ} {ds : List ℕ}
    (hu : 0 < u) (hp : p.Prime) (hpu : ¬ p ∣ u) (hC : 0 < C) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors) (hgap : PrefixGapBound G ds) :
    let m := u * p ^ a
    let v := p ^ (a + 1)
    let T := ∑ d ∈ m.properDivisors, d
    let U := ∑ d ∈ u.properDivisors, d
    Covered m.properDivisors C (T - C) →
    v * G + 2 * C ≤ T + 1 →
    m + 2 * C ≤ T + v * U + 1 →
    ∀ j : ℕ, let n := u * p ^ (a + j)
      Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) := by
  intro m v T U hcover hscaled hlast j
  let M (b : ℕ) := u * p ^ b
  let V (b : ℕ) := p ^ (b + 1)
  let S (b : ℕ) := ∑ d ∈ (M b).properDivisors, d
  have hpush {x y : ℕ} (h : x + 2 * C ≤ y + 1) :
      p * x + 2 * C ≤ p * y + 1 := by
    have hm := Nat.mul_le_mul_left p (show x + (2 * C - 1) ≤ y by omega)
    rw [Nat.mul_add] at hm
    have hl := Nat.le_mul_of_pos_left (2 * C - 1) hp.pos
    omega
  have hstep (b : ℕ) (hc : Covered (M b).properDivisors C (S b - C))
      (hs : V b * G + 2 * C ≤ S b + 1) (hl : M b + 2 * C ≤ S b + V b * U + 1) :
      Covered (M (b + 1)).properDivisors C (S (b + 1) - C) ∧
      V (b + 1) * G + 2 * C ≤ S (b + 1) + 1 ∧
      M (b + 1) + 2 * C ≤ S (b + 1) + V (b + 1) * U + 1 := by
    have hM : M (b + 1) = p * M b := by
      unfold M
      rw [pow_succ]
      ac_rfl
    have hV : V (b + 1) = p * V b := by simp only [V, pow_succ']
    have hS : p * S b ≤ S (b + 1) := mul_sumProperDivisors_le_raise_coprime_prime_power hp hpu
    refine ⟨cover_raise_coprime_prime_power (a := b) hu hp hpu hnd hds hgap hc hs hl, ?_, ?_⟩
    · rw [hV, mul_assoc]
      exact (hpush hs).trans (Nat.add_le_add_right hS 1)
    · rw [hM, hV, mul_assoc p (V b) U]
      have hh := hpush hl
      rw [Nat.mul_add] at hh
      exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hS _) 1)
  have hall (i : ℕ) : Covered (M (a + i)).properDivisors C (S (a + i) - C) ∧
      V (a + i) * G + 2 * C ≤ S (a + i) + 1 ∧
      M (a + i) + 2 * C ≤ S (a + i) + V (a + i) * U + 1 := by
    induction i with
    | zero => exact ⟨hcover, hscaled, hlast⟩
    | succ i ih => exact hstep (a + i) ih.1 ih.2.1 ih.2.2
  exact (hall j).1

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def GapUpTo (n g : ℕ) : Prop :=
  ∀ d ∈ n.properDivisors, d ≤ g + ∑ x ∈ n.properDivisors.filter (· < d), x

instance (n g : ℕ) : Decidable (GapUpTo n g) := by
  unfold GapUpTo
  infer_instance

private theorem sum_filtered_toFinset_eq_listSum {ds : List ℕ} (hnd : ds.Nodup) (d : ℕ) :
    (∑ x ∈ ds.toFinset.filter (· < d), x) = (ds.filter (fun x => decide (x < d))).sum := by
  rw [← sum_toFinset_of_nodup (hnd.filter (fun x => decide (x < d))), List.toFinset_filter]
  simp

private theorem prefixGapBound_of_sortedLT {ds : List ℕ} {g : ℕ} (hs : ds.SortedLT)
    (hg : ∀ d ∈ ds, d ≤ g + (ds.filter (fun x => decide (x < d))).sum) :
    PrefixGapBound g ds := by
  induction ds generalizing g with
  | nil => trivial
  | cons w ds ih =>
    obtain ⟨hsmall, htail⟩ := List.pairwise_cons.mp hs.pairwise
    refine ⟨?_, ih htail.sortedLT ?_⟩
    · have hnil : ds.filter (fun d => decide (d < w)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro d hd
        simpa only [decide_eq_true_eq] using not_lt_of_gt (hsmall d hd)
      have hw := hg w List.mem_cons_self
      simpa [List.filter_cons, hnil] using hw
    · intro d hd
      have hh := hg d (List.mem_cons_of_mem _ hd)
      simpa [List.filter_cons, hsmall d hd, Nat.add_assoc] using hh

theorem GapUpTo.prefixGapBound_sort {n g : ℕ} (hg : GapUpTo n g) :
    PrefixGapBound g n.properDivisors.sort := by
  let ds := n.properDivisors.sort
  have hd : ds.toFinset = n.properDivisors := Finset.sort_toFinset _ _
  apply prefixGapBound_of_sortedLT (Finset.sortedLT_sort n.properDivisors)
  intro d hmem
  rw [← sum_filtered_toFinset_eq_listSum (Finset.sort_nodup _ _) d, hd]
  exact hg d (hd ▸ List.mem_toFinset.mpr hmem)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def HasSubsetSum (D : Finset ℕ) (x : ℕ) : Prop := ∃ t ⊆ D, ∑ d ∈ t, d = x

def DenseLowSums (D : Finset ℕ) (C G : ℕ) : Prop :=
  ∀ j, j + G ≤ C → ∃ x, j ≤ x ∧ x < j + G ∧ HasSubsetSum D x

theorem DenseLowSums.mono {D E : Finset ℕ} {C G : ℕ} (h : DenseLowSums D C G)
    (hsub : D ⊆ E) : DenseLowSums E C G := by
  intro j hj
  obtain ⟨x, hx, hy, t, ht, hs⟩ := h j hj
  exact ⟨x, hx, hy, t, ht.trans hsub, hs⟩

theorem gapUpTo_of_central_and_low {n C G : ℕ}
    (hG : 0 < G) (hC : 2 * C ≤ ∑ d ∈ n.properDivisors, d)
    (hcovered : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hlow : DenseLowSums n.properDivisors C G) : GapUpTo n G := by
  intro d hd
  let D := n.properDivisors
  let T := ∑ v ∈ D, v
  let S := ∑ v ∈ D.filter (· < d), v
  change d ≤ G + S
  by_contra! hgap
  have hdT : d ≤ T := single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hd
  have hC' : 2 * C ≤ T := hC
  have hgap' : S + G < d := by omega
  obtain ⟨x, hx, hx', t, hsub, hsum⟩ : ∃ x, S < x ∧ x ≤ S + G ∧ HasSubsetSum D x := by
    by_cases hS : S < C
    · by_cases hspace : S + 1 + G ≤ C
      · obtain ⟨x, hx, hx', hp⟩ := hlow (S + 1) hspace
        exact ⟨x, by omega, by omega, hp⟩
      · have hc := hcovered C le_rfl (by omega : C ≤ T - C)
        exact ⟨C, hS, by omega, hc⟩
    · by_cases hS' : S < T - C
      · have hc := hcovered (S + 1) (by omega) (by omega : S + 1 ≤ T - C)
        exact ⟨S + 1, by omega, by omega, hc⟩
      · let j := T - (S + G)
        have hj : j + G ≤ C := by dsimp [j]; omega
        obtain ⟨z, hz, hz', t, ht, hs⟩ := hlow j hj
        have ht' := sum_sdiff (f := fun v : ℕ => v) ht
        change (∑ v ∈ D \ t, v) + (∑ v ∈ t, v) = T at ht'
        refine ⟨T - z, ?_, ?_, D \ t, sdiff_subset, ?_⟩
        · dsimp [j] at hz'
          omega
        · dsimp [j] at hz
          omega
        · omega
  have hsmall : t ⊆ D.filter (· < d) := by
    intro v hv
    refine Finset.mem_filter.mpr ⟨hsub hv, ?_⟩
    have hle : v ≤ ∑ k ∈ t, k := single_le_sum (f := fun k : ℕ => k) (fun _ _ => Nat.zero_le _) hv
    omega
  have hle : (∑ v ∈ t, v) ≤ S := sum_le_sum_of_subset hsmall
  omega

def lowDensityOk (ds : List ℕ) (C G : ℕ) : Bool :=
  let bits := subsetBits ds
  (List.range (C + 1 - G)).all (fun j =>
    (List.range G).any (fun i => bits.testBit (j + i)))

theorem lowDensityOk_sound {ds : List ℕ} {C G : ℕ} (hn : ds.Nodup)
    (h : lowDensityOk ds C G = true) : DenseLowSums ds.toFinset C G := by
  intro j hj
  simp only [lowDensityOk, List.all_eq_true, List.any_eq_true, List.mem_range] at h
  obtain ⟨i, hi, hbit⟩ := h j (by omega)
  exact ⟨j + i, by omega, by omega, testBit_subsetBits hn hbit⟩

def lowModulusOk (ds : List ℕ) (C M : ℕ) : Bool :=
  let bits := subsetBits ds
  (List.range C).all (fun i => !(decide (M ∣ i)) || bits.testBit i)

theorem lowModulusOk_sound {ds : List ℕ} {C M : ℕ} (hn : ds.Nodup)
    (h : lowModulusOk ds C M = true) : ∀ i < C, M ∣ i → HasSubsetSum ds.toFinset i := by
  intro i hi hd
  simp only [lowModulusOk, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact testBit_subsetBits hn ((h i hi).resolve_left fun hno => hno hd)

theorem pseudoperfect_of_central_and_modulus {n C M : ℕ}
    (hA : n.Abundant) (hc : C ≤ n)
    (hcover : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hsmall : ∀ x < C, M ∣ x → HasSubsetSum n.properDivisors x)
    (hm : M ∣ 2 * n) (hs : M ∣ ∑ d ∈ n.divisors, d) : n.Pseudoperfect := by
  let T := ∑ d ∈ n.properDivisors, d
  let excess := T - n
  have ha : n < T := hA
  have heq := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  change (∑ d ∈ n.divisors, d) = T + n at heq
  have hdvd : M ∣ excess := by
    have hd := Nat.dvd_sub hs hm
    rwa [heq, show T + n - 2 * n = excess by dsimp [excess]; omega] at hd
  have hwitness : HasSubsetSum n.properDivisors excess := by
    by_cases h : excess < C
    · exact hsmall excess h hdvd
    · exact hcover excess (by omega) (by dsimp [excess]; omega : excess ≤ T - C)
  obtain ⟨t, ht, hsum⟩ := hwitness
  refine ⟨hA.pos, n.properDivisors \ t, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun v : ℕ => v) ht
  change (∑ v ∈ n.properDivisors \ t, v) + (∑ v ∈ t, v) = T at hdiff
  dsimp [excess] at hsum
  omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem cover_of_fresh_finset_steps {D E : Finset ℕ} {C T : ℕ}
    (hcover : Covered D C (T - C)) (hdis : Disjoint D E)
    (hstep : ∀ d ∈ E, d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1) :
    Covered (D ∪ E) C (T + (∑ x ∈ E, x) - C) := by
  induction E using Finset.induction_on_max with
  | empty => simpa using hcover
  | insert d E hlt ih =>
    have hnd : d ∉ E := fun hd => (lt_irrefl d) (hlt d hd)
    have hfilter (x : ℕ) (hx : x ≤ d) : (insert d E).filter (· < x) = E.filter (· < x) := by
      rw [Finset.filter_insert, if_neg (not_lt_of_ge hx)]
    have hc := ih (hdis.mono_right (Finset.subset_insert _ _)) (fun x hx => by
      have h := hstep x (Finset.mem_insert_of_mem hx)
      rwa [hfilter x (hlt x hx).le] at h)
    have hb := hstep d (Finset.mem_insert_self _ _)
    rw [hfilter d le_rfl, Finset.filter_true_of_mem hlt] at hb
    have hnot : d ∉ D ∪ E := by
      have hdD : d ∉ D := fun hd =>
        (Finset.disjoint_left.mp hdis) hd (Finset.mem_insert_self _ _)
      simp [hdD, hnd]
    have hc' := subsetSumIntervalInsert hnot hc (by omega : C + d ≤ T + (∑ x ∈ E, x) - C + 1)
    rw [Finset.sum_insert hnd, Finset.union_insert]
    rw [show T + (d + ∑ x ∈ E, x) - C = T + (∑ x ∈ E, x) - C + d by omega]
    exact hc'

theorem cover_raise_existing_prime {u q a C G : ℕ}
    (hu : 0 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (ha : 0 < a) :
    let n := u * q ^ a
    let T := ∑ d ∈ n.properDivisors, d
    GapUpTo n G → Covered n.properDivisors C (T - C) →
    q * G + 2 * C ≤ (∑ d ∈ u.divisors, d) + 1 →
    Covered (n * q).properDivisors C ((∑ d ∈ (n * q).properDivisors, d) - C) := by
  intro n T hgap hcover hbound
  let D := n.properDivisors
  let E := (n * q).properDivisors \ D
  have hn : 0 < n := Nat.mul_pos hu (pow_pos hq.pos a)
  have hnlt : n < n * q := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hn
  have hDn : D ⊆ (n * q).properDivisors := by
    intro d hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨hdiv.trans (dvd_mul_right n q), hlt.trans hnlt⟩
  have hDis : Disjoint D E := Finset.sdiff_disjoint.symm
  have hUnion : D ∪ E = (n * q).properDivisors := by
    exact (Finset.union_comm D E).trans (Finset.sdiff_union_of_subset hDn)
  have hqn : q ∣ n := by
    have hqa : q ∣ q ^ a := by
      simpa only [pow_one] using pow_dvd_pow q ha
    exact dvd_mul_of_dvd_right hqa u
  have hU : u.divisors ⊆ D := by
    have hpow : 1 < q ^ a := by
      simpa only [pow_zero] using pow_lt_pow_right₀ hq.one_lt ha
    have hult : u < n := by
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hpow hu
    intro d hd
    have hdu := Nat.dvd_of_mem_divisors hd
    exact Nat.mem_properDivisors.mpr
      ⟨hdu.trans (dvd_mul_right u (q ^ a)), (Nat.le_of_dvd hu hdu).trans_lt hult⟩
  have hstep (d : ℕ) (hd : d ∈ E) :
      d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1 := by
    obtain ⟨hdnq, hdn⟩ := Finset.mem_sdiff.mp hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hdnq
    have hqd : q ∣ d := by
      by_contra hnot
      have hcop := (hq.coprime_iff_not_dvd.mpr hnot).symm
      have hdiv' := hcop.dvd_of_dvd_mul_right hdiv
      have hdlt : d < n := lt_of_le_of_ne (Nat.le_of_dvd hn hdiv')
        (fun heq => hnot (heq.symm ▸ hqn))
      exact hdn (Nat.mem_properDivisors.mpr ⟨hdiv', hdlt⟩)
    obtain ⟨w, rfl⟩ := hqd
    have hw : w ∈ D := Nat.mem_properDivisors.mpr
      ⟨(Nat.mul_dvd_mul_iff_left hq.pos).mp (by simpa only [mul_comm n q] using hdiv),
        (Nat.mul_lt_mul_left hq.pos).mp (by simpa only [mul_comm n q] using hlt)⟩
    let I := (D.filter (· < w)).image (q * ·)
    have hscale : I ⊆ D ∪ E.filter (· < q * w) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyD, hyw⟩ := Finset.mem_filter.mp hy
      obtain ⟨hyd, hyn⟩ := Nat.mem_properDivisors.mp hyD
      by_cases hmem : q * y ∈ D
      · exact Finset.mem_union_left _ hmem
      · have hnew : q * y ∈ (n * q).properDivisors := by
          rw [mul_comm n q]
          exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left q hyd, Nat.mul_lt_mul_of_pos_left hyn hq.pos⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hnew, hmem⟩, Nat.mul_lt_mul_of_pos_left hyw hq.pos⟩)
    have hIU : Disjoint u.divisors I := by
      apply Finset.disjoint_left.mpr
      intro x hx hxI
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxI
      exact hqu ((dvd_mul_right q y).trans (Nat.dvd_of_mem_divisors hx))
    have htot := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x)
      (Finset.union_subset (hU.trans Finset.subset_union_left) hscale)
    rw [Finset.sum_union hIU, Finset.sum_union (hDis.mono_right (Finset.filter_subset _ _))] at htot
    have hgw := Nat.mul_le_mul_left q (hgap w hw)
    rw [Nat.mul_add] at hgw
    have hIsum : (∑ x ∈ I, x) = q * (∑ x ∈ D.filter (· < w), x) := by
      unfold I
      rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum]
    change _ ≤ q * G + q * (∑ x ∈ D.filter (· < w), x) at hgw
    rw [← hIsum] at hgw
    change _ ≤ T + (∑ x ∈ E.filter (· < q * w), x) at htot
    omega
  have hf := cover_of_fresh_finset_steps hcover hDis hstep
  change Covered (D ∪ E) C (((∑ x ∈ D, x) + ∑ x ∈ E, x) - C) at hf
  rw [← Finset.sum_union hDis, hUnion] at hf
  exact hf

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem properDivisorSubsetOfDvd {n m : ℕ} (hm : 0 < m) (h : n ∣ m) :
    n.properDivisors ⊆ m.properDivisors := by
  intro d hd
  obtain ⟨hdvd, hdlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨hdvd.trans h, hdlt.trans_le (Nat.le_of_dvd hm h)⟩

theorem cover_mul_existing_prime_factors {u k C G : ℕ} (hu : 0 < u) (hk : 0 < k)
    (hG : 0 < G) (hC : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hcovered : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C))
    (hlow : DenseLowSums u.properDivisors C G)
    (hprimes : ∀ q : ℕ, q.Prime → q ∣ k →
      q ∣ u ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] u).divisors, d) + 1) :
    Covered (u * k).properDivisors C ((∑ d ∈ (u * k).properDivisors, d) - C) := by
  revert hk hprimes
  induction k using induction_on_primes with
  | zero => omega
  | one =>
    intro _ _
    simpa using hcovered
  | prime_mul q k hq ih =>
    intro hkq hprimes
    have hk : 0 < k := Nat.pos_of_mul_pos_left hkq
    have hcov := ih hk (fun p hp hpk => hprimes p hp (dvd_mul_of_dvd_right hpk q))
    let n := u * k
    have hn : 0 < n := Nat.mul_pos hu hk
    have hun : u ∣ n := dvd_mul_right u k
    have hsub := properDivisorSubsetOfDvd hn hun
    have hgap : GapUpTo n G :=
      gapUpTo_of_central_and_low hG (hC.trans (Finset.sum_le_sum_of_subset hsub))
        hcov (hlow.mono hsub)
    obtain ⟨hqu, hbound⟩ := hprimes q hq (dvd_mul_right q k)
    let v := ordCompl[q] n
    have hv : 0 < v := Nat.ordCompl_pos q hn.ne'
    have hqv : ¬ q ∣ v := hq.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl hq hn.ne')
    have hqn : q ∣ n := dvd_mul_of_dvd_left hqu k
    have ha : 0 < n.factorization q := hq.factorization_pos_of_dvd hn.ne' hqn
    have hvn : v * q ^ n.factorization q = n :=
      (mul_comm _ _).trans (Nat.ordProj_mul_ordCompl_eq_self n q)
    have hsubv : (ordCompl[q] u).divisors ⊆ v.divisors :=
      Nat.divisors_subset_of_dvd hv.ne' (Nat.ordCompl_dvd_ordCompl_of_dvd hun q)
    have hbudget : q * G + 2 * C ≤ (∑ d ∈ v.divisors, d) + 1 :=
      hbound.trans (Nat.add_le_add_right (Finset.sum_le_sum_of_subset hsubv) 1)
    have hlift := cover_raise_existing_prime (C := C) (G := G) hv hq hqv ha
      (by simpa only [hvn] using hgap) (by simpa only [hvn] using hcov) hbudget
    simpa only [hvn, n, Nat.mul_assoc, mul_comm k q] using hlift

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem freshPrime_deficiency_lt {u s t r : ℕ} (hu : 0 < u) (ht : 1 < t)
    (hs : s ≤ 2 * u)
    (hratio : 2 < ((s : ℚ) / u) * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - s) * t < 2 * r * u := by
  have huq : (0 : ℚ) < u := by exact_mod_cast hu
  have htq : (1 : ℚ) < t := by exact_mod_cast ht
  have htq0 : (0 : ℚ) < t := zero_lt_one.trans htq
  have hz : (0 : ℚ) < ((t : ℚ) - 1) / t := div_pos (sub_pos.mpr htq) htq0
  have hrecip : ((t : ℚ) / ((t : ℚ) - 1)) ^ r =
      ((((t : ℚ) - 1) / t) ^ r)⁻¹ := by
    rw [← inv_pow, inv_div]
  rw [hrecip, ← div_eq_mul_inv, lt_div_iff₀ (pow_pos hz r)] at hratio
  have hzsub : ((t : ℚ) - 1) / t - 1 = -(1 / (t : ℚ)) := by
    rw [sub_div, div_self htq0.ne', sub_sub_cancel_left]
  have hbern := one_add_mul_sub_le_pow ((by norm_num : (-1 : ℚ) ≤ 0).trans hz.le) r
  rw [hzsub, mul_neg, ← sub_eq_add_neg, mul_one_div] at hbern
  have hmul := mul_lt_mul_of_pos_right
    ((lt_div_iff₀ huq).mp ((mul_le_mul_of_nonneg_left hbern (by norm_num : (0 : ℚ) ≤ 2)).trans_lt
      hratio)) htq0
  have hclear : 2 * (1 - (r : ℚ) / t) * (u : ℚ) * (t : ℚ) =
      2 * (u : ℚ) * (t : ℚ) - 2 * (r : ℚ) * (u : ℚ) := by
    calc
      _ = 2 * (u : ℚ) * ((1 - (r : ℚ) / t) * (t : ℚ)) := by ring
      _ = _ := by rw [sub_mul, one_mul, div_mul_cancel₀ _ htq0.ne']; ring
  rw [hclear] at hmul
  have hq : (2 * (u : ℚ) - s) * (t : ℚ) < 2 * (r : ℚ) * (u : ℚ) := by
    nlinarith only [hmul]
  exact_mod_cast (show (((2 * u - s : ℕ) : ℚ) * (t : ℚ)) < 2 * (r : ℚ) * (u : ℚ) by
    simpa only [Nat.cast_sub hs, Nat.cast_mul, Nat.cast_ofNat] using hq)

theorem freshPrimeBudget_of_ratio {u s t P r : ℕ} (hu : 0 < u) (ht : 1 < t)
    (hus : u ≤ s) (hs : s ≤ 2 * u) (hP : 2 * r ≤ P) (hPt : P ≤ t)
    (hratio : 2 < ((s : ℚ) / u) * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - s) * t < 2 * r * u ∧ (P - 2 * r) * u < P * (s - u) := by
  have htbudget := freshPrime_deficiency_lt hu ht hs hratio
  have hPbudget := (Nat.mul_le_mul_left (2 * u - s) hPt).trans_lt htbudget
  have hsum : 2 * u - s + (s - u) = u := by omega
  have h₁ := congrArg (fun n : ℕ => P * n) hsum
  have h₂ := congrArg (fun n : ℕ => n * u) (Nat.sub_add_cancel hP)
  simp only [Nat.mul_add, Nat.add_mul] at h₁ h₂
  rw [Nat.mul_comm (2 * u - s) P] at hPbudget
  exact ⟨htbudget, by omega⟩

theorem freshPrimeBudget {u t P r : ℕ} (hu : 0 < u) (hdef : u.Deficient)
    (ht : 1 < t) (hP : 2 * r ≤ P) (hPt : P ≤ t)
    (hratio : 2 < u.abundancyIndex * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - ∑ d ∈ u.divisors, d) * t < 2 * r * u ∧
      (P - 2 * r) * u < P * (∑ d ∈ u.properDivisors, d) := by
  have hsum : (∑ d ∈ u.divisors, d) = (∑ d ∈ u.properDivisors, d) + u :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hus : u ≤ ∑ d ∈ u.divisors, d := by omega
  have hs : (∑ d ∈ u.divisors, d) ≤ 2 * u := by
    unfold Nat.Deficient at hdef
    omega
  have h := freshPrimeBudget_of_ratio hu ht hus hs hP hPt hratio
  simpa only [hsum, Nat.add_sub_cancel_right] using h

theorem abundancyIndex_le_pow_of_fresh_primes {v t r : ℕ} (hv : 0 < v) (ht : 1 < t)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ p ∈ v.primeFactors, t ≤ p) :
    v.abundancyIndex ≤ ((t : ℚ) / ((t : ℚ) - 1)) ^ r := by
  let localIndex (p : ℕ) : ℚ :=
    (∑ i ∈ Finset.range (v.factorization p + 1), (p : ℚ) ^ i) /
      (p : ℚ) ^ v.factorization p
  have hindex : v.abundancyIndex = ∏ p ∈ v.primeFactors, localIndex p := by
    have hsigma := ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
      (k := 1) hv.ne'
    rw [ArithmeticFunction.sigma_one_apply] at hsigma
    simp only [mul_one] at hsigma
    rw [Nat.abundancyIndex, hsigma]
    conv_lhs => arg 2; rw [Nat.prod_primeFactors_pow_factorization hv.ne']
    simp only [localIndex, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow, ← Finset.prod_div_distrib]
  have htq : (1 : ℚ) < t := by exact_mod_cast ht
  have hone : (1 : ℚ) ≤ (t : ℚ) / ((t : ℚ) - 1) := by
    exact (one_le_div (sub_pos.mpr htq)).mpr (by linarith)
  rw [hindex]
  refine (Finset.prod_le_prod (g := fun _ => (t : ℚ) / ((t : ℚ) - 1))
    (fun p _ => ?_) (fun p hp => ?_)).trans ?_
  · unfold localIndex
    exact div_nonneg (Finset.sum_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg p) _)
      (pow_nonneg (Nat.cast_nonneg p) _)
  · have hpq : (t : ℚ) ≤ p := by exact_mod_cast hmin p hp
    have hpq1 := htq.trans_le hpq
    calc
      localIndex p ≤ (p : ℚ) / ((p : ℚ) - 1) := by
        unfold localIndex
        rw [div_le_div_iff₀ (pow_pos (show (0 : ℚ) < p by linarith) _) (sub_pos.mpr hpq1),
          geom_sum_mul, pow_succ]
        linarith
      _ ≤ (t : ℚ) / ((t : ℚ) - 1) := by
        rw [div_le_div_iff₀ (sub_pos.mpr hpq1) (sub_pos.mpr htq)]
        nlinarith
  · rw [Finset.prod_const]
    exact pow_le_pow_right₀ hone hcard

theorem freshPrimeBudget_of_coprime_completion {u v t P r : ℕ}
    (hdef : u.Deficient) (hcop : u.Coprime v) (habund : (u * v).Abundant)
    (ht : 1 < t) (hP : 2 * r ≤ P) (hPt : P ≤ t)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ p ∈ v.primeFactors, t ≤ p) :
    (2 * u - ∑ d ∈ u.divisors, d) * t < 2 * r * u ∧
      (P - 2 * r) * u < P * (∑ d ∈ u.properDivisors, d) := by
  have hu := Nat.pos_of_mul_pos_right habund.pos
  have hv := Nat.pos_of_mul_pos_left habund.pos
  have hidx := Nat.abundant_iff_two_lt_abundancyIndex.mp habund
  have hmul : (u * v).abundancyIndex = u.abundancyIndex * v.abundancyIndex := by
    simp only [Nat.abundancyIndex, hcop.sum_divisors_mul, Nat.cast_mul, div_mul_div_comm]
  rw [hmul] at hidx
  have huindex : 0 ≤ u.abundancyIndex := by unfold Nat.abundancyIndex; positivity
  exact freshPrimeBudget hu hdef ht hP hPt
    (hidx.trans_le (mul_le_mul_of_nonneg_left
      (abundancyIndex_le_pow_of_fresh_primes hv ht hcard hmin) huindex))

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem coprime_coordinateProduct {p : ℕ} {xs : Coordinates} (hp : p.Prime)
    (hv : ∀ x ∈ xs, x.1.Prime) (hf : ∀ x ∈ xs, p ≠ x.1) : p.Coprime (number xs) := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro w hw
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
  rw [← pow_one p]
  exact Nat.coprime_pow_primes _ _ hp (hv x hx) (hf x hx)

theorem erase_coordinate {fs : Coordinates} {p e : ℕ}
    (hv : PrimeCoordinates fs) (hm : (p, e) ∈ fs) :
    let rest := fs.erase (p, e)
    PrimeCoordinates rest ∧ p.Prime ∧ ¬p ∣ number rest ∧ number fs = number rest * p ^ e := by
  intro rest
  have hrest : PrimeCoordinates rest :=
    ⟨fun x hx => hv.1 x (List.erase_subset hx), hv.2.erase (p, e)⟩
  have hp := hv.1 (p, e) hm
  have hpw : (fs.map Prod.fst).Pairwise (· ≠ ·) :=
    List.pairwise_map.mpr (hv.2.imp fun h => Nat.ne_of_lt h)
  have hperm := List.perm_cons_erase hm
  have hn : p ∉ rest.map Prod.fst := by
    have hd := (hperm.map Prod.fst).nodup_iff.mp hpw
    exact (List.nodup_cons.mp hd).1
  have hfresh (x : ℕ × ℕ) (hx : x ∈ rest) : p ≠ x.1 := by
    intro he
    apply hn
    rw [he]
    exact List.mem_map_of_mem hx
  refine ⟨hrest, hp, hp.coprime_iff_not_dvd.mp (coprime_coordinateProduct hp hrest.1 hfresh), ?_⟩
  have hnum := (hperm.map (fun x => x.1 ^ x.2)).prod_nat
  simpa [number, Nat.mul_comm] using hnum

theorem cover_proper_central {n lo hi : ℕ}
    (h : Covered n.properDivisors lo hi) (hlo : lo ≤ hi)
    (hhi : hi ≤ ∑ d ∈ n.properDivisors, d)
    (hmid : (∑ d ∈ n.properDivisors, d) / 2 ≤ hi) :
    Covered n.properDivisors lo ((∑ d ∈ n.properDivisors, d) - lo) := by
  intro x hx hy
  by_cases hx' : x ≤ hi
  · exact h x hx hx'
  · exact subsetSumIntervalReflect h hlo hhi x (by omega) hy

structure CentralCoverData where
  seed : List ℕ
  growth : List ℕ
  low : ℕ
  seedHigh : ℕ

def CentralCoverData.ok (data : CentralCoverData) (n total : ℕ) : Bool :=
  let high := data.seedHigh + data.growth.sum
  divisorListOk n (data.seed ++ data.growth) &&
    bitIntervalOk data.seed data.low data.seedHigh &&
    growIntervalOk data.low data.seedHigh data.growth &&
    decide (data.low ≤ high ∧ high ≤ total ∧ total / 2 ≤ high)

theorem CentralCoverData.sound {data : CentralCoverData} {n total : ℕ}
    (hsum : ∑ d ∈ n.properDivisors, d = total) (h : data.ok n total = true) :
    Covered n.properDivisors data.low (total - data.low) := by
  simp only [CentralCoverData.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← hsum]
  exact cover_proper_central (cover_of_validated_growth h.1.1.1 h.1.1.2 h.1.2)
    h.2.1 (hsum.symm ▸ h.2.2.1) (hsum.symm ▸ h.2.2.2)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem affine_mul_bound_of_le {base u a b c : ℕ}
    (hbase : 0 < base) (hu : base ≤ u) (h : a * base + c ≤ b * base) :
    a * u + c ≤ b * u := by
  have hab : a ≤ b := (Nat.mul_le_mul_right_iff hbase).mp (le_trans (Nat.le_add_right _ _) h)
  have hd := Nat.mul_le_mul_left (b - a) hu
  have hb := Nat.sub_add_cancel hab
  have hb₁ := congrArg (· * base) hb
  have hb₂ := congrArg (· * u) hb
  rw [Nat.add_mul] at hb₁ hb₂
  omega

def FreshIntervalBudget (base P r C G M : ℕ) : Prop :=
  let R := base * (P - 2 * r)
  let Z := base * P
  let K := (2 * C - 1) * P
  2 * r * G * Z + M * K ≤ M * R ∧ Z + K ≤ (P + 1) * R

instance (base P r C G M : ℕ) : Decidable (FreshIntervalBudget base P r C G M) := by
  unfold FreshIntervalBudget
  infer_instance

theorem FreshIntervalBudget.lift {base P r C G M u v p a : ℕ}
    (hbudget : FreshIntervalBudget base P r C G M) (hbase : 0 < base) (hle : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (hPt : P ≤ p)
    (hp : p.Prime) (hpu : ¬ p ∣ u) (hdef : u.Deficient)
    (hcop : u.Coprime v) (hA : (u * v).Abundant)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ q ∈ v.primeFactors, p ≤ q)
    (hM : M ∣ 2 * u - ∑ d ∈ u.divisors, d) (hgap : GapUpTo u G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * p ^ a).properDivisors C ((∑ d ∈ (u * p ^ a).properDivisors, d) - C) := by
  let T := ∑ d ∈ u.properDivisors, d
  let delta := 2 * u - ∑ d ∈ u.divisors, d
  let k := 2 * C - 1
  have hu := hbase.trans_le hle
  have hp0 : 0 < P := Nat.zero_le _ |>.trans_lt hP
  have hT : T < u := hdef
  have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u)
  have hdelta : 0 < delta := by dsimp [delta, T] at *; omega
  have hM0 : 0 < M := Nat.pos_of_dvd_of_pos hM hdelta
  have hMle := Nat.le_of_dvd hdelta hM
  have ⟨hpbound, hTbound⟩ :=
    freshPrimeBudget_of_coprime_completion hdef hcop hA hp.one_lt hP.le hPt hcard hmin
  change delta * p < 2 * r * u at hpbound
  change (P - 2 * r) * u < P * T at hTbound
  have ha₁ : (2 * r * G * P) * u + M * (k * P) ≤ (M * (P - 2 * r)) * u := by
    apply affine_mul_bound_of_le hbase hle
    simpa only [FreshIntervalBudget, k, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hbudget.1
  have hb₁ : p * G + k ≤ T := by
    apply (Nat.mul_le_mul_right_iff (Nat.mul_pos hM0 hp0)).mp
    calc
      (p * G + k) * (M * P) ≤ (2 * r * G * P) * u + M * (k * P) := by
        have hm := Nat.mul_le_mul_right (G * P)
          ((Nat.mul_le_mul_right p hMle).trans hpbound.le)
        rw [Nat.add_mul]
        apply Nat.add_le_add
        · simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hm
        · exact le_of_eq (by ac_rfl)
      _ ≤ (M * (P - 2 * r)) * u := ha₁
      _ ≤ T * (M * P) := by
        simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using
          Nat.mul_le_mul_left M hTbound.le
  have ha₂ : P * u + k * P ≤ ((P + 1) * (P - 2 * r)) * u := by
    apply affine_mul_bound_of_le hbase hle
    simpa only [FreshIntervalBudget, k, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hbudget.2
  have hb₂ : u + k ≤ (p + 1) * T := by
    apply (Nat.mul_le_mul_right_iff hp0).mp
    calc
      (u + k) * P = P * u + k * P := by rw [Nat.add_mul, mul_comm u P]
      _ ≤ ((P + 1) * (P - 2 * r)) * u := ha₂
      _ ≤ ((P + 1) * T) * P := by
        simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using
          Nat.mul_le_mul_left (P + 1) hTbound.le
      _ ≤ ((p + 1) * T) * P := by
        exact Nat.mul_le_mul_right P (Nat.mul_le_mul_right T (Nat.succ_le_succ hPt))
  have ha := cover_raise_coprime_prime_power_add (a := 0) hu hp hpu hC
    (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _) hgap.prefixGapBound_sort
  simp only [pow_zero, mul_one, zero_add, pow_one] at ha
  refine ha hcover (by dsimp [k] at hb₁; omega) ?_ a
  change u + 2 * C ≤ T + p * T + 1
  rw [Nat.add_mul, Nat.one_mul] at hb₂
  dsimp [k] at hb₂
  omega

theorem coordinatePrime_dvd_exists {p : ℕ} {ys : Coordinates} (hp : p.Prime)
    (hvalid : ∀ x ∈ ys, x.1.Prime) (hd : p ∣ number ys) : ∃ x ∈ ys, x.1 = p := by
  induction ys with
  | nil =>
    have h := Nat.dvd_one.mp (show p ∣ 1 by simpa [number] using hd)
    exact (hp.ne_one h).elim
  | cons y ys ih =>
    rw [number_cons] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · rcases (Nat.dvd_prime (hvalid y (by simp))).mp (hp.dvd_of_dvd_pow h) with h | h
      · exact (hp.ne_one h).elim
      · exact ⟨y, by simp, h.symm⟩
    · obtain ⟨q, hq, he⟩ := ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx)) h
      exact ⟨q, List.mem_cons_of_mem _ hq, he⟩

theorem primeFactors_card_number_le {ys : Coordinates} (hv : ∀ x ∈ ys, x.1.Prime) :
    (number ys).primeFactors.card ≤ ys.length := by
  have hsub : (number ys).primeFactors ⊆ (ys.map Prod.fst).toFinset := by
    intro p hp
    obtain ⟨x, hx, he⟩ := coordinatePrime_dvd_exists
      (Nat.prime_of_mem_primeFactors hp) hv (Nat.dvd_of_mem_primeFactors hp)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, he⟩)
  exact (card_le_card hsub).trans (by simpa using List.toFinset_card_le (ys.map Prod.fst))

theorem properDivisors_subset_of_dvd {u v : ℕ} (hv : 0 < v) (huv : u ∣ v) :
    u.properDivisors ⊆ v.properDivisors := by
  intro d h
  obtain ⟨hd, hlt⟩ := Nat.mem_properDivisors.mp h
  exact Nat.mem_properDivisors.mpr ⟨hd.trans huv, hlt.trans_le (Nat.le_of_dvd hv huv)⟩

private theorem tailFits_mono_start {xs : Coordinates} {p q : ℕ} (hle : p ≤ q)
    (h : TailFits q xs) : TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨u, e⟩ := x
    exact ⟨hle.trans h.1, h.2⟩

theorem cover_fresh_tail_with_lift {base P r C G M u : ℕ} {ys : Coordinates}
    (hbase : 0 < base) (hbu : base ≤ u) (hG : 0 < G)
    (lift : ∀ {x v p a}, base ≤ x → P ≤ p → p.Prime → ¬ p ∣ x → x.Deficient →
      x.Coprime v → (x * v).Abundant → v.primeFactors.card ≤ r →
      (∀ q ∈ v.primeFactors, p ≤ q) → M ∣ (2 * x - ∑ d ∈ x.divisors, d) →
      GapUpTo x G →
      Covered x.properDivisors C ((∑ d ∈ x.properDivisors, d) - C) →
      Covered (x * p ^ a).properDivisors C ((∑ d ∈ (x * p ^ a).properDivisors, d) - C))
    (hv : PrimeCoordinates ys) (htail : TailFits P ys) (hr : ys.length ≤ r)
    (hcop : u.Coprime (number ys))
    (hA : (u * number ys).Abundant)
    (hprim : ∀ d ∈ (u * number ys).properDivisors, d.Deficient)
    (hsigma : M ∣ ∑ d ∈ u.divisors, d) (h2u : M ∣ 2 * u)
    (hCT : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hlow : DenseLowSums u.properDivisors C G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * number ys).properDivisors C ((∑ d ∈ (u * number ys).properDivisors, d) - C) := by
  induction ys generalizing u with
  | nil => simpa [number] using hcover
  | cons y ys ih =>
    obtain ⟨p, e⟩ := y
    obtain ⟨hPt, _, hp, _, he, htail'⟩ := htail
    have hu : 0 < u := hbase.trans_le hbu
    have hv' : PrimeCoordinates ys :=
      ⟨fun x hx => hv.1 x (List.mem_cons_of_mem _ hx), (List.pairwise_cons.mp hv.2).2⟩
    have he' : 1 ≤ e := by omega
    have hnum : 1 < number ((p, e) :: ys) := by
      rw [number_cons]
      have hw : p ≤ p ^ e := by simpa using Nat.pow_le_pow_right hp.pos he'
      exact (hp.one_lt.trans_le hw).trans_le (Nat.le_mul_of_pos_right _ (number_pos hv'.1))
    have hdef : u.Deficient := hprim u (Nat.mem_properDivisors.mpr
      ⟨dvd_mul_right _ _, by simpa using Nat.mul_lt_mul_of_pos_left hnum hu⟩)
    have hM := Nat.dvd_sub h2u hsigma
    have hpmin (q : ℕ) (hq : q ∈ (number ((p, e) :: ys)).primeFactors) : p ≤ q := by
      obtain ⟨x, hx, hxe⟩ := coordinatePrime_dvd_exists (Nat.prime_of_mem_primeFactors hq)
        hv.1 (Nat.dvd_of_mem_primeFactors hq)
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hxe.symm ▸ le_rfl
      · exact hxe ▸ ((List.pairwise_cons.mp hv.2).1 x hx).le
    have hpu : u.Coprime p := by
      apply hcop.of_dvd_right
      rw [number_cons]
      exact (dvd_pow_self p (by omega : e ≠ 0)).trans (dvd_mul_right _ _)
    have hc : Covered (u * p ^ e).properDivisors C
        ((∑ d ∈ (u * p ^ e).properDivisors, d) - C) :=
      lift hbu hPt hp (hp.coprime_iff_not_dvd.mp hpu.symm) hdef
        hcop hA ((primeFactors_card_number_le hv.1).trans hr) hpmin hM
        (gapUpTo_of_central_and_low hG hCT hcover hlow) hcover
    let u' := u * p ^ e
    have hu' : 0 < u' := Nat.mul_pos hu (pow_pos hp.pos _)
    have hdiv : u ∣ u' := dvd_mul_right _ _
    have hsub := properDivisors_subset_of_dvd hu' hdiv
    have heq : u * number ((p, e) :: ys) = u' * number ys := by
      rw [number_cons, Nat.mul_assoc]
    rw [heq] at hA hprim ⊢
    apply ih (hbu.trans (Nat.le_of_dvd hu' hdiv)) hv' _ _ _ hA hprim _ _
      (hCT.trans (sum_le_sum_of_subset hsub)) (hlow.mono hsub) hc
    · exact tailFits_mono_start (show P ≤ p + 2 by omega) htail'
    · exact (Nat.le_succ _).trans hr
    · apply Nat.Coprime.mul_left
      · apply hcop.of_dvd_right
        rw [number_cons]
        exact dvd_mul_left _ _
      · apply Nat.Coprime.pow_left
        exact coprime_coordinateProduct hp hv'.1
          (fun x hx => ((List.pairwise_cons.mp hv.2).1 x hx).ne)
    · change M ∣ ∑ d ∈ (u * p ^ e).divisors, d
      rw [(hpu.pow_right e).sum_divisors_mul]
      exact hsigma.trans (dvd_mul_right _ _)
    · exact h2u.trans (by dsimp [u']; rw [← Nat.mul_assoc]; exact dvd_mul_right _ _)

theorem cover_fresh_tail {base P r C G M u : ℕ} {ys : Coordinates}
    (hbase : 0 < base) (hbu : base ≤ u) (hC : 0 < C) (hG : 0 < G)
    (hP : 2 * r < P) (hbudget : FreshIntervalBudget base P r C G M)
    (hv : PrimeCoordinates ys) (htail : TailFits P ys) (hr : ys.length ≤ r)
    (hcop : u.Coprime (number ys))
    (hA : (u * number ys).Abundant)
    (hprim : ∀ d ∈ (u * number ys).properDivisors, d.Deficient)
    (hsigma : M ∣ ∑ d ∈ u.divisors, d) (h2u : M ∣ 2 * u)
    (hCT : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hlow : DenseLowSums u.properDivisors C G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * number ys).properDivisors C ((∑ d ∈ (u * number ys).properDivisors, d) - C) :=
  cover_fresh_tail_with_lift hbase hbu hG (fun hx => hbudget.lift hbase hx hC hP)
    hv htail hr hcop hA hprim hsigma h2u hCT hlow hcover

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private def properSum (n : ℕ) : ℕ := ∑ d ∈ n.properDivisors, d

private theorem sumDivisors_fresh_pow {u q : ℕ} (hq : q.Prime) (hqu : ¬ q ∣ u)
    (a : ℕ) :
    (∑ d ∈ (u * q ^ a).divisors, d) =
      (∑ d ∈ u.divisors, d) * ∑ j ∈ range (a + 1), q ^ j := by
  rw [((hq.coprime_iff_not_dvd.mpr hqu).symm.pow_right a).sum_divisors_mul,
    Nat.sum_divisors_prime_pow hq]

private theorem properSum_fresh_pow_step {u q : ℕ} (hq : q.Prime) (hqu : ¬ q ∣ u)
    (a : ℕ) :
    properSum (u * q ^ (a + 1)) = properSum (u * q ^ a) + q ^ (a + 1) * properSum u +
      u * q ^ a := by
  have h := calc
    (∑ d ∈ (u * q ^ (a + 1)).divisors, d) =
        (∑ d ∈ u.divisors, d) * ∑ j ∈ range (a + 1 + 1), q ^ j :=
      sumDivisors_fresh_pow hq hqu (a + 1)
    _ = (∑ d ∈ (u * q ^ a).divisors, d) + (∑ d ∈ u.divisors, d) * q ^ (a + 1) := by
      rw [sum_range_succ, Nat.mul_add, sumDivisors_fresh_pow hq hqu a]
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ a),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u), Nat.add_mul,
    mul_comm (∑ d ∈ u.properDivisors, d)] at h
  unfold properSum
  omega

private theorem properSum_scale_le_fresh_pow {u q : ℕ} (hq : q.Prime) (hqu : ¬ q ∣ u)
    (a : ℕ) : q * properSum (u * q ^ a) ≤ properSum (u * q ^ (a + 1)) := by
  have h : (∑ d ∈ (u * q ^ (a + 1)).divisors, d) =
      q * (∑ d ∈ (u * q ^ a).divisors, d) + ∑ d ∈ u.divisors, d := by
    rw [sumDivisors_fresh_pow hq hqu (a + 1), sumDivisors_fresh_pow hq hqu a,
      geom_sum_succ, Nat.mul_add, Nat.mul_one, mul_left_comm]
  have hscale : u * q ^ (a + 1) = q * (u * q ^ a) := by
    rw [pow_succ]
    ac_rfl
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ a), Nat.mul_add] at h
  conv at h =>
    lhs
    arg 2
    rw [hscale]
  unfold properSum
  omega

private theorem cover_raise_fresh_pow_alternate {u q a C G : ℕ} {ds : List ℕ}
    (hu : 1 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors.erase 1) (hgap : PrefixGapBound (G + 1) ds) :
    let m := u * q ^ a
    let v := q ^ (a + 1)
    let T := properSum m
    Covered m.properDivisors C (T - C) →
      v + 2 * C ≤ T + 1 →
      m + 2 * C ≤ T + v + 1 →
      v * G + 2 * C ≤ T + m + 1 →
      Covered (u * q ^ (a + 1)).properDivisors C (properSum (u * q ^ (a + 1)) - C) := by
  intro m v T hcover hfirst hsecond hthird
  let n := u * q ^ (a + 1)
  let ws := ds.map (v * ·)
  have hv : 0 < v := pow_pos hq.pos _
  have hm : 0 < m := Nat.mul_pos (Nat.zero_lt_one.trans hu) (pow_pos hq.pos _)
  have hn : n = m * q := by simp only [n, m, pow_succ, mul_assoc]
  have hvnot : ¬ v ∣ m := by
    intro h
    apply hqu
    apply (Nat.mul_dvd_mul_iff_left (pow_pos hq.pos a)).mp
    simpa only [v, m, pow_succ, mul_comm q, mul_comm u] using h
  have hvm : v ≠ m := fun he => hvnot (he ▸ dvd_rfl)
  have hvfresh : v ∉ m.properDivisors := fun h => hvnot (Nat.mem_properDivisors.mp h).1
  have hmfresh : m ∉ insert v m.properDivisors := by
    intro h
    rcases Finset.mem_insert.mp h with he | hm'
    · exact hvm he.symm
    · exact Nat.self_notMem_properDivisors hm'
  have hcover₁ := subsetSumIntervalInsert hvfresh hcover (by omega : C + v ≤ T - C + 1)
  have hcover₂ := subsetSumIntervalInsert hmfresh hcover₁ (by omega : C + m ≤ T - C + v + 1)
  have hinterval : Covered (insert m (insert v m.properDivisors)) C (T + v + m - C) := by
    rwa [show T + v + m - C = T - C + v + m by omega]
  have hval {d : ℕ} (hd : d ∈ ws.toFinset) : ∃ e ∈ u.properDivisors, e ≠ 1 ∧ d = v * e := by
    obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    have hei := Finset.mem_erase.mp (hds ▸ List.mem_toFinset.mpr he)
    exact ⟨e, hei.2, hei.1, heq.symm⟩
  have hdisjoint : Disjoint (insert m (insert v m.properDivisors)) ws.toFinset := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    obtain ⟨e, _, he, rfl⟩ := hval hd'
    rcases Finset.mem_insert.mp hd with hm' | hd
    · exact hvnot ⟨e, hm'.symm⟩
    rcases Finset.mem_insert.mp hd with hv' | hd
    · apply he
      apply mul_left_cancel₀ hv.ne'
      simpa only [mul_one] using hv'
    · exact hvnot ((dvd_mul_right v e).trans (Nat.mem_properDivisors.mp hd).1)
  have hws : ws.Nodup := hnd.map (mul_right_injective₀ hv.ne')
  have hwidth : v * (G + 1) + 2 * C ≤ T + v + m + 1 := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hfinal := cover_of_fresh_prefixGapBound hinterval hws hdisjoint (hgap.scale v) hwidth
  have hsub : insert m (insert v m.properDivisors) ∪ ws.toFinset ⊆ n.properDivisors := by
    have hmlt : m < n := by
      rw [hn]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hm
    have hmdvd : m ∣ n := hn ▸ dvd_mul_right m q
    intro d hd
    rcases Finset.mem_union.mp hd with hd | hd
    · rcases Finset.mem_insert.mp hd with rfl | hd
      · exact Nat.mem_properDivisors.mpr ⟨hmdvd, hmlt⟩
      rcases Finset.mem_insert.mp hd with rfl | hd
      · refine Nat.mem_properDivisors.mpr ⟨dvd_mul_left v u, ?_⟩
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hu hv
      · obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
        exact Nat.mem_properDivisors.mpr ⟨hdvd.trans hmdvd, hlt.trans hmlt⟩
    · obtain ⟨e, he, _, rfl⟩ := hval hd
      obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp he
      change v * e ∈ (u * v).properDivisors
      rw [mul_comm u v]
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left v hdvd, Nat.mul_lt_mul_of_pos_left hlt hv⟩
  have hone : 1 ∈ u.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, hu⟩
  have hsum : ds.sum + 1 = properSum u := by
    rw [← sum_toFinset_of_nodup hnd, hds]
    exact Finset.sum_erase_add _ (fun d => d) hone
  have hscaled : ws.sum = v * ds.sum := by
    simpa only [List.map_id, ws, id_eq] using List.sum_map_mul_left ds id v
  have htotal : properSum n = T + v + m + ws.sum := by
    rw [show properSum n = T + v * properSum u + m from properSum_fresh_pow_step hq hqu a,
      ← hsum, hscaled, Nat.mul_add, Nat.mul_one]
    ac_rfl
  change Covered n.properDivisors C (properSum n - C)
  rw [htotal]
  exact cover_mono hsub hfinal

theorem cover_coprime_prime_power_alternate {u q C G : ℕ}
    (hu : 0 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (hC : 0 < C)
    (hgap : GapUpTo u G) :
    let T := ∑ d ∈ u.properDivisors, d
    Covered u.properDivisors C (T - C) →
    q + 2 * C ≤ T + 1 →
    u + 2 * C ≤ T + q + 1 →
    q * G + 2 * C ≤ T + u + 1 →
    ∀ a : ℕ, Covered (u * q ^ a).properDivisors C ((∑ d ∈ (u * q ^ a).properDivisors, d) - C) := by
  intro T hcover hfirst hsecond hthird
  have hu' : 1 < u := by
    by_contra! h
    have he : u = 1 := by omega
    have hT : T = 0 := by simp [T, he]
    have hp := hq.one_lt
    omega
  let ds := (u.properDivisors.erase 1).sort
  have hone : 1 ∈ u.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, hu'⟩
  have hs : u.properDivisors.sort = 1 :: ds := by
    calc
      _ = (insert 1 (u.properDivisors.erase 1)).sort := by rw [Finset.insert_erase hone]
      _ = _ := by
        apply Finset.sort_insert (· ≤ ·)
        · intro d hd
          have hdiv := (Nat.mem_properDivisors.mp ((Finset.mem_erase.mp hd).2)).1
          exact Nat.pos_of_dvd_of_pos hdiv hu
        · simp
  have hds : ds.toFinset = u.properDivisors.erase 1 := Finset.sort_toFinset _ _
  have hrest : PrefixGapBound (G + 1) ds := by
    have hg := hgap.prefixGapBound_sort
    rw [hs] at hg
    exact hg.2
  let M (a : ℕ) := u * q ^ a
  let V (a : ℕ) := q ^ (a + 1)
  let S (a : ℕ) := properSum (M a)
  have hpush {x y : ℕ} (h : x + 2 * C ≤ y + 1) : q * x + 2 * C ≤ q * y + 1 := by
    have hm := Nat.mul_le_mul_left q (show x + (2 * C - 1) ≤ y by omega)
    rw [Nat.mul_add] at hm
    have hl := Nat.le_mul_of_pos_left (2 * C - 1) hq.pos
    omega
  have hall (a : ℕ) : Covered (M a).properDivisors C (S a - C) ∧
      V a + 2 * C ≤ S a + 1 ∧ M a + 2 * C ≤ S a + V a + 1 ∧
      V a * G + 2 * C ≤ S a + M a + 1 := by
    induction a with
    | zero => simpa [M, V, S, properSum, T] using ⟨hcover, hfirst, hsecond, hthird⟩
    | succ a ih =>
      obtain ⟨hc, h₁, h₂, h₃⟩ := ih
      have hm : M (a + 1) = q * M a := by unfold M; rw [pow_succ]; ac_rfl
      have hv : V (a + 1) = q * V a := by simp only [V, pow_succ']
      have hs : q * S a ≤ S (a + 1) := properSum_scale_le_fresh_pow hq hqu a
      refine ⟨cover_raise_fresh_pow_alternate (a := a) hu' hq hqu
          (Finset.sort_nodup _ _) hds hrest hc h₁ h₂ h₃, ?_, ?_, ?_⟩
      · rw [hv]
        exact (hpush h₁).trans (Nat.add_le_add_right hs 1)
      · rw [hm, hv]
        have hh := hpush h₂
        rw [Nat.mul_add] at hh
        exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hs _) 1)
      · rw [hv, mul_assoc, hm]
        have hh := hpush h₃
        rw [Nat.mul_add] at hh
        exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hs _) 1)
  intro a
  exact (hall a).1

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def FreshTwoCaseBudget (base P r C G M : ℕ) : Prop :=
  let R := base * (P - 2 * r)
  let Z := base * P
  let K := (2 * C - 1) * P
  2 * r * Z + M * K ≤ M * R ∧
    Z + K ≤ (P + 1) * R ∧
    2 * r * G * Z + M * K ≤ M * (R + Z) ∧
    2 * r * G * base + (G + 1) * K ≤ R

instance (base P r C G M : ℕ) : Decidable (FreshTwoCaseBudget base P r C G M) := by
  unfold FreshTwoCaseBudget
  infer_instance

private theorem affine_mul_mono {base u a b c : ℕ}
    (hb : 0 < base) (hu : base ≤ u) (h : a * base + c ≤ b * base) :
    a * u + c ≤ b * u := by
  have hab : a ≤ b := (Nat.mul_le_mul_right_iff hb).mp (le_trans (Nat.le_add_right _ _) h)
  have hbase : c ≤ (b - a) * base := by
    have he := congrArg (· * base) (Nat.sub_add_cancel hab)
    rw [Nat.add_mul] at he
    omega
  have hnew := hbase.trans (Nat.mul_le_mul_left _ hu)
  have he := congrArg (· * u) (Nat.sub_add_cancel hab)
  rw [Nat.add_mul] at he
  omega

theorem FreshTwoCaseBudget.alternatives {base u T P r C G M p : ℕ}
    (h : FreshTwoCaseBudget base P r C G M) (hbase : 0 < base) (hle : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (hPp : P ≤ p) (hT : T < u)
    (hM : M ∣ u - T) (hprime : (u - T) * p < 2 * r * u)
    (hratio : (P - 2 * r) * u < P * T) :
    (p * G + 2 * C ≤ T + 1 ∧ u + 2 * C ≤ (p + 1) * T + 1) ∨
    (p + 2 * C ≤ T + 1 ∧ u + 2 * C ≤ T + p + 1 ∧
      p * G + 2 * C ≤ T + u + 1) := by
  let k := 2 * C - 1
  let R := (P - 2 * r) * u
  have hPpos : 0 < P := by omega
  have hdelta : 0 < u - T := by omega
  have hMpos : 0 < M := Nat.pos_of_dvd_of_pos hM hdelta
  have hMle : M ≤ u - T := Nat.le_of_dvd hdelta hM
  have hMp : M * p ≤ 2 * r * u := ((Nat.mul_le_mul_right p hMle).trans_lt hprime).le
  have hk₂ : k + 1 = 2 * C := by dsimp [k]; omega
  change 2 * r * (base * P) + M * (k * P) ≤ M * (base * (P - 2 * r)) ∧
    base * P + k * P ≤ (P + 1) * (base * (P - 2 * r)) ∧
    2 * r * G * (base * P) + M * (k * P) ≤ M * (base * (P - 2 * r) + base * P) ∧
    2 * r * G * base + (G + 1) * (k * P) ≤ base * (P - 2 * r) at h
  have ha : 2 * r * (u * P) + M * (k * P) ≤ M * R := by
    have hx : (2 * r * P) * base + M * (k * P) ≤ (M * (P - 2 * r)) * base :=
      by simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.1
    simpa only [R, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using affine_mul_mono hbase hle hx
  have hb : u * P + k * P ≤ (P + 1) * R := by
    have hx : P * base + k * P ≤ ((P + 1) * (P - 2 * r)) * base :=
      by simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.2.1
    simpa only [R, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using affine_mul_mono hbase hle hx
  have hc : 2 * r * G * (u * P) + M * (k * P) ≤ M * (R + P * u) := by
    have hx : (2 * r * G * P) * base + M * (k * P) ≤
        (M * (P - 2 * r + P)) * base := by
      simp only [Nat.mul_add, Nat.add_mul]
      simpa only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.2.2.1
    have hv := affine_mul_mono hbase hle hx
    simpa only [R, Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hv
  have hd : 2 * r * G * u + (G + 1) * (k * P) ≤ R := by
    apply affine_mul_mono hbase hle
    simpa only [Nat.mul_comm (P - 2 * r) base] using h.2.2.2
  have hR : R ≤ P * T := hratio.le
  have hqk : p + k ≤ T := by
    apply (Nat.mul_le_mul_right_iff (Nat.mul_pos hMpos hPpos)).mp
    calc
      (p + k) * (M * P) = (M * p) * P + M * (k * P) := by rw [Nat.add_mul]; ac_rfl
      _ ≤ 2 * r * (u * P) + M * (k * P) := by
        simpa only [Nat.mul_assoc] using Nat.add_le_add_right (Nat.mul_le_mul_right P hMp) _
      _ ≤ M * R := ha
      _ ≤ T * (M * P) := by
        simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul_left M hR
  have hlast : u + k ≤ (p + 1) * T := by
    apply (Nat.mul_le_mul_right_iff hPpos).mp
    rw [Nat.add_mul]
    calc
      _ ≤ (P + 1) * R := hb
      _ ≤ (P + 1) * (P * T) := Nat.mul_le_mul_left _ hR
      _ ≤ (p + 1) * T * P := by
        have hm := Nat.mul_le_mul_right (P * T) (Nat.succ_le_succ hPp)
        simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hm
  by_cases hsmall : p * G + k ≤ T
  · left
    omega
  · right
    have hscaled : p * G + k ≤ T + u := by
      apply (Nat.mul_le_mul_right_iff (Nat.mul_pos hMpos hPpos)).mp
      calc
        (p * G + k) * (M * P) = (M * p) * (G * P) + M * (k * P) := by rw [Nat.add_mul]; ac_rfl
        _ ≤ 2 * r * G * (u * P) + M * (k * P) := by
          simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Nat.add_le_add_right (Nat.mul_le_mul_right (G * P) hMp) _
        _ ≤ M * (R + P * u) := hc
        _ ≤ (T + u) * (M * P) := by
          simpa only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Nat.mul_le_mul_left M (Nat.add_le_add_right hR (P * u))
    have hmiss : G * (u - T + k) + k ≤ T := by
      apply (Nat.mul_le_mul_right_iff hPpos).mp
      have huT : (u - T) * P + T * P = u * P := by rw [← Nat.add_mul, Nat.sub_add_cancel hT.le]
      have hd₀ : P * u - T * P ≤ 2 * r * u := by
        have hsum : R + 2 * r * u = P * u := by
          unfold R
          rw [← Nat.add_mul, Nat.sub_add_cancel hP.le]
        have hRT : R ≤ T * P := by simpa only [Nat.mul_comm T P] using hR
        exact Nat.sub_le_iff_le_add.mpr (by
          rw [← hsum, Nat.add_comm]
          exact Nat.add_le_add_left hRT _)
      have he := Nat.mul_le_mul_left G hd₀
      have hd₁ : (u - T) * P = P * u - T * P := by
        rw [Nat.mul_comm P u]
        omega
      rw [← hd₁] at he
      calc
        _ = G * ((u - T) * P) + (G + 1) * (k * P) := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
          ac_rfl
        _ ≤ 2 * r * G * u + (G + 1) * (k * P) := by
          simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Nat.add_le_add_right he ((G + 1) * (k * P))
        _ ≤ R := hd
        _ ≤ T * P := by simpa only [Nat.mul_comm T P] using hR
    have hwide : u - T + k < p := by
      by_contra! hm
      have hx := Nat.mul_le_mul_right G hm
      rw [Nat.mul_comm (u - T + k) G] at hx
      omega
    exact ⟨by omega, by omega, by omega⟩

open Finset

theorem FreshTwoCaseBudget.lift {base P r C G M u v p a : ℕ}
    (hbudget : FreshTwoCaseBudget base P r C G M) (hbase : 0 < base) (hle : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (hPt : P ≤ p)
    (hp : p.Prime) (hpu : ¬ p ∣ u) (hdef : u.Deficient)
    (hcop : u.Coprime v) (hA : (u * v).Abundant)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ q ∈ v.primeFactors, p ≤ q)
    (hM : M ∣ 2 * u - ∑ d ∈ u.divisors, d) (hgap : GapUpTo u G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * p ^ a).properDivisors C ((∑ d ∈ (u * p ^ a).properDivisors, d) - C) := by
  let T := ∑ d ∈ u.properDivisors, d
  have hsum : (∑ d ∈ u.divisors, d) = T + u := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hdeficiency : 2 * u - (∑ d ∈ u.divisors, d) = u - T := by rw [hsum]; omega
  obtain ⟨hprime, hratio⟩ :=
    freshPrimeBudget_of_coprime_completion hdef hcop hA hp.one_lt hP.le hPt hcard hmin
  rw [hdeficiency] at hprime hM
  obtain ⟨hw, hlast⟩ | ⟨hfirst, hsecond, hthird⟩ :=
    hbudget.alternatives hbase hle hC hP hPt hdef hM hprime hratio
  · have hstep := cover_raise_coprime_prime_power_add (a := 0) (hbase.trans_le hle) hp hpu hC
      (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _) hgap.prefixGapBound_sort
    simp only [pow_zero, mul_one, zero_add, pow_one] at hstep
    apply hstep hcover hw _ a
    change u + 2 * C ≤ T + p * T + 1
    calc
      _ ≤ (p + 1) * T + 1 := hlast
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]; ac_rfl
  · exact cover_coprime_prime_power_alternate (hbase.trans_le hle) hp hpu hC hgap
      hcover hfirst hsecond hthird a

theorem cover_fresh_tail_of_twoCaseBudget {base P r C G M u : ℕ} {ys : Coordinates}
    (hbase : 0 < base) (hbu : base ≤ u) (hC : 0 < C) (hG : 0 < G)
    (hP : 2 * r < P) (hbudget : FreshTwoCaseBudget base P r C G M)
    (hv : PrimeCoordinates ys) (htail : TailFits P ys) (hr : ys.length ≤ r)
    (hcop : u.Coprime (number ys))
    (hA : (u * number ys).Abundant)
    (hprim : ∀ d ∈ (u * number ys).properDivisors, d.Deficient)
    (hsigma : M ∣ ∑ d ∈ u.divisors, d) (h2u : M ∣ 2 * u)
    (hCT : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hlow : DenseLowSums u.properDivisors C G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * number ys).properDivisors C ((∑ d ∈ (u * number ys).properDivisors, d) - C) :=
  cover_fresh_tail_with_lift hbase hbu hG (fun hx => hbudget.lift hbase hx hC hP)
    hv htail hr hcop hA hprim hsigma h2u hCT hlow hcover

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def CentralCoverData.growUntil (low target : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | high, d :: ds =>
    if high < target && low + d ≤ high + 1 then
      d :: CentralCoverData.growUntil low target (high + d) ds
    else []

def buildCentralCover (fs : Coordinates) : CentralCoverData :=
  let n := number fs
  let total := divisorSum fs - n
  let ds := (sortedDivisors fs).takeWhile (· < n)
  let seed := smallPrefix 1024 ds
  let low := effectiveLow (subsetBits seed) seed.sum
  let high := seed.sum - low
  let growth := CentralCoverData.growUntil low (total / 2) high (ds.drop seed.length)
  ⟨seed, growth, low, high⟩

theorem headRange_of_valid_core {ss : List Slot} {first stop : ℕ}
    (h : PrimeCoordinates (ss.map Slot.minimum) → HeadRangeClosed ss 0 first stop) :
    HeadRangeClosed ss 0 first stop := by
  intro q hlo hhi hp ho xs ys hmatch hvalid hw hproper
  have hc := minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hpref : PrimeCoordinates (ss.map Slot.minimum) := by
    change PrimeCoordinates ((ss ++ [(⟨q, 1, false⟩ : Slot)]).map Slot.minimum) at hc
    rw [List.map_append] at hc
    exact primeCoordinates_left hc
  exact h hpref q hlo hhi hp ho xs ys hmatch hvalid hw hproper

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def paletteModulus (b : Box) : ℕ :=
  Nat.gcd (2 * number b.minimum)
    ((b.slots.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod

theorem fixedPowerSum_prod_dvd {ss : List Slot} {xs : Coordinates}
    (hfit : List.Forall₂ Slot.Fits ss xs) :
    ((ss.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod ∣ divisorSum xs := by
  induction hfit with
  | nil => simp [divisorSum]
  | @cons s x ss xs hs _ ih =>
    cases hf : s.fixed
    · simpa [List.filter_cons, hf, divisorSum] using
        dvd_mul_of_dvd_right ih (powerSum x.1 x.2)
    · have hsum : powerSum s.prime s.exponent = powerSum x.1 x.2 := by
        rw [hs.2.1, hs.2.2.2 hf]
      simpa [List.filter_cons, hf, hsum, divisorSum] using
        Nat.mul_dvd_mul (dvd_rfl : powerSum x.1 x.2 ∣ powerSum x.1 x.2) ih

theorem paletteModulus_dvd_append {b : Box} {xs : Coordinates}
    (hfit : List.Forall₂ Slot.Fits b.slots xs) (tail : Coordinates) :
    paletteModulus b ∣ 2 * number (xs ++ tail) ∧
      paletteModulus b ∣ divisorSum (xs ++ tail) := by
  constructor
  · have hmin : number b.minimum ∣ number xs := minimum_dvd hfit
    have hg : paletteModulus b ∣ 2 * number b.minimum := Nat.gcd_dvd_left _ _
    rw [number_append]
    exact hg.trans (Nat.mul_dvd_mul_left 2 (dvd_mul_of_dvd_left hmin _))
  · have hg : paletteModulus b ∣
        ((b.slots.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod :=
      Nat.gcd_dvd_right _ _
    rw [divisorSum_append]
    exact dvd_mul_of_dvd_left (hg.trans (fixedPowerSum_prod_dvd hfit)) _

theorem paletteModulus_dvd_of_matches {b : Box} {xs ys : Coordinates}
    (hmatch : b.Matches xs ys) :
    paletteModulus b ∣ 2 * number (xs ++ ys) ∧
      paletteModulus b ∣ divisorSum (xs ++ ys) :=
  paletteModulus_dvd_append hmatch.1 ys

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem number_of_fits_mul {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    ∃ k : ℕ, 0 < k ∧ number xs = number (ss.map Slot.minimum) * k ∧
      ∀ q, q.Prime → q ∣ k → ∃ s ∈ ss, s.fixed = false ∧ s.prime = q := by
  induction h with
  | nil =>
    refine ⟨1, Nat.one_pos, by simp [number], ?_⟩
    exact fun q hq hd => (hq.ne_one (Nat.dvd_one.mp hd)).elim
  | @cons s x ss xs hx htail ih =>
    obtain ⟨hq, he, hle, hfix⟩ := hx
    obtain ⟨k, hk, hnumber, hprimes⟩ := ih
    let extra := x.2 - s.exponent
    refine ⟨s.prime ^ extra * k, Nat.mul_pos (pow_pos (he ▸ hq.pos) _) hk, ?_, ?_⟩
    · simp only [number_cons, List.map_cons, Slot.minimum, hnumber]
      rw [← he, ← Nat.add_sub_of_le hle, pow_add]
      dsimp [extra]
      ac_rfl
    · intro p hp hd
      rcases hp.dvd_mul.mp hd with h | h
      · have hf : s.fixed = false := by
          cases hf : s.fixed
          · rfl
          · have hzero : extra = 0 := by dsimp [extra]; rw [hfix hf]; simp
            rw [hzero, pow_zero] at h
            exact (hp.ne_one (Nat.dvd_one.mp h)).elim
        have hs : s.prime.Prime := he ▸ hq
        rcases (Nat.dvd_prime hs).mp (hp.dvd_of_dvd_pow h) with h | hp'
        · exact (hp.ne_one h).elim
        · exact ⟨s, by simp, hf, hp'.symm⟩
      · obtain ⟨t, ht, hfix', heq⟩ := hprimes p hp h
        exact ⟨t, List.mem_cons_of_mem _ ht, hfix', heq⟩

private theorem coprime_coordinate_concat {xs ys : Coordinates} (hv : PrimeCoordinates (xs ++ ys)) :
    (number xs).Coprime (number ys) := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro z hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  have hy' := hv.1 y (List.mem_append_right _ hy)
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  exact coprime_coordinateProduct hy'
    (primeCoordinates_left hv).1 (fun x hx =>
      ((List.pairwise_append.mp hv.2).2.2 x hx y hy).ne.symm)

theorem properSum_of_validCoordinates {fs : Coordinates} (hv : PrimeCoordinates fs) :
    ∑ d ∈ (number fs).properDivisors, d = divisorSum fs - number fs := by
  have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number fs)
  rw [← divisorSum_eq hv] at hs
  omega

def paletteBudgetsOkAt (useAlternate : Bool) (b : Box) (M G : ℕ) (data : CentralCoverData) : Bool :=
  let fs := b.minimum
  let n := number fs
  let T := divisorSum fs - n
  let C := data.low
  lowDensityOk data.seed C G && lowModulusOk data.seed C M &&
    decide (0 < C ∧ 0 < G ∧ C ≤ n ∧ 2 * C ≤ T) &&
    b.slots.all (fun s => s.fixed || decide (0 < s.exponent ∧
      s.prime * G + 2 * C ≤ divisorSum (fs.erase s.minimum) + 1)) &&
    decide (b.remaining = 0 ∨ (2 * b.remaining < b.next ∧
      (FreshIntervalBudget n b.next b.remaining C G M ∨
        (useAlternate = true ∧ FreshTwoCaseBudget n b.next b.remaining C G M))))

def paletteBudgetsOkWith (useAlternate : Bool) (b : Box) (G : ℕ)
    (data : CentralCoverData) : Bool :=
  paletteBudgetsOkAt useAlternate b (paletteModulus b) G data

theorem paletteBudgetsOkAt_excludes {useAlternate : Bool} {b : Box} {M G : ℕ}
    {data : CentralCoverData} {Q : Coordinates → Prop}
    (hM : ∀ {xs}, List.Forall₂ Slot.Fits b.slots xs → Q xs → ∀ ys,
      M ∣ 2 * number (xs ++ ys) ∧ M ∣ divisorSum (xs ++ ys))
    (hdata : PrimeCoordinates b.minimum →
      Covered (number b.minimum).properDivisors data.low
        (divisorSum b.minimum - number b.minimum - data.low) ∧
      data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors)
    (hok : paletteBudgetsOkAt useAlternate b M G data = true) :
    ∀ xs ys, b.Matches xs ys → Q xs → PrimeCoordinates (xs ++ ys) →
      (number (xs ++ ys)).Weird → (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) →
      False := by
  intro xs ys hmatch hQ hv hw hprim
  have hxs := primeCoordinates_left hv
  have hys : PrimeCoordinates ys :=
    ⟨fun y hy => hv.1 y (List.mem_append_right _ hy), (List.pairwise_append.mp hv.2).2.1⟩
  have hbase := minimum_valid hmatch.1 hxs
  let n := number b.minimum
  let C := data.low
  let u := number xs
  simp only [paletteBudgetsOkAt, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨hlow, hmod⟩, hc, hg, hcn, hcT⟩, hslots⟩, htail⟩ := hok
  obtain ⟨hcert, hsnd, hseedsub⟩ := hdata hbase
  have hbaseT := properSum_of_validCoordinates hbase
  have hfixedLow : DenseLowSums n.properDivisors C G := (lowDensityOk_sound hsnd hlow).mono hseedsub
  have hfixedMod : ∀ x < C, M ∣ x → HasSubsetSum n.properDivisors x := by
    intro x hx hdx
    obtain ⟨t, ht, hs⟩ := lowModulusOk_sound hsnd hmod x hx hdx
    exact ⟨t, ht.trans hseedsub, hs⟩
  have hn : 0 < n := number_pos hbase.1
  have hu : 0 < u := number_pos hxs.1
  obtain ⟨k, hk, heq, hprimes⟩ := number_of_fits_mul hmatch.1
  have heq' : u = n * k := heq
  have hnU : n ∣ u := ⟨k, heq'⟩
  have hNle : n ≤ u := Nat.le_of_dvd hu hnU
  have hsub := properDivisors_subset_of_dvd hu hnU
  have hcofactor (q : ℕ) (hp : q.Prime) (hd : q ∣ k) :
      q ∣ n ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] n).divisors, d) + 1 := by
    obtain ⟨s, hs, hfix, hp'⟩ := hprimes q hp hd
    obtain ⟨he, hbudget⟩ := (hslots s hs).resolve_left (by simp [hfix])
    have hsm : (q, s.exponent) ∈ b.minimum := by
      exact List.mem_map.mpr ⟨s, hs, by simp [Slot.minimum, hp']⟩
    let rest := b.minimum.erase (q, s.exponent)
    obtain ⟨hrest, hq, hnot, hnumber⟩ := erase_coordinate hbase hsm
    have hrest' : PrimeCoordinates rest := hrest
    have hnot' : ¬ q ∣ number rest := hnot
    have hnumber' : n = number rest * q ^ s.exponent := hnumber
    have hc : ordCompl[q] n = number rest := by
      rw [hnumber', Nat.mul_comm, Nat.ordCompl_pow_mul_of_not_dvd _ hq hnot']
    constructor
    · have hdvd : q ^ s.exponent ∣ n := by
        rw [hnumber']
        exact dvd_mul_left _ _
      exact (dvd_pow_self q he.ne').trans hdvd
    · rw [hc, ← divisorSum_eq hrest']
      simpa only [Slot.minimum, hp'] using hbudget
  have hpreCover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C) := by
    rw [heq']
    exact cover_mul_existing_prime_factors hn hk hg (hbaseT.symm ▸ hcT)
      (hbaseT.symm ▸ hcert) hfixedLow hcofactor
  rw [number_append] at hw hprim
  have hfull : Covered (u * number ys).properDivisors C
      ((∑ d ∈ (u * number ys).properDivisors, d) - C) := by
    rcases htail with hzero | ⟨hf, hb⟩
    · have he : ys = [] := List.length_eq_zero_iff.mp (hmatch.2.2.trans hzero)
      simpa [he, number] using hpreCover
    · have hmd := hM hmatch.1 hQ []
      simp only [List.append_nil] at hmd
      have hsigma : M ∣ ∑ d ∈ u.divisors, d := by rw [← divisorSum_eq hxs]; exact hmd.2
      have hct := (hbaseT.symm ▸ hcT).trans (sum_le_sum_of_subset hsub)
      rcases hb with hb | ⟨_, hb⟩
      · exact cover_fresh_tail hn hNle hc hg hf hb hys hmatch.2.1 hmatch.2.2.le
          (coprime_coordinate_concat hv) hw.1 hprim hsigma hmd.1 hct (hfixedLow.mono hsub) hpreCover
      · exact cover_fresh_tail_of_twoCaseBudget hn hNle hc hg hf hb hys hmatch.2.1
          hmatch.2.2.le (coprime_coordinate_concat hv) hw.1 hprim hsigma hmd.1
          hct (hfixedLow.mono hsub) hpreCover
  have hmul : n ∣ u * number ys := hnU.trans (dvd_mul_right _ _)
  have hfullSub := properDivisors_subset_of_dvd hw.1.pos hmul
  have hs : divisorSum (xs ++ ys) = ∑ d ∈ (u * number ys).divisors, d := by
    rw [divisorSum_eq hv, number_append]
  have hm := hM hmatch.1 hQ ys
  rw [number_append, hs] at hm
  apply hw.2
  apply pseudoperfect_of_central_and_modulus hw.1
    (hcn.trans (Nat.le_of_dvd hw.1.pos hmul)) hfull _ hm.1 hm.2
  intro x hx hdx
  obtain ⟨t, ht, hs⟩ := hfixedMod x hx hdx
  exact ⟨t, ht.trans hfullSub, hs⟩

theorem paletteBudgetsOkWith_closes {useAlternate : Bool} {b : Box} {G : ℕ} {data : CentralCoverData}
    (hdata : PrimeCoordinates b.minimum →
      Covered (number b.minimum).properDivisors data.low
        (divisorSum b.minimum - number b.minimum - data.low) ∧
      data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors)
    (hok : paletteBudgetsOkWith useAlternate b G data = true) : b.Closed := by
  intro xs ys hm hv hw hp
  exact paletteBudgetsOkAt_excludes (Q := fun _ => True)
    (fun hfit _ ys => paletteModulus_dvd_append hfit ys) hdata hok xs ys hm trivial hv hw hp

theorem CentralCoverData.seed_sound {data : CentralCoverData} {n T : ℕ}
    (hok : data.ok n T = true) : data.seed.Nodup ∧ data.seed.toFinset ⊆ n.properDivisors := by
  simp only [CentralCoverData.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hnodup, hseed⟩ := divisorListOk_sound hok.1.1.1
  refine ⟨(List.nodup_append.mp hnodup).1, ?_⟩
  intro x hx
  exact hseed (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx)))

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def knownTailLiftOk (C G : ℕ) (pre : Coordinates) : Coordinates → Bool
  | [] => true
  | (p, e) :: ys =>
    let m := number pre
    let T := divisorSum pre - m
    decide (p * G + 2 * C ≤ T + 1 ∧ m + 2 * C ≤ (p + 1) * T + 1) &&
      knownTailLiftOk C G (pre ++ [(p, e)]) ys

theorem knownTailLiftOk_sound {pre ys : Coordinates} {C G : ℕ}
    (hv : PrimeCoordinates (pre ++ ys)) (hC : 0 < C) (hG : 0 < G)
    (hCT : 2 * C ≤ ∑ d ∈ (number pre).properDivisors, d)
    (hlow : DenseLowSums (number pre).properDivisors C G)
    (hcovered : Covered (number pre).properDivisors C
      ((∑ d ∈ (number pre).properDivisors, d) - C))
    (hok : knownTailLiftOk C G pre ys = true) :
    Covered (number (pre ++ ys)).properDivisors C
      ((∑ d ∈ (number (pre ++ ys)).properDivisors, d) - C) := by
  induction ys generalizing pre with
  | nil => simpa only [List.append_nil] using hcovered
  | cons y ys ih =>
    obtain ⟨p, e⟩ := y
    let m := number pre
    let T := ∑ d ∈ m.properDivisors, d
    let new := pre ++ [(p, e)]
    have hpre := primeCoordinates_left hv
    have hm : 0 < m := number_pos hpre.1
    have hp : p.Prime := hv.1 (p, e) (List.mem_append_right _ (by simp))
    have hnot : ¬ p ∣ m := by
      apply hp.coprime_iff_not_dvd.mp
      exact coprime_coordinateProduct hp hpre.1 fun x hx =>
        ((List.pairwise_append.mp hv.2).2.2 x hx (p, e) (by simp)).ne.symm
    have hT : T = divisorSum pre - m := properSum_of_validCoordinates hpre
    simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hlift := cover_raise_coprime_prime_power_add (a := 0) hm hp hnot hC
      (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _)
      (gapUpTo_of_central_and_low hG hCT hcovered hlow).prefixGapBound_sort
    simp only [pow_zero, mul_one, zero_add, pow_one] at hlift
    have hs : p * G + 2 * C ≤ T + 1 := by rw [hT]; exact hok.1.1
    have hl : m + 2 * C ≤ T + p * T + 1 := by
      rw [hT]
      simpa only [Nat.add_mul, Nat.one_mul, Nat.add_comm (p * _)] using hok.1.2
    have heq : number new = m * p ^ e := by
      rw [number_append, number_cons, show number [] = 1 from rfl, Nat.mul_one]
    have hv' : PrimeCoordinates (new ++ ys) := by
      simpa only [new, List.append_assoc, List.singleton_append] using hv
    have hm' : 0 < number new := number_pos (primeCoordinates_left hv').1
    have hsub := properDivisors_subset_of_dvd hm' (heq.symm ▸ dvd_mul_right m (p ^ e))
    have hnew := ih hv' (hCT.trans (sum_le_sum_of_subset hsub)) (hlow.mono hsub)
      (heq.symm ▸ hlift hcovered hs hl e) hok.2
    simpa only [new, List.append_assoc, List.singleton_append] using hnew

def prefixPaletteOkWith (useAlternate : Bool) (b : Box) (G k : ℕ) : Bool :=
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  data.ok (number pre) (divisorSum pre - number pre) &&
  decide (2 * data.low ≤ divisorSum pre - number pre) &&
  knownTailLiftOk data.low G pre (b.minimum.drop k) &&
  paletteBudgetsOkWith useAlternate b G data

theorem prefixCoverFromData {b : Box} {G k : ℕ}
    (hv : PrimeCoordinates b.minimum) :
    let pre := b.minimum.take k
    let data := buildCentralCover pre
    data.ok (number pre) (divisorSum pre - number pre) = true →
    2 * data.low ≤ divisorSum pre - number pre →
    0 < data.low → 0 < G → lowDensityOk data.seed data.low G = true →
    knownTailLiftOk data.low G pre (b.minimum.drop k) = true →
    Covered (number b.minimum).properDivisors data.low
      (divisorSum b.minimum - number b.minimum - data.low) ∧
    data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors := by
  intro pre data hdata hCT hC hG hlow htail
  let ys := b.minimum.drop k
  have heq : pre ++ ys = b.minimum := List.take_append_drop k _
  have hv' : PrimeCoordinates (pre ++ ys) := heq.symm ▸ hv
  have hpre := primeCoordinates_left hv'
  have hsum := properSum_of_validCoordinates hpre
  have hcovered := CentralCoverData.sound hsum hdata
  have ⟨hnd, hsub⟩ := CentralCoverData.seed_sound hdata
  have hdense := (lowDensityOk_sound hnd hlow).mono hsub
  have hc := knownTailLiftOk_sound hv' hC hG
    (hsum.symm ▸ hCT) hdense (hsum.symm ▸ hcovered) htail
  have hdvd : number pre ∣ number b.minimum := by
    rw [← heq, number_append]
    exact dvd_mul_right _ _
  rw [heq, properSum_of_validCoordinates hv] at hc
  exact ⟨hc, hnd, hsub.trans (properDivisors_subset_of_dvd (number_pos hv.1) hdvd)⟩

theorem prefixPaletteOkWith_closes {useAlternate : Bool} {b : Box} {G k : ℕ}
    (hok : prefixPaletteOkWith useAlternate b G k = true) : b.Closed := by
  simp only [prefixPaletteOkWith, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hdata, hCT⟩, htail⟩, hbudget⟩ := hok
  apply paletteBudgetsOkWith_closes _ hbudget
  intro hv
  have hstats := hbudget
  simp only [paletteBudgetsOkWith, paletteBudgetsOkAt, Bool.and_eq_true, decide_eq_true_eq] at hstats
  exact prefixCoverFromData hv hdata hCT hstats.1.1.2.1 hstats.1.1.2.2.1 hstats.1.1.1.1 htail

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def prefixSweepOk (b : Box) (first stop G k h shift : ℕ) : Bool :=
  let fs := b.minimum
  let pre := fs.take k
  let data := buildCentralCover pre
  let n := number fs
  let s := divisorSum fs
  let slope := 2 * n - s + h
  data.ok (number pre) (divisorSum pre - number pre) &&
    lowDensityOk data.seed data.low G &&
    knownTailLiftOk data.low G pre (fs.drop k) &&
    decide (2 * data.low ≤ divisorSum pre - number pre ∧ 0 < data.low ∧ 0 < G ∧
      s ≤ 2 * n ∧ (h = 0 ∨ (h ∣ n ∧ h < n)) ∧ (shift = 0 ∨ shift = n) ∧
      s ≤ s - n - data.low + shift + slope * first ∧
      data.low + shift + slope * (stop - 1) ≤ s)

theorem prefixSweepOk_closes {b : Box} {first stop G k h shift : ℕ}
    (hok : prefixSweepOk b first stop G k h shift = true) : HeadRangeClosed b.slots 0 first stop := by
  simp only [prefixSweepOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hdata, hdense⟩, htail⟩, hwidth, hC, hG, hs, hh, hshift, hfirst, hstop⟩ := hok
  apply headRange_of_valid_core
  intro hv
  have hcover := (prefixCoverFromData hv hdata hwidth hC hG hdense htail).1
  exact headRange_squarefree rfl rfl hs hh hshift hcover hfirst hstop

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def pointBitsOk (n s : ℕ) (seed picks : List ℕ) (shift : ℕ) : Bool :=
  let used := 2 * n + picks.sum + shift
  divisorListOk n (seed ++ picks) &&
    (decide (shift = 0) ||
      (decide (shift ∣ n ∧ shift < n) && !(seed ++ picks).contains shift)) &&
    decide (used ≤ s) && (subsetBits seed).testBit (s - used)

theorem pointBitsOk_closes {b : Box} {seed picks : List ℕ} {shift : ℕ}
    (h : pointBitsOk (number b.minimum) (divisorSum b.minimum) seed picks shift = true) :
    b.Closed := by
  simp only [pointBitsOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hdiv, hshift⟩, hbudget⟩, hbits⟩ := h
  obtain ⟨hnd, hsub⟩ := divisorListOk_sound hdiv
  obtain ⟨hseed, hpicks, hd⟩ := List.nodup_append.mp hnd
  obtain ⟨t, ht, hsum⟩ := testBit_subsetBits hseed hbits
  have htdiv : t ⊆ (number b.minimum).properDivisors := by
    intro d hdmem
    exact hsub (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp (ht hdmem))))
  have hpdiv : picks.toFinset ⊆ (number b.minimum).properDivisors := by
    intro d hdmem
    exact hsub (List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_toFinset.mp hdmem)))
  have hdisj : Disjoint t picks.toFinset := by
    refine Finset.disjoint_left.mpr (fun d hdt hdp => ?_)
    exact hd d (List.mem_toFinset.mp (ht hdt)) d (List.mem_toFinset.mp hdp) rfl
  let u := t ∪ picks.toFinset
  have hudiv : u ⊆ (number b.minimum).properDivisors := union_subset htdiv hpdiv
  have husum : ∑ d ∈ u, d = (∑ d ∈ t, d) + picks.sum := by
    dsimp [u]
    rw [sum_union hdisj, sum_toFinset_of_nodup hpicks]
  have close (v : Finset ℕ) (hv : v ⊆ (number b.minimum).properDivisors)
      (hs : divisorSum b.minimum = 2 * number b.minimum + ∑ d ∈ v, d) : b.Closed := by
    apply close_minimum_witness (ds := v.toList) (Finset.nodup_toList v)
    · intro d hm
      exact Nat.mem_properDivisors.mp (hv (Finset.mem_toList.mp hm))
    · simpa only [Finset.sum_toList] using hs
  rcases hshift with rfl | ⟨hproper, hnot⟩
  · apply close u hudiv
    omega
  · have hnot' : shift ∉ u := by
      intro hm
      have havoid : shift ∉ seed ++ picks := by simpa using hnot
      rcases Finset.mem_union.mp hm with htm | hpm
      · exact havoid (List.mem_append_left _ (List.mem_toFinset.mp (ht htm)))
      · exact havoid (List.mem_append_right _ (List.mem_toFinset.mp hpm))
    apply close (insert shift u) (insert_subset (Nat.mem_properDivisors.mpr hproper) hudiv)
    rw [sum_insert hnot']
    omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def pivotPosition (xs : Coordinates) : ℕ :=
  ((xs.zipIdx).foldl (fun (largest, best) ((_, e), i) =>
    if largest < e then (e, i) else (largest, best)) (0, 0)).2

def reconstructLargePicks (fs : Coordinates) (p e : ℕ) :
    List ℕ → ℕ → ℕ → List ℕ × ℕ
  | [], _, target => ([], target)
  | rank :: ranks, cap, target =>
    let base := divisorOfRank rank fs
    let exponent := cappedExponent p (min cap target / base) e
    let d := base * p ^ exponent
    let (ds, remainder) := reconstructLargePicks fs p e ranks (d - 1) (target - d)
    (d :: ds, remainder)

def guidedBitPointOk (b : Box) (slot h : ℕ) (ranks : List ℕ) : Bool :=
  let fs := b.minimum
  let rest := fs.eraseIdx slot
  let k := pivotPosition rest
  let (p, e) := rest[k]?.getD (1, 0)
  let shift := (fs[slot]?.map Prod.fst).getD 0 * h
  let target := divisorSum fs - 2 * number fs - shift
  let (ds, _) := reconstructLargePicks (rest.eraseIdx k) p e ranks (number rest) target
  let seed := smallPrefix 1024 (sortDivisors 20 (divisorsAtMost rest 1024))
  pointBitsOk (number fs) (divisorSum fs) seed ds.reverse shift

def verifyGuidedBitPoint (b : Box) (data : List ℕ) : Option (List ℕ) := do
  let (tag, rest) ← readVarNat 64 data
  let i := tag / 8
  let j := tag % 8
  let fs := b.minimum
  let h := if j < 2 then j else ((fs.eraseIdx i)[j - 2]?.map Prod.fst).getD 0
  let (ranks, rest) ← readLengthPrefixed rest
  if guidedBitPointOk b i h ranks then some rest else none

def guidedBitPoint : PointReplay where
  verify := verifyGuidedBitPoint
  sound := by
    intro b data tail h
    unfold verifyGuidedBitPoint at h
    obtain ⟨⟨tag, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    obtain ⟨⟨ranks, rest'⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    generalize hok : guidedBitPointOk b (tag / 8) _ ranks = ok at h
    cases ok
    · contradiction
    · exact pointBitsOk_closes (by simpa only [guidedBitPointOk] using hok)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def rankedBoundedPoint : PointReplay :=
  PointReplay.ofDivisors fun b data => do
    let (count, tail) ← readVarNat 64 data
    if count = 0 then decodeRankDivisors b.minimum tail else readNatList count tail

private def verifyBoundedPoint (b : Box) (data : List ℕ) : Option (List ℕ) :=
  match data with
  | 0 :: 0 :: rest => guidedBitPoint.verify b rest
  | _ => rankedBoundedPoint.verify b data

def boundedPoint : PointReplay where
  verify := verifyBoundedPoint
  sound := by
    intro b data tail h
    unfold verifyBoundedPoint at h
    split at h
    · exact guidedBitPoint.sound h
    · exact rankedBoundedPoint.sound h

private def decodeBoundedSweepAction : SweepReader := fun b first _ data =>
  match data with
  | 5 :: tail => do
    let (ds, rest) ← decodeRankDivisors (b.minimum ++ [(first, 1)]) tail
    pure (.point ds, rest)
  | _ => decodeSweepAction data

private def literalBoundedSweep : SweepVerifier :=
  SweepVerifier.ofActions decodeBoundedSweepAction

private def sweepCoreShift (b : Box) (tag : ℕ) : ℕ :=
  if tag = 1 then number b.minimum else 0

private def verifyPrefixSweep (b : Box) (first : ℕ) (data : List ℕ) :
    Option (ℕ × List ℕ) := do
  let (params, rest) ← readNatList 5 data
  let [stop, G, k, h, j] := params | none
  if prefixSweepOk b first stop G k h (sweepCoreShift b j) then some (stop, rest) else none

private theorem verifyPrefixSweep_sound {b : Box} {first stop : ℕ} {data tail : List ℕ}
    (h : verifyPrefixSweep b first data = some (stop, tail)) : HeadRangeClosed b.slots 0 first stop := by
  unfold verifyPrefixSweep at h
  obtain ⟨⟨params, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · split at h
    · have he := congrArg Prod.fst (Option.some.inj h)
      dsimp only at he
      subst stop
      exact prefixSweepOk_closes ‹_›
    · contradiction
  · contradiction

def boundedSweep : SweepVerifier where
  run b first top data :=
    if data.head? = some 4 then verifyPrefixSweep b first (data.drop 1)
    else literalBoundedSweep.run b first top data
  sound := by
    intro b first top data stop tail h
    change (if data.head? = some 4 then verifyPrefixSweep b first (data.drop 1)
      else literalBoundedSweep.run b first top data) = some (stop, tail) at h
    split at h
    · exact verifyPrefixSweep_sound h
    · exact literalBoundedSweep.sound h

def boundedPalettePruningWith (useAlternate : Bool) : BranchPruning where
  verify b data := do
    let (G, rest) ← readVarNat 64 data
    if G = 0 then some (false, rest)
    else do
      let (k, rest) ← readVarNat 64 rest
      if prefixPaletteOkWith useAlternate b G k then some (true, rest) else none
  sound := by
    intro b data tail h
    obtain ⟨⟨G, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · simp at h
    · obtain ⟨⟨k, input⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · exact prefixPaletteOkWith_closes ‹_›
      · contradiction

inductive ClosedBelowCuts (B : ℕ) : List Box → Prop
  | nil : ClosedBelowCuts B []
  | cons {b : Box} {bs : List Box} :
      b.ClosedBelow B → ClosedBelowCuts B bs → ClosedBelowCuts B (b :: bs)

theorem ClosedBelowCuts.closedOfMem {B : ℕ} {cuts : List Box} (hcuts : ClosedBelowCuts B cuts)
    {b : Box} (hb : b ∈ cuts) : b.ClosedBelow B := by
  induction hcuts with
  | nil => simp at hb
  | cons hd _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hd
    · exact ih hb

def checkBoundedBlockWithPruning (oddSplit : OddSplitReplay) (fast : Bool) (B : ℕ)
    (prune : BoundedBranchPruning B) (fuel : ℕ) (b : Box) (cuts : List Box) (count value : ℕ) : Bool :=
  match expandPackedTokens count (bytesFromNat count value) 0 0 with
  | none => false
  | some data =>
    match replayWithSizeLimit true fast B boundedPoint boundedSweep prune oddSplit
        (fun q => cuts.any (boxEqual q)) fuel b data with
    | some [] => true
    | _ => false

theorem checkBoundedBlockWithPruning_closes {oddSplit : OddSplitReplay} {fast : Bool} {B : ℕ}
    {prune : BoundedBranchPruning B} {b : Box} {cuts : List Box}
    (hcuts : ClosedBelowCuts B cuts) (fuel count value : ℕ)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (h : checkBoundedBlockWithPruning oddSplit fast B prune fuel b cuts count value = true) :
    b.ClosedBelow B := by
  unfold checkBoundedBlockWithPruning at h
  split at h
  · contradiction
  · split at h
    · apply replayWithSizeLimit_closes _ hlo hodd ‹_›
      intro q hq
      obtain ⟨c, hc, he⟩ := List.any_eq_true.mp hq
      exact (boxEqual_iff_eq q c).mp he ▸ hcuts.closedOfMem hc
    · contradiction

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem primeSucc_dvd_powerSum_of_odd (p : ℕ) {e : ℕ} (he : Odd e) :
    p + 1 ∣ powerSum p e := by
  obtain ⟨k, rfl⟩ := he
  induction k with
  | zero => simp [powerSum, Nat.add_comm]
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, powerSum, powerSum]
    rw [Nat.add_assoc]
    apply Nat.dvd_add ih
    have heq : 2 * k + 2 + 1 = (2 * k + 1 + 1) + 1 := by omega
    rw [heq, pow_succ p (2 * k + 1 + 1)]
    have hs : p ^ (2 * k + 1 + 1) + p ^ (2 * k + 1 + 1) * p =
        p ^ (2 * k + 1 + 1) * (p + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    rw [hs]
    exact dvd_mul_left _ _

private def fixedSigma (ss : List Slot) : ℕ :=
  ((ss.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod

private theorem oddSlot_product_dvd {ss : List Slot} {xs : Coordinates} {i : ℕ} {s : Slot}
    {x : ℕ × ℕ} (hfit : List.Forall₂ Slot.Fits ss xs)
    (hi : ss[i]? = some s) (hx : xs[i]? = some x) (hopen : s.fixed = false) (he : Odd x.2) :
    fixedSigma ss * (s.prime + 1) ∣ divisorSum xs := by
  induction hfit generalizing i with
  | nil => simp at hi
  | @cons t y ts ys ht _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi hx
      subst t
      subst y
      have hd : s.prime + 1 ∣ powerSum x.1 x.2 := by
        rw [ht.2.1]
        exact primeSucc_dvd_powerSum_of_odd x.1 he
      have htail : fixedSigma ts ∣ divisorSum ys := fixedPowerSum_prod_dvd ‹_›
      simpa only [fixedSigma, List.filter_cons, hopen, Bool.false_eq_true, if_false, divisorSum,
        List.map_cons, List.prod_cons, Nat.mul_comm] using Nat.mul_dvd_mul hd htail
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi hx
      have hd := ih hi hx
      cases htFixed : t.fixed
      · simpa only [fixedSigma, List.filter_cons, htFixed, Bool.false_eq_true, if_false, divisorSum,
          List.map_cons, List.prod_cons] using dvd_mul_of_dvd_right hd (powerSum y.1 y.2)
      · have heq : powerSum t.prime t.exponent = powerSum y.1 y.2 := by
          rw [ht.2.1, ht.2.2.2 htFixed]
        simpa only [fixedSigma, List.filter_cons, htFixed, if_true, divisorSum, List.map_cons,
          List.prod_cons, heq, Nat.mul_assoc] using
          Nat.mul_dvd_mul_left (powerSum y.1 y.2) hd

def oddSlotModulus (b : Box) (s : Slot) : ℕ :=
  Nat.gcd (2 * number b.minimum) (fixedSigma b.slots * (s.prime + 1))

theorem oddSlotModulus_dvd_append {b : Box} {xs : Coordinates} {i : ℕ} {s : Slot}
    {x : ℕ × ℕ} (hfit : List.Forall₂ Slot.Fits b.slots xs)
    (hi : b.slots[i]? = some s) (hx : xs[i]? = some x) (hopen : s.fixed = false) (he : Odd x.2)
    (tail : Coordinates) :
    oddSlotModulus b s ∣ 2 * number (xs ++ tail) ∧ oddSlotModulus b s ∣ divisorSum (xs ++ tail) := by
  constructor
  · rw [number_append]
    exact (Nat.gcd_dvd_left _ _).trans
      (Nat.mul_dvd_mul_left 2 (dvd_mul_of_dvd_left (minimum_dvd hfit) _))
  · rw [divisorSum_append]
    exact dvd_mul_of_dvd_left
      ((Nat.gcd_dvd_right _ _).trans (oddSlot_product_dvd hfit hi hx hopen he)) _

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def oddPrefixPaletteOk (b : Box) (s : Slot) (G k : ℕ) : Bool :=
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  data.ok (number pre) (divisorSum pre - number pre) &&
    decide (2 * data.low ≤ divisorSum pre - number pre) &&
    knownTailLiftOk data.low G pre (b.minimum.drop k) &&
    paletteBudgetsOkAt true b (oddSlotModulus b s) G data

theorem oddPrefixPaletteOk_excludes {b : Box} {i G k : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hopen : s.fixed = false) (hok : oddPrefixPaletteOk b s G k = true)
    {xs ys : Coordinates} {x : ℕ × ℕ}
    (hmatch : b.Matches xs ys) (hx : xs[i]? = some x) (he : Odd x.2)
    (hv : PrimeCoordinates (xs ++ ys)) (hw : (number (xs ++ ys)).Weird)
    (hproper : ∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) : False := by
  simp only [oddPrefixPaletteOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hdata, hCT⟩, htail⟩, hbudget⟩ := hok
  apply paletteBudgetsOkAt_excludes
    (Q := fun cs => ∃ x, cs[i]? = some x ∧ Odd x.2) _ _ hbudget xs ys hmatch ⟨x, hx, he⟩
    hv hw hproper
  · rintro cs hfit ⟨y, hy, hyodd⟩ ts
    exact oddSlotModulus_dvd_append hfit hi hy hopen hyodd ts
  · intro hvalid
    have hstats := hbudget
    simp only [paletteBudgetsOkAt, Bool.and_eq_true, decide_eq_true_eq] at hstats
    exact prefixCoverFromData hvalid hdata hCT hstats.1.1.2.1 hstats.1.1.2.2.1
      hstats.1.1.1.1 htail

private theorem forall₂_slot_at {ss : List Slot} {xs : Coordinates} {i : ℕ} {s : Slot}
    (hfit : List.Forall₂ Slot.Fits ss xs) (hi : ss[i]? = some s) :
    ∃ x, xs[i]? = some x ∧ s.Fits x ∧
      ∀ t : Slot, t.Fits x → List.Forall₂ Slot.Fits (ss.set i t) xs := by
  induction hfit generalizing i with
  | nil => simp at hi
  | @cons t x ss xs hf rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst t
      exact ⟨x, rfl, hf, fun v hv => .cons hv rest⟩
    | succ i =>
      obtain ⟨y, hy, hfy, hreplace⟩ := ih hi
      exact ⟨y, hy, hfy, fun v hv => .cons hf (hreplace v hv)⟩

theorem closeBelow_of_oddSlotSplit {b : Box} {B i G k : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hopen : s.fixed = false)
    (hok : oddPrefixPaletteOk b s G k = true)
    (hfixed : Even s.exponent →
      ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B)
    (hraise : let step := if Even s.exponent then 2 else 1
      ({b with slots := b.slots.set i {s with exponent := s.exponent + step}} : Box).ClosedBelow B) :
    b.ClosedBelow B := by
  intro xs ys hmatch hv hsize hw hproper
  obtain ⟨x, hx, hfit, hreplace⟩ := forall₂_slot_at hmatch.1 hi
  obtain heven | hodd := Nat.even_or_odd x.2
  · have hmin := hfit.2.2.1
    by_cases hs : Even s.exponent
    · by_cases heq : s.exponent = x.2
      · exact hfixed hs xs ys
          ⟨hreplace _ ⟨hfit.1, hfit.2.1, hmin, fun _ => heq⟩, hmatch.2⟩ hv hsize hw hproper
      · have hstep : s.exponent + 2 ≤ x.2 := by
          obtain ⟨a, ha⟩ := hs
          obtain ⟨c, hc⟩ := heven
          omega
        exact hraise xs ys
          ⟨hreplace _ ⟨hfit.1, hfit.2.1, by simp [hs, hstep], by simp [hopen]⟩,
            hmatch.2⟩ hv hsize hw hproper
    · have hstep : s.exponent + 1 ≤ x.2 := by
        have hne : s.exponent ≠ x.2 := fun heq => hs (heq.symm ▸ heven)
        omega
      exact hraise xs ys
        ⟨hreplace _ ⟨hfit.1, hfit.2.1, by simp [hs, hstep], by simp [hopen]⟩,
          hmatch.2⟩ hv hsize hw hproper
  · exact oddPrefixPaletteOk_excludes hi hopen hok hmatch hx hodd hv hw hproper

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readOddSplit (b : Box) (data : List ℕ) : Option (Option (ℕ × Slot) × List ℕ) := do
  let (tag, rest) ← readVarNat 64 data
  if tag = 0 then some (none, rest)
  else do
    let s ← b.slots[tag - 1]?
    let (G, rest) ← readVarNat 64 rest
    let (k, rest) ← readVarNat 64 rest
    if !s.fixed && oddPrefixPaletteOk b s G k then some (some (tag - 1, s), rest)
    else none

def fangOddSplit : OddSplitReplay where
  verify := readOddSplit
  sound := by
    intro b data i s rest B h
    unfold readOddSplit at h
    obtain ⟨⟨tag, input⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · simp at h
    · obtain ⟨s', hs, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨G, input⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨k, remaining⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · have hgood : (!s'.fixed && oddPrefixPaletteOk b s' G k) = true := by assumption
        have ⟨he, htail⟩ := Prod.mk.inj (Option.some.inj h)
        have ⟨hi, hval⟩ := Prod.mk.inj (Option.some.inj he)
        subst i
        subst s
        obtain ⟨hopen, hcheck⟩ := Bool.and_eq_true_iff.mp hgood
        exact closeBelow_of_oddSlotSplit hs (by simpa using hopen) hcheck
      · contradiction

end OddWeirdSubproblems

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1

open Finset ArithmeticFunction

namespace OddWeirdFinalPrime

theorem final_prime_alternatives {P D q L g E : ℤ}
    (hg : 1 ≤ g) (hL : 1 ≤ L) (hD : 2 ≤ D) (hq : 3 ≤ q)
    (big : (2*g+1)*(2*L+8*g+8) ≤ P)
    (excess : E = 2*P-D*(q-1)) (low : L ≤ E) :
    (g*q ≤ P-2*L+1 ∧ D+2*L-1 ≤ q*P) ∨
    (q ≤ P-2*L+1 ∧ D+2*L-1 ≤ q ∧ E ≤ 2*P+D+q-L) ∨
    (L ≤ E ∧ E ≤ P-L) := by
  have gL : 0 ≤ g*L := mul_nonneg (by omega) (by omega)
  have gg : 0 ≤ g*g := mul_self_nonneg g
  have g1L : 0 ≤ (g-1)*L := mul_nonneg (by omega) (by omega)
  have pbound : 5*L ≤ P := by nlinarith only [big,hg,hL,gg,g1L]
  have dpos : 0 ≤ D := by omega
  have dlt : D < P := by nlinarith only [excess,low,hL,mul_nonneg (show 0 ≤ q-3 by omega) dpos]
  by_cases small : g*q ≤ P-2*L+1
  · left
    refine ⟨small,?_⟩
    have t := mul_le_mul_of_nonneg_right hq (show 0 ≤ P by omega)
    nlinarith only [t,dlt,pbound,hL]
  · have dcap : D < 8*g := by
      by_contra! h
      have k := mul_le_mul_of_nonneg_left h (show 0 ≤ q-1 by omega)
      have w := mul_nonneg (show 0 ≤ g by omega) (show 0 ≤ q-2 by omega)
      nlinarith only [small,k,w,excess,low,pbound,hL]
    have bigq : 2*L+8*g+8 < q := by
      by_contra! h
      have k := mul_le_mul_of_nonneg_left h (show 0 ≤ g by omega)
      nlinarith only [k,small,big,gg,gL,hg]
    by_cases overlap : q ≤ P-2*L+1
    · right; left
      have h := mul_nonneg dpos (show 0 ≤ q-1 by omega)
      exact ⟨overlap,by omega,by linarith only [excess,h,hD,bigq,hg,hL]⟩
    · right; right
      have k := mul_le_mul_of_nonneg_left hD (show 0 ≤ q-1 by omega)
      exact ⟨low,by nlinarith only [k,excess,overlap,pbound]⟩

theorem four_interval_join {P D q L A : ℤ} (w : q ≤ P-2*L+1) (v : D+2*L-1 ≤ q)
    (lo : L ≤ A) (hi : A ≤ 2*P+D+q-L) :
    (L ≤ A ∧ A ≤ P-L) ∨ (L ≤ A-q ∧ A-q ≤ P-L) ∨
    (L ≤ A-(P+D) ∧ A-(P+D) ≤ P-L) ∨
    (L ≤ A-(P+D+q) ∧ A-(P+D+q) ≤ P-L) := by omega

end OddWeirdFinalPrime

namespace OddWeirdRepeatedFinal

theorem repeated_bounds {P D q L : ℤ} (hD : 0<D) (hq : 3≤q)
    (large : 6*L≤P) (low : D*(q-2)<2*P) (high : 2*P<D*(q-1))
    (divone : ¬ D ∣ 2*P) :
    3≤D ∧ q≤P-2*L+1 := by
  have three : 3≤D := by
    by_contra! bad
    interval_cases D <;> simp at divone
  refine ⟨three,?_⟩
  have a := mul_le_mul_of_nonneg_right three (show 0≤q-2 by omega)
  omega

theorem nondivisor {P D q : ℤ} (hD : 0<D)
    (low : D*(q-2)<2*P) (high : 2*P<D*(q-1)) : ¬D ∣ 2*P := by
  rintro ⟨x,h⟩
  rw [h] at low high
  have a := (mul_lt_mul_iff_right₀ hD).mp low
  have b := (mul_lt_mul_iff_right₀ hD).mp high
  omega

theorem repeated_alternatives {P D q L g E : ℤ} (hg : 1≤g) (hL : 1≤L)
    (hD : 0<D) (hq : 3≤q) (big : (2*g+1)*(2*L+8*g+8)≤P)
    (low : D*(q-2)<2*P) (high : 2*P<D*(q-1)) (excess : E≤2*P+D-q) :
    (g*q≤P-2*L+1 ∧ D+2*L-1≤q*P ∧ E≤2*P+D+q*P-L) ∨
    (q≤P-2*L+1 ∧ D+2*L-1≤q ∧ E≤2*P+D+q-L) := by
  have gL := mul_nonneg (show 0≤g-1 by omega) (show 0≤L by omega)
  have gg := mul_self_nonneg g
  have pl : 6*L≤P := by nlinarith only [big,hg,gL,gg]
  have pd : D<2*P := by nlinarith only [low,mul_nonneg (show 0≤D by omega) (show 0≤q-3 by omega)]
  obtain ⟨_,qw⟩ := repeated_bounds hD hq pl low high (nondivisor hD low high)
  by_cases small : g*q≤P-2*L+1
  · left
    have covers := mul_le_mul_of_nonneg_right hq (show 0≤P by omega)
    exact ⟨small, by omega, by omega⟩
  · right
    have largeQ : 2*L+8*g+8<q := by
      by_contra! h
      have k := mul_le_mul_of_nonneg_left h (show 0≤g by omega)
      nlinarith only [k,small,big,gg,gL,hg,hL]
    have dcap : D<8*g := by
      by_contra! h
      have k := mul_le_mul_of_nonneg_right h (show 0≤q-2 by omega)
      have w := mul_nonneg (show 0≤g by omega) (show 0≤q-4 by omega)
      nlinarith only [k,low,small,pl,hL,w]
    exact ⟨qw,by omega,by omega⟩

theorem repeat_from_excess {P D q : ℤ} (hq : 0 < q-1) (hs : 0 < 2*P+D)
    (E : ℕ → ℤ) (base : E 0 = -D)
    (next : ∀ j, E (j+1) = q*E j+(2*P+D))
    (j : ℕ) (firstDef : E 1 < 0) (previousDef : E j < 0) (abundant : 0 < E (j+1)) :
    D*(q-2)<2*P ∧ 2*P<D*(q-1) ∧ E (j+1)≤2*P+D-q := by
  have closed (t : ℕ) : (q-1)*E t = q^t*(2*P-D*(q-2))-(2*P+D) := by
    induction t with
    | zero => rw [base,pow_zero]; ring
    | succ t ih =>
      rw [next,pow_succ]
      calc
        _ = q*((q-1)*E t)+(q-1)*(2*P+D) := by ring
        _ = _ := by rw [ih]; ring
  have c := closed (j+1)
  have prodPos := mul_pos hq abundant
  have pos : 0 < 2*P-D*(q-2) := by
    by_contra! h
    have x := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (show 0 ≤ q by omega) (j+1)) h
    omega
  have one := next 0
  rw [base] at one
  have qNonneg : 0≤q := by omega
  have neg := mul_le_mul_of_nonneg_left (show E j ≤ -1 by omega) qNonneg
  refine ⟨by omega,?_,?_⟩
  · nlinarith only [firstDef,one]
  · rw [next]; linarith only [neg]

end OddWeirdRepeatedFinal

namespace OddWeirdPowerLayers

theorem index_for_translate {A : Set ℤ} {T L H g r x : ℤ}
    (hr : 0<r) (wide : r*g≤H-L+1) (last : T∈A)
    (gap : ∀ k : ℤ,0≤k → k<T → ∃ i ∈ A, k - g < i ∧ i ≤ k)
    (lo : L≤x) (hi : x≤H+r*T) :
    ∃ i ∈ A,  L≤x-r*i ∧ x-r*i≤H := by
  by_cases finished : L+r*T≤x
  · exact ⟨T,last,by omega,by omega⟩
  let k := (x-L)/r
  have kp : k<T := Int.ediv_lt_of_lt_mul hr (by rw [mul_comm T r]; omega)
  obtain ⟨i,mem,lower,upper⟩ := gap k (Int.ediv_nonneg (by omega) (by omega)) kp
  have decomp := Int.emod_add_mul_ediv (x-L) r
  change (x-L)%r + r*k = x-L at decomp
  have remLo := Int.emod_nonneg (x-L) (by omega : r≠0)
  have remHi := Int.emod_lt_of_pos (x-L) hr
  have left := mul_le_mul_of_nonneg_left upper (le_of_lt hr)
  have right := mul_le_mul_of_nonneg_left (show k-g+1 ≤ i by omega) (le_of_lt hr)
  rw [mul_add,mul_sub,mul_one] at right
  exact ⟨i,mem,by omega,by omega⟩

theorem middle_next {A B C : Set ℤ} {T P b L g r : ℤ}
    (hr : 0<r) (wide : r*g≤P-2*L+1) (overlap : b+2*L≤P+r*T+1)
    (endA : T∈A) (gap : ∀ k : ℤ,0≤k → k<T → ∃ i ∈ A, k - g < i ∧ i ≤ k)
    (central : ∀ y : ℤ,L≤y → y≤P-L → y∈B)
    (layers : ∀ i ∈ A, ∀ y∈B,y+r*i∈C ∧ b+y+r*i∈C) :
    ∀ x : ℤ,L≤x → x≤b+P+r*T-L → x∈C := by
  intro x low high
  by_cases first : x≤P-L+r*T
  · obtain ⟨i,hi,h,k⟩ := index_for_translate hr (show r*g≤(P-L)-L+1 by omega) endA gap low first
    have represented := (layers i hi _ (central _ h k)).1
    convert represented using 1
    ring
  · obtain ⟨i,hi,h,k⟩ := index_for_translate (x:=x-b) hr (show r*g≤(P-L)-L+1 by omega) endA gap
      (show L≤x-b by omega) (show x-b≤(P-L)+r*T by omega)
    have represented := (layers i hi _ (central _ h k)).2
    convert represented using 1
    ring

end OddWeirdPowerLayers

theorem pseudoperfect_of_excess {m : ℕ} (pos : 0 < m) {s : Finset ℕ}
    (subset : s ⊆ m.properDivisors)
    (sum : (∑ d ∈ s, (d : ℤ)) = (sigma 1 m : ℤ) - 2 * (m : ℤ)) : m.Pseudoperfect := by
  classical
  have total : (sigma 1 m : ℤ) = (∑ d ∈ m.properDivisors, (d : ℤ)) + m := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    simp
  have rest := sum_sdiff subset (f := fun x : ℕ => (x : ℤ))
  refine ⟨pos, m.properDivisors \ s, sdiff_subset, Int.ofNat_inj.mp ?_⟩
  push_cast
  linarith only [sum,total,rest]

set_option maxHeartbeats 2400000 in

theorem certified_prime_power {b q j : ℕ} (bpos : 1 < b) (hq : q.Prime)
    (coprime : b.Coprime q) (q3 : 3 ≤ q)
    (primitive : ∀ d ∈ (b*q^(j+1)).properDivisors, d.Deficient)
    (L g : ℤ) (lpos : 1 ≤ L) (gpos : 1 ≤ g)
    (high : L ≤ (sigma 1 (b*q^(j+1)) : ℤ) - 2 * (b*q^(j+1) : ℕ)) :
    let P := ∑ d ∈ b.properDivisors, (d : ℤ)
    let R := fun x : ℤ => ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = x
    (2*g+1)*(2*L+8*g+8) ≤ P → (j = 0 → 2 ≤ (b : ℤ) - P) →
    (∀ y : ℤ, L ≤ y → y ≤ P-L → R y) →
    (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k-g < i ∧ i ≤ k) →
    ¬(b*q^(j+1)).Weird := by
  classical
  let represented (n : ℕ) (x : ℤ) : Prop :=
    ∃ s : Finset ℕ, s ⊆ n.properDivisors ∧ (∑ d ∈ s, (d : ℤ)) = x
  let properTotal (n : ℕ) : ℤ := ∑ d ∈ n.properDivisors, (d : ℤ)
  let excess (n : ℕ) : ℤ := (sigma 1 n : ℕ) - 2*(n : ℤ)

  have combine {b m q : ℕ} (hm : 0 < m) (bm : b ∣ m) (hn : ¬q ∣ b)
      (hq : 1 < q) {s t : Finset ℕ} (hs : s ⊆ b.divisors) (ht : t ⊆ m.properDivisors) :
      represented (q*m) ((∑ d ∈ s, (d : ℤ)) + q * ∑ d ∈ t, (d : ℤ)) := by
    let f (x : ℕ) := q*x
    have positive : 0 < q := by omega
    have inj : Function.Injective f := fun x y eq => Nat.eq_of_mul_eq_mul_left positive eq
    have subset : s ⊆ (q*m).properDivisors := by
      intro x hx
      have d := Nat.dvd_of_mem_divisors (hs hx)
      have dm := d.trans bm
      refine Nat.mem_properDivisors.mpr ⟨dm.trans (dvd_mul_left _ _),?_⟩
      exact lt_of_le_of_lt (Nat.le_of_dvd hm dm) (by simpa using Nat.mul_lt_mul_of_pos_right hq hm)
    have scaled : t.image f ⊆ (q*m).properDivisors := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      obtain ⟨div,lt⟩ := Nat.mem_properDivisors.mp (ht hz)
      exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left q div,Nat.mul_lt_mul_of_pos_left lt positive⟩
    have separate : Disjoint s (t.image f) := by
      apply Finset.disjoint_left.mpr
      intro x hx hx'
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx'
      exact hn ((dvd_mul_right q z).trans (Nat.dvd_of_mem_divisors (hs hx)))
    refine ⟨s ∪ t.image f,Finset.union_subset subset scaled,?_⟩
    rw [sum_union separate,sum_image (fun x _ y _ eq => inj eq),Finset.mul_sum]
    simp [f]

  have layers {b m q : ℕ} (hm : 0 < m) (bm : b ∣ m) (hn : ¬q ∣ b)
      (hq : 1<q) {i y : ℤ} (hi : represented m i) (hy : represented b y) :
      represented (q*m) (y+q*i) ∧ represented (q*m) (b+y+q*i) := by
    obtain ⟨s,hs,rfl⟩ := hy
    obtain ⟨t,ht,rfl⟩ := hi
    have hb : b≠0 := by
      intro z
      subst b
      exact hm.ne' (by simpa using bm)
    have full : insert b s ⊆ b.divisors := by
      rw [←Nat.insert_self_properDivisors hb]
      exact Finset.insert_subset_insert _ hs
    constructor
    · exact combine hm bm hn hq (hs.trans Nat.properDivisors_subset_divisors) ht
    · have nb : b ∉ s := fun h => Nat.self_notMem_properDivisors (hs h)
      simpa [sum_insert nb] using combine hm bm hn hq full ht
  have complement {n : ℕ} (hn : 0<n) {e : ℤ} (rep : represented n e)
      (total : (∑ x ∈ n.properDivisors, (x : ℤ)) = n+e) : ¬n.Weird := by
    obtain ⟨s,hs,h⟩ := rep
    rintro ⟨_,no⟩
    apply no (pseudoperfect_of_excess hn hs ?_)
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    push_cast
    linarith only [h,total]
  have sigma_split (n : ℕ) : (sigma 1 n : ℤ) = properTotal n + n := by
    rw [ArithmeticFunction.sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    simp [properTotal]

  have excess_step {b q : ℕ} (prime : q.Prime) (cop : b.Coprime q) (j : ℕ) :
      excess (b*q^(j+1)) = q*excess (b*q^j)+(sigma 1 b : ℕ) := by
    have recurEq : sigma 1 (b*q^(j+1)) = q*sigma 1 (b*q^j)+sigma 1 b := by
      rw [isMultiplicative_sigma.map_mul_of_coprime (cop.pow_right (j+1)),
          isMultiplicative_sigma.map_mul_of_coprime (cop.pow_right j),
          sigma_one_apply_prime_pow prime,sigma_one_apply_prime_pow prime,geom_sum_succ]
      ring
    dsimp [excess]
    rw [recurEq]
    push_cast
    ring

  have not_weird_repeated_final {b q j : ℕ} (basePos : 1 < b) (prime : q.Prime)
      (cop : b.Coprime q) (q3 : 3≤q) (L g : ℤ) (gpos : 1≤g) (lpos : 1≤L)
      (deficient : properTotal b < b)
      (large : (2*g+1)*(2*L+8*g+8)≤properTotal b)
      (middle : ∀ y : ℤ,L≤y → y≤properTotal b-L → represented b y)
      (gap : ∀ k : ℤ,0≤k → k<properTotal b → ∃ i : ℤ, represented b i ∧ k-g < i ∧ i ≤ k)
      (firstDef : excess (b*q)<0) (prevDef : excess (b*q^j)<0)
      (high : L≤excess (b*q^(j+1))) : ¬(b*q^(j+1)).Weird := by
    let P := properTotal b
    let D : ℤ := b-P
    let E (t : ℕ) := excess (b*q^t)
    have bpos : 0<b := by omega
    have qpos : 0<q := prime.pos
    have hq : (3 : ℤ)≤q := by exact_mod_cast q3
    have sig : (sigma 1 b : ℤ)=2*P+D := by rw [sigma_split]; dsimp [P,D]; ring
    have sPos : 0<2*P+D := by rw [←sig]; exact_mod_cast (sigma_pos_iff.mpr bpos : 0<sigma 1 b)
    have dPos : 0<D := by dsimp [D,P]; omega
    have recurEq (t : ℕ) : E (t+1)=(q : ℤ)*E t+(2*P+D) := by rw [←sig]; exact excess_step prime cop t
    have e0 : E 0 = -D := by simp only [E,pow_zero,mul_one,excess,sig]; dsimp [D]; ring
    have one : E 1<0 := by simpa [E] using firstDef
    obtain ⟨l,h,e⟩ := OddWeirdRepeatedFinal.repeat_from_excess (q:=(q:ℤ)) (by omega) sPos
      E e0 recurEq j one prevDef (lt_of_lt_of_le (by omega : 0<L) high)
    have alt := OddWeirdRepeatedFinal.repeated_alternatives (P:=P) (D:=D) (E:=E (j+1)) gpos lpos dPos hq large l h e
    have total : represented b P := ⟨_,fun _ h => h,rfl⟩
    have zero : represented b 0 := ⟨∅,by simp,by simp⟩
    have unit : represented b 1 := ⟨{1},by simpa using Nat.one_mem_properDivisors_iff_one_lt.mpr basePos,by simp⟩
    have translate (i y : ℤ) (hi : represented b i) (hy : represented b y) :
        represented (b*q^(j+1)) (y+q*i) ∧ represented (b*q^(j+1)) (b+y+q*i) := by
      have divis : b ∣ b*q^j := dvd_mul_right _ _
      have pos : 0<b*q^j := by positivity
      obtain ⟨t,sub,ht⟩ := hi
      have inclusion : represented (b*q^j) i := by
        refine ⟨t,fun d hd => ?_,ht⟩
        obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp (sub hd)
        exact Nat.mem_properDivisors.mpr ⟨dvd.trans divis,lt_of_lt_of_le lt (Nat.le_of_dvd pos divis)⟩
      have holds := layers pos divis (prime.coprime_iff_not_dvd.mp cop.symm) prime.one_lt inclusion hy
      convert holds using 2 <;> ring
    have can : represented (b*q^(j+1)) (E (j+1)) := by
      rcases alt with ⟨wide,join,cap⟩|⟨wide,join,cap⟩
      · exact OddWeirdPowerLayers.middle_next (A:=fun i => represented b i) (B:=fun y => represented b y)
          (C:=fun z => represented (b*q^(j+1)) z) (P:=P) (T:=P) (b:=(b:ℤ))
          (by omega : (0:ℤ)<q) (by simpa only [mul_comm (q:ℤ) g] using wide) (by change (b:ℤ)-P+2*L-1 ≤ q*P at join; omega) total gap middle (fun i hi y hy => translate i y hi hy)
          _ high (by change E (j+1) ≤ 2*P+((b:ℤ)-P)+q*P-L at cap; omega)
      · have bEq : P+D=(b:ℤ) := by dsimp [D]; ring
        rcases OddWeirdFinalPrime.four_interval_join wide join high cap with h|h|h|h
        · simpa using (translate 0 _ zero (middle _ h.1 h.2)).1
        · simpa using (translate 1 _ unit (middle _ h.1 h.2)).1
        · rw [bEq] at h
          simpa using (translate 0 _ zero (middle _ h.1 h.2)).2
        · rw [bEq] at h
          convert (translate 1 _ unit (middle _ h.1 h.2)).2 using 1
          ring
    apply complement (by positivity) can
    change properTotal (b*q^(j+1)) = _ + excess (b*q^(j+1))
    dsimp only [excess]
    rw [sigma_split]
    ring

  have not_weird_simple_final {b q : ℕ} (basePos : 1 < b) (prime : q.Prime)
      (cop : b.Coprime q) (q3 : 3≤q) (L g : ℤ) (gpos : 1≤g) (lpos : 1≤L)
      (deficient : 2 ≤ (b:ℤ) - properTotal b)
      (large : (2*g+1)*(2*L+8*g+8)≤properTotal b)
      (middle : ∀ y : ℤ,L≤y → y≤properTotal b-L → represented b y)
      (gap : ∀ k : ℤ,0≤k → k<properTotal b → ∃ i : ℤ, represented b i ∧ k-g < i ∧ i ≤ k)
      (high : L≤excess (b*q)) : ¬(b*q).Weird := by
    let P := properTotal b
    let D : ℤ := b-P
    let E := excess (b*q)
    have bpos : 0<b := by omega
    have qpos : 0<q := prime.pos
    have hq : (3 : ℤ)≤q := by exact_mod_cast q3
    have formula : E=2*P-D*(q-1) := by
      have first := excess_step prime cop 0
      simp only [pow_zero,pow_one,mul_one,zero_add] at first
      dsimp only [E,P,D]
      rw [first]
      unfold excess
      rw [sigma_split b]
      ring
    have cases' := OddWeirdFinalPrime.final_prime_alternatives gpos lpos deficient hq large formula high
    have total : represented b P := ⟨_,fun _ h => h,rfl⟩
    have zero : represented b 0 := ⟨∅,by simp,by simp⟩
    have unit : represented b 1 := ⟨{1},by simpa using Nat.one_mem_properDivisors_iff_one_lt.mpr basePos,by simp⟩
    have translate (i y : ℤ) (hi : represented b i) (hy : represented b y) :
        represented (b*q) (y+q*i) ∧ represented (b*q) (b+y+q*i) := by
      simpa only [mul_comm q b] using layers bpos (dvd_refl _) (prime.coprime_iff_not_dvd.mp cop.symm) prime.one_lt hi hy
    have can : represented (b*q) E := by
      rcases cases' with ⟨wide,join⟩|⟨wide,join,cap⟩|basic
      · have gb := mul_nonneg (show 0≤g-1 by omega) (show 0≤L by omega)
        have gg := mul_self_nonneg g
        have pL : L≤P := by change _≤P at large; nlinarith only [large,gpos,lpos,gb,gg]
        have qP := mul_le_mul_of_nonneg_right hq (show 0≤P by omega)
        have prod := mul_nonneg (show 0≤D by exact le_trans (by decide : (0:ℤ)≤2) deficient) (show 0≤(q:ℤ)-1 by omega)
        exact OddWeirdPowerLayers.middle_next (A:=fun i => represented b i) (B:=fun y => represented b y)
          (C:=fun z => represented (b*q) z) (P:=P) (T:=P) (b:=(b:ℤ)) (by omega : (0:ℤ)<q)
          (by simpa only [mul_comm (q:ℤ) g] using wide)
          (by change (b:ℤ)-P+2*L-1 ≤ q*P at join; omega) total gap middle (fun i hi y hy => translate i y hi hy)
          _ high (by dsimp only [D] at formula prod; omega)
      · have eq : P+D=(b:ℤ) := by dsimp [D]; ring
        rcases OddWeirdFinalPrime.four_interval_join wide join high cap with h|h|h|h
        · simpa using (translate 0 _ zero (middle _ h.1 h.2)).1
        · simpa using (translate 1 _ unit (middle _ h.1 h.2)).1
        · rw [eq] at h
          simpa using (translate 0 _ zero (middle _ h.1 h.2)).2
        · rw [eq] at h
          convert (translate 1 _ unit (middle _ h.1 h.2)).2 using 1
          ring
      · simpa using (translate 0 _ zero (middle _ basic.1 basic.2)).1
    apply complement (by positivity) can
    change properTotal (b*q) = _ + excess (b*q)
    dsimp only [excess]
    rw [sigma_split]
    ring

  intro P R large simple middle gap weird
  change (2*g+1)*(2*L+8*g+8) ≤ properTotal b at large
  change L ≤ excess (b*q^(j+1)) at high
  by_cases zero : j = 0
  · subst j
    simp only [zero_add, pow_one] at weird high
    exact not_weird_simple_final bpos hq coprime q3 L g gpos lpos
      (simple rfl) large middle gap high weird
  · have earlier (k : ℕ) (hk : k < j+1) : properTotal (b*q^k) < (b*q^k : ℕ) := by
      have mem : b*q^k ∈ (b*q^(j+1)).properDivisors := Nat.mem_properDivisors.mpr
        ⟨Nat.mul_dvd_mul_left b (pow_dvd_pow q hk.le),
         Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq.one_lt hk) (by omega)⟩
      have defic := primitive _ mem
      change ∑ d ∈ (b*q^k).properDivisors, d < b*q^k at defic
      dsimp only [properTotal]
      rw [← Nat.cast_sum]
      exact_mod_cast defic
    have earlierEx (k : ℕ) (hk : k < j+1) : excess (b*q^k) < 0 := by
      dsimp only [excess]
      rw [sigma_split]
      linarith only [earlier k hk]
    have defBase : properTotal b < b := by simpa using earlier 0 (by omega)
    have defFirst : excess (b*q) < 0 := by simpa using earlierEx 1 (by omega)
    exact not_weird_repeated_final bpos hq coprime q3 L g gpos lpos defBase
      large middle gap defFirst (earlierEx j (by omega)) high weird

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1

namespace OddWeird

theorem primePowerCompletionIdentity {m q a e s : ℕ} (hq : q.Prime) (hc : m.Coprime q)
    (hs : (∑ d ∈ m.divisors, d) = s)
    (he : (∑ d ∈ (m * q ^ a).divisors, d) = 2 * (m * q ^ a) + e) :
    (2 * (m : ℤ) - (2 * m - s) * q) * (q : ℤ) ^ a = s + e * (q - 1 : ℤ) := by
  rw [(hc.pow_right a).sum_divisors_mul, hs, Nat.sum_divisors_prime_pow hq] at he
  have h := congrArg (fun v : ℕ => (v : ℤ)) he
  push_cast at h
  have hg := geom_sum_mul (q : ℤ) (a + 1)
  rw [pow_succ] at hg
  linear_combination (q - 1 : ℤ) * h - (s : ℤ) * hg

theorem primePowerCompletionWindow {m q a e s : ℕ} (hq : q.Prime) (hc : m.Coprime q)
    (hs : (∑ d ∈ m.divisors, d) = s) (ha : 2 ≤ a) (helt : e < s)
    (he : (∑ d ∈ (m * q ^ a).divisors, d) = 2 * (m * q ^ a) + e) :
    (s : ℤ) < (2 * m - s : ℤ) * q ∧ (2 * m - s : ℤ) * q < 2 * m := by
  have hi := primePowerCompletionIdentity hq hc hs he
  let Q : ℤ := q
  let S : ℤ := s
  let D : ℤ := 2 * m - S
  let H : ℤ := 2 * m - D * Q
  change H * Q ^ a = S + e * (Q - 1) at hi
  have hQ : 1 < Q := by dsimp [Q]; exact_mod_cast hq.one_lt
  have hE : (e : ℤ) < S := by dsimp [S]; exact_mod_cast helt
  have hS : 0 < S := by have := Int.natCast_nonneg e; omega
  have hH : 0 < H := by
    by_contra! h
    have ht := mul_nonpos_of_nonpos_of_nonneg h (pow_nonneg (by omega : 0 ≤ Q) a)
    have hh := mul_nonneg (Int.natCast_nonneg e) (by omega : 0 ≤ Q-1)
    omega
  have hpow : Q ^ 2 ≤ Q ^ a := pow_le_pow_right₀ (by omega) ha
  have hupper := mul_le_mul_of_nonneg_left hpow hH.le
  have heq := mul_lt_mul_of_pos_right hE (by omega : 0 < Q-1)
  have hl : H * Q * Q < S * Q := by nlinarith [hi, hupper, heq]
  have hl' : H * Q < S := lt_of_mul_lt_mul_right hl (by omega : 0 ≤ Q)
  change S < D * Q ∧ D * Q < 2 * m
  refine ⟨?_, by dsimp [H] at hH; omega⟩
  by_contra! h
  have hmul := mul_nonneg (sub_nonneg.mpr h) (by omega : 0 ≤ Q-1)
  dsimp [H, D] at hl' hmul
  nlinarith

end OddWeird

namespace OddWeirdSubproblems

open Finset

private theorem attained_below_of_prefixGap {ds : List ℕ} {G : ℕ}
    (hgap : PrefixGapBound G ds) (hG : 0 < G) (hnd : ds.Nodup) :
    ∀ k ≤ ds.sum, ∃ i, k < i + G ∧ i ≤ k ∧ HasSubsetSum ds.toFinset i := by
  induction ds using List.reverseRecOn with
  | nil =>
    intro k hk
    have hk0 : k = 0 := by simpa using hk
    subst k
    exact ⟨0, by omega, le_rfl, ∅, by simp, by simp⟩
  | append_singleton ds d ih =>
    rw [List.nodup_append] at hnd
    have split {ws : List ℕ} {R : ℕ} (h : PrefixGapBound R (ws ++ [d])) :
        PrefixGapBound R ws ∧ d ≤ R + ws.sum := by
      induction ws generalizing R with
      | nil => exact ⟨trivial, by simpa [PrefixGapBound] using h.1⟩
      | cons a as ih =>
        obtain ⟨ha, hh⟩ := h
        obtain ⟨hg, hd⟩ := ih hh
        exact ⟨⟨ha, hg⟩, by simp only [List.sum_cons]; omega⟩
    obtain ⟨hp, hd⟩ := split hgap
    have old_subset : ds.toFinset ⊆ (ds ++ [d]).toFinset := by
      intro x hx
      exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx))
    intro k hk
    simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero] at hk
    by_cases hsmall : k ≤ ds.sum
    · obtain ⟨i, hg, hi, t, ht, hs⟩ := ih hp hnd.1 k hsmall
      exact ⟨i, hg, hi, t, ht.trans old_subset, hs⟩
    by_cases hbefore : k < d
    · exact ⟨ds.sum, by omega, by omega, ds.toFinset, old_subset,
        sum_toFinset_of_nodup hnd.1⟩
    · obtain ⟨i, hg, hi, t, ht, hs⟩ := ih hp hnd.1 (k - d) (by omega)
      have hnot : d ∉ t := by
        intro h
        exact hnd.2.2 d (List.mem_toFinset.mp (ht h)) d (by simp) rfl
      refine ⟨d + i, by omega, by omega, insert d t, ?_, ?_⟩
      · exact insert_subset (by simp) (ht.trans old_subset)
      · rw [sum_insert hnot, hs]

theorem attained_below_of_gapUpTo {n G k : ℕ}
    (hgap : GapUpTo n G) (hG : 0 < G) (hk : k ≤ ∑ d ∈ n.properDivisors, d) :
    ∃ i, k < i + G ∧ i ≤ k ∧ HasSubsetSum n.properDivisors i := by
  let ds := n.properDivisors.sort
  have hnd : ds.Nodup := Finset.sort_nodup _ _
  have hset : ds.toFinset = n.properDivisors := Finset.sort_toFinset _ _
  have hsum := sum_toFinset_of_nodup hnd
  rw [hset] at hsum
  have h : ∃ i, k < i + G ∧ i ≤ k ∧ HasSubsetSum ds.toFinset i :=
    attained_below_of_prefixGap hgap.prefixGapBound_sort hG hnd k (hsum ▸ hk)
  rwa [hset] at h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem lastPrime_dvd_of_excess {u p E : ℕ} (hp : p.Prime) (hc : u.Coprime p)
    (he : (∑ d ∈ (u * p).divisors, d) = 2 * (u * p) + E) :
    let s := ∑ d ∈ u.divisors, d
    let D := 2 * u - s
    D * p = s - E := by
  dsimp only
  have primeSum : (∑ d ∈ p.divisors, d) = p + 1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using
      (Nat.sum_divisors_prime_pow (k := 1) (f := id) hp)
  rw [hc.sum_divisors_mul, primeSum, Nat.mul_add, Nat.mul_one] at he
  have hmul := Nat.sub_mul (2 * u) (∑ d ∈ u.divisors, d) p
  rw [Nat.mul_assoc] at hmul
  omega

theorem lastPrime_forced_of_small_excess {u p a E : ℕ} (hp : p.Prime)
    (hc : u.Coprime p) (ha : 2 ≤ a) (hdef : u.Deficient)
    (hE : E < ∑ d ∈ u.divisors, d)
    (he : (∑ d ∈ (u * p ^ a).divisors, d) = 2 * (u * p ^ a) + E) :
    let s := ∑ d ∈ u.divisors, d
    let D := 2 * u - s
    p = (2 * u - 1) / D ∧
      (2 * u - D * p) * p ^ a = s + E * (p - 1) := by
  let s := ∑ d ∈ u.divisors, d
  let D := 2 * u - s
  change p = (2 * u - 1) / D ∧ (2 * u - D * p) * p ^ a = s + E * (p - 1)
  have hss : s < 2 * u := by
    change (∑ d ∈ u.divisors, d) < 2 * u
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at hdef
    omega
  have hd : (D : ℤ) = 2 * (u : ℤ) - s := by
    dsimp [D]
    push_cast [Nat.cast_sub hss.le]
    rfl
  obtain ⟨hl, hh⟩ := OddWeird.primePowerCompletionWindow hp hc (s := s) rfl ha hE he
  rw [← hd] at hl hh
  have hl' : s < D * p := by exact_mod_cast hl
  have hh' : D * p < 2 * u := by exact_mod_cast hh
  have hd' : D + s = 2 * u := Nat.sub_add_cancel hss.le
  constructor
  · symm
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]
      omega
    · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm p D]
      omega
  have iden := OddWeird.primePowerCompletionIdentity hp hc (s := s) rfl he
  rw [← hd] at iden
  have hmul : D * p ≤ 2 * u := hh'.le
  have hpre : 1 ≤ p := hp.one_lt.le
  exact_mod_cast (show ((2 * u - D * p : ℕ) : ℤ) * (p : ℤ)^a =
      (s : ℤ) + (E : ℤ) * ((p - 1 : ℕ) : ℤ) by
    push_cast [Nat.cast_sub hmul, Nat.cast_sub hpre]
    exact iden)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset
open OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1

theorem lastPrime_not_weird_of_small_excess_check {B u p a C G : ℕ}
    (hu : 1 < u) (hp : p.Prime) (hp3 : 3 ≤ p) (hc : u.Coprime p) (ha : 0 < a)
    (hbound : u * p ^ a < B)
    (hprim : ∀ d ∈ (u * p ^ a).properDivisors, d.Deficient)
    (hC : 0 < C) (hG : 0 < G)
    (hwidth : (2 * G + 1) * (2 * C + 8 * G + 8) ≤ ∑ d ∈ u.properDivisors, d)
    (hdef : 2 ≤ u - ∑ d ∈ u.properDivisors, d)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C))
    (hdense : DenseLowSums u.properDivisors C G)
    (hsmall : let s := ∑ d ∈ u.divisors, d
      let D := 2 * u - s
      let q := (2 * u - 1) / D
      ∀ E, 0 < E → E < C →
        HasSubsetSum u.properDivisors E ∨
          ((s - E) % D ≠ 0 ∧ (p ≠ q ∨ B ≤ u * q ^ 2 ∨
            s + E * (q - 1) < (2 * u - D * q) * q ^ 2))) :
    ¬ (u * p ^ a).Weird := by
  intro hw
  let n := u * p ^ a
  let T := ∑ d ∈ u.properDivisors, d
  let E := (∑ d ∈ n.properDivisors, d) - n
  let s := ∑ d ∈ u.divisors, d
  let D := 2 * u - s
  have hs : s = T + u := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hT : 2 * C ≤ T := by
    have h := (Nat.le_mul_of_pos_left (2 * C + 8 * G + 8) (by omega : 0 < 2 * G + 1)).trans hwidth
    omega
  have hdefT : 2 ≤ u - T := hdef
  have hsC : C ≤ s := by omega
  have he0 : 0 < E := Nat.sub_pos_of_lt hw.1
  have he : (∑ d ∈ n.divisors, d) = 2 * n + E := by
    have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    have hab : n < ∑ d ∈ n.properDivisors, d := hw.1
    dsimp [E]
    omega
  have hcastE : ((ArithmeticFunction.sigma 1 n : ℕ) : ℤ) - 2 * (n : ℤ) = E := by
    rw [ArithmeticFunction.sigma_one_apply, he]
    push_cast
    ring
  by_cases hlow : E < C
  · rcases hsmall E he0 hlow with ⟨t, ht, hsum⟩ | ⟨hrem, hpower⟩
    · have hsub := properDivisors_subset_of_dvd hw.1.pos (dvd_mul_right u (p ^ a))
      have hcast : (∑ d ∈ t, (d : ℤ)) = (E : ℤ) := by rw [← Nat.cast_sum, hsum]
      exact hw.2 (pseudoperfect_of_excess hw.1.pos (ht.trans hsub) (hcast.trans hcastE.symm))
    by_cases hfirst : a = 1
    · have hfirstE : (∑ d ∈ (u * p).divisors, d) = 2 * (u * p) + E := by
        simpa [n, hfirst] using he
      have hmul : D * p = s - E := lastPrime_dvd_of_excess hp hc hfirstE
      exact hrem (Nat.mod_eq_zero_of_dvd ⟨p, hmul.symm⟩)
    · have ha2 : 2 ≤ a := by omega
      have hdefu : u.Deficient := by change T < u; omega
      obtain ⟨hforced, hid⟩ :=
        lastPrime_forced_of_small_excess hp hc ha2 hdefu (hlow.trans_le hsC) he
      have hpow : p ^ 2 ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha2
      rcases hpower with h | h | h
      · exact h hforced
      · rw [← hforced] at h
        exact hbound.not_ge (h.trans (Nat.mul_le_mul_left u hpow))
      · rw [← hforced] at h
        exact (h.not_ge ((Nat.mul_le_mul_left (2 * u - D * p) hpow).trans_eq hid))
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    have high : (C : ℤ) ≤ (ArithmeticFunction.sigma 1 (u * p ^ (j + 1)) : ℤ) -
        2 * ((u * p ^ (j + 1) : ℕ) : ℤ) := by
      change (C : ℤ) ≤ _ - 2 * (n : ℤ)
      rw [hcastE]
      exact_mod_cast Nat.le_of_not_lt hlow
    have hTZ : (∑ d ∈ u.properDivisors, (d : ℤ)) = (T : ℤ) := by simp [T]
    have hbig : (2 * (G : ℤ) + 1) * (2 * (C : ℤ) + 8 * (G : ℤ) + 8) ≤
        ∑ d ∈ u.properDivisors, (d : ℤ) := by
      rw [hTZ]
      exact_mod_cast hwidth
    have hdefZ : (2 : ℤ) ≤ (u : ℤ) - ∑ d ∈ u.properDivisors, (d : ℤ) := by
      rw [hTZ]
      omega
    refine certified_prime_power hu hp hc hp3 hprim (C : ℤ) (G : ℤ)
      (by omega) (by omega) high hbig (fun _ => hdefZ) ?_ ?_ hw
    · intro y hy hy'
      rw [hTZ] at hy'
      have hyn : y = (y.toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
      obtain ⟨t, ht, hs'⟩ := hcover y.toNat (by omega) (by omega)
      refine ⟨t, ht, ?_⟩
      rw [hyn, ← Nat.cast_sum, hs']
    · intro k hk hk'
      rw [hTZ] at hk'
      have hkn : k = (k.toNat : ℤ) := (Int.toNat_of_nonneg hk).symm
      obtain ⟨i, hi, hik, t, ht, hs'⟩ := attained_below_of_gapUpTo
        (gapUpTo_of_central_and_low hG hT hcover hdense) hG (k := k.toNat) (by omega)
      refine ⟨(i : ℤ), ⟨t, ht, ?_⟩, by omega, by omega⟩
      rw [← Nat.cast_sum, hs']

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def lastPrimeBoxOk (B : ℕ) (b : Box) (G k : ℕ) : Bool :=
  let fs := b.minimum
  let u := number fs
  let s := divisorSum fs
  let T := s - u
  let D := 2 * u - s
  let q := (2 * u - 1) / D
  let pre := fs.take k
  let data := buildCentralCover pre
  let C := data.low
  let bits := subsetBits data.seed
  decide (1 < u ∧ 0 < G ∧ 0 < C ∧ 2 ≤ D ∧ b.remaining = 1 ∧
    (2 * G + 1) * (2 * C + 8 * G + 8) ≤ T ∧
    2 * C ≤ divisorSum pre - number pre) &&
  b.slots.all Slot.fixed &&
  data.ok (number pre) (divisorSum pre - number pre) &&
  lowDensityOk data.seed C G &&
  knownTailLiftOk C G pre (fs.drop k) &&
  (List.range C).all (fun E => decide (E = 0) || bits.testBit E ||
    decide ((s - E) % D ≠ 0 ∧ (q < b.next ∨ q % 2 = 0 ∨ B ≤ u * q ^ 2 ∨
      s + E * (q - 1) < (2 * u - D * q) * q ^ 2)))

private theorem coordinates_eq_of_fixed {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hf : ∀ s ∈ ss, s.fixed = true) :
    xs = ss.map Slot.minimum := by
  induction h with
  | nil => rfl
  | @cons s x ss xs hx _ ih =>
    have hx' : x = s.minimum := Prod.ext hx.2.1.symm (hx.2.2.2 (hf s (by simp))).symm
    rw [List.map_cons, hx', ih (fun t ht => hf t (List.mem_cons_of_mem _ ht))]

theorem lastPrimeBoxOk_closes {B G k : ℕ} {b : Box}
    (hok : lastPrimeBoxOk B b G k = true) : b.ClosedBelow B := by
  dsimp only [lastPrimeBoxOk] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨hu, hG, hC, hD, hr, hwidth, hpre⟩, hfixed⟩, hdata⟩, hden⟩, htail⟩, hlow⟩ := hok
  intro xs ys ⟨hfit, htailFit, hlen⟩ hv hB hw hprim
  have hxs : xs = b.minimum := coordinates_eq_of_fixed hfit hfixed
  subst xs
  have hyLen : ys.length = 1 := hlen.trans hr
  obtain ⟨⟨p, a⟩, rfl⟩ : ∃ y : ℕ × ℕ, ys = [y] := by
    cases ys with
    | nil => simp at hyLen
    | cons y rest =>
      have he : rest = [] := List.length_eq_zero_iff.mp (by simpa using hyLen)
      exact ⟨y, by rw [he]⟩
  obtain ⟨hpNext, hp3, hp, hodd, ha, _⟩ := htailFit
  have hnum : number (b.minimum ++ [(p, a)]) = number b.minimum * p ^ a := by
    rw [number_append, number_cons]
    simp only [show number [] = 1 from rfl, mul_one]
  rw [hnum] at hB hw hprim
  have hvm := primeCoordinates_left hv
  have hsum := divisorSum_eq hvm
  have hproperSum := properSum_of_validCoordinates hvm
  have hsub := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number b.minimum)
  have hc : (number b.minimum).Coprime p := by
    apply Nat.Coprime.symm
    exact coprime_coordinateProduct hp hvm.1 fun x hx =>
      ((List.pairwise_append.mp hv.2).2.2 x hx (p, a) (by simp)).ne.symm
  obtain ⟨hcover, hnd, hseed⟩ :=
    prefixCoverFromData hvm hdata hpre hC hG hden htail
  rw [← hproperSum] at hcover hwidth
  have hdef : 2 ≤ number b.minimum - ∑ d ∈ (number b.minimum).properDivisors, d := by
    rw [hsum, hsub] at hD
    omega
  refine lastPrime_not_weird_of_small_excess_check hu hp hp3 hc ha hB hprim hC hG
    hwidth hdef hcover ((lowDensityOk_sound hnd hden).mono hseed) ?_ hw
  dsimp only
  intro E hE0 hEC
  obtain h0 | hbit | ⟨hrem, hprime⟩ :=
    (by
      have h := hlow E (List.mem_range.mpr hEC)
      simpa only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] using h :
        E = 0 ∨ (subsetBits (buildCentralCover (b.minimum.take k)).seed).testBit E = true ∨
          ((divisorSum b.minimum - E) % (2 * number b.minimum - divisorSum b.minimum) ≠ 0 ∧ _))
  · omega
  · obtain ⟨t, ht, hsum⟩ := testBit_subsetBits hnd hbit
    exact Or.inl ⟨t, ht.trans hseed, hsum⟩
  · rw [← hsum]
    refine Or.inr ⟨hrem, ?_⟩
    rcases hprime with h | h | h | h
    · exact Or.inl (fun he => (h.not_ge (he ▸ hpNext)).elim)
    · refine Or.inl fun he => ?_
      obtain ⟨i, hi⟩ := hodd
      rw [← he] at h
      omega
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readLastPrimePruning (B : ℕ) (b : Box) (data : List ℕ) :
    Option (Bool × List ℕ) :=
  match data with

  | 128 :: 0 :: tail => do
    let (G, tail) ← readVarNat 64 tail
    let (k, tail) ← readVarNat 64 tail
    if lastPrimeBoxOk B b G k then some (true, tail) else none
  | _ => (boundedPalettePruningWith true).verify b data

def lastPrimePruning (B : ℕ) : BoundedBranchPruning B where
  verify := readLastPrimePruning B
  sound := by
    intro b data tail h
    unfold readLastPrimePruning at h
    split at h
    · obtain ⟨⟨G, rest⟩, _, he⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨k, remaining⟩, _, he⟩ := Option.bind_eq_some_iff.mp he
      dsimp only at he
      split at he
      · exact lastPrimeBoxOk_closes ‹_›
      · contradiction
    · exact closedBelow_of_closed ((boundedPalettePruningWith true).sound h) B

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def splitPivot {α : Type} : List α → ℕ → Option (List α × α × List α)
  | [], _ => none
  | a :: as, 0 => some ([], a, as)
  | a :: as, i + 1 =>
    (splitPivot as i).map fun (left, pivot, right) => (a :: left, pivot, right)

private theorem splitPivot_rel {α β : Type} {rel : α → β → Prop}
    {as : List α} {bs : List β} (h : List.Forall₂ rel as bs) (i : ℕ)
    {left : List α} {s : α} {right : List α}
    (hs : splitPivot as i = some (left, s, right)) :
    as = left ++ s :: right ∧
      ∃ ys x zs, bs = ys ++ x :: zs ∧ List.Forall₂ rel left ys ∧
        rel s x ∧ List.Forall₂ rel right zs := by
  induction h generalizing i left s right with
  | nil => simp [splitPivot] at hs
  | @cons a b as bs hab habs ih =>
    cases i with
    | zero =>
      simp only [splitPivot, Option.some.injEq, Prod.mk.injEq] at hs
      rcases hs with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, [], b, bs, rfl, .nil, hab, habs⟩
    | succ i =>
      cases hp : splitPivot as i with
      | none => simp [splitPivot, hp] at hs
      | some triple =>
        obtain ⟨ls, p, rs⟩ := triple
        simp only [splitPivot, hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, rfl, rfl⟩
        obtain ⟨has, ys, x, zs, hbs, hy, hx, hz⟩ := ih i hp
        exact ⟨congrArg (List.cons a) has, b :: ys, x, zs,
          congrArg (List.cons b) hbs, .cons hab hy, hx, hz⟩

private def capCoordinates (room : ℕ) (left : List Slot) (pivot : Slot) (right : List Slot)
    (raise : ℕ) : Coordinates :=
  left.map (exponentCapSlot room) ++
    (pivot.prime, pivot.exponent + raise) :: right.map (exponentCapSlot room)

def capNonabundant (cs : Coordinates) : Bool :=
  decide (divisorSum cs ≤ 2 * number cs)

def jointExponentCapOk (B : ℕ) (b : Box) (i threshold : ℕ) : Bool :=
  match splitPivot (exponentCapSlots b) i with
  | none => false
  | some (left, pivot, right) =>
    let room := exponentBudget B b
    (decide (0 < threshold ∧ threshold ≤ Nat.log pivot.prime room) && !pivot.fixed) &&
      capNonabundant (capCoordinates room left pivot right (threshold - 1)) &&
      capNonabundant (capCoordinates (room / pivot.prime ^ threshold) left pivot right
        (Nat.log pivot.prime room))

def exponentCost : List Slot → Coordinates → ℕ
  | s :: ss, x :: xs => s.prime ^ (x.2 - s.exponent) * exponentCost ss xs
  | _, _ => 1

theorem cost_pos_and_bound {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ NumericalFit ss xs) :
    0 < number (ss.map Slot.minimum) ∧ 0 < exponentCost ss xs ∧
      number (ss.map Slot.minimum) * exponentCost ss xs ≤ number xs := by
  induction h with
  | nil => decide
  | @cons s x ss xs hx h ih =>
    have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
    have he := hx.2.2.1
    obtain ⟨hm, hc, hbound⟩ := ih
    simp only [List.map_cons, number_cons, Slot.minimum, exponentCost]
    refine ⟨Nat.mul_pos (pow_pos hp _) hm, Nat.mul_pos (pow_pos hp _) hc, ?_⟩
    calc
      s.prime ^ s.exponent * number (ss.map Slot.minimum) *
          (s.prime ^ (x.2 - s.exponent) * exponentCost ss xs) =
        (s.prime ^ s.exponent * s.prime ^ (x.2 - s.exponent)) *
          (number (ss.map Slot.minimum) * exponentCost ss xs) := by ac_rfl
      _ = s.prime ^ x.2 * (number (ss.map Slot.minimum) * exponentCost ss xs) := by
        rw [← pow_add, Nat.add_sub_of_le he]
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left hx.2.1 _) hbound

def indexProduct (cs : Coordinates) : ℚ :=
  (cs.map fun x => index x.1 x.2).prod

theorem indexProduct_cap {ss : List Slot} {xs : Coordinates} {room : ℕ}
    (hf : List.Forall₂ NumericalFit ss xs) (hc : exponentCost ss xs ≤ room) :
    indexProduct xs ≤ indexProduct (ss.map (exponentCapSlot room)) := by
  induction hf with
  | nil => exact le_rfl
  | @cons s x ss xs hx hf ih =>
    obtain ⟨_, ht, _⟩ := cost_pos_and_bound hf
    have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
    have hd : 0 < s.prime ^ (x.2 - s.exponent) := pow_pos hp _
    change s.prime ^ (x.2 - s.exponent) * exponentCost ss xs ≤ room at hc
    have hhead := (Nat.le_mul_of_pos_right _ ht).trans hc
    have htail := (Nat.le_mul_of_pos_left _ hd).trans hc
    have he : x.2 ≤ (exponentCapSlot room s).2 := by
      cases hs : s.fixed
      · have hl := Nat.le_log_of_pow_le hx.1 hhead
        have he := hx.2.2.1
        simp only [exponentCapSlot, hs, Bool.false_eq_true, if_false]
        omega
      · simpa [exponentCapSlot, hs] using (hx.2.2.2 hs).ge
    simp only [indexProduct, List.map_cons, List.prod_cons]
    exact mul_le_mul (index_le_of_numericalFit hx he) (ih htail)
      (coordinate_prod_nonneg xs) (index_nonneg _ _)

private theorem cost_append {ls rs : List Slot} {ys zs : Coordinates}
    (h : List.Forall₂ NumericalFit ls ys) :
    exponentCost (ls ++ rs) (ys ++ zs) = exponentCost ls ys * exponentCost rs zs := by
  induction h with
  | nil => simp [exponentCost]
  | cons hx _ ih => simp only [List.cons_append, exponentCost, ih, Nat.mul_assoc]

private theorem jointCaps_sound {B : ℕ} {b : Box} {xs ys : Coordinates} {i threshold : ℕ}
    (hnext : 1 < b.next) (hodd : Odd b.next)
    (hfit : b.Matches xs ys) (hsize : number (xs ++ ys) < B)
    (hcheck : jointExponentCapOk B b i threshold = true) :
    ∃ cs, indexProduct (xs ++ ys) ≤ indexProduct cs ∧ capNonabundant cs = true := by
  cases hp : splitPivot (exponentCapSlots b) i with
  | none => simp [jointExponentCapOk, hp] at hcheck
  | some triple =>
    obtain ⟨left, pivot, right⟩ := triple
    simp only [jointExponentCapOk, hp, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    obtain ⟨⟨⟨⟨ht, _⟩, _⟩, hlo⟩, hhi⟩ := hcheck
    have hf := numericalFit_of_matches hnext hodd hfit
    obtain ⟨hslots, before, actual, after, hactual, hb, hx, ha⟩ := splitPivot_rel hf i hp
    let room := exponentBudget B b
    have hcost : exponentCost (exponentCapSlots b) (xs ++ ys) ≤ room := by
      obtain ⟨hpos, _, hbound⟩ := cost_pos_and_bound hf
      apply (Nat.le_div_iff_mul_le (exponentCapSlots_minimum_eq b ▸ hpos)).2
      rw [← exponentCapSlots_minimum_eq, Nat.mul_comm]
      exact hbound.trans (by omega)
    let w := pivot.prime ^ (actual.2 - pivot.exponent)
    let l := exponentCost left before
    let r := exponentCost right after
    have hjoint : l * w * r ≤ room := by
      simpa only [hslots, hactual, cost_append hb, exponentCost, Nat.mul_assoc, w, l, r] using hcost
    have hlpos : 0 < l := (cost_pos_and_bound hb).2.1
    have hrpos : 0 < r := (cost_pos_and_bound ha).2.1
    have hp0 : 0 < pivot.prime := Nat.zero_lt_one.trans hx.1
    have hwpos : 0 < w := pow_pos hp0 _
    have hlo_cap : l ≤ room := (Nat.le_mul_of_pos_right _ hwpos).trans
      ((Nat.le_mul_of_pos_right _ hrpos).trans hjoint)
    have hro_cap : r ≤ room := (Nat.le_mul_of_pos_left _ (Nat.mul_pos hlpos hwpos)).trans hjoint
    have hw_cap : w ≤ room := (Nat.le_mul_of_pos_left _ hlpos).trans
      ((Nat.le_mul_of_pos_right _ hrpos).trans hjoint)
    have hcombine (R e : ℕ) (hl : l ≤ R) (hr : r ≤ R)
        (he : actual.2 ≤ pivot.exponent + e) :
        indexProduct (xs ++ ys) ≤ indexProduct (capCoordinates R left pivot right e) := by
      have hleft := indexProduct_cap hb hl
      have hright := indexProduct_cap ha hr
      have hpivot := index_le_of_numericalFit hx he
      rw [hactual]
      simp only [capCoordinates, indexProduct, List.map_append, List.prod_append,
        List.map_cons, List.prod_cons] at hleft hright ⊢
      exact mul_le_mul hleft
        (mul_le_mul hpivot hright (coordinate_prod_nonneg after) (index_nonneg _ _))
        (mul_nonneg (index_nonneg _ _) (coordinate_prod_nonneg after))
        (coordinate_prod_nonneg (left.map (exponentCapSlot R)))
    by_cases hbelow : actual.2 < pivot.exponent + threshold
    · exact ⟨_, hcombine room (threshold - 1) hlo_cap hro_cap (by omega), hlo⟩
    · have hpower : pivot.prime ^ threshold ≤ w := Nat.pow_le_pow_right hp0 (by omega)
      have hcharge : pivot.prime ^ threshold * (l * r) ≤ room := by
        calc
          pivot.prime ^ threshold * (l * r) ≤ w * (l * r) :=
            Nat.mul_le_mul_right _ hpower
          _ = l * w * r := by ac_rfl
          _ ≤ room := hjoint
      have hroom : l * r ≤ room / pivot.prime ^ threshold :=
        (Nat.le_div_iff_mul_le (pow_pos hp0 _)).2 (by rw [Nat.mul_comm]; exact hcharge)
      have hlog : actual.2 - pivot.exponent ≤ Nat.log pivot.prime room :=
        Nat.le_log_of_pow_le hx.1 hw_cap
      have hbase := hx.2.2.1
      exact ⟨_, hcombine _ (Nat.log pivot.prime room)
        ((Nat.le_mul_of_pos_right _ hrpos).trans hroom)
        ((Nat.le_mul_of_pos_left _ hlpos).trans hroom) (by omega), hhi⟩

theorem jointExponentCapOk_closes {b : Box} {B i threshold : ℕ}
    (hnext : 1 < b.next) (hodd : Odd b.next)
    (hcheck : jointExponentCapOk B b i threshold = true) : b.ClosedBelow B := by
  intro xs ys hmatch hcoords hsize hw _
  obtain ⟨cs, hle, hcap⟩ := jointCaps_sound hnext hodd hmatch hsize hcheck
  unfold indexProduct at hle
  rw [coordinate_index_eq, coordinate_index_eq, divisorSum_eq hcoords, ← Nat.abundancyIndex] at hle
  have hc : (divisorSum cs : ℚ) ≤ 2 * number cs := by
    exact_mod_cast (of_decide_eq_true hcap : divisorSum cs ≤ 2 * number cs)
  have hz : (0 : ℚ) ≤ number cs := by positivity
  have hupper : (divisorSum cs : ℚ) / number cs ≤ 2 := by
    refine (div_le_div_of_nonneg_right hc hz).trans ?_
    by_cases h0 : (number cs : ℚ) = 0 <;> simp [h0]
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge (hle.trans hupper)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readJointExponentPruning (B : ℕ) (b : Box) (data : List ℕ) :
    Option (Bool × List ℕ) :=
  match data with

  | 129 :: 0 :: tail => do
    let (i, tail) ← readVarNat 64 tail
    let (threshold, tail) ← readVarNat 64 tail
    if 1 < b.next ∧ Odd b.next ∧ jointExponentCapOk B b i threshold = true then
      some (true, tail)
    else none
  | _ => (lastPrimePruning B).verify b data

def jointExponentPruning (B : ℕ) : BoundedBranchPruning B where
  verify := readJointExponentPruning B
  sound := by
    intro b data tail h
    unfold readJointExponentPruning at h
    split at h
    · obtain ⟨⟨i, rest⟩, _, he⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨threshold, remaining⟩, _, he⟩ := Option.bind_eq_some_iff.mp he
      dsimp only at he
      split at he
      · rename_i hcheck
        exact jointExponentCapOk_closes hcheck.1 hcheck.2.1 hcheck.2.2
      · contradiction
    · exact (lastPrimePruning B).sound h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem twoTail_factorization {u s p q E : ℕ}
    (hp : s * (p + 1) < 2 * (u * p)) (hq : s * (q + 1) < 2 * (u * q))
    (he : s * (p + 1) * (q + 1) = 2 * (u * p * q) + E) :
    let δ := 2 * u - s
    let x := δ * p - s
    let y := δ * q - s
    0 < δ ∧ 0 < x ∧ 0 < y ∧ x * y = 2 * u * s - δ * E := by
  dsimp only
  let δ := 2 * u - s
  let x := δ * p - s
  let y := δ * q - s
  change 0 < δ ∧ 0 < x ∧ 0 < y ∧ x * y = 2 * u * s - δ * E
  have hs : s < 2 * u := by
    by_contra! h
    have hm := Nat.mul_le_mul_right p h
    rw [Nat.mul_add] at hp
    nlinarith [hm]
  have hδ : δ + s = 2 * u := Nat.sub_add_cancel hs.le
  have hdiff {r : ℕ} (hr : s * (r + 1) < 2 * (u * r)) : s < δ * r := by
    have hmul := congrArg (· * r) hδ
    rw [Nat.add_mul] at hmul
    rw [Nat.mul_add, Nat.mul_one] at hr
    nlinarith
  have hxp := hdiff hp
  have hyq := hdiff hq
  have hx : x + s = δ * p := Nat.sub_add_cancel hxp.le
  have hy : y + s = δ * q := Nat.sub_add_cancel hyq.le
  have hmain : x * y + δ * E = 2 * u * s := by
    zify at hδ hx hy he ⊢
    linear_combination
      - (δ : ℤ) * he + ((δ : ℤ) * p * q + s) * hδ +
      (y : ℤ) * hx + ((δ : ℤ) * p - s) * hy
  exact ⟨Nat.sub_pos_of_lt hs, Nat.sub_pos_of_lt hxp, Nat.sub_pos_of_lt hyq, by omega⟩

theorem twoTail_dvd_of_excess {u p q E : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hup : u.Coprime p) (huq : u.Coprime q)
    (hdefp : (u * p).Deficient) (hdefq : (u * q).Deficient)
    (he : (∑ d ∈ (u * p * q).divisors, d) = 2 * (u * p * q) + E) :
    let s := ∑ d ∈ u.divisors, d
    let δ := 2 * u - s
    let x := δ * p - s
    let K := 2 * u * s - δ * E
    0 < δ ∧ 0 < x ∧ 0 < K ∧ x ∣ K ∧ x * x ≤ K ∧
      p = (x + s) / δ ∧ q = (K / x + s) / δ := by
  let s := ∑ d ∈ u.divisors, d
  let δ := 2 * u - s
  let x := δ * p - s
  let y := δ * q - s
  let K := 2 * u * s - δ * E
  change 0 < δ ∧ 0 < x ∧ 0 < K ∧ x ∣ K ∧ x * x ≤ K ∧
    p = (x + s) / δ ∧ q = (K / x + s) / δ
  have primeSum {r : ℕ} (hr : r.Prime) : (∑ d ∈ r.divisors, d) = r + 1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using
      (Nat.sum_divisors_prime_pow (k := 1) (f := id) hr)
  have factor {r : ℕ} (hr : r.Prime) (hc : u.Coprime r) :
      (∑ d ∈ (u * r).divisors, d) = s * (r + 1) := by
    rw [hc.sum_divisors_mul, primeSum hr]
  have reduced {r : ℕ} (hr : r.Prime) (hc : u.Coprime r) (hd : (u * r).Deficient) :
      s * (r + 1) < 2 * (u * r) := by
    rw [← factor hr hc, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at hd
    omega
  have hmul : (u * p).Coprime q := huq.mul_left (hp.coprime_iff_not_dvd.mpr
    fun hd => hp.ne_one (((Nat.dvd_prime hq).mp hd).resolve_right hpq.ne))
  rw [hmul.sum_divisors_mul, factor hp hup, primeSum hq] at he
  obtain ⟨hδ, hx, hy, hxy⟩ :=
    twoTail_factorization (reduced hp hup hdefp) (reduced hq huq hdefq) he
  change 0 < x at hx
  change 0 < y at hy
  change x * y = K at hxy
  have hxs : x + s = δ * p := Nat.sub_add_cancel (Nat.lt_of_sub_pos hx).le
  have hys : y + s = δ * q := Nat.sub_add_cancel (Nat.lt_of_sub_pos hy).le
  refine ⟨hδ, hx, hxy ▸ Nat.mul_pos hx hy, ⟨y, hxy.symm⟩, ?_, ?_, ?_⟩
  · rw [← hxy]
    exact Nat.mul_le_mul_left x (Nat.sub_le_sub_right (Nat.mul_le_mul_left δ hpq.le) s)
  · rw [hxs, Nat.mul_comm δ p, Nat.mul_div_cancel _ hδ]
  · rw [← hxy, Nat.mul_comm x y, Nat.mul_div_cancel _ hx, hys, Nat.mul_comm δ q,
      Nat.mul_div_cancel _ hδ]

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem twoTail_sigma {u p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hup : u.Coprime p) (huq : u.Coprime q) :
    ∑ d ∈ (u * p * q).divisors, d = (∑ d ∈ u.divisors, d) * (p + 1) * (q + 1) := by
  have primeSum {r : ℕ} (hr : r.Prime) : ∑ d ∈ r.divisors, d = r + 1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using
      (Nat.sum_divisors_prime_pow (k := 1) (f := id) hr)
  have hmul : (u * p).Coprime q := huq.mul_left (hp.coprime_iff_not_dvd.mpr
    fun hd => hp.ne_one (((Nat.dvd_prime hq).mp hd).resolve_right hpq.ne))
  rw [hmul.sum_divisors_mul, hup.sum_divisors_mul, primeSum hp, primeSum hq]

theorem twoTail_excess_affine {u s p q E : ℕ} (hs : s ≤ 2 * u)
    (hp : s ≤ (2 * u - s) * p)
    (he : s * (p + 1) * (q + 1) = 2 * (u * p * q) + E) :
    (2 * u - s) * p - s ∣ s * (p + 1) - E := by
  have hd := Nat.sub_add_cancel hs
  have hx := Nat.sub_add_cancel hp
  let D := 2 * u - s
  let x := D * p - s
  change D + s = 2 * u at hd
  change x + s = D * p at hx
  have h : x * q + E = s * (p + 1) := by
    zify at hd hx he ⊢
    linear_combination -he + (p * q : ℤ) * hd + (q : ℤ) * hx
  refine ⟨q, ?_⟩
  change s * (p + 1) - E = x * q
  omega

theorem twoTail_excess_congruences {u s p q E : ℕ} (hs : s ≤ 2 * u)
    (hu : Odd u) (hp : Odd p) (hq : Odd q)
    (he : s * (p + 1) * (q + 1) = 2 * (u * p * q) + E) :
    E % Nat.gcd (2 * u - s) s = 0 ∧ E % 4 = 2 := by
  let M := Nat.gcd (2 * u - s) s
  have hd : M ∣ 2 * u - s := Nat.gcd_dvd_left _ _
  have hσ : M ∣ s := Nat.gcd_dvd_right _ _
  have h2u : M ∣ 2 * u := Nat.sub_add_cancel hs ▸ Nat.dvd_add hd hσ
  have h2n : M ∣ 2 * (u * p * q) := by
    simpa only [Nat.mul_assoc] using
      (h2u.trans (dvd_mul_right _ p)).trans (dvd_mul_right _ q)
  have hσn : M ∣ s * (p + 1) * (q + 1) :=
    (hσ.trans (dvd_mul_right _ (p + 1))).trans (dvd_mul_right _ (q + 1))
  have hE : M ∣ E := by
    have hsub := Nat.dvd_sub hσn h2n
    rwa [he, Nat.add_sub_cancel_left] at hsub
  refine ⟨Nat.mod_eq_zero_of_dvd hE, ?_⟩
  have h4 : 4 ∣ s * (p + 1) * (q + 1) := by
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨s * (a + 1) * (b + 1), ?_⟩
    rw [ha, hb]
    ring
  obtain ⟨j, hj⟩ := h4
  obtain ⟨k, hk⟩ := (hu.mul hp).mul hq
  omega

theorem twoTail_head_le_of_certificate {B u p q E H : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hgap : p + 2 ≤ q)
    (hup : u.Coprime p) (huq : u.Coprime q)
    (hdp : (u * p).Deficient) (hdq : (u * q).Deficient)
    (he : ∑ d ∈ (u * p * q).divisors, d = 2 * (u * p * q) + E)
    (hepos : 0 < E) (hsize : u * p * q < B)
    (hcert : let s := ∑ d ∈ u.divisors, d
      let D := 2 * u - s
      let x := D * (H + 1) - s
      B ≤ u * (H + 1) * (H + 1 + 2) ∨ 2 * u * s ≤ x * x) :
    p ≤ H := by
  by_contra! h
  have hp' : H + 1 ≤ p := h
  rcases hcert with hs | hf
  · exact hsize.not_ge (hs.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp')
      ((Nat.add_le_add_right hp' 2).trans hgap)))
  · let s := ∑ d ∈ u.divisors, d
    let D := 2 * u - s
    obtain ⟨hD, _, hK, _, hsq, _, _⟩ := twoTail_dvd_of_excess hp hq hpq hup huq hdp hdq he
    have hx : D * (H + 1) - s ≤ D * p - s :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_left D hp') s
    have hle := hf.trans ((Nat.mul_le_mul hx hx).trans hsq)
    have hDE : 0 < D * E := Nat.mul_pos hD hepos
    change 0 < 2 * u * s - D * E at hK
    change 2 * u * s ≤ 2 * u * s - D * E at hle
    omega

theorem twoTail_larger_le_of_certificate {B u s p q E L Q : ℕ}
    (hlo : L ≤ p) (hpq : p < q) (hs : s ≤ 2 * u)
    (hL : s < (2 * u - s) * L) (hE : 0 < E) (hsize : u * p * q < B)
    (he : s * (p + 1) * (q + 1) = 2 * (u * p * q) + E)
    (hcert : B ≤ u * L * (Q + 1) ∨
      s * (L + 1) ≤ ((2 * u - s) * L - s) * (Q + 1)) :
    q ≤ Q := by
  by_contra! h
  have hq : Q + 1 ≤ q := h
  rcases hcert with hsiz | hr
  · exact hsize.not_ge (hsiz.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hlo) hq))
  · let D := 2 * u - s
    let x := D * L - s
    let y := D * q - s
    have hy0 : s ≤ D * q :=
      (Nat.le_of_lt hL).trans (Nat.mul_le_mul_left D (hlo.trans hpq.le))
    have hD : D + s = 2 * u := Nat.sub_add_cancel hs
    have hx : x + s = D * L := Nat.sub_add_cancel hL.le
    have hy : y + s = D * q := Nat.sub_add_cancel hy0
    have hcross := hr.trans (Nat.mul_le_mul_left x hq)
    change s * (L + 1) ≤ x * q at hcross
    have hleft : s * (q + 1) ≤ y * L := by
      zify at hcross hx hy ⊢
      linear_combination hcross + (q : ℤ) * hx - (L : ℤ) * hy
    have hright : y * p + E = s * (q + 1) := by
      zify at he hD hy ⊢
      linear_combination -he + (p * q : ℤ) * hD + (p : ℤ) * hy
    have hmono := Nat.mul_le_mul_left y hlo
    omega

theorem twoTail_not_weird_of_filtered_band {u p q C : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hup : u.Coprime p) (huq : u.Coprime q)
    (huo : Odd u) (hpo : Odd p) (hqo : Odd q)
    (hdefp : (u * p).Deficient) (hC : C ≤ u * p * q)
    (hcover : Covered (u * p * q).properDivisors C
      ((∑ d ∈ (u * p * q).properDivisors, d) - C))
    (hlow : let s := ∑ d ∈ u.divisors, d
      let D := 2 * u - s
      ∀ E, 0 < E → E < C → E % (Nat.gcd D s) = 0 → E % 4 = 2 →
        HasSubsetSum u.properDivisors E ∨ (s * (p + 1) - E) % (D * p - s) ≠ 0) :
    ¬ (u * p * q).Weird := by
  intro hw
  apply hw.2
  let n := u * p * q
  let T := ∑ d ∈ n.properDivisors, d
  let E := T - n
  let s := ∑ d ∈ u.divisors, d
  let D := 2 * u - s
  change C ≤ n at hC
  change Covered n.properDivisors C (T - C) at hcover
  have ha : n < T := hw.1
  have hE : 0 < E := Nat.sub_pos_of_lt ha
  have he : s * (p + 1) * (q + 1) = 2 * n + E := by
    rw [← twoTail_sigma hp hq hpq hup huq, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change T + n = 2 * n + E
    dsimp [E]
    omega
  have hdef : s * (p + 1) < 2 * (u * p) := by
    have hsum := hup.sum_divisors_mul
    have hpp : ∑ d ∈ p.divisors, d = p + 1 := by
      simpa [Finset.sum_range_succ, Nat.add_comm] using
        (Nat.sum_divisors_prime_pow (k := 1) (f := id) hp)
    change (∑ d ∈ (u * p).divisors, d) = s * (∑ d ∈ p.divisors, d) at hsum
    rw [hpp, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsum
    change (∑ d ∈ (u * p).properDivisors, d) < u * p at hdefp
    omega
  have hs : s ≤ 2 * u := by
    by_contra! h
    have hh := Nat.mul_le_mul_right p h.le
    rw [Nat.mul_add] at hdef
    nlinarith
  have hpD : s ≤ D * p := by
    have hh := congrArg (· * p) (Nat.sub_add_cancel hs)
    change (D + s) * p = (2 * u) * p at hh
    rw [Nat.add_mul] at hh
    rw [Nat.mul_add, Nat.mul_one] at hdef
    nlinarith
  have hsubset : HasSubsetSum n.properDivisors E := by
    by_cases hEC : E < C
    · obtain ⟨hmod, h4⟩ := twoTail_excess_congruences hs huo hpo hqo he
      rcases hlow E hE hEC hmod h4 with ⟨t, ht, hsum⟩ | hrem
      · exact ⟨t, ht.trans (properDivisors_subset_of_dvd hw.1.pos
          ⟨p * q, by simp [n, Nat.mul_assoc]⟩), hsum⟩
      · exact (hrem (Nat.mod_eq_zero_of_dvd (twoTail_excess_affine hs hpD he))).elim
    · exact hcover E (by omega) (by dsimp [E]; omega)
  obtain ⟨t, ht, hsum⟩ := hsubset
  refine ⟨hw.1.pos, n.properDivisors \ t, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun v : ℕ => v) ht
  change (∑ d ∈ n.properDivisors \ t, d) + (∑ d ∈ t, d) = T at hdiff
  dsimp [E] at hsum
  omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def twoTailHoles (C M bits : ℕ) : List ℕ :=
  (List.range C).filter fun E => decide (E % M = 0 ∧ E % 4 = 2) && !bits.testBit E

def twoTailRemaindersOk (s D L H C bits : ℕ) : Bool :=
  (twoTailHoles C (Nat.gcd D s) bits).all fun E =>
    (List.range ((H - L) / 2 + 1)).all fun i =>
      let p := L + 2 * i
      decide ((s * (p + 1) - E) % (D * p - s) ≠ 0)

private theorem liftPairOk_of_endpoints {fs : Coordinates} {L H Q C G p q : ℕ}
    (hC : 0 < C) (hs : number fs ≤ divisorSum fs)
    (hpLo : L ≤ p) (hpHi : p ≤ H) (hqHi : q ≤ Q) (hpq : p < q) (hp : 0 < p)
    (hhead : H * G + 2 * C ≤ divisorSum fs - number fs + 1)
    (hsize : number fs + 2 * C ≤ (L + 1) * (divisorSum fs - number fs) + 1)
    (htail : Q * G + 2 * C ≤ L * (divisorSum fs - number fs) + divisorSum fs + 1) :
    knownTailLiftOk C G fs [(p, 1), (q, 1)] = true := by
  let u := number fs
  let s := divisorSum fs
  let T := s - u
  have hsum : T + u = s := Nat.sub_add_cancel hs
  have hmul := congrArg (· * p) hsum
  rw [Nat.add_mul] at hmul
  have hT : s * (1 + p) - u * p = p * T + s := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm p T]
    omega
  have hhead' : p * G + 2 * C ≤ T + 1 :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right G hpHi) _).trans hhead
  have hsize' : u + 2 * C ≤ (p + 1) * T + 1 :=
    hsize.trans (Nat.add_le_add_right (Nat.mul_le_mul_right T (Nat.succ_le_succ hpLo)) 1)
  change Q * G + 2 * C ≤ L * T + s + 1 at htail
  have htail' : q * G + 2 * C ≤ p * T + s + 1 :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right G hqHi) _).trans
      (htail.trans (by
        have hm := Nat.mul_le_mul_right T hpLo
        omega))
  let loss := 2 * C - 1
  have hLoss : loss + 1 = 2 * C := by dsimp [loss]; omega
  have hsizeLoss : u + loss ≤ (p + 1) * T := by omega
  have hscaled := Nat.mul_le_mul_left p hsizeLoss
  rw [Nat.mul_add, Nat.mul_comm p u] at hscaled
  have hLossScaled := Nat.le_mul_of_pos_left loss hp
  have hqSize : u * p + 2 * C ≤ (q + 1) * (p * T + s) + 1 := by
    have hstep : p * ((p + 1) * T) ≤ (q + 1) * (p * T + s) := by
      calc
        p * ((p + 1) * T) = (p + 1) * (p * T) := by ac_rfl
        _ ≤ (q + 1) * (p * T + s) :=
          Nat.mul_le_mul (Nat.succ_le_succ hpq.le) (Nat.le_add_right _ _)
    omega
  simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq, and_true]
  refine ⟨⟨hhead', hsize'⟩, ?_⟩
  rw [number_append, divisorSum_append]
  rw [show number [(p, 1)] = p by simp [number],
    show divisorSum [(p, 1)] = 1 + p by simp [divisorSum, powerSum]]
  change (q * G + 2 * C ≤ s * (1 + p) - u * p + 1 ∧
    u * p + 2 * C ≤ (q + 1) * (s * (1 + p) - u * p) + 1)
  rw [hT]
  exact ⟨htail', hqSize⟩

theorem twoTailRemaindersOk_sound {s D L H C p : ℕ} {seed : List ℕ}
    (hL : Odd L) (hp : Odd p) (hpLo : L ≤ p) (hpHi : p ≤ H)
    (hok : twoTailRemaindersOk s D L H C (subsetBits seed) = true) :
    ∀ E < C, E % Nat.gcd D s = 0 → E % 4 = 2 →
      (subsetBits seed).testBit E = true ∨ (s * (p + 1) - E) % (D * p - s) ≠ 0 := by
  intro E hEC hmod h4
  by_cases hbit : (subsetBits seed).testBit E = true
  · exact Or.inl hbit
  right
  have hE : E ∈ twoTailHoles C (Nat.gcd D s) (subsetBits seed) := by
    simp [twoTailHoles, List.mem_filter, hEC, hmod, h4, hbit]
  let i := (p - L) / 2
  have hi : L + 2 * i = p := by
    obtain ⟨a, ha⟩ := hL
    obtain ⟨b, hb⟩ := hp
    dsimp [i]
    omega
  have himem : i ∈ List.range ((H - L) / 2 + 1) := by
    apply List.mem_range.mpr
    dsimp [i]
    omega
  unfold twoTailRemaindersOk at hok
  have check := List.all_eq_true.mp (List.all_eq_true.mp hok E hE) i himem
  exact of_decide_eq_true (by simpa only [hi] using check)

theorem twoTail_no_weird_of_prefix_band {b : Box} {L H Q G k p q : ℕ}
    (hcore : PrimeCoordinates b.minimum)
    (hfull : PrimeCoordinates (b.minimum ++ [(p, 1), (q, 1)]))
    (hup : (number b.minimum).Coprime p) (huq : (number b.minimum).Coprime q)
    (huo : Odd (number b.minimum)) (hL : Odd L)
    (hp : p.Prime) (hq : q.Prime) (hpo : Odd p) (hqo : Odd q)
    (hpLo : L ≤ p) (hpHi : p ≤ H) (hqHi : q ≤ Q) (hpq : p < q)
    (hdefp : (number b.minimum * p).Deficient) :
    let pre := b.minimum.take k
    let data := buildCentralCover pre
    let C := data.low
    let u := number b.minimum
    let s := divisorSum b.minimum
    let T := s - u
    0 < C → 0 < G → C ≤ u → 2 * C ≤ divisorSum pre - number pre →
    H * G + 2 * C ≤ T + 1 → u + 2 * C ≤ (L + 1) * T + 1 →
    Q * G + 2 * C ≤ L * T + s + 1 →
    data.ok (number pre) (divisorSum pre - number pre) = true →
    lowDensityOk data.seed C G = true → knownTailLiftOk C G pre (b.minimum.drop k) = true →
    twoTailRemaindersOk s (2 * u - s) L H C (subsetBits data.seed) = true →
    ¬ (u * p * q).Weird := by
  intro pre data C u s T hC hG hCu hCT hhead hsize htail hdata hdense hknown hrem
  have hsum := properSum_of_validCoordinates hcore
  have hs : u ≤ s := by
    have hs' := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u)
    rw [← divisorSum_eq hcore] at hs'
    change s = _ at hs'
    omega
  obtain ⟨hcover, hnd, hseed⟩ :=
    prefixCoverFromData hcore hdata hCT hC hG hdense hknown
  have hCT' : 2 * C ≤ ∑ d ∈ u.properDivisors, d := by
    have hp := primeCoordinates_left ((List.take_append_drop k b.minimum).symm ▸ hcore :
      PrimeCoordinates (b.minimum.take k ++ b.minimum.drop k))
    have hdvd : number pre ∣ u := by
      dsimp only [u, pre]
      conv_rhs => rw [← List.take_append_drop k b.minimum, number_append]
      exact dvd_mul_right _ _
    have hsub := properDivisors_subset_of_dvd (number_pos hcore.1) hdvd
    have hsmall := properSum_of_validCoordinates hp
    exact (hsmall.symm ▸ hCT).trans (sum_le_sum_of_subset hsub)
  have hd := (lowDensityOk_sound hnd hdense).mono hseed
  have hpqLift := liftPairOk_of_endpoints hC hs hpLo hpHi hqHi hpq hp.pos hhead hsize htail
  have hfullCover := knownTailLiftOk_sound hfull hC hG hCT' hd
    (hsum.symm ▸ hcover) hpqLift
  have hnum : number (b.minimum ++ [(p, 1), (q, 1)]) = u * p * q := by
    rw [number_append]
    simp only [number_cons, pow_one, show number [] = 1 from rfl, Nat.mul_one,
      Nat.mul_assoc, u]
  rw [hnum] at hfullCover
  apply twoTail_not_weird_of_filtered_band hp hq hpq hup huq huo hpo hqo hdefp
    (hCu.trans ((Nat.le_mul_of_pos_right _ hp.pos).trans (Nat.le_mul_of_pos_right _ hq.pos)))
    hfullCover
  dsimp only
  rw [← divisorSum_eq hcore]
  intro E hE hEC hM h4
  rcases twoTailRemaindersOk_sound hL hpo hpLo hpHi hrem E hEC hM h4 with hbit | hn
  · obtain ⟨t, ht, hsum⟩ := testBit_subsetBits hnd hbit
    exact Or.inl ⟨t, ht.trans hseed, hsum⟩
  · exact Or.inr hn

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def twoTailStart (b : Box) : ℕ :=
  firstAllowedOdd (max b.next (nextThreshold b)) 32

private theorem twoTailStart_odd {b : Box} (hodd : Odd b.next) : Odd (twoTailStart b) := by
  unfold twoTailStart
  apply firstAllowedOdd_odd _ 32
  rcases le_total b.next (nextThreshold b) with h | h
  · simpa only [max_eq_right h] using nextThreshold_odd b
  · simpa only [max_eq_left h] using hodd

private theorem closeBelow_twoTailStart {B : ℕ} {b : Box}
    (hr : b.remaining = 2) (hodd : Odd b.next) (hdef : divisorSum b.minimum < 2 * number b.minimum)
    (h : ({b with next := twoTailStart b} : Box).ClosedBelow B) : b.ClosedBelow B := by
  rcases b with ⟨ss, start, r⟩
  change r = 2 at hr
  subst r
  apply closeBelow_jump_next h
  intro p hstart hlt hp hpo
  let b : Box := ⟨ss, start, 2⟩
  have hthreshold : p < nextThreshold b := by
    by_contra! hn
    have hbase : Odd (max b.next (nextThreshold b)) := by
      rcases le_total b.next (nextThreshold b) with hh | hh
      · simpa only [max_eq_right hh] using nextThreshold_odd b
      · simpa only [max_eq_left hh] using hodd
    exact hlt.not_ge (firstAllowedOdd_le_prime hbase hpo hp (max_le hstart hn) 32)
  apply closedBelow_of_closed
  apply close_nondeficient_squarefree_prefix (by decide)
  have hbound := threshold_odd_product_le hpo hthreshold hdef
  have heq := congrArg (· * p) (Nat.sub_add_cancel hdef.le)
  let m := number (ss.map Slot.minimum)
  let s := divisorSum (ss.map Slot.minimum)
  change (2 * m - s) * p ≤ s at hbound
  change ((2 * m - s) + s) * p = (2 * m) * p at heq
  change 2 * m * p ≤ s * (1 + p)
  rw [Nat.add_mul] at heq
  rw [Nat.mul_add, Nat.mul_one]
  omega

private theorem bandCoordinates_eq_of_fixed {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hf : ∀ s ∈ ss, s.fixed = true) :
    xs = ss.map Slot.minimum := by
  induction h with
  | nil => rfl
  | @cons s x ss xs hx _ ih =>
    have hx' : x = s.minimum := Prod.ext hx.2.1.symm (hx.2.2.2 (hf s (by simp))).symm
    rw [List.map_cons, hx', ih (fun t ht => hf t (List.mem_cons_of_mem _ ht))]

private theorem twoTail_exponents_eq_one {B u L p q a e low : ℕ}
    (hL : L ≤ p) (hpq : p + 2 ≤ q) (hp : 0 < p) (hq : 0 < q)
    (ha : 0 < a) (he : 0 < e) (hmin : low ≤ p * q)
    (hbound : B ≤ u * low * L) (hsize : u * p ^ a * q ^ e < B) :
    a = 1 ∧ e = 1 := by
  have hlo : B ≤ u * p * q * L := by
    simpa only [Nat.mul_assoc] using
      hbound.trans (Nat.mul_le_mul_right L (Nat.mul_le_mul_left u hmin))
  have hpp : p ≤ p ^ a := by simpa using Nat.pow_le_pow_right hp ha
  have hqq : q ≤ q ^ e := by simpa using Nat.pow_le_pow_right hq he
  constructor
  · by_contra! h
    have hp2 : p * p ≤ p ^ a := by
      simpa only [pow_two] using Nat.pow_le_pow_right hp (show 2 ≤ a by omega)
    have hh : u * p * q * L ≤ u * p ^ a * q ^ e := by
      calc
        u * p * q * L = u * (p * L) * q := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _
          ((Nat.mul_le_mul_left _ hL).trans hp2)) hqq
    exact hsize.not_ge (hlo.trans hh)
  · by_contra! h
    have hq2 : q * q ≤ q ^ e := by
      simpa only [pow_two] using Nat.pow_le_pow_right hq (show 2 ≤ e by omega)
    have hh : u * p * q * L ≤ u * p ^ a * q ^ e := by
      rw [Nat.mul_assoc (u * p) q L]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hpp)
        ((Nat.mul_le_mul_left _ (hL.trans (by omega : p ≤ q))).trans hq2)
    exact hsize.not_ge (hlo.trans hh)

private def twoTailCoreOk (B : ℕ) (b : Box) (H Q G k : ℕ) : Bool :=
  let u := number b.minimum
  let s := divisorSum b.minimum
  let T := s - u
  let D := 2 * u - s
  let L := b.next
  let least := u * (tailPrimeFloor L b.remaining).prod
  let x := D * (H + 1) - s
  if B ≤ least then true else
    decide (Odd u ∧ s < D * L ∧ B ≤ least * L ∧
      (B ≤ u * (H + 1) * (H + 1 + 2) ∨ 2 * u * s ≤ x * x)) &&
    b.slots.all Slot.fixed &&
    if H < L then true else
      let pre := b.minimum.take k
      let data := buildCentralCover pre
      let C := data.low
      decide (0 < C ∧ 0 < G ∧ C ≤ u ∧ 2 * C ≤ divisorSum pre - number pre ∧
        H * G + 2 * C ≤ T + 1 ∧ u + 2 * C ≤ (L + 1) * T + 1 ∧
        Q * G + 2 * C ≤ L * T + s + 1 ∧
        (B ≤ u * L * (Q + 1) ∨ s * (L + 1) ≤ (D * L - s) * (Q + 1))) &&
      data.ok (number pre) (divisorSum pre - number pre) &&
      lowDensityOk data.seed C G &&
      knownTailLiftOk C G pre (b.minimum.drop k) &&
      twoTailRemaindersOk s D L H C (subsetBits data.seed)

private theorem twoTailCoreOk_closes {B : ℕ} {b : Box} {H Q G k : ℕ}
    (hr : b.remaining = 2) (hodd : Odd b.next) (hdef : divisorSum b.minimum < 2 * number b.minimum)
    (hok : twoTailCoreOk B b H Q G k = true) : b.ClosedBelow B := by
  dsimp only [twoTailCoreOk] at hok
  split at hok
  · exact closeBelow_of_ranked_minimum_ge hodd ‹_›
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨huo, hL, hforce, hheadCut⟩, hf⟩, hband⟩ := hok
  intro xs ys ⟨hfit, ht, hlen⟩ hv hsize hw hprim
  have hxs : xs = b.minimum := bandCoordinates_eq_of_fixed hfit hf
  subst xs
  have hyLen := hlen.trans hr
  obtain ⟨p, a, q, e, rfl⟩ : ∃ p a q e, ys = [(p, a), (q, e)] := by
    cases ys with
    | nil => simp at hyLen
    | cons first ys =>
      obtain ⟨p, a⟩ := first
      cases ys with
      | nil => simp at hyLen
      | cons second rest =>
        obtain ⟨q, e⟩ := second
        have he : rest = [] := List.length_eq_zero_iff.mp (by simpa using hyLen)
        exact ⟨p, a, q, e, by rw [he]⟩
  obtain ⟨hpLo, hp3, hp, hpo, ha, hpq, hq3, hq, hqo, he, _⟩ := ht
  have hnum : number (b.minimum ++ [(p, a), (q, e)]) =
      number b.minimum * p ^ a * q ^ e := by
    rw [number_append]
    simp only [number_cons, show number [] = 1 from rfl, Nat.mul_one, Nat.mul_assoc]
  rw [hnum] at hsize hw hprim
  have hfloor : (tailPrimeFloor b.next b.remaining).prod ≤ p * q := by
    rw [hr]
    have ht' : TailFits b.next [(p, 1), (q, 1)] :=
      ⟨hpLo, hp3, hp, hpo, by decide, hpq, hq3, hq, hqo, by decide, trivial⟩
    have h := tailPrimeFloor_product_le hodd ht' (r := 2) (Nat.le_refl 2)
    simpa only [number_cons, pow_one, show number [] = 1 from rfl, Nat.mul_one] using h
  obtain ⟨rfl, rfl⟩ := twoTail_exponents_eq_one hpLo hpq hp.pos hq.pos ha he hfloor hforce hsize
  simp only [pow_one] at hsize hw hprim
  have hpq' : p < q := by omega
  have hvCore := primeCoordinates_left hv
  let u := number b.minimum
  let s := divisorSum b.minimum
  have hs : s = ∑ d ∈ u.divisors, d := divisorSum_eq hvCore
  have hu : 0 < u := number_pos hvCore.1
  have hxsCoprime {r : ℕ} (hr : r.Prime) (hmem : (r, 1) ∈ ([(p, 1), (q, 1)] : Coordinates)) :
      u.Coprime r := by
    apply Nat.Coprime.symm
    exact coprime_coordinateProduct hr hvCore.1 fun x hx =>
      ((List.pairwise_append.mp hv.2).2.2 x hx (r, 1) hmem).ne.symm
  have hup := hxsCoprime hp (by simp)
  have huq := hxsCoprime hq (by simp)
  have hdefp : (u * p).Deficient := by
    apply hprim
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right
      (Nat.mul_pos hu hp.pos) hq.one_lt⟩
  have hdefq : (u * q).Deficient := by
    apply hprim
    rw [Nat.mul_right_comm u p q]
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right
      (Nat.mul_pos hu hq.pos) hp.one_lt⟩
  let n := u * p * q
  let T := ∑ d ∈ n.properDivisors, d
  let E := T - n
  have ha : n < T := hw.1
  have hpos : 0 < E := Nat.sub_pos_of_lt ha
  have hexcess : ∑ d ∈ n.divisors, d = 2 * n + E := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change T + n = 2 * n + E
    dsimp [E]
    omega
  have hpHi : p ≤ H := twoTail_head_le_of_certificate hp hq hpq' hpq hup huq hdefp hdefq
    hexcess hpos hsize (by
      dsimp only
      rw [← hs]
      exact hheadCut)
  split at hband
  · omega
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hband
  obtain ⟨⟨⟨⟨⟨hC, hG, hCu, hCT, hhead, hsizeLift, htail, htailCut⟩,
    hdata⟩, hdens⟩, hknown⟩, hrem⟩ := hband
  have hexcess' : s * (p + 1) * (q + 1) = 2 * n + E := by
    rw [hs, ← twoTail_sigma hp hq hpq' hup huq]
    exact hexcess
  have hqHi := twoTail_larger_le_of_certificate hpLo hpq' hdef.le hL hpos hsize hexcess' htailCut
  exact twoTail_no_weird_of_prefix_band hvCore hv hup huq huo hodd hp hq hpo hqo
    hpLo hpHi hqHi hpq' hdefp
    hC hG hCu hCT hhead hsizeLift htail hdata hdens hknown hrem hw

def twoTailBandOk (B : ℕ) (b : Box) (H Q G k : ℕ) : Bool :=
  decide (b.remaining = 2 ∧ divisorSum b.minimum < 2 * number b.minimum) &&
  twoTailCoreOk B (freezeSizeSlots B {b with next := twoTailStart b}) H Q G k

theorem twoTailBandOk_closes {B : ℕ} {b : Box} {H Q G k : ℕ}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hok : twoTailBandOk B b H Q G k = true) :
    b.ClosedBelow B := by
  simp only [twoTailBandOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hr, hdef⟩, hcheck⟩ := hok
  apply closeBelow_twoTailStart hr hodd hdef
  have h2 : 1 < twoTailStart b :=
    hnext.trans_le ((le_max_left _ _).trans (firstAllowedOdd_ge _ _))
  have ho := twoTailStart_odd hodd
  apply freezeSizeSlots_closes h2 ho
  apply twoTailCoreOk_closes (b := freezeSizeSlots B {b with next := twoTailStart b}) hr ho _ hcheck
  have hm : (freezeSizeSlots B {b with next := twoTailStart b}).minimum = b.minimum := by
    simp only [freezeSizeSlots, Box.minimum, List.map_map]
    rfl
  simpa only [hm] using hdef

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readTwoTailPruning (B : ℕ) (b : Box) (data : List ℕ) :
    Option (Bool × List ℕ) :=
  match data with
  | 130 :: 0 :: rest => do
    let (H, rest) ← readVarNat 64 rest
    let (Q, rest) ← readVarNat 64 rest
    let (G, rest) ← readVarNat 64 rest
    let (k, rest) ← readVarNat 64 rest
    if 1 < b.next ∧ Odd b.next ∧ twoTailBandOk B b H Q G k = true then
      some (true, rest)
    else none
  | _ => (jointExponentPruning B).verify b data

def twoTailPruning (B : ℕ) : BoundedBranchPruning B where
  verify := readTwoTailPruning B
  sound := by
    intro b data tail h
    unfold readTwoTailPruning at h
    split at h
    · obtain ⟨⟨H, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨Q, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨G, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨k, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · rename_i hok
        exact twoTailBandOk_closes hok.1 hok.2.1 hok.2.2
      · contradiction
    · exact (jointExponentPruning B).sound h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def threeTailHeadOk (B : ℕ) (ss : List Slot) (p : ℕ) (hint : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let b : Box := ⟨ss ++ [⟨p, 1, false⟩], p + 2, 2⟩
  !mayBeOddPrime p ||
    decide (B ≤ number b.minimum * (tailPrimeFloor b.next 2).prod) ||
    decide (2 * number (ss.map Slot.minimum) * p ≤ divisorSum (ss.map Slot.minimum) * (1 + p)) ||
    exponentCapOk B b ||
    twoTailBandOk B b hint.1 hint.2.1 hint.2.2.1 hint.2.2.2

private theorem threeTailHeadOk_closes {B p : ℕ} {ss : List Slot} {hint : ℕ × ℕ × ℕ × ℕ}
    (hp : p.Prime) (ho : Odd p)
    (h : threeTailHeadOk B ss p hint = true) :
    (⟨ss ++ [⟨p, 1, false⟩], p + 2, 2⟩ : Box).ClosedBelow B := by
  have hp2 : 1 < p + 2 := by omega
  have ho2 : Odd (p + 2) := by
    obtain ⟨i, hi⟩ := ho
    exact ⟨i + 1, by omega⟩
  simp only [threeTailHeadOk, mayBeOddPrime_of_prime hp, Bool.not_true, Bool.false_or,
    Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((hsize | hmin) | hcap) | hband
  · exact closeBelow_of_ranked_minimum_ge ho2 hsize
  · exact closedBelow_of_closed (close_nondeficient_squarefree_prefix (by decide) hmin) B
  · exact exponentCapOk_closes hp2 ho2 hcap
  · exact twoTailBandOk_closes hp2 ho2 hband

def threeTailHeadsOk (B : ℕ) (b : Box) (hints : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  let start := twoTailStart b
  let stop := start + 2 * hints.length
  decide (b.remaining = 3 ∧ divisorSum b.minimum < 2 * number b.minimum ∧
    B ≤ number b.minimum * tailMinimum stop 3) &&
  hints.zipIdx.all (fun ⟨hint, i⟩ => threeTailHeadOk B b.slots (start + 2 * i) hint)

theorem threeTailHeadsOk_closes {B : ℕ} {b : Box} {hints : List (ℕ × ℕ × ℕ × ℕ)}
    (hodd : Odd b.next) (hok : threeTailHeadsOk B b hints = true) : b.ClosedBelow B := by
  simp only [threeTailHeadsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨hr, hdef, hsize⟩, hheads⟩ := hok
  rcases b with ⟨ss, next, r⟩
  change r = 3 at hr
  subst r
  let b : Box := ⟨ss, next, 3⟩
  let start := twoTailStart b
  have hbase : Odd (max next (nextThreshold b)) := by
    rcases le_total next (nextThreshold b) with h | h
    · simpa only [max_eq_right h] using nextThreshold_odd b
    · simpa only [max_eq_left h] using hodd
  have hstart : Odd start := firstAllowedOdd_odd hbase 32
  apply closeBelow_jump_next (stop := start)
  swap
  · intro p hlo hhi hp hop
    have hlt : p < nextThreshold b := by
      by_contra! h
      exact hhi.not_ge (firstAllowedOdd_le_prime hbase hop hp (max_le hlo h) 32)
    have hbound := threshold_odd_product_le hop hlt hdef
    have hmul := congrArg (· * p) (Nat.sub_add_cancel hdef.le)
    apply closedBelow_of_closed
    apply close_nondeficient_squarefree_prefix (by decide)
    let u := number (ss.map Slot.minimum)
    let s := divisorSum (ss.map Slot.minimum)
    change (2 * u - s) * p ≤ s at hbound
    change ((2 * u - s) + s) * p = (2 * u) * p at hmul
    change 2 * u * p ≤ s * (1 + p)
    rw [Nat.add_mul] at hmul
    rw [Nat.mul_add, Nat.mul_one]
    omega
  apply closeBelow_jump_next (stop := start + 2 * hints.length)
  · exact closeBelow_of_minimum_ge hsize
  · intro p hlo hhi hp hop
    let i := (p - start) / 2
    have hi : start + 2 * i = p := by
      obtain ⟨a, ha⟩ := hstart
      obtain ⟨c, hc⟩ := hop
      change start = 2 * a + 1 at ha
      dsimp [i]
      omega
    have hil : i < hints.length := by omega
    have hmem : (hints[i], i) ∈ hints.zipIdx := by
      apply List.mem_iff_getElem.mpr
      refine ⟨i, by simpa using hil, ?_⟩
      simp [List.getElem_zipIdx]
    have hhead := hheads _ hmem
    change threeTailHeadOk B ss (start + 2 * i) hints[i] = true at hhead
    rw [hi] at hhead
    exact threeTailHeadOk_closes hp hop hhead

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readThreeTailHints : ℕ → List ℕ → Option ((List (ℕ × ℕ × ℕ × ℕ)) × List ℕ)
  | 0, rest => some ([], rest)
  | count + 1, source => do
    let (H, rest) ← readVarNat 64 source
    let (hint, rest) ←
      if H = 0 then some ((0, 0, 0, 0), rest)
      else do
        let (Q, rest) ← readVarNat 64 rest
        let (G, rest) ← readVarNat 64 rest
        let (k, rest) ← readVarNat 64 rest
        some ((H, Q, G, k), rest)
    let (hints, rest) ← readThreeTailHints count rest
    some (hint :: hints, rest)

private def readThreeTailHeadPruning (B : ℕ) (b : Box) (data : List ℕ) :
    Option (Bool × List ℕ) :=
  match data with
  | 131 :: 0 :: rest => do
    let (count, rest) ← readVarNat 64 rest
    let (hints, rest) ← readThreeTailHints count rest
    if Odd b.next ∧ threeTailHeadsOk B b hints = true then some (true, rest) else none
  | _ => (twoTailPruning B).verify b data

def threeTailHeadPruning (B : ℕ) : BoundedBranchPruning B where
  verify := readThreeTailHeadPruning B
  sound := by
    intro b data tail h
    unfold readThreeTailHeadPruning at h
    split at h
    · obtain ⟨⟨count, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨hints, remaining⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · rename_i hok
        exact threeTailHeadsOk_closes hok.1 hok.2
      · contradiction
    · exact (twoTailPruning B).sound h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def maxIncrement (s : Slot) (room : ℕ) : ℕ :=
  if s.fixed then 0 else Nat.log s.prime room

private def sharedExponentBudgetAux (done : Coordinates) (room : ℕ) : List Slot → Bool
  | [] => capNonabundant done
  | s :: ss =>
    capNonabundant (done ++ (s :: ss).map (exponentCapSlot room)) ||
      (List.range (maxIncrement s room + 1)).all fun e =>
        sharedExponentBudgetAux (done ++ [(s.prime, s.exponent + e)])
          (room / s.prime ^ e) ss

def sharedExponentBudgetOk (B : ℕ) (b : Box) : Bool :=
  sharedExponentBudgetAux [] (exponentBudget B b) (exponentCapSlots b)

private theorem indexProduct_append (as bs : Coordinates) :
    indexProduct (as ++ bs) = indexProduct as * indexProduct bs := by
  simp [indexProduct, List.prod_append]

private theorem indexProduct_le_two {cs : Coordinates} (h : capNonabundant cs = true) :
    indexProduct cs ≤ 2 := by
  have hsum : (divisorSum cs : ℚ) ≤ 2 * number cs := by
    exact_mod_cast (of_decide_eq_true h : divisorSum cs ≤ 2 * number cs)
  unfold indexProduct
  rw [coordinate_index_eq]
  refine (div_le_div_of_nonneg_right hsum (by positivity)).trans ?_
  by_cases hz : (number cs : ℚ) = 0 <;> simp [hz]

private theorem sharedExponentBudgetAux_sound {ss : List Slot} {xs : Coordinates}
    (hf : List.Forall₂ NumericalFit ss xs) {done : Coordinates} {room : ℕ}
    (hc : exponentCost ss xs ≤ room)
    (hok : sharedExponentBudgetAux done room ss = true) :
    indexProduct (done ++ xs) ≤ 2 := by
  induction hf generalizing done room with
  | nil => exact indexProduct_le_two (by simpa [sharedExponentBudgetAux] using hok)
  | @cons s x ss xs hx hf ih =>
    rw [sharedExponentBudgetAux, Bool.or_eq_true] at hok
    rcases hok with hcap | hsplit
    · rw [indexProduct_append]
      refine (mul_le_mul_of_nonneg_left (indexProduct_cap (.cons hx hf) hc)
        (coordinate_prod_nonneg done)).trans ?_
      change indexProduct done * indexProduct ((s :: ss).map (exponentCapSlot room)) ≤ 2
      rw [← indexProduct_append]
      exact indexProduct_le_two hcap
    · let e := x.2 - s.exponent
      have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
      have hpow : 0 < s.prime ^ e := pow_pos hp _
      have htailPos := (cost_pos_and_bound hf).2.1
      change s.prime ^ e * exponentCost ss xs ≤ room at hc
      have hcharge : exponentCost ss xs ≤ room / s.prime ^ e :=
        (Nat.le_div_iff_mul_le hpow).2 (by rw [Nat.mul_comm]; exact hc)
      have he : e ≤ maxIncrement s room := by
        cases hfix : s.fixed
        · simpa [maxIncrement, hfix] using
            Nat.le_log_of_pow_le hx.1 ((Nat.le_mul_of_pos_right _ htailPos).trans hc)
        · simp [maxIncrement, hfix, e, hx.2.2.2 hfix]
      have hbranch := List.all_eq_true.mp hsplit e
        (List.mem_range.mpr (Nat.lt_succ_of_le he))
      let y := (s.prime, s.exponent + e)
      have hhead : index x.1 x.2 ≤ index y.1 y.2 :=
        index_le_of_numericalFit hx (Nat.add_sub_of_le hx.2.2.1).ge
      have hbound : indexProduct (done ++ y :: xs) ≤ 2 := by
        simpa only [List.append_assoc, List.singleton_append] using ih hcharge hbranch
      have hmono : indexProduct (done ++ x :: xs) ≤ indexProduct (done ++ y :: xs) := by
        rw [indexProduct_append, indexProduct_append]
        apply mul_le_mul_of_nonneg_left _ (coordinate_prod_nonneg done)
        exact mul_le_mul_of_nonneg_right hhead (coordinate_prod_nonneg xs)
      exact hmono.trans hbound

theorem sharedExponentBudgetOk_closes {b : Box} {B : ℕ} (hnext : 1 < b.next)
    (hodd : Odd b.next) (hok : sharedExponentBudgetOk B b = true) : b.ClosedBelow B := by
  intro xs ys hmatch hcoords hsize hw _
  have hf := numericalFit_of_matches hnext hodd hmatch
  have hcost : exponentCost (exponentCapSlots b) (xs ++ ys) ≤ exponentBudget B b := by
    obtain ⟨hpos, _, hbound⟩ := cost_pos_and_bound hf
    unfold exponentBudget
    rw [← exponentCapSlots_minimum_eq]
    apply (Nat.le_div_iff_mul_le hpos).2
    rw [Nat.mul_comm]
    exact hbound.trans (by omega)
  have h := sharedExponentBudgetAux_sound hf hcost hok
  change indexProduct (xs ++ ys) ≤ 2 at h
  unfold indexProduct at h
  rw [coordinate_index_eq, divisorSum_eq hcoords, ← Nat.abundancyIndex] at h
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readSharedExponentPruning {B : ℕ} (fallback : BoundedBranchPruning B)
    (b : Box) (data : List ℕ) : Option (Bool × List ℕ) :=
  match data with
  | 132 :: 0 :: tail =>
    if 1 < b.next ∧ Odd b.next ∧ sharedExponentBudgetOk B b = true then
      some (true, tail)
    else none
  | _ => fallback.verify b data

def sharedExponentPruning {B : ℕ} (fallback : BoundedBranchPruning B) :
    BoundedBranchPruning B where
  verify := readSharedExponentPruning fallback
  sound := by
    intro b data tail h
    unfold readSharedExponentPruning at h
    split at h
    · split at h
      · rename_i hok
        exact sharedExponentBudgetOk_closes hok.1 hok.2.1 hok.2.2
      · contradiction
    · exact fallback.sound h

end OddWeirdSubproblems

open scoped BigOperators

namespace OddWeirdSubproblems

theorem fang_multiplicative_mean {qs : List ℕ} {z : ℕ}
    (hprod : qs.prod ≤ z ^ qs.length) :
    (z + 1) ^ qs.length * qs.prod ≤ z ^ qs.length * (qs.map (· + 1)).prod := by
  by_cases hn : qs.length = 0
  · simp [List.length_eq_zero_iff.mp hn]
  let q (i : Fin qs.length) : ℝ := qs[i.val]
  let P : ℝ := ∏ i : Fin qs.length, q i
  let D : ℝ := ∏ i : Fin qs.length, (q i + 1)
  let w : ℝ := (qs.length : ℝ)⁻¹
  let p : ℝ := P ^ w
  let d : ℝ := D ^ w
  have hq (i : Fin qs.length) : 0 ≤ q i := Nat.cast_nonneg _
  have hq1 (i : Fin qs.length) : 0 < q i + 1 :=
    add_pos_of_nonneg_of_pos (hq i) zero_lt_one
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun i _ => hq i
  have hD0 : 0 < D := Finset.prod_pos fun i _ => hq1 i
  have hd0 : 0 < d := Real.rpow_pos_of_pos hD0 w
  have hw0 : 0 ≤ w := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hw : (∑ _i : Fin qs.length, w) = 1 := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, w]
      using mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn : (qs.length : ℝ) ≠ 0)
  have mean_le (f : Fin qs.length → ℝ) (hf : ∀ i, 0 ≤ f i) :
      (∏ i, f i) ^ w ≤ ∑ i, w * f i := by
    rw [← Real.finsetProd_rpow Finset.univ f (fun i _ => hf i)]
    exact Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => w) f
      (fun _ _ => hw0) hw (fun i _ => hf i)
  have hratio := mean_le (fun i => q i / (q i + 1))
    (fun i => div_nonneg (hq i) (hq1 i).le)
  have hcomplement := mean_le (fun i => 1 / (q i + 1))
    (fun i => div_nonneg zero_le_one (hq1 i).le)
  rw [Finset.prod_div_distrib, Real.div_rpow hP0 hD0.le] at hratio
  rw [Finset.prod_div_distrib, Finset.prod_const_one, Real.div_rpow zero_le_one hD0.le,
    Real.one_rpow] at hcomplement
  have hsum :
      (∑ i : Fin qs.length, w * (q i / (q i + 1))) +
        (∑ i : Fin qs.length, w * (1 / (q i + 1))) = 1 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _i : Fin qs.length, w := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← mul_add, ← add_div, div_self (hq1 i).ne', mul_one]
      _ = 1 := hw
  have hmean : p + 1 ≤ d := by
    rw [← one_mul d, ← div_le_iff₀ hd0, add_div]
    exact (add_le_add hratio hcomplement).trans_eq hsum
  have hP : P = (qs.prod : ℝ) := by
    change (∏ i : Fin qs.length, (qs[i.val] : ℝ)) = _
    rw [← Nat.cast_prod (fun i : Fin qs.length => qs[i.val]) Finset.univ,
      Fin.prod_univ_getElem]
  have hD : D = ((qs.map Nat.succ).prod : ℝ) := by
    let shifted (i : Fin qs.length) : ℕ := qs[i.val].succ
    have hshifted : (∏ i, shifted i) = (qs.map Nat.succ).prod :=
      Fin.prod_univ_fun_getElem qs Nat.succ
    calc
      D = ∏ i, (shifted i : ℝ) := by simp only [D, shifted, q, Nat.cast_succ]
      _ = ((∏ i, shifted i) : ℕ) := (Nat.cast_prod shifted Finset.univ).symm
      _ = ((qs.map Nat.succ).prod : ℝ) := congrArg (fun x : ℕ => (x : ℝ)) hshifted
  have hz0 : 0 ≤ (z : ℝ) := Nat.cast_nonneg _
  have hPz : P ≤ (z : ℝ) ^ qs.length := by
    rw [hP]
    exact_mod_cast hprod
  have hpz : p ≤ (z : ℝ) := by
    calc
      p ≤ ((z : ℝ) ^ qs.length) ^ w := Real.rpow_le_rpow hP0 hPz hw0
      _ = (z : ℝ) := Real.pow_rpow_inv_natCast hz0 hn
  have hlinear : ((z : ℝ) + 1) * p ≤ (z : ℝ) * d := by
    calc
      ((z : ℝ) + 1) * p = (z : ℝ) * p + p := by rw [add_mul, one_mul]
      _ ≤ (z : ℝ) * p + z := add_le_add_right hpz _
      _ = (z : ℝ) * (p + 1) := by rw [mul_add, mul_one]
      _ ≤ (z : ℝ) * d := mul_le_mul_of_nonneg_left hmean hz0
  have hpowered := pow_le_pow_left₀
    (mul_nonneg (add_nonneg hz0 zero_le_one) (Real.rpow_nonneg hP0 w)) hlinear qs.length
  change (((z : ℝ) + 1) * (P ^ (qs.length : ℝ)⁻¹)) ^ qs.length ≤
    ((z : ℝ) * (D ^ (qs.length : ℝ)⁻¹)) ^ qs.length at hpowered
  rw [mul_pow, mul_pow, Real.rpow_inv_natCast_pow hP0 hn,
    Real.rpow_inv_natCast_pow hD0.le hn, hP, hD] at hpowered
  exact_mod_cast hpowered

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def exponentOneCoordinates (qs : List ℕ) : Coordinates :=
  qs.map fun q => (q, 1)

private theorem number_exponentOneCoordinates (qs : List ℕ) :
    number (exponentOneCoordinates qs) = qs.prod := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [show exponentOneCoordinates (q :: qs) = (q, 1) :: exponentOneCoordinates qs from rfl]
    rw [number_cons, pow_one, ih, List.prod_cons]

private theorem divisorSum_exponentOneCoordinates (qs : List ℕ) :
    divisorSum (exponentOneCoordinates qs) = (qs.map (· + 1)).prod := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    change powerSum q 1 * divisorSum (exponentOneCoordinates qs) = _
    rw [ih, List.map_cons, List.prod_cons]
    have hs : powerSum q 1 = q + 1 := by simp [powerSum, Nat.add_comm]
    rw [hs]

theorem not_deficient_of_tail_mean {fs : Coordinates} {qs : List ℕ} {z : ℕ}
    (hv : PrimeCoordinates (fs ++ qs.map fun q => (q, 1))) (hz : 0 < z)
    (hprod : qs.prod ≤ z ^ qs.length)
    (hlower : 2 * number fs * z ^ qs.length ≤ divisorSum fs * (z + 1) ^ qs.length) :
    ¬ (number (fs ++ qs.map fun q => (q, 1))).Deficient := by
  have hi := (Nat.mul_le_mul_right qs.prod hlower).trans
    (by simpa only [Nat.mul_assoc] using
      Nat.mul_le_mul_left (divisorSum fs) (fang_multiplicative_mean hprod))
  have hsum : 2 * (number fs * qs.prod) ≤ divisorSum fs * (qs.map (· + 1)).prod := by
    have hc : 2 * (number fs * qs.prod) * z ^ qs.length ≤
        divisorSum fs * (qs.map (· + 1)).prod * z ^ qs.length := by
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hi
    exact le_of_mul_le_mul_right hc (pow_pos hz _)
  rw [deficient_iff_divisorSum_lt hv, not_lt, number_append, divisorSum_append]
  change 2 * (number fs * number (exponentOneCoordinates qs)) ≤
    divisorSum fs * divisorSum (exponentOneCoordinates qs)
  simpa only [number_exponentOneCoordinates, divisorSum_exponentOneCoordinates] using hsum

private theorem primeCoordinates_of_primes_eq {xs ys : Coordinates}
    (heq : xs.map Prod.fst = ys.map Prod.fst) (hv : PrimeCoordinates ys) :
    PrimeCoordinates xs := by
  have hprime (cs : Coordinates) :
      (∀ x ∈ cs, Nat.Prime x.1) ↔ ∀ p ∈ cs.map Prod.fst, Nat.Prime p := by simp
  have hordered (cs : Coordinates) :
      cs.Pairwise (fun x y => x.1 < y.1) ↔ (cs.map Prod.fst).Pairwise (· < ·) :=
    List.pairwise_map.symm
  exact ⟨(hprime xs).mpr (heq.symm ▸ (hprime ys).mp hv.1),
    (hordered xs).mpr (heq.symm ▸ (hordered ys).mp hv.2)⟩

private theorem number_exponentOne_dvd {ys : Coordinates} {p : ℕ} (h : TailFits p ys) :
    number (exponentOneCoordinates (ys.map Prod.fst)) ∣ number ys := by
  induction ys generalizing p with
  | nil => simp [exponentOneCoordinates]
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨_, _, _, _, he, ht⟩ := h
    change q ^ 1 * number (exponentOneCoordinates (ys.map Prod.fst)) ∣
      q ^ e * number ys
    exact Nat.mul_dvd_mul (pow_dvd_pow _ he) (ih ht)

def oldDecrementTailMeanOk (B : ℕ) (b : Box) (i z : ℕ) : Bool :=
  let m := number b.minimum
  let ds := decrement b.minimum i
  let k := b.remaining
  decide (0 < z ∧ number ds < m ∧ B ≤ m * (z ^ k + 1) ∧
    2 * number ds * z ^ k ≤ divisorSum ds * (z + 1) ^ k)

theorem oldDecrementTailMeanOk_closes {B : ℕ} {b : Box} {i z : ℕ}
    (hok : oldDecrementTailMeanOk B b i z = true) : b.ClosedBelow B := by
  intro xs ys hmatch hv hsize hw hproper
  unfold oldDecrementTailMeanOk at hok
  obtain ⟨hz, hdec, hB, hsum⟩ := of_decide_eq_true hok
  let qs := ys.map Prod.fst
  let ds := decrement b.minimum i
  let ys' := exponentOneCoordinates qs
  have hymap : ys'.map Prod.fst = ys.map Prod.fst := by
    simp [ys', qs, exponentOneCoordinates, List.map_map, Function.comp_def]
  have hminmap : b.minimum.map Prod.fst = xs.map Prod.fst := by
    have matchesPrimes {ss : List Slot} {xs : Coordinates} (h : List.Forall₂ Slot.Fits ss xs) :
        (ss.map Slot.minimum).map Prod.fst = xs.map Prod.fst := by
      induction h with
      | nil => rfl
      | cons h _ ih => simp only [List.map_cons, Slot.minimum, h.2.1, ih]
    exact matchesPrimes hmatch.1
  have hv' : PrimeCoordinates (ds ++ ys') := by
    refine primeCoordinates_of_primes_eq ?_ hv
    simp only [List.map_append, ds, decrement_primes, hminmap, hymap]
  have hxs : number b.minimum ∣ number xs := minimum_dvd hmatch.1
  have hys : number ys' ∣ number ys := number_exponentOne_dvd hmatch.2.1
  have hxsle := Nat.le_of_dvd (number_pos (primeCoordinates_left hv).1) hxs
  have hyspos : 0 < number ys := number_pos (fun p hp => hv.1 p (List.mem_append_right _ hp))
  have hysle := Nat.le_of_dvd hyspos hys
  have hys'pos : 0 < number ys' :=
    number_pos (fun p hp => hv'.1 p (List.mem_append_right _ hp))
  have hbound : qs.prod ≤ z ^ qs.length := by
    rw [← number_exponentOneCoordinates qs]
    change number ys' ≤ z ^ qs.length
    have hq : qs.length = b.remaining := by simpa [qs] using hmatch.2.2
    rw [hq]
    by_contra! hlarge
    apply hsize.not_ge
    rw [number_append]
    exact hB.trans (Nat.mul_le_mul hxsle ((Nat.succ_le_of_lt hlarge).trans hysle))
  have hdvd : number (ds ++ ys') ∣ number (xs ++ ys) := by
    rw [number_append, number_append]
    exact Nat.mul_dvd_mul ((decrement_dvd _ _).trans hxs) hys
  have hlt : number (ds ++ ys') < number (xs ++ ys) := by
    rw [number_append, number_append]
    exact (Nat.mul_lt_mul_of_pos_right hdec hys'pos).trans_le (Nat.mul_le_mul hxsle hysle)
  have hnondef := not_deficient_of_tail_mean hv' hz hbound (by
    simpa only [qs, List.length_map, hmatch.2.2] using hsum)
  exact hnondef (hproper _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readTailMeanPruning {B : ℕ} (fallback : BoundedBranchPruning B)
    (b : Box) (data : List ℕ) : Option (Bool × List ℕ) :=
  match data with
  | 133 :: 0 :: tail => do
    let (i, tail) ← readVarNat 64 tail
    let (z, tail) ← readVarNat 64 tail
    if oldDecrementTailMeanOk B b i z then some (true, tail) else none
  | _ => fallback.verify b data

def tailMeanPruning {B : ℕ} (fallback : BoundedBranchPruning B) :
    BoundedBranchPruning B where
  verify := readTailMeanPruning fallback
  sound := by
    intro b data tail h
    unfold readTailMeanPruning at h
    split at h
    · obtain ⟨⟨i, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨z, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · exact oldDecrementTailMeanOk_closes ‹_›
      · contradiction
    · exact fallback.sound h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private theorem prod_le_power {ps : List ℕ} {z : ℕ} (h : ∀ p ∈ ps, p ≤ z) :
    ps.prod ≤ z ^ ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
      rw [List.prod_cons, List.length_cons, pow_succ']
      exact Nat.mul_le_mul (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

private theorem tailExponentPositive {ys : Coordinates} {p : ℕ} (ht : TailFits p ys) :
    ∀ y ∈ ys, 0 < y.2 := by
  induction ys generalizing p with
  | nil => simp
  | cons y ys ih =>
      obtain ⟨q, e⟩ := y
      obtain ⟨_, _, _, _, he, ht⟩ := ht
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact he
      · exact ih ht x hx

theorem dropLastTailMean_closes {B z : ℕ} {b : Box}
    (hr : 0 < b.remaining) (hz : 0 < z)
    (hB : B ≤ number b.minimum * (z ^ b.remaining + 1))
    (hsum : 2 * number b.minimum * z ^ (b.remaining - 1) ≤
      divisorSum b.minimum * (z + 1) ^ (b.remaining - 1)) :
    b.ClosedBelow B := by
  intro xs ys hmatch hv hsize _ hproper
  have hne : ys ≠ [] := by
    intro h
    rw [h] at hmatch
    have := hmatch.2.2
    simp at this
    omega
  let zs := ys.dropLast
  let last := ys.getLast hne
  have hsplit : zs ++ [last] = ys := List.dropLast_concat_getLast hne
  have hlast : last ∈ ys := by
    rw [← hsplit]
    simp
  have hp : last.1.Prime := hv.1 last (List.mem_append_right _ hlast)
  have he := tailExponentPositive hmatch.2.1 last hlast
  have hsub {y : ℕ × ℕ} (hy : y ∈ zs) : y ∈ ys := List.dropLast_subset _ hy
  have hvz : PrimeCoordinates (xs ++ zs) := by
    apply primeCoordinates_left (ys := [last])
    rw [List.append_assoc, hsplit]
    exact hv
  let ps := zs.map Prod.fst
  let slots := zs.map fun y => (⟨y.1, 1, false⟩ : Slot)
  have hfits : List.Forall₂ Slot.Fits slots zs := by
    change List.Forall₂ Slot.Fits (zs.map fun y => ⟨y.1, 1, false⟩) zs
    rw [List.forall₂_map_left_iff, List.forall₂_same]
    intro y hy
    exact ⟨hvz.1 y (List.mem_append_right xs hy), rfl,
      tailExponentPositive hmatch.2.1 y (hsub hy), by simp⟩
  have hbases : slots.map Slot.minimum = ps.map (fun q => (q, 1)) := by
    simp [slots, ps, Slot.minimum, List.map_map, Function.comp_def]
  have hproduct : number (slots.map Slot.minimum) = ps.prod := by
    rw [hbases]
    simp [number, List.map_map, Function.comp_def]
  have hvalid : PrimeCoordinates (b.minimum ++ ps.map (fun q => (q, 1))) := by
    rw [← hbases]
    simpa only [Box.minimum, List.map_append] using minimum_valid (List.rel_append hmatch.1 hfits) hvz
  have hminDvd := minimum_dvd hmatch.1
  have hbaseDvd : ps.prod ∣ number zs := hproduct ▸ minimum_dvd hfits
  have hxsPos : 0 < number xs := number_pos (primeCoordinates_left hv).1
  have hzsPos : 0 < number zs :=
    number_pos fun y hy => hvz.1 y (List.mem_append_right xs hy)
  have hminLe := Nat.le_of_dvd hxsPos hminDvd
  have hbaseLe := Nat.le_of_dvd hzsPos hbaseDvd
  have hpLe : last.1 ≤ last.1 ^ last.2 := by
    simpa using Nat.pow_le_pow_right hp.pos he
  have hfullBase : ps.prod * last.1 ≤ number ys := by
    rw [← hsplit, number_append]
    exact Nat.mul_le_mul hbaseLe (by simpa [number] using hpLe)
  have hroom : ps.prod * last.1 ≤ z ^ b.remaining := by
    by_contra! hlarge
    apply hsize.not_ge
    rw [number_append]
    exact hB.trans (Nat.mul_le_mul hminLe ((Nat.succ_le_of_lt hlarge).trans hfullBase))
  have hlen : ps.length = b.remaining - 1 := by
    simp [ps, zs, hmatch.2.2]
  have hprefixRoom : ps.prod ≤ z ^ ps.length := by
    by_contra! hlarge
    have hzlast : z < last.1 := by
      by_contra! hlz
      apply hlarge.not_ge
      apply prod_le_power
      intro p hp
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
      have hnext := (List.pairwise_append.mp hv.2).2.1.rel_dropLast_getLast hy
      exact hnext.le.trans hlz
    have hpow : z ^ b.remaining = z ^ ps.length * z := by
      have hr' : b.remaining = ps.length + 1 := by omega
      rw [hr', pow_succ]
    rw [hpow] at hroom
    exact hroom.not_gt ((Nat.mul_lt_mul_of_pos_right hlarge hz).trans_le
      (Nat.mul_le_mul_left _ hzlast.le))
  have hnondef := not_deficient_of_tail_mean hvalid hz hprefixRoom (by simpa only [hlen] using hsum)
  have hdvd : number (b.minimum ++ ps.map (fun q => (q, 1))) ∣ number (xs ++ ys) := by
    rw [← hbases, number_append, hproduct, number_append, ← hsplit, number_append]
    exact Nat.mul_dvd_mul hminDvd (dvd_mul_of_dvd_left hbaseDvd _)
  have htailLt : number zs < number ys := by
    rw [← hsplit, number_append]
    have hpPow : 1 < number [last] := hp.one_lt.trans_le (by simpa [number] using hpLe)
    simpa using Nat.mul_lt_mul_of_pos_left hpPow hzsPos
  have hlt : number (b.minimum ++ ps.map (fun q => (q, 1))) < number (xs ++ ys) := by
    rw [← hbases, number_append, hproduct, number_append]
    exact (Nat.mul_le_mul hminLe hbaseLe).trans_lt
      (Nat.mul_lt_mul_of_pos_left htailLt hxsPos)
  exact hnondef (hproper _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))

def dropLastTailMeanOk (B : ℕ) (b : Box) (z : ℕ) : Bool :=
  decide (0 < b.remaining ∧ 0 < z ∧ B ≤ number b.minimum * (z ^ b.remaining + 1) ∧
    2 * number b.minimum * z ^ (b.remaining - 1) ≤
      divisorSum b.minimum * (z + 1) ^ (b.remaining - 1))

theorem dropLastTailMeanOk_closes {B z : ℕ} {b : Box}
    (hok : dropLastTailMeanOk B b z = true) : b.ClosedBelow B := by
  obtain ⟨hr, hz, hB, hsum⟩ := of_decide_eq_true hok
  exact dropLastTailMean_closes hr hz hB hsum

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readDropLastTailMean {B : ℕ} (fallback : BoundedBranchPruning B)
    (b : Box) (data : List ℕ) : Option (Bool × List ℕ) :=
  match data with
  | 134 :: 0 :: tail => do
    let (z, tail) ← readVarNat 64 tail
    if dropLastTailMeanOk B b z then some (true, tail) else none
  | _ => fallback.verify b data

def dropLastTailMeanPruning {B : ℕ} (fallback : BoundedBranchPruning B) :
    BoundedBranchPruning B where
  verify := readDropLastTailMean fallback
  sound := by
    intro b data tail h
    unfold readDropLastTailMean at h
    split at h
    · obtain ⟨⟨z, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · exact dropLastTailMeanOk_closes ‹_›
      · contradiction
    · exact fallback.sound h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def freshSizeLiftOk (B C G : ℕ) : ℕ → ℕ → List ℕ → List ℕ → Bool
  | _, _, [], [] => true
  | base, total, lo :: floors, hi :: ceilings =>
    decide (B ≤ base * (hi + 1) ^ (floors.length + 1) ∧ hi * G + 2 * C ≤ total + 1) &&
      freshSizeLiftOk B C G (base * lo) (total * lo) floors ceilings
  | _, _, _, _ => false

private theorem suffixPower_le_number {ys : Coordinates} {p : ℕ}
    (ht : TailFits p ys) : p ^ ys.length ≤ number ys := by
  induction ys generalizing p with
  | nil => simp [number]
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, _, hq, _, he, ht⟩ := ht
    rw [List.length_cons, pow_succ', number_cons]
    exact Nat.mul_le_mul
      (hpq.trans (by simpa using Nat.pow_le_pow_right hq.pos he))
      (ih (tailFits_weaken (by omega) ht))

theorem freshSizeLiftOk_sound {B C G base total P : ℕ}
    {pre ys : Coordinates} {floors ceilings : List ℕ}
    (hP : 2 ≤ P) (ht : TailFits P ys) (hf : RankFloor floors ys)
    (hlen : floors.length = ys.length) (hB : number (pre ++ ys) < B)
    (hb : base ≤ number pre) (hs : total ≤ divisorSum pre - number pre)
    (hCT : 2 * C ≤ divisorSum pre - number pre)
    (hratio : number pre ≤ 2 * (divisorSum pre - number pre))
    (hok : freshSizeLiftOk B C G base total floors ceilings = true) :
    knownTailLiftOk C G pre ys = true := by
  induction ys generalizing pre floors ceilings P base total with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨p, a⟩ := y
    cases floors with
    | nil => simp at hlen
    | cons lo floors =>
      cases ceilings with
      | nil => simp [freshSizeLiftOk] at hok
      | cons hi ceilings =>
        obtain ⟨hPp, hp3, hp, hpodd, ha, ht'⟩ := ht
        obtain ⟨hlo, hf'⟩ := hf
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        simp only [freshSizeLiftOk, Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨⟨hBhi, hGhi⟩, hok'⟩ := hok
        have hhi : p ≤ hi := by
          by_contra! h
          have hpow := Nat.pow_le_pow_left (show hi + 1 ≤ p by omega) (ys.length + 1)
          have hh := Nat.mul_le_mul hb (hpow.trans
            (suffixPower_le_number (p := p) (ys := (p, a) :: ys)
              ⟨le_rfl, hp3, hp, hpodd, ha, ht'⟩))
          rw [number_append] at hB
          exact hB.not_ge (hBhi.trans (by simpa only [hlen] using hh))
        let T := divisorSum pre - number pre
        let q := p ^ a
        let next := pre ++ [(p, a)]
        have hq : p ≤ q := by simpa [q] using Nat.pow_le_pow_right hp.pos ha
        have hq1 : 1 ≤ q := hp.one_lt.le.trans hq
        have hn : number next = number pre * q := by simp [next, q, number]
        have htNext : T * q ≤ divisorSum next - number next := by
          have hsum : divisorSum next = divisorSum pre * powerSum p a := by
            simp [next, divisorSum]
          rw [hn, hsum, show T = divisorSum pre - number pre from rfl, Nat.sub_mul]
          have hpower : q ≤ powerSum p a := by
            cases a <;> simp [q, powerSum]
          exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ hpower) _
        have hb' : base * lo ≤ number next := by
          rw [hn]
          exact Nat.mul_le_mul hb (hlo.trans hq)
        have hs' : total * lo ≤ divisorSum next - number next :=
          (Nat.mul_le_mul hs (hlo.trans hq)).trans htNext
        have htMono : T ≤ divisorSum next - number next := by
          simpa using (Nat.mul_le_mul_left T hq1).trans htNext
        have hratio' : number next ≤ 2 * (divisorSum next - number next) := by
          calc
            number next = number pre * q := hn
            _ ≤ 2 * T * q := Nat.mul_le_mul_right q hratio
            _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 htNext
        have hstep₁ : p * G + 2 * C ≤ T + 1 :=
          (Nat.add_le_add_right (Nat.mul_le_mul_right G hhi) _).trans
            (hGhi.trans (Nat.add_le_add_right hs 1))
        have hstep₂ : number pre + 2 * C ≤ (p + 1) * T + 1 := by
          have hs₄ : 4 * T ≤ (p + 1) * T := Nat.mul_le_mul_right T (by omega)
          change 2 * C ≤ T at hCT
          change number pre ≤ 2 * T at hratio
          omega
        simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨hstep₁, hstep₂⟩, ?_⟩
        apply ih (P := p + 2) (by omega) ht' hf' hlen
          (by simpa only [next, List.append_assoc, List.singleton_append] using hB)
          hb' hs' (hCT.trans htMono) hratio' hok'

private theorem fixed_core_eq {ss : List Slot} {xs : Coordinates}
    (hfits : List.Forall₂ Slot.Fits ss xs)
    (hfixed : ∀ s ∈ ss, s.fixed = true) :
    xs = ss.map Slot.minimum := by
  induction hfits with
  | nil => rfl
  | @cons s x ss xs hx _ ih =>
    have he : x = s.minimum := Prod.ext hx.2.1.symm (hx.2.2.2 (hfixed s (by simp))).symm
    simp [he, ih (fun t ht => hfixed t (List.mem_cons_of_mem _ ht))]

def boundedTailPaletteOk (B : ℕ) (b : Box) (G k : ℕ) (ceilings : List ℕ) : Bool :=
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  let m := number b.minimum
  let T := divisorSum b.minimum - m
  b.slots.all Slot.fixed && data.ok (number pre) (divisorSum pre - number pre) &&
    lowDensityOk data.seed data.low G && lowModulusOk data.seed data.low (paletteModulus b) &&
    decide (2 ≤ b.next ∧ Odd b.next ∧ 0 < G ∧ 0 < data.low ∧ data.low ≤ m ∧
      2 * data.low ≤ divisorSum pre - number pre ∧ 2 * data.low ≤ T ∧ m ≤ 2 * T) &&
    knownTailLiftOk data.low G pre (b.minimum.drop k) &&
    freshSizeLiftOk B data.low G m T (tailPrimeFloor b.next b.remaining) ceilings

theorem boundedTailPaletteOk_closes {B : ℕ} {b : Box} {G k : ℕ} {ceilings : List ℕ}
    (hok : boundedTailPaletteOk B b G k ceilings = true) : b.ClosedBelow B := by
  intro xs ys hmatch hv hsize hw _
  have hmod := paletteModulus_dvd_of_matches hmatch
  simp only [boundedTailPaletteOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hfixed, hdata⟩, hliftlow⟩, hlowmod⟩, hP, hodd, hG, hC, hCm, hpre, hCT,
    hratio⟩, hknown⟩, hfresh⟩ := hok
  have he := fixed_core_eq hmatch.1 hfixed
  change xs = b.minimum at he
  subst xs
  let data := buildCentralCover (b.minimum.take k)
  have hvmin := primeCoordinates_left hv
  obtain ⟨hcover, hnd, hseed⟩ :=
    prefixCoverFromData hvmin hdata hpre hC hG hliftlow hknown
  have hT := properSum_of_validCoordinates hvmin
  have htail : knownTailLiftOk data.low G b.minimum ys = true :=
    freshSizeLiftOk_sound hP hmatch.2.1 (tailPrimeFloor_correct hodd hmatch.2.1 _)
      (by rw [tailPrimeFloor_length, hmatch.2.2]) hsize le_rfl le_rfl hCT hratio hfresh
  have hdense := (lowDensityOk_sound hnd hliftlow).mono hseed
  have hfull := knownTailLiftOk_sound hv hC hG (hT.symm ▸ hCT) hdense (hT.symm ▸ hcover) htail
  have hdiv : number b.minimum ∣ number (b.minimum ++ ys) := by
    rw [number_append]
    exact dvd_mul_right _ _
  have hsub := properDivisors_subset_of_dvd hw.1.pos hdiv
  apply hw.2
  rw [divisorSum_eq hv] at hmod
  apply pseudoperfect_of_central_and_modulus hw.1
    (hCm.trans (Nat.le_of_dvd hw.1.pos hdiv)) hfull _ hmod.1 hmod.2
  intro x hx hdx
  obtain ⟨s, hss, hsum⟩ := lowModulusOk_sound hnd hlowmod x hx hdx
  exact ⟨s, hss.trans (hseed.trans hsub), hsum⟩

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readBoundedTailPalette {B : ℕ} (fallback : BoundedBranchPruning B)
    (b : Box) (data : List ℕ) : Option (Bool × List ℕ) :=
  match data with
  | 136 :: 0 :: tail => do
    let (k, tail) ← readVarNat 64 tail
    let (G, tail) ← readVarNat 64 tail
    let (ceilings, tail) ← readNatList b.remaining tail
    if boundedTailPaletteOk B b G k ceilings then some (true, tail) else none
  | _ => fallback.verify b data

def boundedTailPalettePruning {B : ℕ} (fallback : BoundedBranchPruning B) :
    BoundedBranchPruning B where
  verify := readBoundedTailPalette fallback
  sound := by
    intro b data tail h
    unfold readBoundedTailPalette at h
    split at h
    · obtain ⟨⟨k, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨G, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨ceilings, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · exact boundedTailPaletteOk_closes ‹_›
      · contradiction
    · exact fallback.sound h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem cofactor_ge_of_excess_residue {A S E L r t : ℕ}
    (hS : 0 < S) (hL : L ≤ t)
    (hr : S ∣ A * r + E) (ht : S ∣ A * t + E) :
    let M := S / Nat.gcd S A
    L + ((r % M + M - L % M) % M) ≤ t := by
  let M := S / Nat.gcd S A
  change L + ((r % M + M - L % M) % M) ≤ t
  have h0 : 0 < M := Nat.div_pos (Nat.le_of_dvd hS (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ hS)
  have he : A * t ≡ A * r [MOD S] :=
    Nat.ModEq.add_right_cancel' E
      ((Nat.modEq_zero_iff_dvd.mpr ht).trans (Nat.modEq_zero_iff_dvd.mpr hr).symm)
  have hmod : t ≡ r [MOD M] := he.cancel_left_div_gcd hS
  have hLmod : L % M < M := Nat.mod_lt _ h0
  have hsum : L % M ≤ r % M + M := by omega
  have hLadd : t ≡ r % M + M [MOD M] := by
    calc
      t ≡ r [MOD M] := hmod
      _ ≡ r % M + 0 [MOD M] := by simpa using (Nat.mod_modEq r M).symm
      _ ≡ r % M + M [MOD M] := Nat.ModEq.rfl.add (Nat.modulus_modEq_zero.symm)
  have hsub : t - L ≡ r % M + M - L % M [MOD M] :=
    hLadd.sub hL hsum (Nat.mod_modEq L M).symm
  have hle := (show (r % M + M - L % M) % M = (t - L) % M from hsub.symm).trans_le
    (Nat.mod_le _ _)
  omega

theorem cofactor_residue_excludes {A S E L H r t : ℕ} (hS : 0 < S)
    (hL : L ≤ t) (hH : t ≤ H) (hr : S ∣ A * r + E)
    (hcut : let M := S / Nat.gcd S A
      H < L + ((r % M + M - L % M) % M)) :
    ¬ S ∣ A * t + E := by
  intro ht
  exact hcut.not_ge ((cofactor_ge_of_excess_residue hS hL hr ht).trans hH)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem residue_number_of_fits_mul {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    ∃ k : ℕ, 0 < k ∧ number xs = number (ss.map Slot.minimum) * k ∧
      ∀ q, q.Prime → q ∣ k → ∃ s ∈ ss, s.fixed = false ∧ s.prime = q := by
  induction h with
  | nil =>
    refine ⟨1, Nat.one_pos, by simp [number], ?_⟩
    exact fun q hq hd => (hq.ne_one (Nat.dvd_one.mp hd)).elim
  | @cons s x ss xs hx htail ih =>
    obtain ⟨hq, he, hle, hfix⟩ := hx
    obtain ⟨k, hk, hnumber, hprimes⟩ := ih
    let extra := x.2 - s.exponent
    refine ⟨s.prime ^ extra * k, Nat.mul_pos (pow_pos (he ▸ hq.pos) _) hk, ?_, ?_⟩
    · simp only [number_cons, List.map_cons, Slot.minimum, hnumber]
      rw [← he, ← Nat.add_sub_of_le hle, pow_add]
      dsimp [extra]
      ac_rfl
    · intro p hp hd
      rcases hp.dvd_mul.mp hd with h | h
      · have hf : s.fixed = false := by
          cases hf : s.fixed
          · rfl
          · have hzero : extra = 0 := by dsimp [extra]; rw [hfix hf]; simp
            rw [hzero, pow_zero] at h
            exact (hp.ne_one (Nat.dvd_one.mp h)).elim
        have hs : s.prime.Prime := he ▸ hq
        rcases (Nat.dvd_prime hs).mp (hp.dvd_of_dvd_pow h) with h | hp'
        · exact (hp.ne_one h).elim
        · exact ⟨s, by simp, hf, hp'.symm⟩
      · obtain ⟨t, ht, hfix', heq⟩ := hprimes p hp h
        exact ⟨t, List.mem_cons_of_mem _ ht, hfix', heq⟩

private theorem properSum_ratio_of_dvd {m u T : ℕ}
    (hm : 0 < m) (hu : 0 < u) (hdiv : m ∣ u)
    (hT : T = ∑ d ∈ m.properDivisors, d) (hratio : m ≤ 2 * T) :
    u ≤ 2 * ∑ d ∈ u.properDivisors, d := by
  have h := Nat.abundancyIndex_le_of_dvd hu.ne' hdiv
  rw [Nat.abundancyIndex, Nat.abundancyIndex, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_divisors_eq_sum_properDivisors_add_self, ← hT, Nat.cast_add, Nat.cast_add,
    div_le_div_iff₀ (by exact_mod_cast hm) (by exact_mod_cast hu)] at h
  have hr : (m : ℚ) ≤ 2 * T := by exact_mod_cast hratio
  have hs : (0 : ℚ) < m := by exact_mod_cast hm
  have hineq : (u : ℚ) ≤ 2 * ((∑ d ∈ u.properDivisors, d : ℕ) : ℚ) := by
    by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show (0 : ℚ) ≤ u by positivity),
      mul_pos (sub_pos.mpr hh) hs]
  exact_mod_cast hineq

private theorem odd_number_of_factors {xs : Coordinates}
    (h : ∀ x ∈ xs, Odd x.1) : Odd (number xs) := by
  induction xs with
  | nil => simp [number]
  | cons x xs ih =>
    rw [number_cons]
    exact (h x (by simp)).pow.mul (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem odd_of_fits {ss : List Slot} {xs : Coordinates}
    (hfit : List.Forall₂ Slot.Fits ss xs) (h : ∀ s ∈ ss, Odd s.prime) :
    ∀ x ∈ xs, Odd x.1 := by
  induction hfit with
  | nil => simp
  | @cons s x ss xs hx _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx.2.1 ▸ h s (by simp)
    · exact ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) y hy

private theorem odd_of_residue_tail {p : ℕ} {ys : Coordinates} (ht : TailFits p ys) :
    ∀ y ∈ ys, Odd y.1 := by
  induction ys generalizing p with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨_, _, _, ho, _, ht⟩ := ht
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ho
    · exact ih ht y hy

private def cofactorHoles (S M C bits : ℕ) : List ℕ :=
  ((List.range (C / M + 1)).map (M * ·)).filter fun e =>
    decide (0 < e ∧ e < C ∧ (¬ 4 ∣ S ∨ e % 4 = 2)) && !bits.testBit e

private theorem mem_cofactorHoles {S M C bits e : ℕ} (he : 0 < e) (hC : e < C)
    (hM : M ∣ e) (h4 : ¬ 4 ∣ S ∨ e % 4 = 2) (hb : bits.testBit e = false) :
    e ∈ cofactorHoles S M C bits := by
  simp only [cofactorHoles, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', he, hC, h4, hb, and_true]
  refine List.mem_map.mpr ⟨e / M, List.mem_range.mpr (Nat.lt_succ_of_le
    (Nat.div_le_div_right hC.le)), ?_⟩
  exact Nat.mul_div_cancel' hM

private def cofactorResiduesOk (A S L H : ℕ) : List ℕ → List ℕ → Bool
  | [], [] => true
  | e :: holes, r :: residues =>
    let M := S / Nat.gcd S A
    decide (S ∣ A * r + e ∧ H < L + ((r % M + M - L % M) % M)) &&
      cofactorResiduesOk A S L H holes residues
  | _, _ => false

private theorem cofactorResiduesOk_excludes {A S L H t : ℕ} {holes residues : List ℕ}
    (hS : 0 < S) (hL : L ≤ t) (hH : t ≤ H)
    (hok : cofactorResiduesOk A S L H holes residues = true) :
    ∀ e ∈ holes, ¬ S ∣ A * t + e := by
  induction holes generalizing residues with
  | nil => simp
  | cons head holes ih =>
    cases residues with
    | nil => simp [cofactorResiduesOk] at hok
    | cons r residues =>
      simp only [cofactorResiduesOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact cofactor_residue_excludes hS hL hH hok.1.1 hok.1.2
      · exact ih hok.2 e he

private def cofactorFixedSigma (b : Box) : ℕ :=
  ((b.slots.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod

def cofactorPaletteOk (B : ℕ) (b : Box) (G k : ℕ) (ceilings residues : List ℕ) : Bool :=
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  let m := number b.minimum
  let T := divisorSum b.minimum - m
  let S := cofactorFixedSigma b
  let floors := tailPrimeFloor b.next b.remaining
  data.ok (number pre) (divisorSum pre - number pre) &&
    lowDensityOk data.seed data.low G &&
    decide (2 ≤ b.next ∧ Odd b.next ∧ 0 < G ∧ 0 < data.low ∧ data.low ≤ m ∧ 0 < S ∧
      2 * data.low ≤ divisorSum pre - number pre ∧ 2 * data.low ≤ T ∧ m ≤ 2 * T) &&
    b.slots.all (fun s => decide (Odd s.prime) && (s.fixed || decide (0 < s.exponent ∧
      s.prime * G + 2 * data.low ≤ divisorSum (b.minimum.erase s.minimum) + 1))) &&
    knownTailLiftOk data.low G pre (b.minimum.drop k) &&
    freshSizeLiftOk B data.low G m T floors ceilings &&
    cofactorResiduesOk (2 * m) S floors.prod ((B - 1) / m)
      (cofactorHoles S (Nat.gcd S (2 * m)) data.low (subsetBits data.seed)) residues

private theorem odd_excess_mod_four {n E S : ℕ} (hn : Odd n)
    (hS : S ∣ 2 * n + E) : ¬ 4 ∣ S ∨ E % 4 = 2 := by
  by_cases hs : 4 ∣ S
  · right
    obtain ⟨u, hu⟩ := hn
    obtain ⟨v, hv⟩ := hs.trans hS
    omega
  · exact Or.inl hs

theorem cofactorPaletteOk_closes {B : ℕ} {b : Box} {G k : ℕ}
    {ceilings residues : List ℕ}
    (hok : cofactorPaletteOk B b G k ceilings residues = true) : b.ClosedBelow B := by
  intro xs ys hmatch hv hsize hw _
  let m := number b.minimum
  let u := number xs
  let n := number (xs ++ ys)
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  let C := data.low
  let T := divisorSum b.minimum - m
  let S := cofactorFixedSigma b
  let floors := tailPrimeFloor b.next b.remaining
  simp only [cofactorPaletteOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨hdata, hlow⟩, hP, hodd, hG, hC, hCm, hS, hpreT, hCT, hratio⟩, hslots⟩,
    hknown⟩, hfresh⟩, hresidue⟩ := hok
  have hxs := primeCoordinates_left hv
  have hvmin := minimum_valid hmatch.1 hxs
  have hm : 0 < m := number_pos hvmin.1
  have hu : 0 < u := number_pos hxs.1
  have hn : 0 < n := hw.1.pos
  have hnodd : Odd n :=
    odd_number_of_factors fun x hx => (List.mem_append.mp hx).elim
      (odd_of_fits hmatch.1 (fun s hs => (hslots s hs).1) x)
      (odd_of_residue_tail hmatch.2.1 x)
  obtain ⟨hcover, hnd, hseed⟩ := prefixCoverFromData hvmin hdata hpreT hC hG hlow hknown
  have hTm : (∑ d ∈ m.properDivisors, d) = T := properSum_of_validCoordinates hvmin
  have hdense : DenseLowSums m.properDivisors C G := (lowDensityOk_sound hnd hlow).mono hseed
  obtain ⟨extra, hExtra, hEq, hprimes⟩ := residue_number_of_fits_mul hmatch.1
  change u = m * extra at hEq
  have hmu : m ∣ u := ⟨extra, hEq⟩
  have hsub := properDivisors_subset_of_dvd hu hmu
  have hTu := properSum_of_validCoordinates hxs
  have hleT : T ≤ divisorSum xs - u := hTm ▸ hTu ▸ Finset.sum_le_sum_of_subset hsub
  have hratio' : u ≤ 2 * (divisorSum xs - u) :=
    hTu ▸ properSum_ratio_of_dvd hm hu hmu hTm.symm hratio
  have hcofactor (q : ℕ) (hp : q.Prime) (hd : q ∣ extra) :
      q ∣ m ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] m).divisors, d) + 1 := by
    obtain ⟨s, hs, hfix, hp'⟩ := hprimes q hp hd
    obtain ⟨he, hbudget⟩ := (hslots s hs).2.resolve_left (by simp [hfix])
    have hsm : (q, s.exponent) ∈ b.minimum := by
      exact List.mem_map.mpr ⟨s, hs, by simp [Slot.minimum, hp']⟩
    let rest := b.minimum.erase (q, s.exponent)
    obtain ⟨hrest, hq, hnot, hnumber⟩ := erase_coordinate hvmin hsm
    have hrest' : PrimeCoordinates rest := hrest
    have hnot' : ¬ q ∣ number rest := hnot
    change m = number rest * q ^ s.exponent at hnumber
    have hc : ordCompl[q] m = number rest := by
      rw [hnumber, Nat.mul_comm, Nat.ordCompl_pow_mul_of_not_dvd _ hq hnot']
    constructor
    · rw [hnumber]
      exact dvd_mul_of_dvd_right (dvd_pow_self q he.ne') _
    · rw [hc, ← divisorSum_eq hrest']
      simpa only [Slot.minimum, hp'] using hbudget
  have hcoverU : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C) := by
    rw [hEq]
    exact cover_mul_existing_prime_factors hm hExtra hG (hTm.symm ▸ hCT)
      (hTm.symm ▸ hcover) hdense hcofactor
  have htail : knownTailLiftOk C G xs ys = true :=
    freshSizeLiftOk_sound hP hmatch.2.1 (tailPrimeFloor_correct hodd hmatch.2.1 _)
      (by rw [tailPrimeFloor_length, hmatch.2.2]) hsize (Nat.le_of_dvd hu hmu) hleT
      (hCT.trans hleT) hratio' hfresh
  have hfull := knownTailLiftOk_sound hv hC hG (hTu.symm ▸ hCT.trans hleT)
    (hdense.mono hsub) hcoverU htail
  have heqN : n = m * (extra * number ys) := by
    change number (xs ++ ys) = _
    rw [number_append]
    change u * number ys = _
    rw [hEq, Nat.mul_assoc]
  have hdivN : m ∣ n := ⟨_, heqN⟩
  have hCN : C ≤ n := hCm.trans (Nat.le_of_dvd hn hdivN)
  have hsubN := properDivisors_subset_of_dvd hn hdivN
  let total := ∑ d ∈ n.properDivisors, d
  let E := total - n
  have ha : n < total := hw.1
  have hE : 0 < E := Nat.sub_pos_of_lt ha
  have hσ : divisorSum (xs ++ ys) = 2 * n + E := by
    rw [divisorSum_eq hv, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change total + n = _
    dsimp only [E]
    omega
  have hfixed : S ∣ 2 * n + E := by
    rw [← hσ, divisorSum_append]
    exact dvd_mul_of_dvd_left (fixedPowerSum_prod_dvd hmatch.1) _
  have hM : Nat.gcd S (2 * m) ∣ E := by
    have h1 := (Nat.gcd_dvd_left S (2 * m)).trans hfixed
    have h2 : Nat.gcd S (2 * m) ∣ 2 * n := by
      rw [heqN, ← Nat.mul_assoc]
      exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
    simpa using Nat.dvd_sub h1 h2
  have hAttained : HasSubsetSum n.properDivisors E := by
    by_cases hEC : E < C
    · by_cases hb : (subsetBits data.seed).testBit E = true
      · obtain ⟨ds, hds, hs⟩ := testBit_subsetBits hnd hb
        exact ⟨ds, hds.trans (hseed.trans hsubN), hs⟩
      · have hhole := mem_cofactorHoles hE hEC hM (odd_excess_mod_four hnodd hfixed)
          (Bool.eq_false_of_not_eq_true hb)
        let t := extra * number ys
        have hL : floors.prod ≤ t :=
          (tailPrimeFloor_product_le hodd hmatch.2.1 hmatch.2.2.ge).trans
            (Nat.le_mul_of_pos_left _ hExtra)
        have hH : t ≤ (B - 1) / m := by
          apply (Nat.le_div_iff_mul_le hm).mpr
          change n < B at hsize
          have hle : n ≤ B - 1 := by omega
          rwa [heqN, Nat.mul_comm] at hle
        have hselected : S ∣ 2 * m * t + E := by
          rw [Nat.mul_assoc, ← heqN]
          exact hfixed
        exact (cofactorResiduesOk_excludes hS hL hH hresidue E hhole hselected).elim
    · change Covered n.properDivisors C (total - C) at hfull
      exact hfull E (by omega) (by dsimp only [E]; omega)
  obtain ⟨ds, hds, hs⟩ := hAttained
  apply hw.2
  refine ⟨hn, n.properDivisors \ ds, Finset.sdiff_subset, ?_⟩
  have hsum := Finset.sum_sdiff (f := fun d : ℕ => d) hds
  change _ + _ = total at hsum
  dsimp only [E] at hs
  omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readCofactorPalette {B : ℕ} (fallback : BoundedBranchPruning B)
    (b : Box) (data : List ℕ) : Option (Bool × List ℕ) :=
  match data with
  | 137 :: 0 :: tail => do
    let (k, tail) ← readVarNat 64 tail
    let (G, tail) ← readVarNat 64 tail
    let (ceilings, tail) ← readNatList b.remaining tail
    let (residues, tail) ← readLengthPrefixed tail
    if cofactorPaletteOk B b G k ceilings residues then some (true, tail) else none
  | _ => fallback.verify b data

def cofactorPalettePruning {B : ℕ} (fallback : BoundedBranchPruning B) :
    BoundedBranchPruning B where
  verify := readCofactorPalette fallback
  sound := by
    intro b data tail h
    unfold readCofactorPalette at h
    split at h
    · obtain ⟨⟨k, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨G, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨ceilings, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨residues, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · exact cofactorPaletteOk_closes ‹_›
      · contradiction
    · exact fallback.sound h

theorem checkCofactorPaletteBlock_closes {B : ℕ} {b : Box} {cuts : List Box}
    (fallback : BoundedBranchPruning B) (hcuts : ClosedBelowCuts B cuts)
    (fuel count value : ℕ) (hlo : 1 < b.next) (hodd : Odd b.next)
    (hc : checkBoundedBlockWithPruning fangOddSplit true B
      (cofactorPalettePruning (boundedTailPalettePruning
        (dropLastTailMeanPruning (tailMeanPruning (sharedExponentPruning fallback)))))
      fuel b cuts count value = true) : b.ClosedBelow B :=
  checkBoundedBlockWithPruning_closes hcuts fuel count value hlo hodd hc

end OddWeirdSubproblems
namespace OddWeirdSubproblems

private theorem oddPrimesBelowThirtyThree {p : ℕ} (hp : p.Prime) (hlt : p < 33)
    (h2 : p ≠ 2) :
    p ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by
  have checked : ∀ i : Fin 33, i.val.Prime → i.val ≠ 2 →
      i.val ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by decide
  exact checked ⟨p, hlt⟩ hp h2

theorem fangSupportPrefix_of_divisibility {n next : ℕ} {ps : List ℕ}
    (ho : Odd n) (hnext : next ≤ 33)
    (hvalid : ps.all (fun p => decide (p.Prime ∧ 3 ≤ p ∧ p < next)) = true)
    (hdiv : ∀ p ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ),
      p < next → (p ∣ n ↔ p ∈ ps)) :
    n.primeFactors.filter (· < next) = ps.toFinset := by
  ext p
  rw [Finset.mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨hmem, hlt⟩
    have hp := Nat.prime_of_mem_primeFactors hmem
    have hd := Nat.dvd_of_mem_primeFactors hmem
    have h2' : p ≠ 2 := fun e => ho.not_two_dvd_nat (e ▸ hd)
    exact (hdiv p (oddPrimesBelowThirtyThree hp (hlt.trans_le hnext) h2') hlt).mp hd
  · intro hmem
    obtain ⟨hp, h3, hlt⟩ := of_decide_eq_true (List.all_eq_true.mp hvalid p hmem)
    have hp' := oddPrimesBelowThirtyThree hp (hlt.trans_le hnext) (by omega)
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp, (hdiv p hp' hlt).mpr hmem, ho.pos.ne'⟩, hlt⟩

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem pseudoperfect_of_fangSpecifiedPrefix {n next remaining : ℕ} {ss : List Slot}
    (root : Box.ClosedBelow ⟨ss, next, remaining⟩ (10 ^ 21))
    (hn : n < 10 ^ 21) (ho : Odd n) (ha : n.Abundant)
    (hproper : ∀ d ∈ n.properDivisors, d.Deficient)
    (hfits : ∀ s ∈ ss, Slot.Fits s (s.prime, n.factorization s.prime)) (hnext : 2 < next)
    (hcard : n.primeFactors.card = ss.length + remaining)
    (hsorted : (ss.map Slot.prime).Pairwise (· < ·))
    (hprefix : n.primeFactors.filter (· < next) = (ss.map Slot.prime).toFinset) :
    n.Pseudoperfect := by
  let tailPrimes := n.primeFactors.filter (next ≤ ·)
  have memSmall (p : ℕ) : p ∈ ss.map Slot.prime ↔ p ∈ n.primeFactors ∧ p < next := by
    rw [← List.mem_toFinset, ← hprefix, Finset.mem_filter]
  have memLarge (p : ℕ) : p ∈ tailPrimes.sort ↔ p ∈ n.primeFactors ∧ next ≤ p := by
    simp only [tailPrimes, Finset.mem_sort, Finset.mem_filter]
  have hsort : n.primeFactors.sort = (ss.map Slot.prime) ++ tailPrimes.sort := by
    apply n.primeFactors.sortedLT_sort.pairwise.eq_of_mem_iff
    · refine List.pairwise_append.mpr ⟨hsorted, tailPrimes.sortedLT_sort.pairwise, ?_⟩
      intro p hp q hq
      exact ((memSmall p).mp hp).2.trans_le ((memLarge q).mp hq).2
    · intro p
      rw [Finset.mem_sort, List.mem_append, memSmall, memLarge]
      constructor
      · intro hp
        by_cases hlt : p < next
        · exact Or.inl ⟨hp, hlt⟩
        · exact Or.inr ⟨hp, Nat.le_of_not_gt hlt⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  let xs : Coordinates := ss.map (fun s => (s.prime, n.factorization s.prime))
  let ys : Coordinates := tailPrimes.sort.map (fun p => (p, n.factorization p))
  have hcoords : primeCoordinates n = xs ++ ys := by
    simp only [primeCoordinates, hsort, List.map_append, List.map_map, Function.comp_def, xs, ys]
  have hvalid : PrimeCoordinates (xs ++ ys) := by
    rw [← hcoords]
    exact ⟨fun x hx => (primeCoordinates_prime_pos hx).1, primeCoordinates_pairwise n⟩
  have hslots : List.Forall₂ Slot.Fits ss xs := by
    change List.Forall₂ Slot.Fits ss (ss.map fun s => (s.prime, n.factorization s.prime))
    rw [List.forall₂_map_right_iff, List.forall₂_same]
    exact hfits
  have htail : TailFits next ys := by
    apply tailFits_of_sorted hnext _ _ (List.pairwise_append.mp hvalid.2).2.1
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact ((memLarge p).mp hp).2
    · intro x hx
      have hmem : x ∈ primeCoordinates n := hcoords.symm ▸ List.mem_append_right xs hx
      exact ⟨(primeCoordinates_prime_pos hmem).1, primeCoordinates_odd ho hmem,
        (primeCoordinates_prime_pos hmem).2⟩
  have hlength : ys.length = remaining := by
    have hlen := primeCoordinates_length n
    rw [hcoords, List.length_append, hcard] at hlen
    have hxs : xs.length = ss.length := by simp [xs]
    omega
  have hnumber : number (xs ++ ys) = n := by
    rw [← hcoords]
    exact primeCoordinates_prod ho.pos.ne'
  by_contra hno
  exact root xs ys ⟨hslots, htail, hlength⟩ hvalid (hnumber.symm ▸ hn)
    (hnumber.symm ▸ ⟨ha, hno⟩) (hnumber.symm ▸ hproper)

end OddWeirdSubproblems

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1
-- Credit: @willdannemann-code
-- Certificate generated with a replay generator for the OddWeirdSubproblems interpreter
-- (library reused from the accepted proof Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H4).

namespace OddWeirdSubproblems

def closesDef (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) : Prop :=
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

def tupleSlot (t : ℕ × ℕ × Bool) : Slot := ⟨t.1, t.2.1, t.2.2⟩

theorem tailFits_iff_foldr (ys : Coordinates) (p : ℕ) :
    TailFits p ys ↔ ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) p := by
  induction ys generalizing p with
  | nil => simp [TailFits]
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    simp only [TailFits, List.foldr_cons]
    rw [ih]

theorem forall₂_tupleSlot (slots : List (ℕ × ℕ × Bool)) (xs : Coordinates) :
    List.Forall₂ Slot.Fits (slots.map tupleSlot) xs ↔ List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs := by
  rw [List.forall₂_map_left_iff]
  rfl

theorem closes_of_closedBelow {slots : List (ℕ × ℕ × Bool)} {next remaining bound : ℕ}
    (h : (⟨slots.map tupleSlot, next, remaining⟩ : Box).ClosedBelow bound) :
    closesDef slots next remaining bound := by
  intro xs ys ⟨hf, ht, hl⟩ hv n hlt hw hp
  exact h xs ys ⟨(forall₂_tupleSlot slots xs).mpr hf, (tailFits_iff_foldr ys next).mpr ht, hl⟩ hv hlt hw hp

theorem closedBelow_of_closes {slots : List (ℕ × ℕ × Bool)} {next remaining bound : ℕ}
    (h : closesDef slots next remaining bound) :
    (⟨slots.map tupleSlot, next, remaining⟩ : Box).ClosedBelow bound := by
  intro xs ys ⟨hf, ht, hl⟩ hv hlt hw hp
  exact h xs ys ⟨(forall₂_tupleSlot slots xs).mp hf, (tailFits_iff_foldr ys next).mp ht, hl⟩ hv hlt hw hp

end OddWeirdSubproblems

open OddWeirdSubproblems

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h
  obtain ⟨c1, c2⟩ := h
  have hc1 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩],29,3⟩ : Box).ClosedBelow (10 ^ 21) := closedBelow_of_closes (slots := [(3, 1, true), (5, 2, false), (13, 1, false), (19, 1, false), (23, 1, false)]) c1
  have hc2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩],39,3⟩ : Box).ClosedBelow (10 ^ 21) := closedBelow_of_closes (slots := [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false)]) c2
  have blk0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,1,true⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 471 0x3e94b2b8a9fe8501028386af8ac4ff9e8605c1bfd1f6c9c1f20704008904b98a829dbdd70106838ffda2ab8c9c10b48aeaf8dfbc0704008900000407000033d7cdfbdf0135b0f8c3e8a40191b0eeb0b40704008900003c93ded5013cfbf5b6a0b40704008900005f0201000001c7cbc0dd014d92b5c4e5b50704008900000000000199eeeebd015f9cacd49bd50704008904070080000000000000000000000000000000000000006302000004076204610203000000005f0201000003be87db0110a6d0f0b5a3ffa307040089040700800000040700800000040700800000000004074f040100000000000004074d0401000000000407450401000004070080000000000407430401000000000000000000000000000000005b02000004075a0435020300004b02000004074a043b02030000000004074104010000000000000000000000000000000004070697f58dbe8a8f010bc4cbdff5e3e6c21bee8df1a8c384070400890000158bad9c9bc1011fb5adcedfedc84beffa9ee4fd07040089000051f5abf2ef0155c7e3daa9d001ced1ca93ff07040089000004070000450200000407440402000004070080000000000407430401000000000000000000000407410401000000000000000000000000000003d400
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨41,1,false⟩],43,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 558 0x71bf8adcdcf5c70101aa9be9b19a92beeb03fad8e3b09e99950704008938e5918ad1df010493b4c2e1b4869a0cadefd8cbd0b407040089000011f8fdbda9b7010cfb84e082f59b26cac3dcaca50704008900002788bab8cf0128bbb7b3d5ca78b9ecaec407040089000001968acfdf012cc2effdc4fd0704008900000000000185fe9ac70134fce0c98b830704008900006b020100000000007aa9eabf0152debaf882c2070400890407008000000000001a99e5af0158abd5f5d19b070400890000470201000000000000000000000000000000000000000000000407018f04010000000000000407018504010000000004076f0401000000006b02000004076a046502030000000004075504010000000004074b04010000040700800000000004074904010000490200000407480402000000004702000004074604020000000000000000000000000000000000000000018502000004070184047f0203000000007d02000004077c044302010004073e042f0205000069020000040768040200000000650200000407640435020300000886bf01139793befadaac9d0704008904070080000004070080000004070080000004070080000000000407530401000000000000040751040100000d8c9f0124adf1b590e294bd07040089040700800000040700000407008000000407008000000000470200000407460402000000000407450401000004070080000000000407430401000000000000000000000000000000000000000004ab00
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨37,2,false⟩],39,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 459 0x6d487a6c3a2da8f0116ffc3e4fdd9c5ddd347e5c792d6bd82960704008903859dde8cb8b70102939bdff6e5f9fd06db9ba8ae98dc070400890407060004070facd593dd011ca3e0dec2b50704008919c4a6ba91011ee58cc2b9ad0704008918e9e6ed830122c78e98abe0070400890b97effaed0126a98fee9e93070400890ececee38b0127c9e5e099cf070400891f93e1bff5012babe7b68c82070400892580e0c4e9012ded939a82f907040089000000000000000000000000000000000000000000000000000000000407060002c1020000040702c0040200000000028f0200000407028e0401e30203000001eb020000040701ea040200000407008000000000040701e904010000000001d1020000040701d00402000000000407019f040100000000019502000004070194040189020300007302000004077204710203000000006f02000004076e046702030000000004075b040100002cb9970133a58f8abffffc07040089040700800000040700000000040759040100000000000004075704010000040701f38ea7015dd8898e89d2fe070400890407008000000407008000000000000000000000000000000000000000000000000000000000000000000407060003c800
      (by decide) ⟨19, rfl⟩ (by decide +kernel)
  have blk3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨31,2,false⟩],45,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 545 0x5f3e4eabca7feaf0106bcb9d8c8a8aea8bd11d09ab2c7d5b4bf070400890407000058ffbdbaeeef016eac96fe83b8b402acc1ecf2baa4070400890000040700000b839bc381010fab968faecf0704008905b9c8c7d301119baae3b8eb0704008910f0e2ee9d01138bbfb7c3880704008901f592f0db0113dbc6a8f191070400890794f7a2a50115cbdafcfbad0704008900000009ba98e8b70117bbefd185ca0704008911d884aba10119ac84a58fe6070400890c9db8f5b5011acc9287ebf907040089000000000000000000000000000000000000000000000000000000000000000000000407000001c0c6af010cfab0a4adfbf607040089000008bf0201000000000000040708b304010000000005d9020000040705d80403a5020300000000040702a7040100000000028d0200000407028c040200000000040701bb04010000000001b3020000040701b20402000047b4bf0124b2e5d4a086e60704008904070407070004070700000004070187040100000407008000000000040701830401000077020000040776046b0203000075020000040774040200000407008000000000040771040100006ab5af0165ce82bde8e4f60704008904070080000004070080000000006702000004076604610203000069c5ff017bd3a4d3dcb9ef07040089040700000407000000006102000004076004590203000000000000000000000000000000000000000000000000000000000000000000000000049e00
      (by decide) ⟨22, rfl⟩ (by decide +kernel)
  have blk4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 497 0x77cd97998695c101018b8aa292adffe1fb02fae2e2b7b997e107040089040700000bdcffc0bdb90109d0b1fed195b31a9ca68ccfa9070400890000058aa1be9d011df5bf85e7d10704008921c88984e70121c9e88683ac0704008923f0ce9dc901259e91869f870704008912d8dac3cf0126ba9edbd2fb070400890000000000000000000000000000000073020000040772040200005b02000004075a045902030000000004074d040100004b02000004074a040200000000000000000000000000000000000002abbcbb010d8fcfa4f7e4fa0704008904070000040700800000000004077104010000040700800000000004076b0401000057020000040756044f020300004b02000004074a0443020300004902000004074804020000040700800000000004074704010000000000000000000000000000000000000197f2a9b3cedde901028aa9839099f6adf20583989aefcad7d9070400897deedbc3e70105d5a698ed99f2af0dd7d4ffd2ccf507040089000007d3a3a9bda9010fb7a3f792bdad25a2bed085f0070400890000040700004d02000004074c0402000045020000040744040200000000430201000000000000000000000000000004074b0401000004070080000000000407490401000041020000040740040200000000000000000000000000000000000003ee00
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩,⟨41,2,false⟩],43,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 410 0x258189fc93ef8bd1011ed9d1cca5b9e5abde5bb1c3a1ceded1a4070400895eacccaed7f9d9015fec91bc9d9ef6d3029da78da7b0aca90704008900001ffde9bac9a10102ab9cc383c8f5ae06fadaee9cbe9407040089000008fccbf79bc90107a694aed3a7a315dce0abce990704008900000dd49faff9010883e0aff0b2fc07040089000001b1020100000eabde8edf0119ffb3acffc60704008915f8efdacd011d96abc7ceb3070400890bb6aee2c30120ada3e29da00704008909b99a87c50121b4f6c0b7c40704008916db828cbb0124cbeedb86b107040089000000000000000000000000000000000000000000004fb08781011988c0b488c10704008900000000040701af0401000062e9fcf9011de9d1bf95ce07040089040700800000000004070183040100004697aca10125decb98ecb8070400890000650200000407640461020300005502000004075404530203000051020000040750044f0203000061a7b5f1013be9a7bef0c80704008900004902000004074804470203000000000000000000000000000000000000000000000000039700
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩],37,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk4 (.cons blk5 (.nil)))
      400 496 0x2e868be5a685810131d1cafeaf96bebc019afbcaf1c59dc1070400890407060005f897ebf8990104d286e99ba3ed0ebecdbf8da007040089040706000da0d9d90105feeefcf48af707040089000005f9020000040705f804049d02030000000000000407048f040100000395020000040703940402d10203000000000000040702cd0401000045cf8fbf0108fbed9fb2ebbd07040089000001df020000040701de0401d302030000000001cb020000040701ca0401b30203000048d49df9011ef3c09cdd8907040089040700800000000004070189040100004594c0f9012692c3dedfa907040089040700800000000004076d040100003abee3c90128dd9ba0f0d00704008904070080000000000407670401000004072cedcba10136f598b6c3a6070400890407008000000000040753040100004cf6ee81013a80f2fd86a10704008904070700000000000000000000000000000000000000000000000000000000000000040706000407060001af020000040701ae0401a302030000000000000407019f040100000000040701810401000000007b02000004077a0465020300006302000004076204610203000000005f02000004075e04530203000051020000040750044702030000000004074d0401000000000000000000000000000000000000000000000000000003ed00
      (by decide) ⟨18, rfl⟩ (by decide +kernel)
  have blk7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩,⟨31,1,false⟩],47,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 631 0x40715f296a0f7e4890116b8c593a4a78bd23699baa9def6b90704008900000407000002b3bda3abe90102fecdd5d19fa4079c8483f99e070400890000040700000000040704fb0401000000000489020000040704880402db02030000029d0200000407029c04020000040700800000000004070287040100000bfeecf90106c896e7cdebf8ae07040089040704070700040707001fd180cb0112998ab598c1aa07040089040700000000040701b304010000000001ad020000040701ac0401950203000000000407019b040100000407008000000000040701970401000000000407018f04010000040775020000040774046b020300001acaefe1012aaa9fc9fec89d0704008904070080000000006b02000004076a046102030000000000000000000000000000000000000000000000000000000000000000000000000000000004074299040100000000000004073da7047a7725092e6a250f4b010a05010004071ed304030000040700800000000004070dd90406ed020100040706ec0403a5020400000000040703830401000000000000040702d5040100000000040701dd04010000000001d1020000040701d00402000004070080040700800407070004070407070004070700019902000004070198040195020300000000000004070193040100000187020000040701860402000004070080000000000407018304010000018102000004070180047f020300000000000004077d040100000407690200000407680459020300006bcc970179a3fe91939dea070400890407008000000407008000000000610201000000000000000000000000000000000000000000000000000000000000000000000000000004f400
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,3,true⟩],41,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 699 0x18b0c70135e39edbb592f8d901a089d2bfdfd983070400890183ce86bffadf0101a7f191e5aafeac03f3dfd5daa6c607040089000002e68197d8b701048c8fffbea7890c9897e6d49307040089000006d391b3ed010db2cff9bddc070400890dbd84dae1010ecaead6f0ef07040089040702fea0fcfd011293baef8aa8070400890ab1909bfb0112dfc89de3f10704008905d0f9b5850114c3f0a9f0cd070400890000000000000000000000000000000000000000000001b10201000000000000040701a1040100000183020100000000000004077b04010000040703d7eacd010c849ea89dbefc07040089040700800000000004075304010000000000000407510401000018a08ddb010da4a5cabc96da0704008904070000000004074f04010000000000000016de85a50111c697e494ee8907040089040700800000000047020100000000000000000000000000000000000000000000000010dccd014ab3d7f3ec8dc2e901cad0ecd6dcf0fc070400890289a9fdadc9ef0101ddbdca8b84a38f04db97aec496b607040089000005d4fcb190a5010593a5b2b9d2810e83c2b7d8e40704008900001398f7f4f9011080cddfd0d70704008904070ac2f7f8b50113f5d5ddd8b0070400890ce889cb830114c9978884a90704008900000000000000000000000000000000730200000407720402000000006d02000004076c0402000004074b0201000011d88db9010df39dfceaf78507040089040700000000040749040100000407008000000000000000000000000000000000000000000050cecde1c2c1b1010182acc9bba9d0e0f302bae6e8fbfaa3c40704008901d1a08cb7b4ff0102e2feebb69e839206d9ab8ad7c19407040089000004070000040712a18dc1ad0117d9d086bfd30704008900000000000000000000040700000407410401000000000000000000000000000000000000000005b800
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,3,true⟩,⟨31,1,false⟩],47,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 484 0x1a592e10110d3cabbe0b4bbf1289bfca685e8ef0704008926f8f5b5e5bf0144e1afa2b8ffc001a68891c78eaf07040089000004070000040704fefba48d010ac68bbffbe1070400890992f7efeb010af2a9c294a60704008909f3b8a195010bf783c8ddf40704008901a9f7c789010ccfbfcd8efe0704008907bffcbe87010cfbddcfa7c3070400890a819ef6df0108d2cfc4809ac60704008900007f0201000005fb8592a5010ed8f3daa29b070400890a87d18697010fddcde0ebea0704008900000000000000000000000000000000000000000000000000000000000000000000000019cdb58f0104db96d6b1c9df07040089000001a083020000040701a08204508302010004075081043dad020500000000000004070ff104010000040701e1020000040701e00401df020300000407008000000000040701d3040100001edfdd910104ee9985f7cdaaad0704008904070407070004070700019b0201000004070080000000000407019504010000018502000004070184040200000000040701810401000000007f0201000073020000040772040200000000710201000000000407690401000063020000040762040200000000610201000000000000000000000000000000000000000000000000000000000000000000000000000003e100
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,4,true⟩],41,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 431 0x4ddd999011e95add6cf8bd0f859e6a2e18c96ce070400896ff1c7f6aee1015e96fae2dee7890298acc3e4b7ef07040089000050ba95d8c90102a681f2ea99c806eb9abe80be070400890000098ac291930107c0dfc4a9d90704008903a5a8a4df01089683f0e58f0704008909a6e79f8d010995fab3bea10704008909e0b1ff990104d8b6ffa395dc07040089000000000007ca8ba7c5010ac0c38cb58d0704008906dfd08efb010bc0b9cf8e9f070400890000000000000000000000000000000000000000000008f8fae30176bbe9dfd5dcd802c2d19da2c0c00704008901cdf0bae1c10102e0d1d883dcd207c0b095eee607040089000009b6f68ba50108c6cdced8c00704008905f6fdbaff0109ccbbd987a6070400890792eba6b1010ad2a9e3b68d070400890999eeeba7010afef991c5da070400890000000000000000000000000000000011c6d9d70101addc96bce0a1ff03a3c6bb8df2850704008944f8d6b6f90103d98cf5959bdd08f6cad4f6e007040089000006c3abaabb010ab9bea499b1070400890687e7f2b5010bcb9bbdf3c20704008900000000000000000000000000000000000003ac00
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,4,false⟩],25,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk10 (.nil))
      400 473 0x2efcb08cd9deef010ad4b2bde9efb199c02c81d0b98becf8ba01c2a1d5eaabbdb6070400890407000015e3f6dec0df0102ca91c4f5c5e7b90ad392ded0d9f82f80d2db87b40704008900000bc6f8a6a9010eada4b1ced48e3ba29aaffaac0285cbf8e9d0070400890000040700000003dcffaaecf10fb1c3b9940706008915b387f9010cadc0f4898ba4bd1debbec8cff4c00704008904070000018bd4faf4f90101d2d18fc3c9a203fcd9d3b1c9070400890000000004befdaae70102a795c4ca9c9a070400890000000004070fff04010000079fe4a38b010785b3f7d18607040089079696b7e50107e7d4d3fded0704008904f1e4c4d3010888b4f2e2900704008902d9efd4ad0108ead5cf8ef80704008904fc9e85810109ac968cd7bd0704008905e4a5e6970105bd90fcad81c50704008900007f0201000004af92fa89010aaf9787e8c70704008903f087b4bd010af0d7c5b18c070400890582b19e9f010bd2f8a1ddf40704008900000000000000000000000000000000000000000000000000000000000000000000000000002c88c9011397c393a7d794b43bf283cbf2c1f90704008902a4809fa3c10101e5ca97beb3a505ccde9dcf98070400890407060004070600000000000000000000000000000003d600
      (by decide) ⟨12, rfl⟩ (by decide +kernel)
  have blk12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩],25,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk0 (.cons blk1 (.cons blk2 (.cons blk3 (.cons blk6 (.cons blk7 (.cons blk8 (.cons blk9 (.cons blk11 (.nil))))))))))
      400 567 0x607000000000990b1b383bb9bc70108f5ec89babff2e5db1bece49184d78bde0704008947e281bcaaaf016ae1b7abe8b8c502cda6e88bf4e407040089040706000387dec4ff010abdd3fbd4820704008906b28a8985010afbfdbfb4cd0704008909abed98d9010bf8d0c6f5e507040089040702d183a195010eeec9ddb9ab070400890ccaea80a3010facf3a199f70704008904070dab858ef10111e4c2f3fcf1070400890bf9abbb9f0112a2ecb7ddbd0704008900000000000000000000000000000000000000000000000000000000000004070600040706000000000000000000000000000000060700000000000000000000000000000607000000000000000011cb020000040711ca0408e9020100040708e5042f0205000004850200000407048404020000000003a5020000040703a40401d3020100040701d204350205000001e5020000040701e4040200000407008000000000040701d3046b020100040769043b02040000019f0200000407019e04020000040700800000000004070197044f02010004074b0403000003d8d9012287f8cbf6ebc9e507040089040700800407070004070407070004070700750200000407740447020300006d02000004076c0402000000006b02000004076a040200006902000004076804020000000067020000040766044f020300005d02000004075c04530203000000000000000000000000000000000000000000000000000000000000000000000000040706000000000000000000000000000000000004b400
      (by decide) ⟨12, rfl⟩ (by decide +kernel)
  have blk13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 710 0x8c7ece0aa85ad01738b85faa9c0a59202b9b6cc919cccf8070400890407000014bda59185c50107fbe3f1e6feaa15d9a38d8ae007040089000015f9a7a0d90118e0dbfde3c00704008910c4a1c3db011be49faebc91070400890b95b6c595011ee7e2df94e20704008910b3b0f4a3011fe8f99a87d2070400890ef7b0acdd0122ecbccae0a3070400890000000000000000000000000000000000000000018aa6e9fd011b8abf85f583070400890000000004077d0401000001aba592c50122a2a1f7dae90704008904070080000000000407610401000001d79ea8a5012aa697a3c58907040089000053020000040752044f0203000003b5fedcb5012d94ed94b0cb0704008900004f02010000019a91d1f50136a8fb8dcbb9070400890000470201000000000000000000000000000000000000000000000000040775040100005d02000004075c044f02030000510200000407500402000000004f02000004074e044302030000000004074b040100000000000000000000000000000000000001f7fbc794a39a950101dcb091f490cdaaef04949da8eac9f4d0070400890ed891a5bec2db0104d89695c499f3d60ba9bce4a790c807040089000022f287bad7b5010ce2c1e8da95f41eebc0e2a6f907040089000004070000018acaf8fd0128e2f297d6e807040089000000000407510401000003f3c5e39d0132a9f0e8b38807040089000047020100000407000000000000000000000000510200000407500402000000004f02000004074e044302030000450200000407440402000008ac9dab01219abad3f8c7f8070400890407008000000407000000004302010000000000000000000000000000008445bbb88096850116efa8aae9b6e631cee4c2efbb07040089000026898cc28901379ddee1e09877e9def8ec070400890000778cb8e5013fd6eda8b9db07040089000000000000000000000000000000000000000005c300
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨41,1,false⟩],43,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 565 0x1995c5014fa7d1a3ddb2a4f201ec8ae9829680e0070400890aefe3bdebbbcd0101f7ccf4b0f1cf8705e185d7bb99c507040089000004bac2efced5010684ffdbc19b8211fd8290b39007040089000019deadd8d70113e0e2a49c9707040089349c84b1f30115c1a0f4b0a7070400894aa3b0c5c9011891feeccebe070400896e8faeb687011ae2dce4ecd507040089289dff97e1011bd2fc8cf6dd0704008920cdf2f79f011ea3da8594f4070400891cefe6d1fb01208498d5a98307040089000000000000000000000000000000000000000000000000000002e2a2c08d0114deeece93d80704008900000000040701cd040100006ad3e2850118d6f39aa3bb0704008900000000040701930401000002bde49eb9010cf78892f8f3fc07040089040700800000000004077104010000040700800000000004076d040100005b02000004075a04590203000057020000040756045302030000000004074d040100002386dfb50137bef99cfcb0070400890000000000000000000000000000000000000000000000000000000001cb020000040701ca0401bf0203000000000000040701b704010000019102000004070190040189020300000000000004070187040100006b02000004076a0402000000006702000004076604530203000057020000040756044702030000550200000407540402000000005302000004075204020000000004074b040100000407008000000000040749040100000000000000000000000000000000000000000000000004b200
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨31,1,false⟩],49,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 693 0x407438fb2d1e6abb50112c8f7d8afffafcf2cecc2effffeb00704008900000407000002a88ccacab50102bccc92a9fafd05fccdd0becb070400890000040700003bc0ce890107c1d4a4f58cf507040089040700800000000004070aa90401000000000789020000040707880403df020300000198e283bd0116b2eba49a8307040089000002cf020000040702ce0401fb02030000018ed3ba8d0117f5839ab1d807040089040707000000040701c90401000001d9e6a8c501209fb6faeee907040089000001ad020000040701ac0401950203000001eb81b7e5012287e6f8899b0704008900000000040701a1040100007c969bd50127e78ef6db900704008904070080000000000407018b040100000181020000040701800402000075020000040774046b02030000000004076904010000000000000000000000000000000000000000000000000000000000000000000000000000000000000407008000000407008000000000040704b90401000000000000040704b70401000000000000040703d90401ef020100040701ec0403000007d6a19b0113cdf79799e39a0704008904070080000004070080000000000407028d04010000000001fb020000040701fa040200000407008004070080040707000407040707000407070004e0e7fb0120bce597a8acba07040089040700800000040700000000040701ad040100000407008000000000040701a7040100000296aecb0128f0f9c9c59ed8070400890407008000000407008000000000040701970401000000000000040701930401000000000407018f0401000004070080000000000407018b040100007b02000004077a046102030000000004077304010000040700800000000004077104010000690200000407680461020300000000000000000000000000000000000000000000000000000000000000000000000005b200
      (by decide) ⟨24, rfl⟩ (by decide +kernel)
  have blk16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,2,true⟩,⟨23,2,true⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 649 0x5ca83d9013de4e7f3f8d991cc01a8a2f29097d7b5070400890396c9d6e489cb0101b7f6c195ace49a03f4f3e2bfcbc707040089000002ab8491c8c10104a3bffe99f2840bd38890f1fd07040089000026a8e3e585010da585d7daf20704008923c6bc87b7010ef58c8cef8207040089358bb2bc910110c592c28391070400892df29c83e701118abfa989ec0704008937b8dbb4d10112dac5de9dfc070400891bdaeac4cd0113e59facabb10704008900000000000000000000000000000000000000000000000001a1020000040701a0040200000407008000000000040701950401000001bc8cbba10112b09c96d78f0704008900006f02000004076e046102030000000004075b0401000001dfbbd885010bc5b4dae7edc40704008904070000000004075904010000000000000407570401000001d7aedff1011d90d9dae79f070400890000000004074d040100004b02000004074a0402000004070080000000000000000000000000000000000000000000000000000003a7979186e4a7dd016c9fd096b2de9cfe0285b6d2c4ca9db5070400890ad7d281adb89b0102a6e6bcacd4ead305c7fca7bdfd8907040089000004070000399fa4a18301118abcb4978529a0c4cdce070400890000000004075b04010000018cbfe4a50118d994819ead0704008900004f02000004074e0447020300004b02000004074a0443020300000000000000000000000000000596ae9301048ffce5efd0abfe08f9b7fbb18bbe070400890a85aaf5a3df0109fb8dfaa9a8a515ceaba5caab07040089000043b4a5c68b011887bbdddaf83498f09dd107040089000001a996d5df011bdbd6dd9aeb070400890000430200000407420402000000000000000000000000000000000000058600
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,2,true⟩,⟨23,2,true⟩,⟨41,1,false⟩],43,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 452 0x3a9e6bb012cd486e3c9d199c80184f79d8dcfa49a070400890184c4ca87d8a301018bb59ebea6a7f5039f80dae092d707040089000005f48bf9cbeb0103b39ff69bf3980a8fd092c18a070400890000078ee59ef9010b8fd9e7e795070400891d88e4efad010c8e8ceef9ea070400892de498a7c7010dcbd9b9d5ea07040089379fc780f1010f89a684b1e90704008920aa93ccbf010fc8bfc7fb940704008949c29ce2a90111868c92d7940704008924a7c9a2a5011284bf99e9e9070400890ab59f8ceb0112c3d8ddb393070400890000000000000000000000000000000000000000000000000000000001b7cebf93010bd4ffa2c6e20704008900000000040702910401000001c3020000040701c2040200000407008000000000040701b3040100006cc184e70107a2e0d2feccde070400890407008000000000040701830401000000007f02000004077e0467020300000000040769040100000000670200000407660459020300000000040763040100000000610200000407600453020300000000040755040100005102000004075004020000040700800000000004074f04010000000000000000000000000000000000000000000000000000000003c100
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,2,true⟩,⟨23,2,true⟩,⟨31,1,false⟩],53,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 601 0x1c5c5ad010fb2b7df9ef394b321b2ebf5d6c7ea070400890a8eb693888b013fc7feefc7e18e0189f2fbb0f8ee070400890000040700000a8ac8daf90108e180f4b4d0070400890abbebc397010985dececcff070400891ddce183e10109f3f7dd968d0704008915f3c5b7f5010abdb391c6eb070400892386f7d4c3010ae290ebdf9a0704008904070795b292b1010c99e5aed986070400890d87cadf93010d87febda29307040089268a9ec6eb010e9af5a683d0070400890bf8a5d1b7010ee4b0dab4ae0704008920869293d5010f898eb4ccdd0704008929baa88ca9010fd2c9e8fdbc0704008914d69dc4df010ff7a7c395eb070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019dd020000040719dc040cf902010004070cee0403df0205000001a9bab8d50110d2b7b6d2b4070400890407008000000000040703c9040100000192f595bd010484d082d8d9fa8c070400890407040707000407070001fd020000040701fc040200000407008000000000040701ef0401000001c9020000040701c8040195020300005cfaa6bd0119a7f5c1858c07040089000001bb020000040701ba040200000407018f0200000407018e04020000018102000004070180046b020300007302000004077204650203000001afd0e89501308a97b9dcf407040089040700800000000004076d040100000199e0ec9d0131fde8eed09a070400890407070000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d600
      (by decide) ⟨26, rfl⟩ (by decide +kernel)
  have blk19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,2,true⟩,⟨23,3,true⟩],41,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 468 0x1594b2cd014e9cad98f2e0ac01e8ec9bafa8ea0704008902b1eb9c8dd50101f49995d1e0dd05d6f4cca8eb07040089000005b4fab7d701069dede7b7bc0704008904f9fdd0f30106e4d8c180de07040089040704e7cad9870108b998cddcc30704008904c1ca9ee10108dccdfac1940704008903bcddee9f0109c6ee80ef860704008906a2b8c8fb010a8dd8dab8a80704008900000000000000000000000000000000000000000000000000000bba95b5012186fda2c6f28ba35a82d594c99e8b0704008922f18a9c93e70162b2c4a993a899028bfc80f088f507040089000048d3abe3cd0102a4f1e1829cfb069dd3e28bb307040089000002a5f4a1c101078d84e7cda107040089040706d3e5b4dd0108ebb2e7f8ec070400890897f2b29b010990babdaae30704008904f78dbae50109ffd1bdc0c90704008906c492bf99010ac9e0e8a4b70704008900000000000000000000000000000000000000000000000017bfb48b010190a4e58faaf5e602dcbbefb18e980704008901f29693ef85010388f980c2b6e407b58081a0a9070400890000040703c38bdf910109cfe79cb1bf0704008906dfff97c70109f893c2fe8307040089000000000000000000000000040700000000000000000000000003d100
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,2,true⟩,⟨23,3,true⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk19 (.nil))
      400 511 0x1f4dea5010bb695e1f791c1cf18e49597dbb589070400890407000001aa86d7dde50101c2ded9bdcfb403a6bea1cb800704008900000000040704e98fb9810106be95cacef407040089459bbaa3010398e7a5d9f69b070400890407070004b8949aa90107aafcd1d7b9070400890683da86ab0104a79db9a8f88a0704008900000000040701cb0401000005befed3e30107fcc9f6fdee0704008902afd0c1d50108ce979ca4a20704008902fae6f7f9010984cadfe8c50704008901d5d6e0b30109d698858ef90704008900000407730401000006a3a7ef9f010af9b2cfdbe20704008902a99adf8d010b94ccb1bdf307040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015cde7f5010ff7b6c9a9dffea531defed5a7e6f007040089019eeba3b5870101d1c0b89591c307040089798ddab7e30101e48dc8e6e08007040089040701e2d5ec97b701029bf4fadbcbb7070400890e8395c7b10102a59bc384b2d607040089040701b0abb1a6eb0102d3dcacd0b6ef0704008936cbb8b4c50102dd82f4f99e8d070400892b9ee984c30102f8f6cdf3d3e907040089019aa2e6caff01038bc3dec5a2a6070400890000000000000000000000000000000000000000000000000000000000000000000000000407060004070600000000000000000003fc00
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,2,true⟩,⟨23,2,false⟩],25,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk16 (.cons blk17 (.cons blk18 (.cons blk20 (.nil)))))
      400 567 0x40703a1c190c7cc850131a3c3d6ec9fbbbc01cbbbfed689a2ec078288e48992e00704008900004be491d492b30102929ee2b0f1c89808ecacbbb18abd2785f99c96a9070400890000040700000ad5aab2ef014797c6e8ce8602a5f5f2ede20704008906fd97eeed015ab69ce9a8e902b8e8c884ba0704008909b7aa959b0122a1cba9af93906afbcbf7e4a1070400890407060007c5dcb6db010188e9dda2d2c10397a5f1f5f30704008911bbfdecd101019cbf828dd4fe03aa98c78ccc070400890cc2b19fbd0101c08f8ffd86a903cffdf1b9fc070400891688fcadff0101efffcb8a92f40488d5f0fe8507040089000000000000000000000000000000000000000000000000000000038c93b682f90ce3dccab2070600890000000000000007b8dcd2f99c1092f6c7b907060089060706000000000001f5e1b1ce83a5930107b49ad4c082c0af821790a1a3f3c9afef0704008901eccd87dabaf30158d482ffbc86880294e3fceeddd9070400890407060009c79ef8b101098ddfebb694070400892387cfab950109f5a19b87a40704008919a0e6c1e7010b90c3a2c0fd0704008917de9aef81010cabe5a9fad6070400892898d6d7df010cdfc681e39e070400890407338ab6a4cd010ee2a9b8ee880704008935f5bd81cb010f968a90d6d007040089040735b0faa3f1011198edc7e1b90704008900000000000000000000000000000000000000000000000000000000000000000000000004070600040706000000000000000000000000000000000004b400
      (by decide) ⟨12, rfl⟩ (by decide +kernel)
  have blk22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,3,true⟩,⟨23,1,true⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 507 0x3ae3950132eef5e0e28294f1018ac3eeffaeabf4070400890187e1dcfdf087010197b5abf283a1a7039caf9dd4bf9e07040089000003e3e4ed9aad0103c2dda283a4c909cbc28afb9c070400890000089794b3a1010af8bea6f0af0704008902ace88fc701058ba2a5f0a2cc07040089000063020000040762040200000dbfb2dfbd010dcf859befe80704008902da8891bb010e889184dab10704008901ecb5a3c5010fb3b4bf9a8d070400890000000000000000000000000000000000000000000004077704010000000004075d04010000000004075104010000040700800000000004074f040100004d020100000000000000000000000000000000000033f281ebeacd9901598ec5cbfbe8e7eb01d79bf0c3c5ccdc07040089028fd4eee1c4970101f2d8d0c7d79f9a04ca9081ad8efc070400890000040700000ae19eeafb010ece8fe9fca80704008908ead7d9f5011099f2e6f8cb070400890407000000000000000000000000000004075104010000040700800000000004074f0401000000000407450401000028f2d4890104f78dae93b0c8ec07040089040700800000040700000000430201000000000000000000000000000000840187b3e1c5f3010899dbbead99cc11e5acb996820704008900000ba3eefdfd0114c08aaef1f10704008900000000000000000000000000000000000003f800
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,3,true⟩,⟨23,1,true⟩],41,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk22 (.nil))
      400 404 0x728e9f0124e1e0bdb1a8fa916db7e9cec5b5ab0704008942cf8d99f7f70172e39189c2c2a402d5d3dfbd8aae07040089000003a1c487898f0102e6a8fc87e9c108aad0a3f3bb07040089000074bab29f01038a98b5a2f786070400890407008000000000040701d3040100000ae7cfd1c90109fc9bf6e9870704008903bacef0ab010b98a78c8ed3070400890ac28df2c5010cb4b2a1b4a00704008901aef087f3010ce8b5fdebb907040089049d85c98d010e84c1939185070400890ad6a8ace1010eecc8cbffb807040089000000000000000000000000000000000000000000000000000001d102010000000001bd02010000000004070193040100000000018b0200000407018a040189020300006d02000004076c046b0203000000006902000004076804670203000018f8859501089cfab791c9f40704008904070080000000000407590401000000000000040757040100000000040755040100000407008000000000040753040100004b02000004074a04020000000000000000000000000000000000000000000000000000039100
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,3,true⟩,⟨23,1,true⟩,⟨31,1,false⟩],49,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 551 0x63b9c9010bb19efae3e1dde91bbfb09a84a187070400892ae5ecdfecd7012f80ffe3d2bfc871c3cf94f0970704008900000407000005e488969b0106c09db8969a0704008901ae88efaf0103a9d581f1cdbf0704008900000000040702df0401000005b0a9cee30107b998d2a6ee0704008902a8ccf29d010893f585f3ac0704008902e5e1ceb10108d0b2d2fbd60704008903f3b7ffdf0108eed1b9bfeb0704008902f098b6b90109c9aded8ca907040089038aedc0ad010a85ebba94d30704008905929280ef010ae0c7ede192070400890586b7d6d70108ef8ad698b0bc0704008900006b0201000005df85fecb010c9680d4fa8f07040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008e2a5ad0104ccb0b7c48df80704008900000000040704e704010000000003fb020000040703fa0403df020300000000040702970401000000000000040702830401000006b8eef90103a9acc5a49ef9c5070400890407040707000407070001b3020000040701b20402000000000000040701ab04010000019b0200000407019a04020000000001970200000407019604019502030000018f0200000407018e040200007d0201000000000407730401000012dfc9810115b784cdaff5e107040089040700800000000004076b0401000000000000040769040100000000000000000000000000000000000000000000000000000000000000000000000004a400
      (by decide) ⟨24, rfl⟩ (by decide +kernel)
  have blk25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,3,true⟩,⟨23,2,true⟩],41,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 559 0xaeea2890140d08af6db919101c0aff0f39e870704008901a496fbfff10101c9e0a5f4b2d004d8c8a9b3d607040089000005a6dabd8b01059396f08ce10704008906bf909cf70105cdd9d6a8f70704008902fd9aa4950106a5bdefd3990704008902b7ffc2fb0106fda288fdba070400896302000004076204610203000006d38dabb30107f2a7d5b5e70704008902c2c0fbdf0108aceabbd1fd0704008905cfd1f7910108ca8beee08807040089000000000000000000000000000000000000000000000000000000000ddf8d9b0151a5ba85d0a3d001ddb2a0e6bcc80704008918ffc9b7890101f1fdcbccabfa059381cdf0be07040089000004cacdaaad0105ef84ae8af80704008927fada9b0102dda0d1e8ace30704008900007102010000000004075d040100000792d5deff0107c5aebedc82070400890696d184810108a19bfcda980704008905ea8bc8a50108debaa683d20704008900000000000000000000000000000000000000000000000006c8eeef01779ad9a9e6d7c7029ff398f8a3ad0704008901cceff9a4e10102c4d2e5e7bcd5069086e091f807040089000006bdaaf2b3010795d9e4f4f90704008903f5bab9bd0107f9d9ec9afa07040089000004074b0401000000000000000000000000000004fe93850101bda9feb7b7ab8b039adfb796d0f20704008902b2f6d996c90103c99ec8f5ece107dffcf2e7d907040089000005aee084c70108f691cfb8ba0704008900000000000000000000000000000000000004ac00
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,3,true⟩,⟨23,2,false⟩],25,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk25 (.nil))
      400 747 0x37eba3f7efcd870107a8c5fcabbbc6f7f81e9b8481b3bc8c820185aca3adf4ea9e0704008963c9b391d6e10128dc8afca388e5e101a890efaec6bcfd05e68cd5bbe7c107040089000004070000169af984f10109ed92e890b0d628d7a8c2cbe401b3c882a5e8070400890000003ae8ffe3bcbe01f2efbd81f6070600890385eba0a70119fcdbc4c2be933eddc08af4fe0704008919a087d9b9016b83d9ec83b90282be89a497070400890000000001e697d3bf011ca7f0a384a1b558b1c8d4b2d4070400890407060003abd5eaf70124a186dd9ea1ed6bf79cfadff7070400890188febfa08f017187ef9ceff802d0c786cff207040089000002a0c4859f012bbebbe2929ead76b7ded7c4cf0704008955b3afc9b5010181a7f9b7fdff02e095d2f29d07040089000003d8b2cc87013aac8b9485bcea018cf491a4aa8c0704008968a5d4e6c901019ee086bde4a002ffb2ebb6f5070400890000040700000000000000000000000000000000000000000000000000000002c7a5e7f0f90ac7b4f38c0706008915a3e3810109b883aa90d1ba9e14bce6d787f1d807040089040700001fe6eb95c10101a0f28efdc1b902dd86e1cae1070400890000000004f2c4e4d7010280a0f786cf850704008900002f9702000004072f960419e302030000038c8b85ed0105adefe3cca50704008902ff8ce48b0105c4acaef99807040089178585e70103969fa3a7def50704008900000000040701f70401000004d6fda9e90106b4dba7d9d50704008903fbcaeba70106cb97f386c70704008904070000040701910401000004a383dbb70107fefccdeddc070400897502010000000004076f04010000059ffbce8901099ca4dda7fe07040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007bdc4d1010d94f9baa6aad08c298caa80f7d691070400890185e69ad1a901019dc4b5b0b1bd03ebe8a9e1f0070400890407060004070600000000000000000000000000000005e800
      (by decide) ⟨12, rfl⟩ (by decide +kernel)
  have blk27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,4,true⟩,⟨23,1,true⟩],41,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 477 0x4dc8968d011184dfdaf3dbacb532dbc3cd8e83f30704008912bec7adde9501359897b9e8b2d4019eaa9c91a7e20704008900000983809de7dd0101a6869997c5c503eea4a79fa307040089000003ecb8a9af01049ec98390e407040089179bbeedab0104cede95e1e60704008918f9febcf1010596fdf1dba80704008917b2d8a3df0105df9dcdd4eb070400890e8bf588c90105f7a896fdac0704008915bbd296b70106bfc7f2f6ee07040089000000000000000000000000000000000000000000003e96a9ff0142f3fcbc8880f101b69b94abdf9d0704008901ffdfcad6950101c7948e87c483049eb1a981ab07040089000017a0e5f4a90104ea95de83b90704008905e0f3f0cb0105b5e2b8f68f070400890492bce6a5010681af93e8e40704008918efedae9301069ac8dce4ab07040089000000000000000000000000000000000896fcc301628e9ce5e2f7ce01ecf9a692e2e00704008930baf3c9cd01028b98bac990fc0585a5aab7e107040089000016c7c4a5b70105f3abc7abdc070400890f9cb1b0f90106c5d2a090d7070400890686c9ad9f0106e189e8b2ab07040089000000000000000000000000008403c6bddff1d50102f8a88e8f8ae406b0b4a7a790070400890000000000000000000000000000000003da00
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,4,true⟩,⟨23,1,false⟩],25,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk27 (.nil))
      400 619 0x22e8f9a6b6f0bb010685d792e89cc297c918fac6e6badcfcc36e948cae94ee8f07040089040700001de7ef93e2c30101bb9a94bea799f00684fcc489c2e51ad3df84def107040089000039b4d196dd010891e9d5c793cf21cdddcccefd0194aaf9e8910704008900000fcc9ef1df0130cada98bd9e01c8cd9dd8ca070400890cc5ac9ebd013ddbbff480c101d5bfffd6b2070400890f9cf6bcaf0150e3e486cdde01fc98a5cfeb0704008906e2feaae3015db1a2bcb1d90295fde9cbbb0704008907c8b0f489016ae7abdff9a602a2f0cbc9a40704008908a2ec948d0101838fd4b7ca8102bcd68fc4f40704008907aafcf2b70101a3e6b2d3e5ac02e3aeb5bead07040089000000000000000000000000000000000000000000000000000000028db19188a108d8a5db8a07060089368eacf3011ce7f19b8ba99e45cacbb0c1f0070400890481e8e3c5ad0176fab19dccf7029fa593f0b807040089000000000b8ca5dac70103fd878dd5a70704008908ffacfeab010284af8c96b6f807040089000002850201000009e6bfdadb01029680bed7cea3070400890407070007bb8c87d10104fec49b96910704008906ddc6deb50105a3c3b1a8d4070400890ae2fd809b0105b682fcb1f6070400890cbbd0fadd0105edc1ddcdda070400890dfed2cea1010692c0f3e09d070400890ac8f9fdeb0106c9ffd4fc81070400890000000000000000000000000000000000000000000000000000000000000000000000001fb4f8bd010aeae3e9d5fbfe9d21e9bae2f0a5a80704008903aa99fff7f5010181d48ee1ebdc0394e4a1cdb9070400890407060004070600000000000000000000000000000004e800
      (by decide) ⟨12, rfl⟩ (by decide +kernel)
  have blk29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,7,false⟩,⟨23,1,false⟩],25,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 411 0x2008300000000000000000000000001cd02010000000000000000018902010000000000750201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028502010000000000000000019702010000018f020100007d020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ed02010000000000018f0201000071020100000000005d02010000000000530201000000000000000000000000000000000000000000000000000000000000000001bd02010000018b0201000069020100000000000000004b02010000000000000000000000000000000000000000000079020100000000000000004d02010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017ac88a7c8ad010fcd94918fffb4f440b6a9ebefbbb4029cadcaabc8c80704008900000487b6f0e701698ec4a2c081a103b28299f1c6900efbd4e0cdac070400890000039800
      (by decide) ⟨12, rfl⟩ (by decide +kernel)
  have blk30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,5,false⟩,⟨23,1,false⟩],25,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk29 (.nil))
      400 578 0x58be7b8f3017fddb7bec2b088048fb3aba7a6cd1297ebb6a8f90704008933f49db4e90105f7dfd3ac97b718c182d89195070400890190e783ccfb0107c58ae3bbdac61a8ad5dbc7c30704008901af8abea7c10109ef989ecf97ee1ee7cee5eacf070400897fd6fbee9d010bb4a5a0c1b0ce21faf4ecd7ac0704008934adae84ef010d8696b29589c623c4c7f08ddb070400893fe2b799ab011082b0c2a0df8626d7edf6fab807040089008400000000000000000000000000000000000000000000000009cba889011be4f1b4a3d8e8e972debfcfcd97f503fab794b39b990704008940fcb7c6cf01019ad2d9dfa5dce904fec4fae8b8c81682b0afdec407040089000027b4ab9ed90106dcbfc687d6de1be182a1a3dc7ac2a4bac00704008900000027fea685cfb601a58dced0fe0706008901b7c0cfff0111d495c4a6f4db2ad2c2bfc3a60704008931d6d48be10148e190de96f101afdc8bb7ef070400890000000001ce929ed701139fbeb89b8fdd3c8af1e1b8bc07040089040706000182ced9cf0118d2f68798dca549afb2e2e79f070400896ba2a3d8a7014ceddffce0f001e4e4bbbada0704008900007bd1e6b7011dc7febbfef1c550c1aa90a8b7070400894e96c2b8bd0157f3da94b3c701efb2f8a1d507040089000001a9f4fddf0127d4d19ac8b1b25fe4c6c4feb40704008948edfbcdf1016bf58a93a0d80284cff1efcd07040089000033f6d3f70137edfae983cbf07997e3b490ae0704008900000000000000000000000000000000000000000000000000000000000004bf00
      (by decide) ⟨12, rfl⟩ (by decide +kernel)
  have blk31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,2,false⟩,⟨23,1,false⟩],25,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk13 (.cons blk14 (.cons blk15 (.cons blk21 (.cons blk23 (.cons blk24 (.cons blk26 (.cons blk28 (.cons blk30 (.nil))))))))))
      400 644 0x6070000000007a38b8bd995919f01068ccfd3c6ca8ac6c3138588a48886c086070400895eec92a694c70148feb0adbab5ed01e3eeb9a6f1cc070400890407060007feaf809701079597b9e1ea0704008909a0febca70102c2e2dfa3e5c707040089000003e9020000040703e80402000003a3cbc58101089580fcdbbd070400890a83cbe1d3010994eabfd5900704008909c3b99a9d010a94d482cee30704008905af958cdb010abfa1eea1ff0704008904075b02000004075a0402000004d08be4b7010cbef4f495a50704008900000000000000000000000000000000000000000000000000000000000004070600040706000000000000000000000000000000000000028f97b79a9abe04ccaa93fc8a070600890407060706000607060000000000028ae285d2d0eacd012989b891ee94cacd01809dbbe0ac9ad807040089040706000991daa3ecc50103ebc8a4cb978c0bfed28889e90704008904070600018da5c8ad010fbcf88aa4d307040089000007a1020000040707a00404b30203000002c287f3e50110fdedf3f1db070400890407008000000000040703c9040100000291020000040702900401fb0203000000000000040701f3040100005bd2fea50119c8fce783c0070400890000019b0200000407019a040200007902000004077804710203000002a68c89d50121d9d7d3d8d907040089000071020000040770046b0203000004070296fbd28d012db8abf09bf3070400890407008000000000040759040100007bb2d8dd010fcea886dba7ff91070400890407008004070700040707000000000000000000000000000000000000000000000000000000000000000407060004070600000000000000000000000000000000000000058100
      (by decide) ⟨12, rfl⟩ (by decide +kernel)
  have blk32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨23,1,true⟩],47,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 464 0x18488e183af9a8b010197d68eebcceaffc202eea6f5fa9a95cf0704008901aa84b495878501039d88be99fdf1d107e5cc85a9828407040089000004e5d19cc5eb0108e4f993ba9a98159ced85f6dc07040089000004070000040700800000040700800000040700800000000004076d0401000000000000040769040100005b02000004075a04020000000059020100000407000004074b04010000000000000000000000000000000000006902000004076804020000000065020000040764044302030000550200000407540402000004070183acb5012194a3cdb48f9d07040089040700800000040700800000000049020000040748044702030000000000000000000000000000000000000192dac0aefac5b30102d9b690fa8a95e3f905edb297e1e6aae70704008906ad8bf4de8e8f0106c29da6c3d3e5fa0e91ed90aad1f207040089000001e6c0c8989b010fdedef585a2af2292fbbceae30704008900000c9cf3a4d50127ac83ff9deb07040089040700000000000000004fbb8bbb012be9a4bef89f07040089000049020000040748044702030000040700000000000000004902000004074804020000000047020000040746040200000407000000000000000000000000000003cd00
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨43,1,false⟩],45,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 542 0x1797a1d7f3fc99d9011acdf18ae9eac7fa9c48bbccbe95aab0e5070400892c99cd98e48df3014f9ab8e7d5d5e29501d7db8ab08fb8b9070400890000040700000396ed95f79b0105bdece7d482b40ef7b5f9cef60704008900000a8ad082c7011184c6d3e1f00704008903dbbec68501138fa1c1b6bb0704008912c0e6918b011599fcaf8b860704008904071394acb7c30117fdcaebfbe9070400890cb0a2eaaf0119afb28ab49b070400890c84ef83c1011a88a5d9d0b40704008900000000000000000000000000000000000000000000000000000000040701d50401000000000000040701c304010000018d0200000407018c040189020300000000000004070185040100006f02000004076e04020000040700800000000004076b0401000004075b02000004075a040200000000590201000039ca8bf30129f3fb929c9407040089000053020000040752040200003ad5ce93012ca1f6af8af407040089040700800000000004074f04010000000000000000000000000000000000000000000000000000000001c1020000040701c00401b30203000000000000040701b104010000018302000004070182047f020300000000000004077d0401000069020000040768040200000407008000000000040765040100000407550200000407540447020300005102000004075004020000040700800000000004074f04010000000000000000000000000000000000000000000000000000049b00
      (by decide) ⟨22, rfl⟩ (by decide +kernel)
  have blk34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨41,2,false⟩],43,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 477 0x6bda0a7dbf69aa30111bdf5d8be8bc5829e3485dbae8c96b8c0070400891fe0bc80c3d59b0136cad6b9dad5b6ed01a2bdc5e7a8d7bf0704008900007dcfe4f2e7d30101aab487d39dd18e03fba0f683d5900704008900000588dda4a3cb0104948097ddeadd0cafd0f6a38f07040089000002bfa89c89010dcc91e5a9fe070400890388ef99ed010ee6d1ef89b8070400890e9ea4c3d70110ceb1fdd8ce0704008912b793c6d90112b6928ca7e50704008904070f9091f3c10114eb929fe6d80704008909caf7ede5011685d2a9c6920704008904a0e4b6eb0116d2f2aeb5ef0704008900000000000000000000000000000000000000000000000000000000000004070597040100000407008000000000040703eb0401000030a9dbd501069e99afbde1fd0704008904070080000000000407029b04010000000001fd020000040701fc0401df02030000088985a70108f2f7f598fca3070400890407008000000000040701a7040100000000019f0200000407019e040195020300007b02010000040763020000040762046102030000000004075b040100000d89c0b3011780d5d9f183d407040089040700800000000059020000040758040200000000000000000000000000000000000000000000000000000000000003da00
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨23,1,true⟩],37,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk32 (.cons blk33 (.cons blk34 (.nil))))
      400 541 0x1d9697de9bdad3011ca2a395fafbbe9a58a089f3b1ebc707040089040706003e80b982db0102d2a780beb19208a095eee4ff070400890407060027828fad01058dca86a0999c0704008900000000040709b904010000040700800000000004070693040100000000040702b1040100000000000004070293040100001eaae7a1010a81bfa1f082f8070400890407008000000000040701bf040100000407008000000000040701b5040100000407040779020000040778047102030000119ae3c3010adf9595a9bcdb8e070400890407008004070700040707006902000004076804020000040700800000000004076704010000630200000407620402000004070080000000000407610401000000000000000000000000000000000000000000000000000000000000000000000000040706000407060003e3020000040703e2040200000407008000000000040703df04010000000002ff020000040702fe0401c102256b14044917214008050100040701bf047f020600000000040701f304010000000001dd020000040701dc047102010004076e04650205000001990200000407019804019502030000000000000407019104010000730200000407720447020300000407000004075d0401000057020000040756040200000000040755040100000407008000000000040753040100000000000000000000000000000000000000000000000000000000000000000000000000000000049a00
      (by decide) ⟨18, rfl⟩ (by decide +kernel)
  have blk36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩],59,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 418 0x4070080000004070080000000000407098b0401000000000985020000040709840406ed02030000000006e9020000040706e80403b7020100040703b404040000040702d7020000040702d60402cb0203000000000000040702bf0401a30201000407019f047f0204000000000407028904010000000001fd020000040701fc047f02010004077e046b0205000001f1020000040701f00401e902030000000001e7020000040701e6047f02010004077304670205000001c1020000040701c00401bf02030000000001bb020000040701ba0461020300000000040701ab040100000407008000000000040701a70401000001970200000407019604019502030000000000000407019304010000018502000004070184040200000000018302000004070182046502030000000004077b040100004dcc95017bbfe7ced7e7bd0704008904070080040707000407070075020000040774040200007302000004077204020000040700800000000004077104010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039f00
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨31,2,false⟩],59,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 427 0x4070cf0a6d7f2b2eb010e9cfe97dda4aad11eeecec0bfc3ef0704008900000407000001e3ea9d8fab0101f2c5e8c0e0a4048e99d1af8a0704008900000407000000000407008000000000040737ef041bfd02010004071bf70406ed0204000004071397c3b1010aae95efaab1d6070400890407000000000407048b0401000000000000040703d50401000002eb020000040702ea0402db02030000000002d3020000040702d20402810203000010fba7a3010daf84ff8ffdf7070400890407008000000000040702bd0401000000000000040702ab0401000001ef020000040701ee040200000407008000000000040701e5040100000000040701c9040100000000040701b1040100000407008000000000040701ad04010000019902000004070198040200000407008000000000040701950401000000000407018d0401000004070080040700800407070004070700018502000004070184040200000407008000000000040701830401000001810200000407018004020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a800
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨23,2,true⟩],47,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 653 0x1a9af3014abffaf7ade1c48e01b3f69f9dec8da0070400896df5a6aceefd0101caf2a398bcfc9c03ea80d4fede81070400890000040700000281af99a9010c9b949acda5070400890cdaeffee501069fbfd5c38ad007040089000069020000040768046502030000040709f5facb8f010fa8d3f19fbb0704008904c8e8eb9b01109a9cf7dbc1070400890580b4c2e50110d381baf9c40704008900000000000000000000000000000000000000000000018102000004070180047f020300000000000004077b0401000023c4a1c10107eadea0c5b2fd07040089040700800000000004076704010000000065020000040764045902030000040700000407550401000004070080000000000407530401000021afe6f5010dc999bea9a2940704008904070080000000004f02000004074e0402000000000000000000000000000000000000000000000186f0dfc2fc9b89010196bb82a2d7b4c1f302c6b6a3a6aeb9b50704008902f99fbea0aebd0102ebb0ac8cbab3be0694ac91c8cac3070400890000069993b8e8810106edcbd5f4bcf00eeff6cdf3f407040089000002e2abe2af011191b9b4a29f07040089040707ecefc0f70113b0ea9ad4da0704008900000000000000000000000026d6e3d30108e5adf6d2dbd007040089040700800000000004075304010000000000000407510401000004071bef9afb010ce993d1afbdb107040089040700800000000047020100000000000000000000000000005e96d8fac1cc87010288efadb6fdedccd904abe5bbd3f38dde0704008902bdacf68ce5cd0104bed1859fa0c8a109b5e4e7aac0830704008900000e87e3a1ef0109ded4d687b2bf14b7f9829bff07040089000004070000000004070000000000000000000000000000058a00
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨23,2,true⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk38 (.nil))
      400 403 0x2fcac7012ac3899ac2e6d9c073e7d7dba5cbaa07040089619aba81c2ed017ecad0fafaf1a202d8dea8df9ae807040089000061808f96df0102f8e7889692c8088298d7cfa20704008900000699a8cc8b010992c7e0c99a0704008903febcaa81010aa1dfc9c1cf070400890ac6adf78f010bb0f7b2ba840704008904070496d8c587010cefecbeaff50704008903e3fde7b3010dcfa784aaee070400890386d1cdbd010dff84a7a8aa07040089040700000000000000000000000000000000000000000000000000000000000002a7020000040702a60402870203000000000285020000040702840401b3020300000000040701ab0401000000000000040701a104010000018102000004070180047f0203000000007d02000004077c0402000004070799e0e5010abf91b9fdb0c00704008904070080000000000407650401000000000000040763040100005d02000004075c040200005b02000004075a04020000040700800000000004075904010000000000000000000000000000000000000000000000000000000000000000039000
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨23,2,true⟩,⟨41,1,false⟩],43,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 593 0x386e3b18f8aa8ed0109ec8af1add1a0f18a1da6f9daaec59da807040089128d91b3e99de5011eddf6a3b6dab9bf5bbea4c5deb0ed0704008900000683a9f1c8fd015ff9c2b2f7f9da029dcef8a0c79807040089000001e0abcaf3b50102abc6a39e918f06fbd792c7dd07040089000009e9abf8e70107d3d8c6fbca0704008903f3aae8f30108aad7af88a20704008906bd8ab2d50103f086bdbaa0a90704008900000000040701dd0401000003d1b5bad7010aafd3e7aeac07040089040701d3a5b48f010bddd1b7c7dd07040089068c9cfbfb010cb4d09fd4b60704008969020000040768046502030000040709b3aef1f50109afd9a2acb3d0070400890407008000000000040759040100000000000000000000000000000000000000000000000000000000000000000000000000000d8780870102d992989588a70704008900001c9102000004071c90040e8902010004070e880409e102050000000009d9020000040709d80404f7020100040704ec0402ff020500000000040703b30401000000000000040702ed0401000008889799010580bfd29ccdc907040089000001d3020000040701d204020000000001c5020000040701c4040195020300000e9795f70106f08ecab88aaa0704008904070080000000000407019504010000000000000407018f040100000407730200000407720471020300000000000004076f04010000690200000407680402000000006702000004076604590203000063020000040762040200000407000000000000000000000000000000000000000000000000000000000000000004ce00
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨23,2,true⟩,⟨31,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 651 0x1c5b1afaea89d0102f4f8ffbcdba3a3cd05c8bf84dd8895b8070400890407000015f1b1d8de8d0131d6a7c89db5fb5ef39be9c1d30704008900000407000004e2dc85bf0106e8c0cfdad20704008956b8dbdd0104809b8ad8def10704008900000000040706e50401000005e388b1850107b4abcfe5ad07040089040702b49fd4af0108b2ddfaccc60704008903d4afa1b50108fec8fad7a20704008905a2e1d69d0109e3d7d0909c070400890385f9b6d9010a969efaecd907040089029bdfdabd0108acb8a4a9efe8070400890407070003a29ecec7010ae289faf7b50704008901f8e4eef1010afbadd0a5d40704008902cefbfd8d010badf4fb82910704008904ddf696f3010cdeeed0c5e70704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000407078504010000000005f1020000040705f00402fb020100040702f80402cb0205000004e2dea5010992e2daf6add2070400890407008000000000040703fd040100000407008000000000040703cf040100000000040703a9040100000000038b0200000407038a0401e902030000040701f9020000040701f804020000000001f1020000040701f0040200000000040701c904010000029cf9f3011792d2cca5a1b9070400890407008000000000040701ad04010000000001ab020000040701aa0401830203000000000407019f0401000014d8f5b30116a2ebefad86eb8b07040089040700800407070004070700019302000004070192047f0203000000000407018f0401000004070080040704070700040707000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058800
      (by decide) ⟨31, rfl⟩ (by decide +kernel)
  have blk42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨23,3,true⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 479 0xdc9b6f90143dbf5a890f99701b8b69ee7ecd7070400896788ebd6d30101c9c9c2ca88be04a4fbfc90b407040089000003a4dd9ad10101e5f2facca9ff07040089000000000407028904010000040701f3d2a8990102e78acad7baee070400890000000004077d04010000040701b1b8f2a90103cd92e5dfdea7070400890000650201000002ad9b84870107a3cf8cded50704008904b0c8bce90107bd8feb939e0704008904a3d597bf010889d286b0f8070400890000000000000000000000000000000000000000000000000000000000000deec2d50163a6f3fc90bde601efea84e0f4fd070400890407029ed2e9d8a10102b7c593a9e89d07040089040701dbda87c9c90102e0ae9fd8c7ac070400891ef3e2868d0102f4e2e5eff6f30704008922acbc9dc30102fefd88fbced70704008900000000000000000000000000000000000000000000040702cd84b68f0106cfd8b895a807040089040755020000040754040200000f9d94850104b2ebd59395840704008900004f02010000000000000000000000000000000000000000000004070498b0e90101e085ef9baee6f503d690c1bfdbe70704008903eb818fc2b30103e687e3d5e78807fbf79298d4070400890000040700000000000000000000000000000000000003dc00
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨23,3,true⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk42 (.nil))
      400 683 0xdc1d1fb0108f6d8baf4f4fd8c118786ce94ecdf070400890407000065cbc9c6bb01019898a7b7998202a2e08e998c070400890000000003cdccc8f701058691f2d1f70704008903eac7dfb50102fba994bdb7d40704008900000000040703e10401000002859bac95010390d6ee99f9e207040089000003970200000407039604038d0203000003dde798cb0105f6bad5d9a1070400890185c1a1dd0104849ec6c78dc80704008900000000040701f50401000001cd020100005fd1d6e50105becbeb8f908007040089000001ad020100007d8bf4ad0105f98cfcbf988a0704008900000000040701a10401000005e0c5f50106979dedfaa3b907040089040707000195d6e7cd0106d5a0a2b6c8ea07040089000001950201000001910201000001f8c5dff50108b4d8eeae8207040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bb1a0ab010afbc7b5bdd6a5c2229debb9d9c2af070400891eaaa9fdf30101839cf49ce1c30399d790a7de07040089040706000407060009a68a9b01119f98b5a4d0d29133aa9f80ed84e30704008915c2fef1a0d30135eadeaae9cda001a09ffb85b7a20704008900003887cfb4cb0101a887f5f3ca8103f4a3be9cb307040089000004bcc9bc9b0101b8d1aa9dc09a0704008900000adf02000004070ade0409e10203000002e4ad96a30101dbd8d7c0d29b0704008900000000040702f704010000040704a48d9bd90105e883e5aa9c07040089040705d6d6f6ab0103b8d7b2c6eef8070400890000710201000004e586aae50106faa3cdf2a4070400890297c0bdeb010792d3c9fea60704008902ea919a8d0107dbe3bea2aa0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000005a800
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨23,4,false⟩],25,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 444 0x40751bf95a9ae9b0121f5d6adaebfaed9018c86f589e181b304ea95d8ceb0bf07040089000007999db9a6dd0101bce2aebf80d2ad068bb796d6ddb11af09fd6ed85070400890000040700000030feb7dbfdc301caa2ea98d50706008902acd5defd011bacb29981f086349fa8bf899a0704008948e8e280a30170d7d69ad99d01d7a3d6af89070400890000000002fab99cf50117ca9bcaac9fec49cedcace4c9070400890407060002e8d8c7dd011e99b9d38bb0e359f2babee3a1070400895d998c82d5015e95b3dbcff40298a7f39fc20704008900000391bdefc501249c9f8fd6e5a162d2aed0e9c4070400890dce8292f7016bd9fb84efb202a5a8dfb6800704008900000190d5f5ed0130cc93d7f4d7b075aea18783fa07040089589cd8d0d30101849cc98c83f502bfaab7e2fe070400890000028c99bed50144b8dbc4cb8f940194bea685cea00704008901a5a6c0b4890101a596dda5e38102e6acfca6b907040089000001cdb2b2950157abbd80f1c9ac01b7a2c9bac29207040089019ba78ea4a70101bdafd1f2c3cb038dafc0e9f507040089000000000000000000000000000000000000000000000000000000000000000003b900
      (by decide) ⟨12, rfl⟩ (by decide +kernel)
  have blk45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨19,2,true⟩,⟨23,1,true⟩],47,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 614 0x2d0d1c7013dd2e491f187998f0194f0fdf687b0d50704008905fba2a9ccc9e90101a7f1e58fd4ccbb0395bbefb1f2ec0704008900000407000008dc8cb0e5010a8db7d1e0db0704008927a7dcaf8b010b9ab39ec7c107040089040719b09edfa3010cd6adafd0c9070400892be1dbd0ef010db4aab8958d0704008924b2e7d381010de3a8fcb7af070400890000000000000000000000000000000000000000000000000407018f0401000000000189020000040701880465020300007102000004077004020000040700800000000004076d040100000407000004075b04010000040700800000000004075904010000609485f701149fbac6d8ae0704008904070080000000000407530401000000000407510401000000000000000000000000000000000000000000000000019de3f6aaf6cad5017cc0b9f7efeeae92028e8dffeeafb6f40704008901b9e48daba9990102acd884d3cbfbd6058cabbbff8f8007040089000038869ea2ed0105d6989bc1d48a0ca7bb85b9dc07040089000037c0e4ddc3010e96fdd5e5ae0704008904070387f7dbdb011084e4adeae30704008900000000000000000000000001a4bada970107a397d497caa00704008904070080000000000407590401000000005702000004075604470203000004074b02000004074a04470203000000000000000000000000000068d293f796bdbb0101db96b9a1dfe5d1bc03cbf4accf9aec9f07040089098e93dfd9c1990103dbbff1aec388fc07e5e2b183999c07040089000002a680e694c3010887cbd4ded88210f4d39ceaa00704008900000407000000000407000000000000000000000000000004e300
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨43,1,false⟩],45,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 466 0x16dbab012397ffd7f3ca89b65fea9ab0e0f2bc07040089018ea6d98b95b90168df9fe4f48bee029da1addcabdc07040089000002ecfefbbdf30102b7e5f6b6c7ba06d192ee8ca70704008900001bc299dfbf0107c8c9ad99a6070400891fc3b7d1ed0108bf8791d3c10704008921f5f0b0c30109b5c4f68ddb0704008904070aecd7899b010ad3c1fc85ff070400891eecb6a087010ba2c0bf8290070400890deb90d7c9010bc9ffe0c099070400890bcbd4859f010cc0bdc4fab40704008900000000000000000000000000000000000000000000000000000000000003830200000407038204020000000002cb020000040702ca0401b3020300000daca2c70104aacbf7fe889507040089000001c7020000040701c60401bf0203000000000000040701b90401000000000407018f040100000407008000000000040701890401000004077cfabf830110cb9cc7b4f20704008900006d02000004076c0459020300001a96949d010aa8a3dcc4b2ac07040089040700800000000004076504010000000000000407630401000065aadbab0113d29aa8dd9c070400890000000004075f0401000000000407570401000000000000000000000000000000000000000000000000000000000000000003cf00
      (by decide) ⟨22, rfl⟩ (by decide +kernel)
  have blk47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨41,1,false⟩],45,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 509 0x286a1e1011be682dee8b4ce964bd9f78febaab4070400892deac4fbe4890156e3fc85d3e2b501ecabbee18cf00704008900000cdc99eb8dd101028ef6c1d7d3a605e1ebce8fa4070400890000089ffa8c970106f2cf8ff9bc0704008907a8b4dcf50107decbdee2d4070400890af8b6e9db0108cac8adcbec07040089040723f6b5d9b30109dac3ec82e20704008929e2a0edff010aa2c1cb9e9d070400890cfb96dad1010ac6c0baebfa070400891fc792e397010bb2bd89d5930704008919b097e5c3010bfabae8f0ce07040089000000000000000000000000000000000000000000000000000000000000000000002ac2f78f0102f3b5c7c2a0df0704008900000000040705a3040100000000048902000004070488040287020100040702840401df0205000001ff020000040701fe040200000407008000000000040701e90401000001ab020000040701aa04020000000001a3020000040701a2047f020300000407000004077b04010000730200000407720471020300000000000004076f040100007c8485c9010adaa1b1c3dfd907040089040700800000000004076d04010000040700800000000004076b040100006302000004076204020000000061020000040760045302030000000004075b040100000000000000000000000000000000000000000000000000000000000000000000000003fa00
      (by decide) ⟨22, rfl⟩ (by decide +kernel)
  have blk48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨31,1,true⟩],67,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 423 0x31f6f0b50106afbaafb49fe6070400890000000004071ae30401000000000fa502000004070fa40407d7020100040707d20402cb0205000006eb020000040706ea0405ef02030000000005eb020000040705ea0402fb02301d1d02d9380e020108050100040702f50402810206000000000407058b0401000000000000040704c50402a5020100040702a20401e9020400000383020000040703820402ef02030000000002ed020000040702ec0401bf0203000002b9020000040702b80402b302030000000002ab020000040702aa0402000001f9020000040701f8040200000407008000000000040701f1040100000000040701c9040100000407008000000000040701c5040100000000040701b704010000609d92c7011cbaffb8fc950704008904070700619aa18f011ed8c5df9bbb07040089000001a7020000040701a6047f0203000001a5020000040701a40401a30203000000000000040701a1040100005890f8b701229988f596b707040089040707000407000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a400
      (by decide) ⟨33, rfl⟩ (by decide +kernel)
  have blk49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨19,2,true⟩,⟨23,1,true⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk45 (.cons blk46 (.cons blk47 (.cons blk48 (.nil)))))
      400 599 0x1abf097010ac6a3f5babc83cd1382a7c1dce4f307040089208ddc8adae9012bc7ad83f0b9924ec3aba99fac0704008900000407000010ccddb6af0105fbe3e0a2c8070400890a85859f81010690d991d0980704008906e2bfeae70106cfb9a5d9870704008918abe8cef30106f9a488b4a70704008917c4cbf9d10107b8849cbd960704008913a6898ca901088bd9e1f3d5070400890488edfcf50108b5c4c4cef4070400890bd7b1f1ef0108cab9f5fcc40704008901fed8dfbb0108f4a4d8d7e30704008902eea9d5ad0109899a8a85b30704008910c8a9e5990109b384ece0d20704008904070e8ce599a3010aefa5a8fba00704008903c5b29c81010bae85bd848f070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013e1829cfebeeca101049bfdb2f192ceaca50d95e592afa4a09807040089018ff5e2c9d7990132beb3a5ed92e8019dcfa6b1bee5070400890407060004aed0e2cd0106ab8ed3acbc0704008917c5c6f0e3010783c4b3fe9707040089040704071388fcb2870108b4aff5a1cc070400891d8fb9c5a90108d1ecc09295070400891c9ef193df0109aaa2a0e3ef0704008905dfb9a78b0109e59bb6c5810704008917bef1e9b9010abdd19796dc0704008908c4a0ecf1010bb3c3c2d8ff0704008908f1f695bd010beebcd8ba910704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000004070600040706000000000000000000000000000000000004d400
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨19,2,true⟩,⟨23,2,true⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 601 0x15e2cf8d01389df7a3a8f0a1019992f0b4cec407040089079f93dfa3fb0101a7b1eec3b89f03c7efa4eba607040089000000000de78fa0e3010487b3fcc3b90704008909b0dff0b90104c6f99be9d9070400890da9b8dcc50102aa94bae7e0f20704008900000000040701b704010000040712aeb69f9f0105db9ae4edcf0704008916a886f49b010685c8f9dcba0704008910c0f4dea501069ae08493f007040089040702938beba50104c897e389fe9407040089040700800000000004076104010000000000000000000000000000000000000000000000000000000000000000000000001bebc2850152bbb28cb69c9801c794a285ed8d070400890dd5dcfbb30101e0ca85b7fad8049eb0b3e2e70704008900000da9d587ad0104fad9db80c10704008914ecfdc9a30105bff0ada5920704008904070ac5a0f2db01069c8ec5d5ff0704008909c7c390e70106ca9dd1eeb50704008909d6adfcc90106e1a597fad0070400890407000000000000000000000000000000000000000000000000000041f9dfb7010182fcd1c99188b4029c92dec3c5ba0704008907dd8bc58bdb0102bca7d0f8eeb105ae9dc9d2840704008900001284c6f8c1010695fb98c4f707040089040702ba81fbf10106fdbc96f2c60704008913e5d1c5950107b19cd689ad070400890000000000000000000000000000000035e9c8ad0101ba87a1a2c1ffee0386b580c8b6b907040089058df7b0b2f3010393d2bfb4ebc606cefef8bcb4070400890000040701fc95a7ff0107dee9e88f8d07040089000000000000000004070000000000000000000000000000000004d600
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨19,2,true⟩,⟨23,2,true⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk50 (.nil))
      400 575 0x45e2e0a7010997b9adde9db2880e94decfe4cc87070400890407000004b599b1cfc701019cc6dfaae4a301f1b78ff7ec070400890000000004070cf8e5cc9b010594ecfdfce30704008907c3b0cfa90105c3be84a7f00704008907ed9dc9e1010681d4e28c810704008905dcb5bdad0106a0e090fe8a0704008906c0b7d7970106b0a5e8b78e0704008907a5a3c9830106cfb197a9970704008906bde5c2a50106def6eee29b0704008903fcede8d10106fe829dd4a407040089040703c8f3c7eb010889f5b0d5ca070400890af6eae1f90108b8c6b780d70704008906e6e5efe30108c88c8eb9db0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ba7f9bf01098dc0d5ccc2a6fd1cb6d3a18afddc07040089019699c8e493016cfc85ba98aa02d4998df3ff07040089040706000407060046ade5db01378cea8ba7fc960185899fce84d30704008902d2c4b0e8db0101ac81f9dbf2f3039fb7b6eede070400890000000017aec2c2b10103f0acb6b79e0704008910cfbbf78b0104ad88fc9ea60704008906e08b8fc50104e9e5c285ad07040089040703b69adbf50105bae0f4b9b80704008912c395d9910105e39ecdd3bd070400890f85b3cc870105f7bdbaa0bf07040089040709b9d38b9d0106dcd7d9a1cc0704008905eaaca5d7010799b49f88d40704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004bc00
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨19,2,true⟩,⟨23,3,true⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 516 0x1c1faddb9011ae3ddafa0c58a2bb1e586f2970704008934cb8cb3e9017196e982c6c2070400894ecaf2c99d0176e1fd84d0ac070400890281cff2bf017f92db87df8b0704008944fea8a8c701018aa9838bf2de0704008942a0ccdedb01018ff4978dfcc8070400891c8288ab81010192d9e18f81bd07040089718dd4f5010198a4f5918ba60704008935d0f9a0a301019b8abf92909b070400894af7f8b1d70101a0d5d3949a850704008904073ce28e95cd0101b9e7ed9dc6a10704008929b7ecafef0101c298cba0d4ff0704008901a102010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002afbad8e10113cad8ad8af6853d91e1f0d3f8070400890407060001a38196a9011bb5839d9d90f54ad4bfa1a6b0070400894c809ce9d10155be82cce8ef01e8e7c5dbff070400890000000001b68694c1011e8aca8bdffc8451f6d7b387fd070400890dcaafc4eb0159b9e7a48d9601f3ceb9fadc07040089000002b799d0990128ae91c0b5ee9961bcdac9bbf7070400896586e9ecd7016de8daa1a7c802899ca2b8970704008900000407029fd6bea10148c5a9e083e4dd01989bfba3ddef0704008922e793bcdb01019da4dce4d98a02ca85dbf0c807040089000004070000000000000000000000000000000000000000000000000000048100
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨19,3,true⟩,⟨23,1,true⟩],47,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 414 0xbd189b30118f6e5e8c7ca87cc3c9a899bf5a98b0704008904070000018ceffea9930101b8f1b8bad0ec03bec2a2f5ab07040089000018c398a50101d8c2fff195ad0704008904070080000000000407018b0401000002d1b5fc8501028ba2b4fea3f20704008900006f02000004076e0402000004075b02000004075a04020000550200000407540402000003d193b8950105c8b28d8086070400890000000000000000000000000000000000000000000008e0fbe3012cd2d8d1d88b9cb260edfd85eabfa40704008943a3d592b5ff016be9c2a5fdb4f301e9f6a3adc1ef07040089000001e5f3db9bcb010284b3c281fde804b4f8b8b8a1070400890000029adfa59f0102abfa8df8e6f4070400890000000004075704010000040704b38fd1ed0105dfcbad8ca5070400890000000000000000000000000ed4bb8df2fca30146cd87ad83e6b6b401949380debec3f70704008963dfcbffda9101019995e8bda6aaed02c1b489b2febf0704008900000195e2a7b7eb0102cca69dddd3f005b9a494b5dc07040089000004070000000000000000000000000000039b00
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨19,3,true⟩,⟨23,1,true⟩],41,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk53 (.nil))
      400 576 0x5c0be93010cf1a789a7f7cf91238bdce5cee6ab0704008902eefed8f08b01289d8680d9a6db6dc6f7ec8eaa0704008900007295ababc3017dcacde586c102d681d3ecfb070400890000029fb8a6db01019697f0fecaa307040089000004b1020000040704b00404890203000002df97ebd30101be85ad9ec390070400890407008000000000040701f10401000001f19ee1f30101eacadc83e0f007040089000001a7020000040701a60401a302030000040737c4b1a30102ada1dae8a5c0070400890000000004077d040100004d92bfab0102d1dd919e8b8a0704008904070080000000000407710401000003908bace30104f1a4b680ee0704008902f1d9f0d50105a3a3a6b9a2070400895d0201000000000000000000000000000000000000000000000000000000000000000000000000000004e1bee3010fc6d9e8b0d5bfbc2aadbe91b08eee0704008917a5b4cff3a1012ea5e798d7aabf7e8aaee9acaf0704008900000db8add48b010189e79592f4b602f7a6c9f7bc07040089000003d9e5b8b901019d94f5c4b59707040089000002db020000040702da0402cb0203000001d4feb7e10101c6ef9e8fb3ef07040089000001bf02010000018d0200000407018c0402000004076f02000004076e046d0203000003a4dba5df0104fcf18686fd070400890384bf99890102f5a79f85dcfe0704008904070080000000000407610401000003dfb9b6d70105c2d0e4c2e00704008900000000000000000000000000000000000000000000000000000000000000000000000004bd00
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨19,3,true⟩,⟨23,1,true⟩,⟨31,1,false⟩],67,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 442 0x5b3b1f30106bbe9b0b782c9b90bd4b4fbaef4a7070400890407000045f7909cb3016ea0c2e992e601c6e2a5c4d407040089000000000292c999850101e7a7e9a6908407040089000014f9020000040714f8040fb50203000002f8dbcebd010283a7f6e0c78c07040089000006c1020000040706c00405ef0203000002c1a9899d010291f4e1fec79a07040089000004f9020000040704f80404cb0203000002fcbca6cd0102c08eb5dbd9ea070400890407008000000000040702ff0401000002a9d1a1a50102e0f4e79cb5c0070400890407008000000000040702b70401000029b0a9fd0103958ea881b5f10704008900000000040701f9040100000000040701cb040100004ea4c4f5010488a7bad9c9820704008900000000040701bb040100004ea398fd01049cf492ffb6f1070400890407070001ab020000040701aa0401a70203000002d1a6f6a50104dd8dadf492e40704008900000000040701a50401000002f08defcd010589f3b9c4c9fc070400890407070002cb9d82d30106b9d1f39c90070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b700
      (by decide) ⟨33, rfl⟩ (by decide +kernel)
  have blk56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨19,3,true⟩,⟨23,2,false⟩],25,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 636 0x15aef68684f385010497beb2a5d1e7968011a385e097a4ae824c9f8c92bad0f6070400890407000004b7f2d8d5b5010181c8f5f8eefcb50496ffd6bdb1a912b9af8faddd070400890000138dd1a1df0106859af1d9a78f18f8cdfee08f0704008928c79d8cdd0107d69bf7d58cc01ac5f8edc5b5070400890af3cb8ac7010a85dbf3c6ce921fadf9b9f5a7070400890dc1ebb78b010bceb2ccf2c0c122c8cf97bff30704008928f5cdcec9010da487e8a7d9c32495fa86a599070400893198bed2ad0110a79184adaaee27b0cfe3efe507040089040717eebeb1990117ada6cbb1fce13180d0fccfc907040089040700000000000000000000000000000000000000000000000000000000000000000021ceb2f6a1d9018ae4ded3d2070600897596d88501168ff8e8dd8cef23ecbbd3e7e0070400890fa3c2e0db015b95abbbfdc20193dba4b3da07040089000000000198f2c28d011096ffafe5b68432c1c5eccfa1070400890407060063c9e8f50119c59b8d8f80fd3dd7ba9aeccb0704008928d0d0a8bd014fd29cbdc1f001c0ac8194ba070400890000000001f2ccadad0118eda6b482909b43d7fbd4bc93070400895a9dd0f98f0149f3d884edc101c9a2c6f4cd0704008900000192e0ed850121ac99b6a2cac450c48d8cdd890704008910e291e28b015addbd8ff9d401db8fd2b4f307040089000020b6cccd012efbcbace5a3dc65f28bcdd2f8070400896ba8f58e910171ac91b8b29b01f5f3a3d5ad07040089000002849be4cd013bf7b6cdcea8887de1b5ddce98070400895ddeee9ebf010181f9b5dc98c10290d6f4f5e60704008900000407000000000000000000000000000000000000000000000000000000000000000004f900
      (by decide) ⟨12, rfl⟩ (by decide +kernel)
  have blk57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨19,4,true⟩,⟨23,1,false⟩],25,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 459 0x2fc6a1ef01139deea7d8eaebf44fb58dd5b98fe102dec2d6e7be9d0704008905eec399cf91016b84d9aac291ff03b9facfe9adf20f9edb83d0f607040089000044fca7a2af0104d3cae5dc999b139b97f6cb8354e6abe7ff070400890000001bd59ab08e90729de0c2bf0706008905ebcce5c1010fb8eba584cdb31dc0d2d9edf80704008901f48a8e8dbf013fd1e08b9aa279ca83feaf070400890000000003e9b8b6a9010da8c683c2a29d29c9c1d2e4d0070400890407060078fba5910112d28e8bbcb1ef32e2abe8e2ff0704008901b6e59de6b9013a90bccac3d7019ea7b5aa97070400890000000001b2c3cde90114baad90d398e337daeac8c9f90704008902a68685aee3013ce9ddcdc5f301a5d3d8e69207040089000002c9b49de1011bb8f28bcfeea342a3fbb1e7b40704008901ffffc7f3af014ad6a991ffb401b4ac9fde8807040089000001b6df85890126d3dca396df8153ee84f7dab90704008902f4e198ebfd015da4cfd6a9e301cab18a91fa07040089000002a391c2a90131a9e2c3eedac367c0c8babc90070400891194b4bad3016af9d8c5aafb01e0b5f4c5eb07040089000000000000000000000000000000000000000000000000000000000000000003c800
      (by decide) ⟨12, rfl⟩ (by decide +kernel)
  have blk58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨19,8,true⟩,⟨23,1,true⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 423 0x3810201000002b90201000001fb0201000000000001bd0201000000000001ab020100000000000000000189020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a30201000001fb0201000001b9020100000000000197020100000183020100000000006f020100000000000000000000000000000000000000000000000000000000000000000000000000000001f30201000001a7020100000199020100000000000000006d0201000063020100005d020100000000000000000000000000000000000000000000000000000000000000000000000002db02010000000000018d020100000183020100006f0201000065020100000000005902010000000000000000000000000000000000000000000000000000000000000000006f0201000069020100005b0201000055020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000004902010000000000000000000000000000000000000000000000000000000003a400
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨19,5,false⟩,⟨23,1,false⟩],25,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk58 (.nil))
      400 443 0x40083000000030083000000000000000000000000000000000000028d0201000000000000000000000001b90201000001af02010000000000019f0201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aef5e88683010ae6aca7e5e09ea12ccbe0a097dfeb01c4e8eb859dd70704008900000ed9e6aaf90148e0d2f7c5aef402acb49cd0d88e0aadf894b7f207040089000001a9afa0ad0158b48ea1b68d8f02ed84cbb3a5bd0ccb98d5d0d10704008909ecc3b4f701048dd2fbe8ecde10fab5c5b98a070400891e978ae5a501059bddd4b3eee11285fee997d20704008907dbfdbe9f0106ea858584bd9e15a8dad4b3ab070400891593a1ad830107f2b9d8aee8d917bfed9bf0bb0704008907b7fae0f1010983d981ae87c618cbb6bfcf840704008916e8d5dbf5010b8ae89ff88aa11ae2c9878c94070400890f8986d2ef010decb880d8b5ec1e85a4f2a7ed070400891296d1a6c1010ff088acc99f9021a880ddc3c607040089000000000000000000000000000000000000000000000000000000000000000003b800
      (by decide) ⟨12, rfl⟩ (by decide +kernel)
  have blk60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨23,1,false⟩],25,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk35 (.cons blk36 (.cons blk37 (.cons blk39 (.cons blk40 (.cons blk41 (.cons blk43 (.cons blk44 (.cons blk49 (.cons blk51 (.cons blk52 (.cons blk54 (.cons blk55 (.cons blk56 (.cons blk57 (.cons blk59 (.nil)))))))))))))))))
      400 549 0x1bab098f4f70681c6ffce0706008900000bb0a9a30107bfc49cebe5d2ca17b3cee0a4e8f7070400893edefafbab0159db8c88e58b029889d4c0e6070400890407060004070600000000000000000000000000000000000ca1d3c69af6d901058884abf0dee7fade14f3e0b18797ffdc5ca29c96a8c6c00704008904aafeb0f8b0ff011c96b9c7d392c8f874ab92e9f49b820481beb8cf859e07040089000004070000269de18be30106e8d1d290efe81c93939598927c9fc7acee0704008900000028d7c4fcd3bf01a7fe8ca3d9070600890000000000000001e2b0bd82ea07a6dce7a5070600890000000000000005d6b69ecaca0998fee290070600890607060000000000000000000000000290d08bfe9f08e5d78ca60706008900000000000006070000000029bf9fb4aca0f501058cc8e6bbd68bce950ff5a4ebcd83b3e007040089039a8f87ebbd013d81ecf8afb0d401bebdfcd8c8f1070400890407060006c8c3ae810107d4a2a38ddd0704008907cfffcb8f0108bf8fececf607040089040704070488aac793010a94eb80aba9070400890489ba98f50105fabdc7f2f4800704008904070700040704da94edc7010beac693e9dc0704008901b797cb9d010cd5b3ddc8f5070400890000000000000000000000000000000000000000000000000000000000000000000004070600040706000000000000000000000000000000000006070000000000000000000000000000000000000000000004a200
      (by decide) ⟨12, rfl⟩ (by decide +kernel)
  have blk61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,3,true⟩,⟨19,1,true⟩,⟨23,1,true⟩],47,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 435 0x1cded90129fec195ec84a6d065b3f995adfbe50704008965fbb098aad70172acfb8098d1c8029495d28efa97070400890000040700004de3c4af0102ed88d0eca2e40704008900006f02000004076e046b02030000000004075b040100000407000004074d0401000006bfb4ffe7010588deb48ca1be070400890000000000000000000000000000000000000000000007c5b8bd01039ba7cab9aae807040089040700800000000004076d0401000000000000040769040100005b02000004075a040200000000590201000055020000040754045302030000000004074b040100000000000000000000000000000000000047ec93fea2a58b0154e6b1b5bbbef2df01b7fcbfe992b5f30704008901a6fdcd9ce1c70101cce6aef0c6e18003bca7ec9b9dde07040089000002aae295ceb30103eece93aee0d508b186eb8cb00704008900000681e8b9bd0109d4a588a3c30704008905e8c9dfbb0109fce485db9f0704008900000000000000004b02000004074a0402000004070080000000000407490401000015eab8bf0105bc9985b1a98b070400890407000000004702010000000000000000000000000000000003b000
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,3,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨43,1,false⟩],45,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 524 0x2eead50117fbe181e8e2f2d641a2dfade6efa20704008953c29ae5a6c70147abf78ca6d68c01c2a5f88bdbcc07040089000040ba9191ed0101d4afb3e9deae04c2afb3a2ca07040089000001b2c5ccef0101f2bd94c5abb607040089000001d5020000040701d40401c502030000048599da870102b2e8fbea95e707040089000000000407018d0401000004b0c9e2fd0106b596f59cf10704008905f6c9f9fb0106d08a93989607040089000004075b0401000005fff6c8b90107d6caa980ce07040089029bbb819f0104bff7dcfe84cf0704008900005302000004075204020000000000000000000000000000000000000000000000000000000001d1020000040701d00401c1020300000407008000000000040701bf04010000018b0200000407018a040189020300000000018502000004070184047f020300000b95b2d70104878cfaa3918507040089040700800000000004076d040100000000000004076904010000670200000407660402000000006502000004076404610203000011f5bbdf0105f584b2f29cb40704008904070080000000000407590401000000000000040757040100001184dd83010783a9c0cef9e00704008904070080000000000407530401000000000000040751040100005102000004075004020000040700800000000004074f040100000000000000000000000000000000000000000000000000000000048900
      (by decide) ⟨22, rfl⟩ (by decide +kernel)
  have blk63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,3,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨41,1,false⟩],43,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 560 0x4bb95eab782f6c70105c6998fc48387afa210c289a5a6e2b3cc0704008915c1dd9196d4df0111a999adacf8fbe333c8848482e7fd0704008900000aace3adf6b7013689fdfc81fdd201a0fcfcf78edc0704008900001ca7ad9bcf0101a8ea8ab7a39303f6c7d7ce8d0704008900002c96a4df0101b9d9e1d797b4070400890407008000000000040704eb0401000005eba99b890104d99dadcdec0704008903a5f080eb0105a2e2f1fdca070400890499a2efbf0102d98fe387d0af070400890000018102000004070180047f020300000387959cb3010684eaa2bd9e0704008902e491b4cd0106ceafe6ecfc070400895f02010000000004075b04010000049bd3f9a90107e1baefccb907040089000000000000000000000000000000000000000000000000000000000000000004dd020000040704dc04020000000004d9020000040704d80402000000000000040703c7040100000291020000040702900402000004070080000000000407028f04010000000001f3020000040701f20401df020300000e9692ef010195bdc3ba8eafdb070400890407008000000407008000000000040701a3040100000000019b0200000407019a040195020300000000040777040100000000040773040100000000710200000407700402000000000407630401000000006102010000000004075b0401000004070080000000000407590401000057020000040756040200000000000000000000000000000000000000000000000000000000000004ad00
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,3,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩],59,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 412 0xaafddc30102fcf0f29efab20704008900000000040711c9040100000000000004070adf0401000006f8e8b90101c8b0c4c4fc9d9707040089040704070700040707000a9df1eb0104abbdd6f9deef0704008900000391020000040703900402f502030000000002f1020000040702f00402cb0203000002ab020000040702aa040200000000029b0200000407029a0402810203000000000407028b0401000000000000040701ff0401000001cb020000040701ca0401bf020300000000040701b904010000000001b5020000040701b40402000001a1020000040701a00402000004070080000000000407019d0401000006cfa1e9010d85ee93809fb00704008904070080000000000407018b0401000004070080000000000407018904010000018502000004070184040200000000018302000004070182047f0203000004a7c8a9010cc6ebdc99c9f0a707040089040700800407070004070700000004077904010000000004077704010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039900
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,3,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨31,2,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 442 0x5bab8cb8d8c6d70101bfb09be6d6e3e3ae0391c9f2ffa9c0bc070400890407000004829d95a7970119bee1daddd2c935beba92a98e0704008900000407000065aabedf0101d68e85bcf1b407040089040707002b9bf8df010281c488db84c607040089000004c9020000040704c80403df0203000002cfaaf0870102a0daafbccfe7070400890000038b0200000407038a0402db02030000038c87f8a70102b0fb8184d4fe07040089000002d7020000040702d60402b30203000002888882b70102e4b2eeb9e2dc0704008900000000040701fd0401000049ea91bf010388f586d5aaaf07040089000001dd020000040701dc0401d30203000001cfbaa6c70103c383e1f2f3cc0704008900000000040701bb0401000000000407019f0401000001f5fcc2af0104c3a3f7d0bdf60704008900000197020000040701960401950203000001efd3dbc70104da9bb780fecc070400890407070002d582f6c5010688deb1d6c4070400890382b09dd3010696fe8af19007040089038fc0edc70106b3bdbda6a7070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b700
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
  have blk66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,3,true⟩,⟨19,1,true⟩,⟨23,2,true⟩],47,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 453 0x5b5dfc10114cff199c9e5adb531e7c8f7ddd7d807040089040700002bf0aee7a1010198fbb9f3c0cc02f1b69cdfa607040089000002b9e0e8870101b392a7c89ad5070400890000000004070181040100002de2d5a70101dd90a6c88bb50704008900006902000004076804650203000002a7b3dd970101ec8da3d7ccea07040089000063020000040762046102030000570200000407560402000051020000040750044f0203000003b4f3d79f0102d0a2b7d7f9bd0704008900004f020100000000000000000000000000000000000000000000000004ef81910124f88091a5fb9eb75091aded8f8db6070400891385f3fbb8c501599ac8b3ea8ddd01c1c4bdcff38d07040089000017e8aff3890101d7b8c4ffc2c603d3b388d5d00704008900005502000004075404530203000051020000040750044f020300004980ccf50102bed9f180ebdd0704008900004902000004074804470203000000000000000000000000000007d9bcab017edcd581d4bfde0289f4e6ecb3a60704008959ffe7d4e9010292f69fbbe6a304c0f1e9f2f007040089000002b4ec959b0102a5eccf8c8dbf070400890000000004074504010000000000000000000000000000000003c200
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,3,true⟩,⟨19,1,true⟩,⟨23,2,true⟩,⟨41,1,false⟩],43,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 524 0x5b7bfa1010ad4c686a797d9db1d849baf90ec810704008904d3fe81c0890121a48681c9cade5ad1ea9fc2ec07040089000050c6d6d4df016cb6c79ab0eb07040089709eb9bbcd0179d8aaff90ea070400897bddef9fc3010186fa8ee3f0e9070400890184fcadd6c501018bb085b090e9070400892ab1a2c5fb010198d1e994f0e8070400897dd599da870101a1bdd6adb0e70704008921acacb6e90101a5f3ccf9d0e70704008904072aadd6eeab0101bc819df6f0e6070400890000000000000000000000000000000000000000000000000000000000000000000000000298959de10168b78ce090940704008904070080000000000407149f040a9102010004070a8f0409e1020400005cd3f5f9017ca197e1ead7070400890407008000000000040703af0401000001e6adf8a101019d9df594989d07040089000001d7020000040701d60401c502030000029b96b6810101c28afbccd9bd0704008900000199020000040701980401950203000000000407018d04010000000004077504010000029dd2dde9010297b683d0978c0704008916969aa79d010704008900000000000004076b0401000001ecab91c90102a793c6daa1f5070400890000670200000407660465020300000407118cdeb10102fca2afeca3c40704008900005902010000000000000000000000000000000000000000000000000000000000000000000000000000048900
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk68 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,3,true⟩,⟨19,1,true⟩,⟨23,2,true⟩,⟨31,1,false⟩],65,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 643 0x1dbcb810105acf3cd80f4d49c09d2e0d191ef86070400890407000048bba1ebf7015de9f499dfee0704008939d688e8f90160b2e7e3f9bc07040089040726c2f78c9b016d9fa9d6f9bf070400892296b89ea90174fa84b5c6a70704008925e4828de1017f9dd2deacdd0704008920b6eff1ed010184afb9f2dff8070400891fe6a393d7010186f8adbcf9c5070400891ece8ed9c301018c8a94d1ace00704008946e4b9a9a501018ed3889bc6ad070400890cb8a9d891010193e4efaff9c8070400892afbb7b9ff0101a5e398b7ace60704008918b496d8eb0101aaf4ffcbe08107040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051c8accd016496bece9e88b30704008900000bab02000004070baa0408cf02030000000008cd020000040708cc0405f5020300003dd3958f0101d6c5f0d5c0cd0704008900000000040704bf04010000029c88ffaf0101e2d08ab3bad207040089000003d9020000040703d804038d020300000407029bd8b3870102a3feafc5dfd507040089000000000407028b0401000001b3a2abcf0102cf96afe7c4fb07040089000001dd020000040701dc0401d3020300000000040701b70401000001d1acd8f70103aebdf1febb8a07040089000001ab020000040701aa0401a302030000019fe380cf0103bfc3b098f7fb070400890407070009beeed70103e2cdb3f3cbf3070400890000019d0200000407019c040195020300000199020000040701980401950203000058b487bf010499da8bd9eb9d07040089040707000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058000
      (by decide) ⟨32, rfl⟩ (by decide +kernel)
  have blk69 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,3,true⟩,⟨19,1,true⟩,⟨23,3,false⟩],25,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 448 0x108e9491de93c70103b9abd4fb92ebcd810e9ea7f3bab582b03eeba7a5a9c6cc070400890196b2b7ddc5a101139894b1ed8abbc64f9dc7e6cee4f402dddae09d99b80704008900000407000019d08092b10104d2a7a2a5e0df1395f4dc879254cf87cb96070400890000001bdb9481efa272b6a9aced0706008901d7ae8ee7010fbc9497caa1bc1dc6feb8c1ac0704008911efe0b2f9013fdfb5f1989979e492f0fc07040089000000000182a09701018ed5f59da5eaae9d03bdb4e7decab2fc0704008908ef86f58dff010dabb39fca899a29d2b5ebf9ef07040089040706000407060031cdf9b701118ad7db95c1e432ed99f7c8ee0704008942b58dd2cf0135a2cecdc581019ec9a2c5fb070400890000449affdf0114bedcedc585ff37e6def6c9c60704008931fdcdecf5013cf6ddb7e2d101a5f78c8a94070400890000019aedd2c7011bbee090d1f79842b28ee6fda70704008926e8c8d889014ae6a1b2dda901b4d2df92c707040089000004072a8982bf0131b4a2fcf3ede667d6cdcbabd40704008960fdeaeb85016b90bb8cf3b001e0e5d8abe007040089000000000000000000000000000000000000000000000000000000000000000003bd00
      (by decide) ⟨12, rfl⟩ (by decide +kernel)
  have blk70 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,3,true⟩,⟨19,1,true⟩,⟨23,1,false⟩],25,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk61 (.cons blk62 (.cons blk63 (.cons blk64 (.cons blk65 (.cons blk66 (.cons blk67 (.cons blk68 (.cons blk69 (.nil))))))))))
      400 703 0x19a99c6adcc04fcd8fda807060089000001e5fb91010699ef9cbdb4d79513aeb5e2a3d0880704008931839da2e9014a9cc3e0e18f01e7dc989b9e0704008904070600040706000190c6d1010ceeffe3cb999bcb2385b8cb90f091070400892890ec8a939b0126a6d8a38ad4d968a880dfc5e30704008900001ca8b691c9017281d7ddd68302b6c0c0d0d907040089000003a98ab9a301018284849ba9c007040089000002a5020000040702a40402870203000001cec8d0db0101a4c4dba5c3da070400890407008000000000040701ad0401000002be8dfefb0101cb8cdfa0bfba070400890000018302000004070182047f020300007b020100003ad8b7ab010284e9ffd7b58a0704008904070080000000000407670401000002a6e3d0f30102a4b2ede8dbcb070400890000000004075f040100005d02000004075c040200000407000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006070000000000000000000003c1dcdfee80cfdf0102efe683d4b193b59508fc9fa7c2e1a0b4070400890ccfba92d7870122b1df9d85e9d26bae83eaa4e7070400890407060003fd81e78f0101b4f6bf85e7df0704008900000999020000040709980402000003a79adea70101e4f89dda89ec070400890407008000000000040702b70401000003edefefc701029accd6f282cc07040089000001c5020000040701c40402000004c585c19b0104f8e9b486d107040089040702e983e4990105dd99c4c8800704008902f8ab8af70105f1a394d58a0704008903c0d3d2e10106adc084fca60704008903d9d5d4970104a9d9c4f6c88e0704008904070080000000000407650401000000000000000000000000000000000000000000000000000000000000000000000407060004070600000000000000000000000000000000000000000005bc00
      (by decide) ⟨12, rfl⟩ (by decide +kernel)
  have blk71 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,3,true⟩,⟨19,2,true⟩,⟨23,1,true⟩],47,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 439 0x6e4bcad011188b8b08a8c91dc299bd0cdbccdc1070400890407000027c2f8d8cd017ec9c2fdc58502b1d89ac2b3070400890000028fdce5fb0101949dd5d7f5a807040089000000000407019104010000730200000407720402000002e6aff4cb0101c3aed7b8d6b307040089040700800000000004076b04010000000004075d0401000057020000040756040200007fb0adb30102969fe080edb007040089040700800000000004075304010000000000000000000000000000000000000000000000000691ecfd011ec8a9b4e5ccfafe42a7e0ad8ea9830704008917abd0cda8e10149e8d0b1a0b6d001a092dbfa859407040089000060929680950101b2a382b0beff0382e1d5b7990704008900005b02000004075a0459020300000000040755040100004d020100003d99e0a90102a7d0c6e582a70704008900000000000000000000000000000000000004d2e6bd0130aaecc9a3c8f7e165b69eca83a5c3070400890495a1e1ab8f0168eea880d9bb9f01dc84ed9093df0704008900000181c6c9f1f50101e3bfa794a8ee03ddaee793b90704008900004b02000004074a04020000000000000000000000000000000003b400
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk72 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,3,true⟩,⟨19,2,true⟩,⟨23,1,true⟩],41,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk71 (.nil))
      400 677 0x18de4cd0108e98fe7baf09ab2188387d2fa9bd80704008914d2dde8d1d5011bc588b9b78e9f4b80978195fd07040089000062ff828d9d0155fce1fdc38201ea92b6b588070400890000000001feccc7850166e8cee6d8f207040089000000000407059904010000029d0200000407029c0402870203000000000000040702830401000013aa99ed0101a0cca1899bdc07040089000001af020000040701ae0401a3020300002299d0bd0101abbcca8bf3fa07040089000000000407019f0401000002b9a0dabd0101ce9faaea938c0704008900000000040701810401000000000407750401000002d39881950101f49ce489d3f4070400890000710200000407700402000001d086efc501029db4f5eab6b207040089000065020000040764046102030000000004075f0401000000000000000000000000000000000000000000000000000000000000000000000000000001f197fd010ad2ecaabd9ebbe21cffcab7e2d8a8070400890cecaa82b5ff011fd8ebecb2d2e856a8b686c38207040089000078efed90d5015eabf0bc85fa0280f7bff59007040089000002c99ffae7016bcbff9bddf5070400890407008000000000040702ff0401000001f4beb9bf01018892cf82988b0704008900000000040701c90401000051e0e4df0101a886fed7c2eb0704008900000193020000040701920402000002e5ddd7cf0101b3b7f99aea8d0704008900000000040701870401000001b0d5c1cf0101d7e9a8d9aafb0704008904070080000000000407710401000001b489d5f70101f1f8fdceea8a070400890407008000000000040767040100004e9bf6970101ffc8b886dcb30704008900000000040763040100005b02000004075a04590203000000000000000000000000000000000000000000000000000000000000000000000000000005a200
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk73 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,3,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨31,1,true⟩],67,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 424 0x55e9020000040755e8042afd02010004072af4040fb5020500005ebacde30101b1c38c9acd80070400890407008000000000040708bf0401000040c9eb830101bbc2c098a9bb07040089040700800000000004070681040100005ab1a9d30101db92fecfcea207040089000003af020000040703ae0402ef0203000047c69cfb0101f1cd9aa89ea80704008900000000040702d5040100006998a2a3010295abaefae9d2070400890000028d0200000407028c040200000000040701d7040100000795fdab0102e499f3b7c5d307040089000001c7020000040701c60401bf0203000001d7d4d3a30102f2a6fdd0c8d207040089040707007ed3e08b01038faaa3a1d6aa07040089000001b3020000040701b20401a70203000001fcfec7fb01039ea0bed9e183070400890407008000000000040701ad0401000062b2c0d30103bcf686e8fe90070400890407070004077eabd49b0104d4bde7ee809a070400890407008000000000040701890401000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a500
      (by decide) ⟨33, rfl⟩ (by decide +kernel)
  have blk74 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,3,true⟩,⟨19,2,true⟩,⟨23,1,true⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk72 (.cons blk73 (.nil)))
      400 596 0x40746a49196fced0104c6d8e8adc8a48407fddaedab89930704008900000407000031b486d59d012dc0ebb0b7eee30704008900001ad702000004071ad6040dad02010004070dab040b810205000005e28b8ec30156928cb2ece90704008938d9e0a9ff015ab2b3e6c7a60704008909baf4d0f50160e2eef48f820704008919f8d981cd0169a3bddbc3fc070400893adb8ba0a9016dc3e58f9eb90704008917e79ca2cb016fd3f8e98bd8070400890989a5d8c70173f4a09ce695070400893b8b8adea50164c3f49e9ae19b07040089000001d3020000040701d20402000022e7bd93fd017aa4dbaaadf1070400890407129cfd8e8f01018db68cd385840704008910bebac285010193e6c7e0cce00704008932c4e9e5a7010195f6dbbab9fe07040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f8e4bd010590f3a2b6a6db941082e7eecbefb1070400893fdc818d810152b9aea3e2bd070400890cb19f8ecf015bb7e7a5efd6070400891af890d2d9015eb7a4fbf48907040089040759fda9eba3016db4d9aa8a890704008939c1c8c98d0170b497808ebc0704008945a8b9dabb0179b2d0829bd60704008908e6ee82d7017fb1cbaea4bc0704008913bec8e1bd010188b084b0b1d50704008916caf6ced5010194adfb88c3a20704008957d2f2889101019aacf6b4cc8807040089000000000000000000000000000000000000000000000000000000000000000000000000000000000407060004070600000000000000000004d100
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk75 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,3,true⟩,⟨19,2,true⟩,⟨23,2,true⟩],41,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 405 0x1b8b3a1cb0111be8f8dd7db822a9da288f38f070400892f8e8f8e830136c38286afb70183d6fdda92070400890000000070849c890105dbd5c685ebd99c0fc8d0bc8581e50704008905fbf7a1a9a3011181f7d3b5d3da2eabb2e5f48707040089000032d88ddad10132cc93de89940189e597e4ed0704008900000000018e9db4bb0116ea84bae98a8d3790fed8f6b6070400891ca898fbd5013e8ed4b9d5f8019681cbfaa20704008900001ef0e0c3012093c9e4d9eb9045e0dad3fb99070400894ba8e1a4fd0150a69dc3d7fa0704008912cdeee0db0152f6f5f88cfa07040089238192e9c5015ae8ff95abfb070400890eecf3e8f901608aaffe95fc0704008937acac8db70162db88b2cafc070400890000000000000000000000000000000000002ad5cef3012983f5db92deff568cb5fa81b90704008940c08ca6a10158fbafe3f7f901bad6e8bac10704008900005ae1929301308f86d38889ef5bf6c68283ee0704008959ca9bb4d70164f4f0aaa58c01c0e582c59c070400890000000000000000000000000000000000000000039200
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk76 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,3,true⟩,⟨19,3,true⟩,⟨23,1,true⟩],37,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 436 0x20d3a6ef0161c4d09f9697c88502b0c0b2db89f8a40704008901ae99c7a99701098fa0a0aaa7c21cbc8da3afd707040089040706000407060032c994f701048bb396eeb1c8ce0b91b6fa96ebd3070400890e858fade28f010ce1fdcff8fdaf22e1fefd9096070400890000000029dff1c6e70127e793f1adbe6cb495bce3070400890000000039a998f7010e8182cdaeb19726938fa1d5ae0704008914becc97fd0129d3cbbadc9971b889b5cc070400890000018496f09f0112e5cc9ba683e02db1deda89cf0704008920b9b2de8d01358efed3a5e107040089399cd3ce83013af3fdfb91f20704008920899ded85013ceafddde0cd070400891fecd4a9fb0142cffd85ccdf07040089189cb68cc70146bdfccaea95070400890894cdc4a90148b4fcadb8f007040089000000000000000000000000000000000000000000005ac2f8b7011abc94cba7b0f939b6cb8580dc070400892e8e81c6e3013ff0ecc79bd7018acbcd91db0704008900000188f9a9d70121e3d0b38184ae46f0c3fdf5bc070400892a9688b38d01499ecec39e880199d7a8fc98070400890000000000000000000000000000000000000000000003b100
      (by decide) ⟨18, rfl⟩ (by decide +kernel)
  have blk77 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,3,true⟩,⟨19,3,true⟩,⟨23,1,false⟩],25,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk76 (.nil))
      400 618 0x40743b0efe0f8c9010d95f1fed2bcd58e36b18cabf9d9ac01f084ebb994d007040089000001d9ca88898f0149a6a3ee90b2bb02aed3deb289e30ab7ed97e5df0704008900001ba8fe86ed0103b5aaddb19ba70e8de1fdbaca070400890ec8a4ef870104abc6c9dfecb10f81f493f1c3070400890fa2f8b4a50105d79bd5f6998811deaad796ad0704008910c6eca3b10106c8dcc6adbb9913c6cf84849f070400890d9294a18b0107c1c9d8dbe38014bae19abb98070400890798a3c5f701099cc1a6c486f116a385c7a98a0704008919d590e295010bc2e0d8f1fb9218ffbc8acdf40704008918fdbec2fb010d9ae5cf8fddfc1bdbf2cdf2df0704008902a3f895cd010efdf2c0c1f0ad1cd084e4a9d80704008900000000000000000000000000000000000000000000000000000000000000000012f8fadc969a4e9cdde7f50706008977d2debf010b9ac3a0e9a7be149a97f387d40704008912f4e7a7d7012fc090c0d6aa070400891ee981db990130e6d1e497ee0704008924bbe8888f0134da95cedcbb0704008912c6f5d9bb0137a79895dfc307040089048195f389013b9adc80a4900704008911f4aed0c10140b4e18eaaa1070400891da783ab8d014381e3d5adaa0704008926a7bde3b70144a8a4f8eeee070400890b89ceaca30146f5a7bff1f70704008924c7f0d18501489be8e3b3bb070400890ed6b7b6b1014ae8ebaab6c40704008917a78cdddf0153f6b4a381a20704008913cad3d28b0156c3b6ea84aa0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e700
      (by decide) ⟨12, rfl⟩ (by decide +kernel)
  have blk78 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,3,true⟩,⟨19,7,true⟩,⟨23,1,true⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 418 0x3cb0201000000000000000001df0201000001cd0201000001c50201000000000001b30201000001a902010000000000018d0201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cb0201000000000000000000000001a102010000018b020100000000000000006902010000000000000000000000000000000000000000000000000000000000000000000000000000000005e10201000000000001b30201000000000001850201000000000073020100006702010000610201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018b020100000000000000000000000000000000000000000000000000000000000000000000000000000000000001950201000075020100000000005f0201000000000055020100000000000000000000000000000000000000000000000000000000000000000000000000000000004b020100000000000000000000000000000000000000000000000000000000039f00
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk79 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,3,true⟩,⟨19,4,false⟩,⟨23,1,false⟩],25,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk78 (.nil))
      400 514 0x60083000000000005008300000000000000000000000000000000000000000002a10201000000000001d30201000001c90201000000000001b90201000000000001a7020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004099d2e3ed0107b2d3ab9adee78f1ec4e0aea48bbd0186e4b6c7eed10704008900000dd4abd0e70131e9b89199c2f301cddcd391abab078c82eef8c707040089000010eaf8e5010af0da84fb80fce72cf6c29cdeffe501c6a5cc83a3990704008903c2f0aca4e3013cc5b5e7f7c48601f9fdcdd6b7e208cfaee8bfce0704008900000983c0a9e90102e7faf2c3daae0bcea4dd82e70704008914c3ffb1fb0103c9a18fcafaf40cadef8feeba0704008911eaec8bc10104d6c58af7ee890ecccea8b1b407040089048cf0b3dd0105b3faa5dcfafc108be38e88da0704008904ba9682af010697b5daeae1e110ebadc0f4ad070400890dba9398c50102e58affa9a7aba406deb2da91d2e90704008904c9c2a1c7ab0107cbcdb9fdafb412aac2a6cbd30704008900000ad7bbcbf10109bde2b88be3fb14c9a1bf8ecd070400890dc8b7c4df010aefc8a9e1f5a116e880d7d1c607040089000000000000000000000000000000000000000000000000000000000000000003ff00
      (by decide) ⟨12, rfl⟩ (by decide +kernel)
  have blk80 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,4,true⟩,⟨19,1,true⟩,⟨23,1,true⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 626 0x483aaa301079fc2fce8d995fc13de82d3f780ae0704008903e090bbf0e10115c8ffdbfec5923adfa88aeea60704008900004d8cf6c7cb01409ac9eac99b01aeeec0f3ea07040089000001ada9d1f901499dfdbaa7d707040089000001c1020000040701c00402000001b7ab95a1015cd5aee3e4d4070400890000018502010000248b8e810172b19d9194980704008900006b0201000070b4ab91017a90ebf6bdbf07040089000065020100004ac2b591010192f2d6a985e407040089000000000001d0e9dee90101a4d6b0f7caf907040089000000000001a2eaaec90101adf8fddfc0d007040089040700800000000000000000000000000000000000000000000000000000000000000017c39992e9b2fd0104a1f1a28996d7d7b90aa6aec3e5eeaacc0704008904d59495e587f3010bced59385e4a1b01c86b7f484a7940704008900000407000047d985a2e70159beb4b1d4870704008954dcc2c5c901639ed5acbbbe07040089040728a88cdab101709f81a5c5b10704008919b0c0fb950176df97a28aab070400890000000000000000000000000000000000000000018ed4d3e50164f29d9fb5a40704008900000000007ad9b7c5017cc4dbfdf8b2070400890000590201000055020100000000000000000000000000000000000000000077b3a30114e6c9beb69a8f972d90b7a5e6b49b0704008903a392b5a0bf01329eaeed9ec6c56cfecffa818b07040089000020eecec38b0179a9ddafc59602879bcef48607040089000002b188e3df01018be1faa18ed80704008904070080000000000012c1aecf0101959dc0b5f09f070400890000470201000000000000000000000000000000000000000004ef00
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk81 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,4,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨31,1,false⟩],57,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 418 0x2cf82ed0150a1a493e0b2b1cd01a8b586cf9c8da50704008901c0cbdef8b1b30102cbb2db8d91d5ad05b7b1e0dedbc2070400890000040700001a94a5eaf3012c91c7af9b925ccee7cbf007040089000000004af4caf50153f6e0cae7cb07040089040700800000000004070b9f0401000001b0b282c50159ceb9ddcdb207040089040707003bc0b4c5016be4d3b4bbb207040089000002f5020100005d81fdfd0178eadb87e1f1070400890000029d0200000407029c04029b0203000073bd88dd017fd1c2b984a307040089040700800000000004070281040100000000040701cb0401000042a38ce50101a4b9aafbc7db070400890407008000000000040701b504010000019f0200000407019e040200000198f39cad0101dfe7d494b4d3070400890000018b0200000407018a040200000187f4c8b50101f2b9a3808a8b07040089040700800000000004070183040100004eeb88bd0101fc85edfdc3fa07040089040707007b0201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039f00
      (by decide) ⟨28, rfl⟩ (by decide +kernel)
  have blk82 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,4,true⟩,⟨19,1,true⟩,⟨23,2,true⟩],41,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 502 0x53c0ab9d0103b0d8a398b99ff7099ab1e2c883a5070400890bcb8da3d8e5010ac6e5ffa18cba1cdee283b6d0070400890000000019ab8fa7b7011fc59ad2f0b7070400890390dba9930122abd7e3a1c7070400890da496c9c90126c5b3bbeb9e07040089068fed9287012adf8f94b4f50704008911ee918b81012c92addccdbd0704008918c99cc9df0130ac89b597940704008913c8d98dfb013392c6c5c8a3070400891affaae5cd011dfd9e9eaf85dc0704008904070080000000000407670401000004071fda9de6af013bc5fdf6dbd2070400890000000000000000000000000000000000000000000000000000000000000000000000007b9af38d010bcaa2bda0fab21fc4e8e5bbd8070400891f98cf978f0122b7c7cbd2b85de3c8b5b20704008900002a8186fb0105da9da7a0bfabf40de3c998e1e693070400890789e1aef4e5010fc4d5e3d6e2ad25c2e9ddb4bb0704008900002ad7def2cb012aa38388a4ef668c9187ea0704008900005dfbe3f9010987e39df8e3a8e813d48fd8e9e8dc0704008908b185cff2ed0115f0f6efa09fd72fbccbd2fea10704008900001eca95edb10134e7d28bd4d272c8fe83bf070400890000318c92ed011bf69fdaddcb963acc87e4948107040089079cf2ecab013ecc83f0a6a607040089000000000000000000000000000000000000000003f300
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk83 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,4,true⟩,⟨19,1,true⟩,⟨23,2,false⟩],25,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk82 (.nil))
      400 662 0x40746410000040754460000040701834c00040702ae52040703d75600040703a8610000040703900180040702eb01952000830407000002dfaabf9db5013caec1d5d3f6a701f99f82e1d6a508cc8dab8bd9070400890000128887ba9f0102e8a486feacbd0bcfced6d3f4070400891092848c9d0103c9d597b389a50cafa39d8788070400890481d8ab870104d788c3fab9f60ecea0f0a0c3070400890abeb4e1cb0105b4c7ed81aab8108dc9fd86ea07040089058bc0b0890106988e9ae2aaba10ed9ec3b9fe070400890f91d7efed0107ccb9d49db5ae12acc7d0a0a507040089040704c0ce92d9010af0e1f2c5dafc16eac2f6d39c07040089000000000000000000000000000000000000000000000000000000000000000fd4dcfb89c640d5ca94f607060089578df7db01029f9e95adfbbdc50485ead5b0cea30704008907a2e7d2fcc50109a1f6d6eb9aa710da819cc6c907040089000000000cc7f785c901258fa3daadd00704008906aba8928d0127a2cb94a6aa070400890384c2bbc30128ac9ef1a2d707040089040717c1959f99012ddcc1c290b7070400890a98ab90930130f9bcd985be0704008902cfbab0fb0135a08bccf6f10704008913fbcccdff0137b3b386efcb0704008916dfc5afad0138bd86e3ebf8070400890c91b3bd91013ad0ae9de4d10704008902aac39ca7013bda81fae0fe070400891ac19e8bcb013deda9b4d9d807040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006dff8d850150d0fd86bef9cbdc01fbddcb8af3adb9070400890fe7ebdb9d0107c4fb83f3ddd217c4c7f39b930704008904070600040706000000000000000000000000000000059300
      (by decide) ⟨12, rfl⟩ (by decide +kernel)
  have blk84 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,4,true⟩,⟨19,2,true⟩,⟨23,1,true⟩],41,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 406 0x2a1fce0b10108dddfb4ada99d17e489a4af880704008901acfe84e7f9011b9db3dceece4a949584fc070400890000000003e2c298890109cac4e89382da1a8cade595de0704008949c7f1b5a3011cbf91e3ebc54dccd18d8907040089000003a9da99af0104dc9fcaefd1a8b00bb3a886f7efdf070400892ac7a2f0d7c1010cedc9e2ffabbe1f869cb7c4aa07040089000001aff6a8ba930124aaf9bce2ab0704008901bcf3c699dd0128a5eaf492da0704008977d6e3f99b0129cee686cdbf0704008936cc88b7e5012dc9d7bdfded07040089399c82cc9901309bcde2f3b7070400895ebafbe6f70131c4c8f5ae9c070400890000000000000000000000000000000000000000000001b7f2e8a50107bfd8aacbf0b7e210a28587e5d9e4070400893bb9fbbcedc901128ddafc8debe627a4a0bcfdb00704008900000194cec7f4bd012bd9bbe7e0da5ee6fdb5cc07040089000001c8d2c68901178dd09a8f84f130be95b4da99070400891983f0ba9301328ce7d297a86990b1cdf407040089000000000000000000000000000000000000039300
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk85 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,4,true⟩,⟨19,6,true⟩,⟨23,1,true⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 410 0x1e10201000000000000000001b902010000000000000000000000018d02010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078102010000000000029b0201000001c90201000001ad02010000000000018b020100000181020100007502010000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f30201000000000000000000000001850201000000000073020100006702010000610201000000000000000000000000000000000000000000000000000000000000000000000000000000000000019702010000018b020100000000000000000000005d020100000000000000000000000000000000000000000000000000000000000000000075020100000000005f020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039700
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk86 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,4,true⟩,⟨19,3,false⟩,⟨23,1,false⟩],25,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk85 (.nil))
      400 474 0x31020085000000000000000008008300000000000000000000000000000002b30201000002a302010000028b0201000000000000000000000000000001ab02010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004cf3e8caf3010587e0aa81dddd8614f2cbd6e1fee25c9d8be8f2ce07040089000008b2e790a101228be6e8aacaa2018ce2a4b2f5f304eda8fdabd707040089000049e8efeb0107b8f9f3d0f48bd21edee2d9a8f3f00187d7a1fcffbc070400896ede92d0dd0129b6c1dbb4a9e601ab869fed85af05f2fcd7cfc30704008900000001f6a6c3c6c6df07f8fe86b3e6070600890bb4f5fde50102b8f0a3c8e2fd08bab1b2b380070400890ea6e6cab30176c7a3a7de878302f290bca4d19e07040089040706000c92e5fcc30103d9bbeae9fad00b81b28eafb20704008901c2dabdb101049dc3a0b796e20bc2e5baaed607040089038ca8c6b5010598e8c3cce3860cc5cc92ad9d070400890fb8d8beaf0106bec28ca5f3be0e89e696ab880704008903a3ff8d810107b8968cc5c5f40fce809aa8f407040089000000000000000000000000000000000000000000000000000000000000000003d700
      (by decide) ⟨12, rfl⟩ (by decide +kernel)
  have blk87 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨23,1,false⟩],25,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk80 (.cons blk81 (.cons blk83 (.cons blk84 (.cons blk86 (.nil))))))
      400 597 0x7f0cbd50101cf9cdc82decdb8e606d7d1b5e282bfd41dc0ccf1dce3980704008902abc4d5befdbf0109819fe3fcc5a1c02599e6a996f0ba01a499ccba95b6070400890000029e85f4e5910132928483b49af601cf84a19299c40791e6d4bec80704008900005d88ffe8bb010296ffedb984b008ffffb3b1ca27dcd5d186070400890000000cfae9e8b9f535c1acd4b60706008903c389d98101079e82e6e6c4980de98ef49481070400894fddf2ffff011de7e1e8b98638f9e8dcb8070400890000000002fdd7b28901069ebcd280beef13bce5f3c2fe0704008904070600000000000000000000000000000000000056ebea9ea502e6c9cfb307060089000001ee8fe30103bf8aba90a6c88a0af3e299afe2b70704008931d7d4d0eb0129e6b2c5d6820182bfd5feef0704008904070600040706000497d6d30105bf87e193d7f3c510aceab98285c70704008905b2e0f1c8cb011192f5d7b3f2a63385dbaaf0d80704008900004c89afd3830135c49ddedcb5019fadabf09707040089000001dd9cb2d3013ae8bdf4ac9007040089000003cf020000040703ce0403c9020300007091bb9b0145fdf2bc859a07040089000001f5020100000186c2ce930158c6f7c5fcab07040089000000000407019b04010000790201000063b08de30174db8e9d80920704008900007102010000019f90bbe301018cb0ab95cedb070400890407008000000000040761040100005b02000004075a040200000000040757040100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d200
      (by decide) ⟨12, rfl⟩ (by decide +kernel)
  have blk88 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,5,true⟩,⟨19,1,true⟩,⟨23,1,true⟩],41,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 581 0x3b8dbb70101def68cc087f79b0597cadae5b2a5070400893fe993bacf0105b7f7bce1afca1097cee7bcc407040089000016cfd59af50111e1d3f9ffcb0704008906d7fb80c701078de59abea18307040089000001f50201000012e7d6f1eb0115daa9e682ef0704008911a7a1a18501188990c0b8840704008904070fccf5ebcd011b9ceee3d4a10704008913e9f8dda1011ce6ddf5a2af070400890bd5e5baef011dcbd5be89b607040089000000000000000000000000000000000000000000000000000000002ba5fba5010298b593e68cfda605fbd7c8fdc6d20704008901f0d6d8d3b70106c2da85d2a1fc11e19e89f5dc07040089000007a5f1afd301149ec0f8ddfe0704008908b0dee4e90116dbadf7bcb00704008917eaece0e70119989af69ae307040089040710ba93cfff011cbed6f4c3a60704008906fc889bdb011e91f4f3d7c8070400890af8aae7d5011efbc3f3a1d907040089000000000000000000000000000000000000000000000000000026b18fd101039b9ac2f4effac107e18daba1c0ff0704008901d193e7c8df0108dfeea6dba4fb1590c997bac607040089000009efc1c5cd0118ddb69aafb30704008916b8d89ec3011bb6afe1e0a007040089040714cb9b8ebb011f82a796a1b1070400890000000000000000000000000000000030faf2fb01058d8b97fdcbf2fd0b88ef86bbeea80704008906cfd9b0b0f7010ca99fc2b192cb1adde9a1aff70704008900001c8e86cfb9011ee3cf8388bc070400890407000000000000000000000000000000000000000004c200
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk89 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,5,true⟩,⟨19,1,true⟩,⟨23,2,false⟩],25,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 430 0x759e9f01018d80e098decac3cb04c69bf0a48ad4d31489e4fceaa68f070400891d81848083c9010690dd98f1ac8ed719a895b9aadb9a6fddb6f8d2be07040089000047d19ce3cf01228f93a9e881a0018cf08dde98da04ede5feead607040089000004a3abce8d0101cbcdc9a8b4f906c8d989c7e5070400890bd9b4caa7010282d1fdcbfa9606fee0e6b0950704008903fdf6a2e1016280c7c5eab0b702b1fbc0929a86070400890407060003a0a58ac9017dc1f8c8cfc7a302f5d099c0ae99070400896ae9e49ef1010387b1bfa5c3fe098d87b6ba8407040089000006bfef91e1010196c5cce58bd39b0399fef4c4aac10704008903ebcb8c8fcb0103bfd2c889d68909c38f93a2b30704008900000ab89fac990101c9fcec82e1999403e7e587a687ce0704008901eedfcdedb70104a5c7d5ebdcd60aaf9eccf39307040089000007abf18cb50105aec3e4e5ba9b0bd1b5e3aca2070400890bd9e9cec10102eb81badd94eaeb05f9dda599c2d80704008902a4d4a182bb0106938bd685af970cf3ccf9e5b107040089000000000000000000000000000000000000000000000000000000000000000003ab00
      (by decide) ⟨12, rfl⟩ (by decide +kernel)
  have blk90 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,5,true⟩,⟨19,5,true⟩,⟨23,1,true⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 454 0xac90201000000000003d30201000002ed02010000029b023c2334048d07f2305e01080502000001e10201000000000000000001b902010000000000000000000000018d02010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078302010000000000029b0201000001c90201000001ad02010000000000018b020100000181020100007502010000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f50201000000000001b50201000001a50202bb079603ac04931b0e0401080502000001850201000000000073020100006702010000610201000000000000000000000000000000000000000000000000000000000000000000000000000000000000019702010000018b020100000000000000000000005d020100000000000000000000000000000000000000000000000000000000000000000075020100000000005f02010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c300
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk91 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,5,true⟩,⟨19,2,false⟩,⟨23,1,false⟩],25,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk90 (.nil))
      400 475 0x370200853402008500000005cb0201000003b10201000002f10201000002d90201000002b302010000000000028b0201000000000000000000000000000001ab020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003deb19780b50103bb99dec0d2d7860ea5fef5d9b08f3f8d9a90a9a307040089000008cbba89e70117a9ddbaaa95d860a896c3b6a203a98e82a9be0704008900005afaa0ed01058beaebff969bde1583b994cf95b75ce7bec0c2eb0704008903b6e88bf5d3011cab80c4bad4f17580829ad59b0484b585aac707040089000007d7e9d3e90101a8bcedc1b8dc05b7d1fdfdcc0704008923bd92a7fb0101d681f49db28f05e4b08ed0e8070400891ddcdef4c101029891eed7f28006eacac0cabd070400892c99f3e59d0102c3eea2f0fc9707c486e1f0f50704008910d3e9c9ef0102f2b5868787d807f0e4f2c4920704008921f2c9b7eb0103c6dfdd9b96cf08caa193eaca0704008925a5fb80f10104b88bb995a0f209d0bbc5e49f07040089329cdda2df01058ba6fa87e7860ad6d5f7ddf407040089000000000000000000000000000000000000000000000000000000000000000003d800
      (by decide) ⟨12, rfl⟩ (by decide +kernel)
  have blk92 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,10,true⟩,⟨19,1,true⟩,⟨23,1,true⟩],29,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 445 0x1f10201000001c50201000001b70201000001b102010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019f02010000018b020100000000000181020100007b02010000790201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019f02010000000000750201000000000065020100005f020100000000000000000000000000000000000000000000000000000000000000000000000000000001f502010000000000790201000071020100000000005b02010000000000000000000000000000000000000000000000000000000000000001c1020100000185020100006b0201000065020100000000000000000000000000000000000000000000000000000000000000000059020100005502010000000000000000000000000000000000000000000047020100000000000000000000000000000000000000000000000000000000000003ba00
      (by decide) ⟨14, rfl⟩ (by decide +kernel)
  have blk93 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,6,false⟩,⟨19,1,false⟩,⟨23,1,false⟩],25,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk92 (.nil))
      400 609 0x2c02008500000000040083000000030083000000000000000062a9cfbbef010eaae1efd8ccc0e93b97e6d9c8d4c802859e838baac407040089000003dab5dbe301018d91affcf58be104c6e0c1fbc2ab148c93f782970704008900000d85a3af011ee68ccdf985fbe07f9586d2adce9a04b1a3c585fe96070400894985d9ac9d0101cfb5cbead9b2b406d8b88fea8df41dc49299dd8807040089000002a881e5f10101fad3e3be9af3f1088afaf9dfeaed23d88d83a6f1070400892984b8a6a7010aedd2bae4c2e12ce9f1b0d4d001c5edebcdec070400890000000000003f0200852ea3e4bbb2f1012d81cef2bcdbfd9a01b9edf396cda4fb06b4abd98789ff07040089000016e7d992c30102af9ec0f5d5a68f09e48aad8b818f2b96b6c2cafb0704008900000aace6b1930102f0af89afcfebc80bf180a6d9a4b234b9b1f1b68e0704008901d0aeb9f599010ffaa3aec7bcbe41f0cffa85fc02a2e3ee91e007040089000000001cfad68b0103bbc4fe95bbecb70ea7b1bed0b0e73f93aea68ab3070400896da6e49d9d0113a3fde5ffc6f44fceb0dae9b402dfb29dcec80704008900000072d4b9bdec8d03d9b7c487cb0706008904f992f5a5010191d3a992e4f403f7efe8a59b0704008906af90a69f0101bed2f39cc09e04d398d4feab0704008907b1e3cf830101dcb38cf2b7fe0590899db9e00704008903dedcb5f10101fc8a878f93d805aec1c1d7ba0704008902f8eed9f50102b5bbde99ee8f05ebb28a92f00704008904ef9fd4ef010382cbf4e3eaa306c6daf6ebff0704008900000000000000000000000000000000000000000000000000000000000004de00
      (by decide) ⟨12, rfl⟩ (by decide +kernel)
  have blk94 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,3,false⟩,⟨19,1,false⟩,⟨23,1,false⟩],25,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk70 (.cons blk74 (.cons blk75 (.cons blk77 (.cons blk79 (.cons blk87 (.cons blk88 (.cons blk89 (.cons blk91 (.cons blk93 (.nil)))))))))))
      400 643 0x8e8fac2bfa324b5c08aa20706008913ea9da101018afcc5d1debd9d02a3cee3fba0af070400897faeb8d0ff0104bde4cfaa8def09b481a6baef070400890000000001d3f28a930112bddcb3caab0704008904070fbccd9b8b0114f3e68fa986070400890da785e69701168eeafd98b307040089048eb2c4d90116dcadb490890704008911a8e0bacf0118c4f4d8f78d0704008901ebe7bdfb0119dff9c6e6ba070400890bd38284c9011bc8c0ebcdbe0704008903bcdfd681011dfecac7ac98070400890c8b9bd2cd011f99cfb59bc50704008901ebe4b1f7011fe791ec939c070400890b88b3cce301218296da82c907040089790201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040dd83af012db48bd7ead093ea018de188b1b783bf070400890194c2c2b3d701049fb3beac99cb0da0bceb9cce070400890407060004070600000000000000000000000000000000000000000000000b8be7dfaee4fb0102eecd95ec90bfd2d00be9dbc5c6dcf28534999cf0e4a791070400890407000001f0fc9e95cb0158daa59ea6f3ae02eea29df0deba0cd0d0bda2860704008900001f90f29f9d0103edd4d2c0aec60ff6abf9e8cf46a4e9dbe3070400890000001781b6c5a6a45f81e199fd070600890d9ea6b50103edaccdb087ccc305f8e9e6aeadc40704008908bed5f9e8db010ff4f5bd85a2ce18c5a2d4f0f107040089000000002090c58185013eb4ed8bd4ca658ffba4cd070400890000000070e9ef83010b89e7e5c3bbc322caab87f1de07040089040706000000000000000000000000000000007fcbff92ce048eeba9ee07060089000000000000000000000000058000
      (by decide) ⟨12, rfl⟩ (by decide +kernel)
  have blk95 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 439 0x30d3aed2a693c7011da6f0e0e4d2b98c238784bf92dbb607040089040704070600040706000c81b0dff493c70122dedcf5dad9b3cf28e5ebf8cea9c6070400890407040706000407060025d4bcafd1b2870126e2cfc1bbd9c0fa2bf5b093e4bcca070400890407040706000407060044aff48993e8970132a689f68cd6cb9932d8e2d8e5bc83070400890407040706000407060010a1a5b0c5ad870152cebfebb0b6fdf650dcaaeaefe7c30704008904070000040700007594acb10157f3a0cc98c807040089040707006083b1e901608996d6dabc070400890407070064ccc2c10162f092eaa2e107040089040707002beb88810171c0bbc4c5d807040089040707002b83bea90174c6b688a4fc070400890407070000000000000000000000000000000000000004074282a6c6ef015daac8c1dbe65799e0dba207040089040706000407060017bab0e2b3fc870176c890b881c5eada6d9791f38f9e9a0704008930decbc5c5016980ee9792ae070400894f86adaa8b0170b9f78cebce07040089000000000000040706000407060004070407060004070600000000000000000000000000000000000000000000000000000003b400
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
  have blk96 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩,⟨97,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 403 0x407040700800407070004070700040700800407040707000407070004070080040704070700040707004c93bcaf012eed82dc9cd40704008904070700040700800407040707000407070044d3a4e7013fb7efbedbdf070400890000000004070393040100004d9ab0af0143bb9bf6e5d007040089040707001ce2f9f70149ddfbf5cedc070400890407070004070080040704070700040707002debd8df01578ebf8cffc0070400890407070030a0d6b70159b9e4e4e99c070400890407070001ff020000040701fe040200000407008000000000040701fb0401000048c598af016890e5ebad9007040089000001ef020000040701ee0401a70203000058f1e9f7016da2ebf0b58f0704008904070700438acccf01759bd2a2dbb00704008904070700040700800407008004070700040707000407040704070700040707004cfe8c8701018edc8bed8ba80704008904070700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039000
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
  have blk97 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩],89,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk95 (.cons blk96 (.nil)))
      400 770 0x128981efedb987010eedbac6d5e7d7cc13cd91f186acb607040089040706000ab18ef6d3012395b6d3cf820704008911cfd3e5970124b7cebc96ba0704008920afe3dce90128efa1ea90c0070400890bd9e8db8d012a91b9d2d7f907040089168892828f012c84ddafc38e070400892ae2c3b0a5012cd5e9a3e6ea0704008908dffd9c8b012feba4e999b70704008908d192b9b10130bcb0ddbd94070400890b9cd196d30132afd4baa8a80704008915dad0b8dd0134a2f89793bd070400893897deb7d10135c58fffdaf60704008933a0e0fba30137b8b3dcc68b070400890efbd389fd0139abd7b9b1a00704008918f794e5ab0139fce3add4fc070400892ac3a2c189013d929ef387c90704008936a0f7faa7013de3aae7aba60704008908899eefeb013f85c2cff2de070400891c92e3ded1013fd6cec496ba070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040706000407060004071384f892dfe0970115e4a7ffb0ddd99c1bcdd9fcd78dc307040089000004070000040700000000000004071792fcb3d9012add85f584ee0704008917d4c2c4cd012cadacc4e7b40704008901adadfad70126bc90d2f6c0fa07040089040707002acfbaffaf012ee5e6bcbb9e070400892e85f3caa10134beedd3d4940704008917a1dbe29501368f94a3b6da070400891de39eb0a70138c7ce9b8ac30704008934d6a7b6bd0139afe1c2fbe60704008914f9a6b0b3013db8c28ab2960704008945fb8ec0f9013ea0d5b2a3b90704008946c9b9b3fb0140d98fa9f7a30704008907eca1c9b5014391c9a1cb8c07040089169c95a0b90144e1eff1add207040089229da1ceeb01479aa9e981bc0704008948cda88df50149d2e3e0d5a5070400893589acdfd3014abaf788c6c80704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004070600040706000000000000000000000005ff00
      (by decide) ⟨44, rfl⟩ (by decide +kernel)
  have blk98 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩,⟨73,1,true⟩],193,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 431 0x1e9be6cf016eb2d9f581e70704008900000000040704a90402950202000024f5bae70172ffb0f0f7e8070400890407070034caffff0175aa9d81b7d7070400890407070010b990b7010183eaaee7faf80704008900000000040703bd040100000fe7d2ef01019396d08bb2f00704008900000391020000040703900401e90203000014e0e0f7010198bdb3fa8a8f0704008904070700159fc3e701019b95a6c3facc0704008904070700040700800407008004070700040707000ca18eaf0101a8f9e9eeddd007040089040707002098e9ef0101abe3df82e1c7070400890407008000000000040702e10401000017c2c8e70101baa2afa0a5e807040089040707001789d9af0101c39f97dff5d4070400890407070033c49adf0101ccb7848ee2d707040089040707001f83f2d70101d5e9f4acecef070400890407070002b1020000040702b00402950203000002a9020000040702a8040299020300002b928c9f0101e9a0e0b6d8e007040089040707000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ac00
      (by decide) ⟨96, rfl⟩ (by decide +kernel)
  have blk99 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩,⟨71,2,true⟩],193,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 411 0x23d8fe8a970127c5bec7ba8a070400890b82f3ec9b0128ada7aa9be7070400891ec9dbbed10128e19bdbccd6070400891fb7f5999d012b98d683f1ed0704008919e7cad3f9012dd090ac97850704008903a498f6fd012eb7f98ef8e20704008920e69cd7db012eebedc0a9d0070400890db3a2b7cf012fd3d6a38bae070400890dfddcf3a90130efb3b79df90704008916d5b9f3d70131a3a7e8cee80704008919b48db3b50133a6eddfc39107040089138fccddf70134c2caf3d5dc070400890de8e5fbc10135dea887e8a80704008912f9b68ea30136fa859bfaf4070400890aa7a58ab90137adf9cdabe20704008914b0eee09b0138c9d6e1beae0704008905f3f5a3ff0139b1bfc4a08b070400890aa0fcab850139e5b3f5d0fa07040089229fcba3ab013be8f9ecc5a3070400891ea6dcedad013ed4a8c69ba907040089219aa59881013fbc91a8fd8607040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
      (by decide) ⟨96, rfl⟩ (by decide +kernel)
  have blk100 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩],71,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk97 (.cons blk98 (.cons blk99 (.nil))))
      400 502 0x4070407060002b5b0ebe301209f8fcecac40704008908ce8ec99d0121baece2dd900704008915c5c7c8f10122a2d5c5beed0704008903a087e8830123beb2d9d1b8070400891897dcf9ad0124da8fede4840704008922b6aff5bb01258e849f94f30704008910f5fcd9a9012791ca96899c070400890000000000000000000000000000000000000000000000000000040706000407060004070794f8ea89bac7010ab0d5b4c3d6d78708f5b3f2dae49a070400890000040700000407000000002fa8d0c70142808ee0c7ac070400890407070029a5d6df0143e2f0c8b9b7070400890407070020b5f09701499d98caa38f0704008900000cb902000004070cb804069d0201000407069c0403a30205000023eec9b7014ef2c4bba9fc0704008900000000040709890404cb020100040704c40402fb0204000031f7fa9f0152e58ec4bee007040089040707000407008004070080040707000407070035f1b797015f84f788caef07040089040707002f99dde7016194dfa9edc807040089040707001fe1bbef016c90ef89cbd40704008904070700000000000000000000000000000000000000000000000000000000000000000000000000040712ffafebc4b3a7010aa9eafaf8c1b8940eed88c9a1e893070400890407060004070407060004070600000000000000000000000000000003f300
      (by decide) ⟨35, rfl⟩ (by decide +kernel)
  have blk101 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩,⟨67,1,true⟩],241,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 429 0x24f0de8d01019e85c1ccefed0704008900000000040704e7043e01992b0c01b833191508050100040702b30402a5020400002ec0e2b50101abafec8eaeec07040089040707003984c8ad0101b3d0e6ddfae0070400890407070020dcfebd0101bc8ad0cbe39d07040089040707001fc59ee50101c4dda9d7e8a5070400890407070003e1020000040703e0040295020300003cbdb2d50101d0c7cdc1c69507040089000003cf020000040703ce04029902030000219385bd0101d6cda9cac8940704008904070700040700000000040703c104010000000003bf020000040703be0402a50203000004070080040707000407070016a3eaa50101fffff58ccadc0704008904070080000000000407038d040100000407040707000407070029eea6fd01028a88fdf6a1b00704008900000385020000040703840402bd0203000035d1f6c5010290f296f895d807040089040707000000040702eb0401000010f3e1cd0102b4a5f9cb99e40704008904070700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003aa00
      (by decide) ⟨120, rfl⟩ (by decide +kernel)
  have blk102 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩,⟨61,1,true⟩],353,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 409 0x4070407070004070700199fa6a30102bfabb4db81db07040089040707001bc095d30102cdd89fb787d4070400890407070004e1020000040704e00402fb0203000007df868b0102e3e79897edf0070400890407070019b6b8930102ebab82e0a8eb070400890407070004070080040707000407070004ab020000040704aa040391020300002ec7beb301038e9994cf8c8b07040089040707002debf18301039e99f7d197a4070400890407070021ec92db0103b2d3d5f4eba00704008904070700000004070481040100002599b1930103cbec9be5b6d4070400890407070003f1020000040703f00403b70203000032a8b0830103dd84b094fcbb07040089040707002293d78b0103e5dfcc8af283070400890407070023dce3930103f2fbac91b9d8070400890407070003d5020000040703d40403cd020300002e91c9bb01048df6fc869d80070400890407070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039600
      (by decide) ⟨176, rfl⟩ (by decide +kernel)
  have blk103 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩,⟨61,1,true⟩],271,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk102 (.nil))
      400 445 0x2fe7eab30101b6a6d0a094cb070400890000000004070c9d0406930201000407068e04039902040000118e84cb0101beb7b5d6b9ec070400890000000004070aef0405bd020100040705b704038d0204000024b0c6a30101c3f9f2deb7c8070400890407070009ff020000040709fe04020000000009eb020000040709ea0404f7020100040704f50403850205000010c8b1ab0101d4fdf0eefbb007040089040707001688fadb0101e9dfffec988007040089000007a7020000040707a60403df02019b7027066238280908050100040703d3040500000ef18da30101efee95caf38407040089040707000000040706fb040100000407008000000000040706f30403bb020100040703b90402db0204000033defbdb0101f996acaed2f3070400890407070000000407068304010000000005ff020000040705fe0403850201801f220e2e1f334f0181010a050100040702ff0402d10206000009c09df3010299c0a38cb1f8070400890407070013c2fdab0102aab3eda7d68c0704008904070700040704070700040707000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ba00
      (by decide) ⟨135, rfl⟩ (by decide +kernel)
  have blk104 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk100 (.cons blk101 (.cons blk103 (.nil))))
      400 644 0x4070407000003baaba28dfb0111fec0febd91a1099697fb92b307040089000004070000000029e2ad83010186f6a2ad87fb07040089040707001d99b7f301018df79fa4fbf8070400890407070024a793f3010190a7a496fe9407040089040700800000000004072b83040d4801fd081621214e1a010a050100040715c10403f702040000279ccceb01019cbda8fcb7f007040089040707002a9df6d30101a482b5dbffeb07040089040707002d8cf3e30101abde9d88e3e4070400890407070033aad19b0101b3d0df82e3dc0704008904070700000000000000000000000000000000000000000000000000000000000000040702e0878aa9a2f70108fc9584a9e187fc06abfb89b6a48a070400890000040700000407000000002684a8a50151dabcc1fcf807040089040707002eb1b8a50157b89188d5a50704008904070700040704070407070004070700040704070407070004070700000004070dd104010000040700800000000004070d830406c7020100040706c10403a30204000019ecccf50169e6aa9289ec07040089040707001482a3fd016bf9a3ceca9d07040089040707001fc3dde50179a580808f9c07040089000007c3020000040707c20403e7020100040703e10402e1020500002d9ebead010187b499aac6c407040089040700800000000004070685040385020100040703820402cb02040000040700800407008004070700040707003aebd5f501018ee18ced8d88070400890407070028e4f1dd010193e297d4f6d00704008904070700108bb98d01019bb8c4c9ece40704008904070700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
  have blk105 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩,⟨59,2,true⟩],433,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 415 0x59a0bdff013da296df89d4070400890fe6ebd0c9013e8eac82b9be0704008910d0fdee8d013ed6ba9a8484070400890188cee0bf013fc2cfbdb3ee0704008904a1d5daa70140d2ebecc8fa0704008907f48d83cb01419afa8493c00704008911dc8ad6810141bf818ff8e40704008914a3e0e2f50142878fa7c3aa0704008915d6b0a8b10143dfb9eea2fd07040089148984dcf90144efd69db8890704008912f086fe8d0145b7e4b582d0070400890feabf82f50146c880e497dc070400890b96a895c90147908efbe2a207040089159f9195ab0147fca49f928c0704008915d6dddeb70149d4cee5f1df0704008908e7d5e3ad0149f8d5f1d782070400891098f4c6bb014cbd95dbe6be070400890ba5d384e5014da9aaff96a80704008909fa97f6db014eddceba90d70704008927ed9ac5014fc9e3ddc0c10704008908e7d5a1e70150b5f980f0aa07040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039c00
      (by decide) ⟨216, rfl⟩ (by decide +kernel)
  have blk106 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩,⟨59,2,true⟩],307,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk105 (.nil))
      400 413 0x12e6eba3f5012bc2d7f89dae0704008917ce96f5c9012c8ae68fe7f50704008906f9f789e7012caeed9bcd98070400890dde9ae6fb012cf6fbb397de070400890cc5bed88d012ef3ad85dcd40704008906c496888f012fdfc2a98cbe0704008907c1c7b6ed013193e5e486ed0704008901de9aaadb0131b7ecefec90070400891289ceafaf0131fffb87b6d70704008909ddbdbef90132ec90aae6c0070400890fcbd7aec10133fcacd9fbcd0704008911f5edbdf30134e8c1fdabb60704008917fe94898d0135d4d7a0dba00704008903eaa2ffd101369ce5b8a5e6070400890dc4e78483013788fadbd5cf0704008961acbacb013899978aeadc070400890baecacadf0138e1a5a2b5a20704008966b5b9f70139f1c1d1caaf0704008910bfd4b195013ba5e58cc4de0704008903888f80d3013bc9ec98aa820704008915d6fb8dd1013cfe8fd3a4b10704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039a00
      (by decide) ⟨153, rfl⟩ (by decide +kernel)
  have blk107 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩,⟨53,2,true⟩],1153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 415 0x4d8b0cd8f010183e4a4d4cda0070400890391b1f6ad010184f6aabc8c90070400890de6a8b2a5010185eb95c28b9c070400890bc1f6dd9b010186fd9ba9ca8c0704008910a2c9cfd5010187d4ebce89b50704008912bec291a7010188acbbf2c8df0704008907dcf091ef010189a1a6f8c7eb070400890eede6a8bb01018ad0c7c1c6be070400891388baf6ff01018b8afd84c6840704008909a3c6fb9901018be2cda985ae0704008905c4a4828b01018cba9dcdc4d7070400890fa0e39b9101018cd7b8af84ba070400890ff0a6b9a301018daf88d3c3e40704008910e0feb78f01018edea99cc2b70704008901aaf5a58d01018ff0af8481a60704008908e789b7eb010191f79ff1bfa3070400890caca3bba101019294bad2ff860704008903b9bdd885010192cef095fecc0704008905d6939887010193a6c0babdf60704008901d9b88ffd010193c3db9bfdd907040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039c00
      (by decide) ⟨576, rfl⟩ (by decide +kernel)
  have blk108 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩,⟨53,2,true⟩],1013,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk107 (.nil))
      400 412 0xdf4bc9df30173e7d3abdd840704008909e7c3affd0174bfa3d09cad0704008903fcc7dd9b0174dcbeb1dc900704008907f997d8b90175eec4999b800704008913cde2af8701768bdefadae3070400890c97a988a10176e3af9f9a8d070400890d8ab1fc870177f5b586d8fc07040089078288ee9d017892cfe898e0070400890dade6eae30179a4d5cfd7cf070400896cdda8990179c1f0b197b207040089028df9cdcb017a99c0d5d6dc0704008904cccdc1f1017ca0b1c394d80704008913b4bad1e5017cdae786949e0704008902e393bd83017cf881e7d48207040089099ccbd4b7017db2b7aad3c80704008913ffcece91017e8a87cf92f10704008965edc0e3017ee1d7f3d29b070400890e9aed9bab017fd6c2f9d1a70704008908f7f5f885010180ae939e90d10704008912c9cfa0b701018185e3c2cffa0704008904c9bdd681010183c789f38dbd07040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039900
      (by decide) ⟨506, rfl⟩ (by decide +kernel)
  have blk109 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩,⟨53,2,true⟩],859,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk108 (.nil))
      400 419 0x78dcebffd01629ec6d8aeb2070400890dd2dce7c10162d8fc9badf807040089148ad387ab0164a5b7c5ecae070400890dbdf4f3bf0164dfed88ebf4070400890cc0a5f1e50164fd87eaabd8070400890f9ed2e5e90165b7bdadab9e0704008914c0a2bd0167dbc8fca8fd070400890ba7c3dcf1016895febfa8c4070400890f85c0faf901698ae9c5a7d00704008908c49885ff016a9ceface6c00704008906d8a2eed7016b91dab2e5cc0704008913c8b9a1bb016bcc8ff5e593070400893ff683e5016ca3e09aa4bc070400890ac6ddaad7016cfbb0bee3e607040089029fcac199016ec7ebe9a29c070400890d97b5bb9d016f82a1aca1e207040089139f91edff016fd9f1d0e18b0704008902c89dd6b90170b1c1f5a0b50704008913b6c48c910171a6acfb9fc10704008903bcc7d2930171fdfd9fdeeb0704008913fcbd81ff0173ad9de8ddbe070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a000
      (by decide) ⟨429, rfl⟩ (by decide +kernel)
  have blk110 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩,⟨53,2,true⟩],719,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk109 (.nil))
      400 415 0x129dc2b8c10152a1f5afbe960704008906de8686f9015396e0b5bda2070400890fc4c8f19b0153eeb0d9fccc070400890ad9b99c850154c680febbf50704008908d7ccd0c9015580b6c1bbbc0704008911c188e5810155f5a1c7bac80704008907a0a6a6b30156ccf1ebf9f20704008904e1fdc6b7015787a7aef9b807040089109c90ccff0157fc92b4f8c40704008912938ca3f30158b6c7f7f88b0704008903becec3f5015a8383a2b6c10704008907ba888bfb015b958989f5b00704008909bfa88c87015cc4a9d2f4830704008905e7d5fe8d015ce1c4b4b3e60704008913e48ad1e3015df3ca9bf2d6070400890fa78292d9015e90e4fdb2b907040089038fd3fa9d015ecb9ac0b280070400890ba5a1f9eb015ee8b5a1f1e3070400890dbffae589015ffabb89b0d2070400890fabef86a30161c6f6b3ef880704008901a2b28ed7016281abf6eecf0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039c00
      (by decide) ⟨359, rfl⟩ (by decide +kernel)
  have blk111 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,4,true⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 408 0x288aba48f0165c2b789e2e2ef019280cf9affd2070400890407060002dff1f2c7017f818c8587b1ac01a7ccd4c0de96070400890407060055cbd5d701019ce5b4dbc2edd001c6dac0a2f0ca070400890184fce493970101ceeddc8291da028693f5f0f807040089000050d9f9bf0101ad9b90f0d8bda201d7a0bcdfa78b070400890407060002b2cdced70101bb87f8f79699ec01dfe39cd0add60704008904070600040704070600040706006eb19fcf0101dcffc583efe28b01faaac2eeeedb070400890407060001dfa5e1f701028ae1ddf5bdeea0028ceeccc1ffea070400890407060003c085a4a70102daf0d8c39baaf902d2f7f0f0c9ca0704008903cfbb83fca90102ddc8dd8c9bfb02d5c884fda007040089000037a7ddaf010381e590a6b6c9a302e8b98ea5e2ce07040089040706003ec2c8e70103abe79e90fa90910389f9e2d3e0e307040089040706004ef7c5ef0103d7fc91bb9fc7af0395b9d6a6efa2070400890407060000000000000000000000000000000000000000000000000000000000000000000000000000000000039500
      (by decide) ⟨41, rfl⟩ (by decide +kernel)
  have blk112 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,2,false⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk104 (.cons blk106 (.cons blk110 (.cons blk111 (.nil)))))
      400 591 0x4070bc9d299edc701028b9ee3e8ff9af604c3e3a8eaa5a70af89bab87f607040089040705003fb2f39f011be9d991fcabe23caf88fde2ab070400890407060001e1f68fbf0123c1c7e0cbc0a04ac29ceead8b070400890407060003b5a9bbaf010194c7feaed7fbe44fc8a5d7d58e070400892dd9b0a9830102b7c99c8adec901a6eefdaefb07040089000000000198d28a9f010185ea9df6e5a6bc5fd9c6defabb0704008901aadbc6a99d0101ffc7fcdee0eb01b6dfe6e4d0070400890000000002f891b287013d97d7c5dee1b46ba4a2a2ceba0704008904070600040704070000000001bd9eaaf39f0101e79bedaed18401c6d0d09aa4070400890000000065a0c4970155f097bbf4c9960184b7e6c0d18607040089040706000000000000000000000000000000000000000000000000000000040705000407019add0a97008210ffffb2ab014ade829e85ce0704008909c9b99bd5014bb5d2c2c4f80704008905a2c0c2f3014bd2eda484db070400890499ec918f014d828ded83ae0704008911aee093c3014dbcc3b082f4070400890281bee49d014e9493d4c29d0704008907c7d3b2e5014f88fedac1aa07040089018eb8cadb01509b84c2809a070400890d9697b5c301518fefc7ffa6070400890000000000000000000000000000000000000000000000000000000000000000000000000000040706000407060004d0d4ffaafcb70101e9d2da80dedafb03eaa386a7a9aa07040089040706000c818cb2d30129c6a6a5d8b8070400890000000000000000040706000407060000000000000000000407050004cc00
      (by decide) ⟨24, rfl⟩ (by decide +kernel)
  have blk113 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨19,3,true⟩,⟨23,2,true⟩],107,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 422 0x66a9a9e701018cffba8381d7df01a5c9abbd8a96070400890407060043c3bad7010197d0f7ddffeaa301abe1abf091f30704008904070600018dffa9cf0101b784bb93a991c801b8bcf88bb4c207040089040706000190f8cecf0101ee80f0a981cac101e8c79ad8f6e207040089028ed7b799d10101efecf8da92d301eaadef8ce807040089000001d9b7dfb7010288da96b9d898bb01f7a8abb38ca60704008904070600029380999f0102a5c4ae8a93f8d9028ea780ff9cbb070400890407060001b5fd8de70102c3eb86c7f0d1e7029698fabc83fa07040089040706000187fd99a70102f8ddd5e8ff8d9102bfacd2f5e996070400890407060001f1c9dc9f0103929bbadabdfa8c02c7f5e39cf6fb070400890407060001b79ca9f70103c399aedcce819002e2a8aafcc6d30704008901acf9a2edfb0102efe9daaacbee02a0ec91c4e0070400890000029cedb2970103f28599eda592da02fdddd4fbcfe607040089019981feb28501038788f7bbdecb02abdefee9c507040089000000000000000000000000000000000000000000000000000000000000000000000000000003a300
      (by decide) ⟨53, rfl⟩ (by decide +kernel)
  have blk114 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨19,3,true⟩,⟨23,2,true⟩,⟨97,1,true⟩],151,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 405 0x1c1a4e9d7c90101d78392e093d20704008901fc959da6db0101dfbab0ac918a0704008939d188e7a50101e7f1cdf88ec10704008976c6b1b6990101edc18caae2900704008901a1aff0c2eb0101f5f8a9f6dfc70704008901f9c398c4f50101feafc7c2dcfe07040089040768fddabcb101028f9e82dad7ed070400890193a3f9b98f01029285e1f481d40704008938d9fbad83010297d5a0a6d5a40704008910cdb2d4f901029abcffbfff8c070400893c93fdc6950102ababbad7f9fa0704008901cac8cae9910102bc99f5eff4e80704008911f4bd8aa50102c1e9b4a2c8b8070400894dcbb0e8a30102c4d193bbf29f0704008901f692ea94f70102caa0d1eec5ef070400891de092c0a10102d2d7efbac3a6070400893e92b3ecff0102d5bfced3ed8e0704008901b3fc93c7bd0102e3c6aad2be9407040089019391abbe8f0102ebfdc89ebbcb070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039200
      (by decide) ⟨75, rfl⟩ (by decide +kernel)
  have blk115 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨19,3,true⟩,⟨23,2,true⟩],59,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk113 (.cons blk114 (.nil)))
      400 431 0x2c5a784870118aedb95829098339097b6cbe3070400890407060001c9a2d7d70102929d90f7e4fee636cbbcc0baa6070400895893a18cdb0104bf8fec8fda8972bebcf8930704008900000000040704070000000001ae9f809ca50102ca8ef096a1a87db1aa9cf80704008900000000388890df0129fdb4a4b9838c49cdeefbc2d207040089040706003584a6ff01019196f086c4af914de0aaefd7bb07040089019ac3e59ab70101febbc7f3e3820188a497c1dc070400890000000004077ed4a4d70145d3dda2a3e7876496cfbe9faa070400890407060032aee5ff015792adbe99d98472ff938ee3ee070400890407060001aeebf5cf010191f6a7fec783e60188aba2c7c3a20704008901b1ecd097970101c3acf8aeeefc070400897e808dd28d0101c694d7c898e40704008967f5e8c2930101d49bb3c6e9eb0704008900000000000000000000000000005be384c70176ec9cb2b6aeca0193d8c18e99a3070400890407060001f990cadf010180accedc8fcdf40199c4f68c8dee0704008904070600000000000000000000000000000000000000000000000000000000000000000000000000000003ac00
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk116 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨19,4,true⟩,⟨23,2,true⟩],97,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 427 0x11f5e4d0c134e3ed90a1021588db95d195a61ad9cee4f6850704008901b4b1acccc92489efa8f50216ad97f9b680af1be3d399b0b80704008951add296cb10a2dd9e8f0217d5ffb291f6c01ca8d5b3cdd20704008901c3c7b8df8b0189c0bdacf702198496bdceef931db2d9e888840704008902b48ec7cd62efe88ed1021ab6d89e82f2ee1df7dc82a59e0704008901b6ffdac98524ccdef581021ee2ded6a8f5831f81e0b6dfd1070400893e8df0869b3dcf8981b30223cd9ebdf78aec22e4efeeac83070400893e8bbd9bc33dcecbd2bb0226b1dab99fd3cb23eef4a2e6b60704008901d7c9ebc6dd018dc0fadba10228daa4b99eb0aa25bdfaf1be820704008901b2ed84d4ab018694e69197022ca1bbced19bb22682fd8bdb9b070400893d98d0afb5019fe9e7f0ad023084cdc9c2eeef28dc888eed9a07040089040701bac6948b9525a7d0e8d10236cce5c8c1eb9f2af090f7e2800704008901f1c6eeeed701c3f387c9e7023a86b7dcf597f42cbf97c6b9cc070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a800
      (by decide) ⟨48, rfl⟩ (by decide +kernel)
  have blk117 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨19,4,false⟩,⟨23,1,false⟩],51,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk116 (.nil))
      400 413 0x1ba2d584f6ccad0102a2bcf49ee7a1bc9504f697d590f7f1a50bf1faae9ab4a8070300895ae8aaa0e9010fa4f1f492b8bff72195bab085a5f8508d96d29ba007040089000037bba48de30b8bedcfc70266ffa1879ee1e401dfb8fbe4a8d7049bd284a7b0070400890000040700000fa2b3b9259bc681021faad6cce6f7a79441dfeca3a1b796018ed28dced5c2070400890407000068c0f0baeb468cbca5c30207ebe3cacdf19310baa4f2cba207040089698eb9a89101a8ce96bbd90208f2d1bbdad99f10ffa78ce8bc0704008901ca95cecb8b018ae9dba8f7020aa9bbade0c6c612ceaddbc088070400896895a4b9fb01d9cf84f2cf020b9db4cb8cedde13d8b28ffabb0704008979c3eb8ccd49c0a1cfbd020cbe93a684cfaf149db4aa97d40704008904075c88f6a3db43ce8aa0f3020ff8b286c1fdd416f6bfada9d307040089538cd595e541e8b6eaf50212ccda82fcfbf618c5c5fc81a007040089000000000000000000000000000000000000000000000000000000000000000000000024c2b29dd8d54f9d8781bc01bfabcda40704008900000000039a00
      (by decide) ⟨25, rfl⟩ (by decide +kernel)
  have blk118 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨19,2,false⟩,⟨23,1,false⟩],51,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk115 (.cons blk117 (.nil)))
      400 419 0x18e48791e4908f0105f5fbcc8786a7baf20cecb397fdf7fee61f83b0e0c8a6cb0704008903b5bbefebff0101b7b3b7b8d1b39e038df1e0b5b99f07c0f894aa8e070400890407050000000000040705000407050000000002aae9eac8a60588a6d7fd0c9ddafe070400890001d5bf98d9aa1d95889007040089000000078df7a3a1a20ef5aedef80704008904070600004cbb9ea7b021b3d3c6070400890000003ca6fbc1b424cacc8e0704008900000034a7beeff426d9f1e90704008900000032d19abee127e1c4d6070400890000001198b7bad2901ac1b89cdc0704008904070600002e8efaa6982d87e2f90704008900000019b6b0bdfbde21c6b887ec07040089040706000021a09ad0a09a27e3c4f7f307040089002cd99be28407040089002cd89a96fa34bda6f70704008900000000000000000022d6a2ebdccc2b8bc2f4b807040089002ce5f7c4a507040089002dd2848bfd36ccccd20704008900000000002dcfdcbbfa36c9eb8043e9b307040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a000
      (by decide) ⟨25, rfl⟩ (by decide +kernel)
  have blk119 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,4,true⟩,⟨19,1,true⟩,⟨23,2,true⟩],113,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 425 0x4e3e4dcf30109f5d5d3c28be109ffd5a8eaf3070400890bec9bb2c5010bbd86f3ccd8b60b9bb4d5cbf1070400890c9acbe599010caffbd693f4910bc7f4bde7cc0704008906aee2ade3010d8fc9b8b0d4f00c8ad49a9194070400890da9c8d7c1010ea2a794ca91900ca0f48e9f81070400890b949296bf010fbe8796d4abd50d9093d2e4a407040089099db6cba50110a88d9dfa84e40da6b3c6f292070400890ef5c6a9cf0111ccf3c5eca8ed0de993a39bda070400890caac9df890112dba384b3b58e0eabf2ffc5a207040089098186a2cd0113edbcd69e8eda0ed8b2e7e0fd070400890fbac7bdb70115a2faf59ae4ed0f9b92c48ac60704008907c2dafb8901169fe2c7e9dd9c0fddf2a0b48e0704008903d7b094d70117dea78ccebcf40ff49294c1fb07040089028081a6ed0119a5edf7a3faf110e3b1d9879e0704008908b9cb97bb011a8b9acbe1c1b010f9d1cd958c0704008906ffa584bf011af2a589fef5f011a691b5b0e70704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a600
      (by decide) ⟨56, rfl⟩ (by decide +kernel)
  have blk120 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨23,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk119 (.nil))
      400 407 0x40703d5f2aae9a35dfda295870209928492ffeee6d10ee7dfeaf7d79219fc86dce8cf07040089000008b6e98de3010b8dc4e6fe95f88c11ffa08ba8e4aa1fc6c9e6a0f40704008904070500000000039edea8849ed9059ffda28a8a099aa1e487070400890000000011f1c3c8e1cb010bbc9faee9f087ad15f580d9bafe962dfdf4f09783070400890407050003b09bd9ed0103cfabc2db868c06acb7a2c7f90704008906dfedfee301048393e6fefcbd06c2d796d5e6070400890407049cb084f1010591dbc5b5ec9a07b1f6db9b890704008904bc9398a30105ffb5c08b84e807f4d6b7c4d20704008901fde4c2930106e5a4f4a4f4f008cdd687fc870704008905818e81cb0105d7f3b5fda0a3ac0788c9ec8bbfd807040089040706000681b48acd0107d0dcfaebbcea0990b5e4a5d00704008908cbf897c9010888f09293d4c109bcf5ccc1aa070400890e9ea4ebef0108c2b5fe85f7c809d395c0cf9807040089000000000000000000000000000000000000000000000000000000000000000000000000000004070500040705000000039400
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
  have blk121 : (⟨[⟨3,1,true⟩,⟨5,4,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 511 0x4070407000009dd8cbf930126c38cebfea20704008922c9ccfda90126f4d3efde85070400891fced5928501299dfe869cd80704008911d7e18681012bc7a89cdbaa070400891188b8df95012caab6a49af10704008910808fe8f3012cdbfda7fad40704008904cfe79dc7012dbf8bafba9a0704008934dbb6d1012ed3e0bad9c40704008922f7a5f7cf012f85a7beb9a707040089018baabecd0130fd8ad198960704008911b1b8dcff013291dfdcb7c00704008900000000000000000000000000000000000000000000000000000000000000000000000000000000040704070600040706000407040706000407060006a2d2b5e8fd01018090ecc8a8d0b08449c5f8a4f5ba94070400890407000001bd8d91db012fc9f4fb8ddc070400891baf9385b70130b695f18bdc0704008915a59893a10130eca6ac8add0704008924ff8cfabd0131d8c7a288dd07040089108adfe58b0132faf8d385de0704008918d5ceecd50133b1898e84de0704008900000000000000000000000000000000000000000000040704070000118da4d9cb013393aaf9d6fa07040089018bcbc1ed0133ccc1d9c08d0704008916b0d692d90134beef9992b5070400890000000000000000000000000cc1e1d2ee97015ca9a2ebfab3a033cda4e6e9a3070400890407060004070600000000000000000000000000000000000000000003fc00
      (by decide) ⟨96, rfl⟩ (by decide +kernel)
  have blk122 : (⟨[⟨3,1,true⟩,⟨5,4,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩,⟨163,1,true⟩],179,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 406 0x190bf9f97011dd39296c5aa070400891bf2aee2e1011dfd89be9bdd0704008901eab8b7eb011fcede84cbda0704008904b59ac6d5011ff8d5aca28c0704008901e3a6bcd10120ccc3fbcef1070400890fc8eb80c30120f6bba3a5a4070400891aef9ba4b70122f28791abd30704008902e1bbd98b0124edd2ffb283070400890ec7d688e70125c1c1cedee80704008903cbeaf5b10125ebb8f6b59a070400890ac0eeebcd0126bfa7c5e280070400890793b5c0fb0127bd8dbce597070400897b829da50127e784e4bbca0704008909d1acf0ef0129b8d9aaebc70704008901ae9dfed5012ab6bfa1eede070400890fb092de83012bb4a598f1f6070400890e93dfeea9012cb28b8ff58e0704008912a6e19edb012cdc82b7cbc0070400891aaaece781012dd9e8aeced80704008913e0cfd99d012eadd6fdfbbd0704008909a3babd8f012ed7cea5d1f0070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039300
      (by decide) ⟨89, rfl⟩ (by decide +kernel)
  have blk123 : (⟨[⟨3,1,true⟩,⟨5,4,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩,⟨157,1,true⟩],181,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 414 0x1ab690e9ff011cf1c7a1baee0704008907a6be9dd5011ebbcc8be1ba07040089168ffa9dcb011ee480a182e30704008908b0c2ac8f011fb4e8cbc5b4070400890adde3b5bb0131aaa0b0dd94dc070400890407070010ffebe1e90121cfd5e0aed2070400890cd1c1b0b50123c28edff6c8070400890792dcaad9012492f78ab9990704008912c2ebec8f0124bbab9fdac20704008908c6bffbd301258c93ca9d94070400891ab8e39da5012685b08a818e070400890ab2ae95fb0126ade49fa2b7070400890792aff2910127f7e989c9840704008917daa2888b0128f185c9acfe070400890784af83fd0129eaa28990f9070400890fb9d493f7012ae3bec8f4f307040089098498d4c5012b8bf2de969c0704008901c584b7bf012c858f9dfa970704008919aa80d0c3012cd5f7c8bce8070400891aa0dfcbf1012cfeabddde91070400890c92bbc4cf012ec8b0c884de0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039b00
      (by decide) ⟨90, rfl⟩ (by decide +kernel)
  have blk124 : (⟨[⟨3,1,true⟩,⟨5,4,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩],131,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk121 (.cons blk122 (.cons blk123 (.nil))))
      400 413 0x4f88daad0c70112c1f5c984818b11a69dbfc7f607040089040706000407060009d0d1c6eabf0114c4859ad0c58912f488bdadcb0704008904070600040706000407040706000407060015ebade8fef7011aacf89699dd8116ab9784b4a60704008904070600040706000407040706000407060004070407000004db919bd9011a85f1e28efe070400890eea8584dd011ad6da8cd1d00704008912b6ed99d7011bcff6ccb5ca070400890bcde1cfe9011cc9938c99c50704008900000000000000000000000000000000000004070407000003aad8c2e3011bd7c6a8befb0704008919f882e8c9011cd5ac9fc292070400890000000000000000000000000d90d695f5bf0125efa8ecfef4831c82baabd2e20704008904070600040706000fb289d3fa87012a8484bc8280dd1e8796c0af9607040089040706000407060025d0acc8fcf7012dbde0e8c7dca3209585c3ca83070400890407060004070600040704070600040706000407040706000407060000000000000000000000000000000000000000000000000000000000000000000000000000000000039a00
      (by decide) ⟨65, rfl⟩ (by decide +kernel)
  have blk125 : (⟨[⟨3,1,true⟩,⟨5,4,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩,⟨127,1,true⟩],269,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 412 0x9faeacfe50122dabfe5f3ee0704008907ebfad0cf0122fba49f8be70704008911ffee96dd0123ddd1cad3d00704008913c69bafc901249f9abd83c007040089088ab58bf30124bffef69bb8070400890fe0ea9bcd0125e3f5949392070400891599b8efdb0127c9b4a4badc0704008903c990cbe701288afd96eacc0704008904f9b6dba90128abe1d082c50704008915ebbee4b50128edaac2b2b5070400896cb3bec3012ad2e9d2d9ff0704008912d985d2d1012bb596fea1e80704008907ba9eb7b3012cd98d9c99c2070400890ef994d695012cf9f1d5b1ba070400890adcf7a4c1012dbbbac7e1aa0704008909a9ddcbb7012e9de7f3a9930704008910dd8ed7ef012fa0f9d888f4070400890cefcb9ffd013083a783d0dd0704008910fecbdd930130e5d4af98c60704008907eba6a5df0131a79da1c8b70704008909b0aafced013289cacd90a0070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039900
      (by decide) ⟨134, rfl⟩ (by decide +kernel)
  have blk126 : (⟨[⟨3,1,true⟩,⟨5,4,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk124 (.cons blk125 (.nil)))
      400 409 0x295e8c7d9ae8c8f0105e887faaca19cd2d006fa8bf4b9ddc9db070400890407040706000407060003fcddb8dffa8baf0106f28d87abc9f594de088beeb9f8baceeb070400890407040706000407060002ead1c8bafdcfdf0107d8b8e0f9cea7d68e08db8fcada9780de07040089040704070600040706000de2968bd380a1bf0109fd91e1a7a1ebc7980a8798faa1c3aef20704008904070407060004070600040704070000000004a79b80d70119df8494adfc0704008908efc3c2bb011ba3deebbdce0704008906a9d196ff011ce8b9c2cda00704008914919ad9ab011daa82b4fd90070400890a8b9dc08d011dcae6ee9589070400890199ffc3f9011e8cafe0c4f9070400890fae84e8ef011eeedd8c8ce2070400891387dfbbb1011f8fc1c5a4da070400891283a0f6930120b3b7e39cb40704008902dab2f5a1012195e58ee49d0704008915d6c088970121f892baac86070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039600
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
  have blk127 : (⟨[⟨3,1,true⟩,⟨5,4,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩,⟨97,1,true⟩],631,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 416 0x10ebbee1f9013e9be8d8be9e0704008908f5c2efff013f99d0aa8784070400895aafc695013fb2e58795cc0704008906ddf5f6a9013fe58ec1b2dc0704008907cbd98d9b0140b0ccd8deb307040089028ac5aca50140fc8af08a8a07040089068e8e9ba30141959fcd98d2070400891182eacbff0142ac9bfbf080070400890e8080c1b30142dec5b68d8f070400890dd98c90bd0143aa83cdb8e6070400890490fddfc501448ed6c1f385070400890accccf5cb01458cbe93bbec070400890bb9d184f30145f19187f68b070400890fa2c6d5910146eef8d9bef10704008909c8919ad90147d3cbcdf9900704008902c2f2d2eb01489f89e5a4e70704008904f8a2a6950148eac7fcd0be0704008901a9bd8ca901499cf1b6edce0704008903d4d4caf1014a81c4aba7ed070400890a838f9de3014acd82c2d3c40704008904bcb3e897014affabfcf0d307040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039d00
      (by decide) ⟨315, rfl⟩ (by decide +kernel)
  have blk128 : (⟨[⟨3,1,true⟩,⟨5,4,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩,⟨97,1,true⟩],491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk127 (.nil))
      400 405 0x7c0ea88dd0130babde2c3820704008909a1c1a38501319f90d6fda10704008911af94a7990131d1ba919ab00704008903b1f4a8eb01329cf8a8c687070400890aaa81b6a70133b3f4d79db6070400891083d9f1bd0133cd89b4abfd0704008906f0b192eb0135afc3faaf83070400890db5efb4f50135fb8291dada0704008908a688939b0136f8e9e3a3c0070400890384a3a2a50137c4a7facf98070400890c849bdaf701388fe691faef0704008907b0fcc7ed0138a8faef89b60704008908eef8c5ff0138f4b986b58e070400890dcbb8929d0139f2a0d7fdf40704008907c78bf18f013abddeefa9cb0704008904cbcb8899013b899d86d5a2070400890bf5f4a0d7013ba2b1e3e3ea070400890407040707000a85ecf3f3013cb9ae92bb980704008902dafbd9c7013cebd7ccd8a80704008902efe0dedd013d84eca9e6f00704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039200
      (by decide) ⟨245, rfl⟩ (by decide +kernel)
  have blk129 : (⟨[⟨3,1,true⟩,⟨5,4,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩],97,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk126 (.cons blk128 (.nil)))
      400 422 0x40704070000000050f2f0c10125ebdebeb0e107040089059ac682d30126b79cd5dcb80704008904a6d0a99b01279befca96d70704008906c0cfb88f0127ce9984b3e7070400890fc9c397b70128b2ebf8ee86070400890f8f948dd50129b0d3cab6ec07040089039bedaab30129c9e8a7c5b40704008905e799aaf1012ac7cff98e9a0704008908eba5d08f012ae0e4d69ce20704008901dbf399d9012baca2edc8b90704008903bab6c8ed012bdecca7e5c907040089048a8cc9bf012caa8abf91a00704008904070000129f0200000407129e0409930201000407098f0404cb0205000008d7cedd9b012dc186ede8ce070400890ff2b5c0f1012dda9bcaf7960704008908f4f2d6a5012e8cc58594a5070400890efac6e3a1012fa3c1b3ebd4070400890f84f0938901308894a8a5f2070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004070bdb94aad5d70108a880fdd2d8ba0aaaa1c3f4b307040089040706000407060000000000000003a300
      (by decide) ⟨48, rfl⟩ (by decide +kernel)
  have blk130 : (⟨[⟨3,1,true⟩,⟨5,4,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,4,true⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 409 0x14f3dabad90162c8dcf8c0c5c250ae9fdfe6a90704008920edd491fb016aacbec4cbb79253c1c7f0e0f30704008902b3d8c0a5017188de929eb0d456d4f081dbbc070400891d96cea4890177fc8ef1ccb99458e1e08d82c20704008953a2d597fb010180c4dac1f5fd925bf5889dfd8c07040089428ce1ceb5010186b6ecb2afa19d5f88b0aef7d50704008902d8c1aba301018fb68de6bc9fb2608ee8b4cb98070400895bf2c0a2f1010198ebeff9f48f8465af80d0ece807040089439ddfae8f01019dd0a09d9188df66b5b8d6c0ab070400894894a1d0b30101a2bf8db087e4a168c2a8e1e7b20704008904ebf9bbd90101ae82f7cac694fb69c8e0e7baf5070400891aa0d4a6b50101c2f386bfaae4906fefb189b088070400890297d081a10101d1c984afe384f7769681aba59a0704008918e9c594d50101d796b4f6d6bdd478a2f1b6cca1070400890aba84ca930101dcec9cbed5f48379a9a9bc9fe4070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039600
      (by decide) ⟨75, rfl⟩ (by decide +kernel)
  have blk131 : (⟨[⟨3,1,true⟩,⟨5,4,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,4,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk130 (.nil))
      400 589 0x40701f101ed040701f801ee00040701ff01f100000000000407029701f80000000000040702c80281040702f10283000407038002860407038c028800000000040703a60293040703c302950000040703d8029d0000040703f902a5000407049802ac0000040704ba02b10000040704d102b7040704cb02b900000000040704cb02c4040704cd02c70000040704c102ce00040704a102d30000000000000407048302e800040703e402ee040703d202f200040703ac02f9040703a102fd00000000000000000000005200830695a99291011bcbdaa795cbfc2ac6be94a7b807040089368e91c585011f85fb93fdcc942cd3ae9fcebe0704008906c5df858701249ce7bae7b1fa2fe6d6b0c9880704008918d6ef8cdf012984ab8695a69f3480b6c7979407040089228ae2c9e3012bc4da8cb08ad8368da6d2be9b0704008947afb881e9012e8dc093d6ece33793ded891de0704008932f186a7bd0130e0e38ad7b0d439a0cee3b8e4070400895b87a0c4ab0133bcbd82e3f2973aa786e98ca70704008957ead6f1bf013bf7c2fdbefe943cb3f6f4b3ae070400892ecfe5c2910145aca299cffbdc43e0ff9bfc84070400892598f5b0f5014ae2cc9184c9e645edefa7a38a0704008913c7e49bd7014fa4a4ba889de1498197b89dd30704008944d4c9cf8d01569aefc384e3de4a87cfbdf196070400891088b8eec3015dc7fbabac9b984fa7e7da92e60704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000407050004ca00
      (by decide) ⟨34, rfl⟩ (by decide +kernel)
  have blk132 : (⟨[⟨3,1,true⟩,⟨5,4,true⟩,⟨13,1,true⟩,⟨19,3,false⟩,⟨23,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 600 0x407028802820407029702830000040702a2028600040702b20289040702bd028a00040702c9028d0000000000040702f202970000000000040703ce02a2040704a202a400040704d502a90407059302ab00000000040706d302b90407099302bc0000040709c902c6000004070aa102d10004070ac102d9000004070ab702e8000004070aa302f904070aa702ff0000000004070a8d03a6040709da03b00000040709db03d100040709a603ec000000000000040707f604c400040707b404ce0407078f04d400040706b404df0407068304e5000407058404f2000000007b00830407000004aea9b5e905adb789cd0203cddfc4cccc91e904e1a8a5debced06eca8d8e5aa07040089001480aa9dc9fab41ab2ca99eae625fb8aade0070400890000000000000407029d0299040702a6029a0000040702af029e0000040702bd02a10000040702cc02a400000000040702e202aa040702f402ac00000407038002af000407039102b20407039c02b300040703a702b60000000000040703c702bf0000000000040703fe02c80407048302ca000407048d02cd0407049302cf000000000407049202d80407048f02da00000407048502e00000040703fe02e600040703ff02eb0000040703ec02f10000040703e402f9040703d402fb00000000040703b40389040703aa038b0000000000000000000000000000000000005800832b90abfbc70118a6d5abd3adb22088e687bac02e8fc3d6f6070400890407050004070500000004d500
      (by decide) ⟨42, rfl⟩ (by decide +kernel)
  have blk133 : (⟨[⟨3,1,true⟩,⟨5,4,true⟩,⟨13,4,true⟩,⟨19,2,false⟩,⟨23,1,false⟩],163,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 421 0x40703fc03f200000000000407049203f800040704a403fa040704ab03fb00040704b203fd000000040704c104820000040704d4048500040704e104880000040704ef048b040704fb048d000000000407058d0493040705a0049400000000040705b3049a000000040705d204a000040705e804a3000000040705ff04a800000407069b04ac00040706b004af0000040706c604b40000040706e104b80000000407078304bf0000040707a704c400040707c104c7040707d204c900000000040707f504d10000040708a604d7000000000000040708a204e4000407089e04e70407088e04e9000407089b04ed0000000000000407088f04fc00000000040707ff0587040707ee058a00040707f8058e0000040707e30595040707e205980000040707d9059f0000040707c205a70000040707b205af000000000407078205bd040706fa05c00000040706d905c900040706c605cf040706bb05d3000407069505d90000000000000000000000000000000000000000000000000000000001a10083000384ace6bcbb8a9a02a9d494a592b601e9df92a4ff07040089000003a200
      (by decide) ⟨81, rfl⟩ (by decide +kernel)
  have blk134 : (⟨[⟨3,1,true⟩,⟨5,4,true⟩,⟨13,3,false⟩,⟨19,1,false⟩,⟨23,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk133 (.nil))
      400 456 0x407158899a2c916bc8792f70210b486bef0bccce61083facf83b2b210948edde1900704008900000001a1c5b585f6ddf2019debf1b1e1b6019f8afcae8c070400890000000006c2ff8ef7b5c30109a1d890bab4ebfb800986c4c2f1dfcd90098fd49788e8b2070400890295a1befaab01029eecd3ff9c988b0298a3e8c5cbb2029abea6ecb40704008904070500040705000000000000000000040703bf03b7040703cc03b800000000040703d903bd000000040703ee03c200040703fd03c40000000407048d03c90000040704a003cc00040704ae03cf0000040704bd03d20000040704d003d6000000040704e703db00000407058003df000407059203e20407059d03e400000000040705b503eb0000040705d703ef000000000000040705d403fa00040705d103fd040705d603ff00040705cf0482000000000000040705c7048e00000000040705bc0497040705c1049900040705ba049d0000040705b604a3040705ae04a50000040705a204ab00000407059204b200000407058704b900000000040704ee04c4040704ec04c70000000000000000000000000000000000000000000000000000000000000000000000000184008304070407040004070400000003c500
      (by decide) ⟨57, rfl⟩ (by decide +kernel)
  have blk135 : (⟨[⟨3,1,true⟩,⟨5,6,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩],157,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 429 0x16f4fb8f010695be83a083ecd504ebfba7baf5d20704008901e6f29ab7c3010583cda7efeaea03f9b489a9bb070400890000000003f8df86ef0106e7b9c49af899a5059bf7fd8c9bdb0704008901a9cba78bdd0105aca3b8d0efdc048cbcf1f5f4070400890000049eeebfc10105d685c9c6cf8c0499988cfe9a070400890787a3baa390bf01089bb890ab968cbc05efeef6f8fcbb070400890407060008998bb6bfb2ff0108f1e282a286978406a4cde6ddb0f2070400890407060004070407060004070407060003baead3d70107b9f8c89ee7e704ebe8fcf49307040089040704070600040704070600040705c897ad80cd01099bc0fca5fcd805a583b6d9c0070400890000040702c9cc9df8a90109f4a6acfff6bf05cb9587f2b20704008900000d9290bcada7df011285bef7a2e495cb0a8af2c682d6920704008904070600039b8084bb010ab8c4b1e2b9cb05de9df0beec0704008905bbcfaebefcd70113eaeeb1c09592c90acfdcee87cb830704008904070600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003aa00
      (by decide) ⟨78, rfl⟩ (by decide +kernel)
  have blk136 : (⟨[⟨3,1,true⟩,⟨5,6,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩],97,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk135 (.nil))
      400 414 0x407018091d0c8970108a8d0f19b9eb602badbf3acfc070400890000000002e4fda4ff0101cff8cba38e8bd50282b4f6b38ba2070400890407060004b9da82a70101e0c8f9ebbcabe8028cd2be81e1a3070400890407060003f7d5f79f0101f6d9c4e7e2dffe02a1d9f0c1bf8b070400890407060007e9c88f010289a7e3d7d0cea202acc3dbb2c6f20704008904070600028e8181870102c0a0f0e2d1a19c02c2e3d4b788a6070400890407060001f4e6cfe70105c4f4dce5c298d20396f4aeaff8860704008904b2ebe691c90105cab3f58dabfc039a87feab9c07040089000000000288c496bf0103cf94c8d5fda5ba03b0ddfb82e49b07040089040706000390bdabd7010481cdcfd8ea9efa03d8fb869582fa070400890407060001bbcaa1bf0104b6d0b0ef9eb0c603e6e2a1b283de07040089040706005eff8d8f01059397cf81f9ddc004aee3d9ef80cb070400890407060002deadaeb70105bfe380928beed804bde3bbd0e4fa070400890407060000000000000000000000000000000000000000000000000000000000000000000000000000000000039b00
      (by decide) ⟨48, rfl⟩ (by decide +kernel)
  have blk137 : (⟨[⟨3,1,true⟩,⟨5,6,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩],71,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk136 (.nil))
      400 513 0x407028b0286000000000407029f028c040702b1028d0000040702be029100040702d20294040702df029600040702ee02990000000000040703a102a300000000000407049a02b00407059002b200040705db02b70407068e02ba00000000040706c202c8040706fa02cc0000040707a302d70000040707c402e3000407079e02ed0000040707c102fd0000040707890390040707950397000000000407079203c30407078703cb0000040706ed03d600040706cc03dd000000000000040705c703f900040705870483040704e6048700040704990491000000000000006c00835fe8f3eef74b9ba0c8cf0203f4b0889ff2cdf00594a584a4e7da07b5d0cb99cb0704008900000a8f9f8c82bf0104dff6fa898aeac606a29bd39d929c0981dfedd0db070400890407050004070500000000000001b1aef0ebd7e401ea86b8c49602d0cea690070400890000000010b0ebbaf0dff7011196b4d5879a9f89921e8edfece7e7f0a836a5b481bb93ca0704008912a3ede5cac7010493f8b2e08b93be07a4dbefe48cc10d91c2bcf3c307040089040705007291daaf0179efad81effc9801afa382f2f08e07040089040706000297eeceb7010198bca998b6d19f01c999bfcbe3e307040089040706000000000000000000000000000407050004070500000003fe00
      (by decide) ⟨35, rfl⟩ (by decide +kernel)
  have blk138 : (⟨[⟨3,1,true⟩,⟨5,6,true⟩,⟨13,4,false⟩,⟨19,1,false⟩,⟨23,1,false⟩],119,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 458 0x40702ec02e7040702f202e8000000000407038102ed00000407039702f1000000000000040703b802fa00040703dc02fd040703ea02ff00040703fa0382000000000000040704b2038d00000000040705990397040705e00399000407068b039e0000040706e403a5040707bd03a70000040708af03af000004070aa303b7000004070dbe03c000000000040710fe03d1040711eb03d50000040712a603e100040711f003ea0407128403ef00040711f703f800000000000407128d049b0000000000040711cf04c8040710fe04d000040711ac04e3040711a604ee00000000040710ae05ab040710b905b9000004070fd605ec000004070f8506aa0004070ed006dd000004070dd50794000004070cb807a604070c8a07ac00000000040709b207cd040708e007d4000000000001be008302bf9dcaef048cf2eafb022eb1bebbcf86dbba2da9c1f5edbe9d2dd7998efcb7070400890baef0f6cd0102b6ecdbbb91aeff02afddc2f2b9fd02b28fd2c4fb070400890000000003c700
      (by decide) ⟨59, rfl⟩ (by decide +kernel)
  have blk139 : (⟨[⟨3,1,true⟩,⟨5,10,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩],71,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 429 0x40701e901d700040701f201da040701fc01db000000000407029401e2040702a901e40000040702b701e90000040702cd01ee00040702e201f30000040702f801f800000407039601fd040703ac01ff00000000040703d10287040703d702890000040703ed028f00040703e30294000000000000040703d702a400040703ce02a9040703c402ac00040703a302b2040703ab02b5000407038b02bb000000040702d502c9000000000000000000460083001acad0fc96fffb872ecea1a1d0d488548489beb79e07040089000001a6b0b6ef028a8dcdeb0205a8c3b2b5f3b89809a9a0a0a6b3cb10e79bbfd1e90704008900000407000004070007dee0a482a39b9a07e6c6eaed90a808eb8db3f8980704008900000000000180cbf3dbe58edcd401a9d8a4c9cfa9ea01f48694fb91d9070400890006e288e3fec3948b08f6ed9eaaf5cf0cebd3e0ebdc070400890000000009d295e7f1e1970114a5b7bda9ddc9b1c523cab3d89f8bc3a44092e0e5b2d2860704008912b69e9fa0b70104f4b1b5cafbf98208cde9f8a1a1980fc2b2afabda07040089040705000407050000000000000003aa00
      (by decide) ⟨35, rfl⟩ (by decide +kernel)
  have blk140 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩],45,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk112 (.cons blk118 (.cons blk120 (.cons blk129 (.cons blk131 (.cons blk132 (.cons blk134 (.cons blk137 (.cons blk138 (.cons blk139 (.nil)))))))))))
      400 596 0x5b8edf9fdd2ce09c5f1f1f8ab119aebfca10704008900000407000004070000030704070407040004070400000000000001caf3a6ff918501ccbfe6e5f301e7d2bbe3070400890000000000000000000000018ed9afceba01fa9afa8403c38ada07040089000000000006fb87dff2f107f1abf2a109a1a4a007040089000000000000000688c897dea508dcedc8f80dbab0d40704008900000000040702b093aacaccd5ff01028699fa92a5a2b89f02f98cf0b1a8d482070400890407040706000407060004b390bc97b6bfbf0102f997b4f5c6d2e89703f1dcf5aafaa0db0704008901d18ebae8ef01068c968ca4b6940885c0e4d4fe0704008904070600040706000000000000000000000000000000040705000407050000000000000000000407000000000307001ae9b08ef5dca4b7339fa4c2db95c46bc3dfc2c5c907040089000002b3e8a4c30127b4eeffee9f90854ba5faa28fdfde019dfff3fc87eb070400890407040000007ceab1f918fbd6e50251a784a49f86c1e70183de83d9c0f29c01e6fea6869389070400890004a3caf3c9cff8d106f79d80f7a5920c93d7d7c6cf070400890000000004d9cc95eb0103d4fe95fce0d3b506fffcc0f488ee0ed889bac7bb0704008904070500000000000001c88498b6aff802fe93bc84c106a1f2a5e8070400890000000004070baba8eceb013fe3e2be92a6a479ecba9eebc301ffd6feb48c070400890407040004070407040004070400000000000001c3ed8ec0a5039afc859c06fbcbff070400890407040000000000000000000407040700000000000000000000000004d100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)
  have blk141 : (⟨[⟨3,1,true⟩,⟨5,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩],25,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk12 (.cons blk31 (.cons blk60 (.cons blk94 (.cons blk140 (.nil))))))
      400 12 0xa00
      (by decide) ⟨12, rfl⟩ (by decide +kernel)
  exact closes_of_closedBelow (slots := [(3, 1, true), (5, 1, false), (13, 1, false), (19, 1, false), (23, 1, false)]) blk141
